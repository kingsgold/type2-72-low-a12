"""A single private submission: independent table replay, cold checks and LP."""
import json,sys
from build_lp import lp_source
from package import HERE,pack
from stage_kaggle import stage
sys.path.insert(0,str(HERE/'lead_audit'))
from check import check_inputs

if __name__=='__main__':
    data=check_inputs(sys.argv[2]);data.update(lp_source(sys.argv[1]))
    # Compare all rows and bins on return, not an on-device digest. No previous hits
    # are given to the GPU except for the six witnesses and calibration minima.
    del data['expected.json']
    data['entry.py']='''import json,subprocess
from pathlib import Path
from remote import checked,emit,gpu_run
import cold
raw=checked(['nvidia-smi','--query-gpu=compute_cap,name','--format=csv,noheader']).splitlines()[0]
print('DEVICE',raw,flush=True)
arch='sm_'+raw.split(',')[0].strip().replace('.','')
checked(['nvcc','-std=c++17','-O3','-arch='+arch,'glue.cu','-o','glue'],110)
inputs=json.loads(Path('cold.json').read_text())
seeds=inputs['seeds']
for i,orig,pure,other in inputs['recovery']:seeds[i]['pure']=pure
actual=gpu_run(seeds)
emit('blind',actual)
cold.main()
subprocess.run(['python3','-B','-u','frame_lp.py'],check=True,timeout=1700)
'''
    if '--cpu' in sys.argv:
        data['entry.py']="""import subprocess
subprocess.run(['python3','-B','-u','cold.py'],check=True,timeout=1250)
subprocess.run(['python3','-B','-u','frame_lp.py'],check=True,timeout=1700)
"""
        pack(data,HERE/'confirm_cpu.py','entry.py',3100)
    else:
        pack(data,HERE/'confirm.py','entry.py',3200)
        stage('confirm.py','kg_confirm.py',3400)
