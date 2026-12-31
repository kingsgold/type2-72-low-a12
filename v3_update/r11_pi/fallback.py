"""One bounded, serial Colab/Kaggle handoff for the same motion wave.
No retry on an accepted, ambiguous or failed computation. No session management
outside launch.sh and no periodic polling. A fresh local tag is mandatory.
"""
import os,re,subprocess,sys
from collect import HERE,lifecycle


def handoff(routes):
    assert __debug__ and 1<=len(routes)<=3
    os.chdir(HERE)
    for provider,device,tag in routes:
        assert re.fullmatch('[a-z0-9-]+',tag) and not (HERE/'runs'/tag).exists()
        host=device in ('V5E1','V6E1','standard','cpu')
        sec=4450 if host else 14000
        job='host' if host else 'motion'
        if provider=='kaggle':
            assert device in ('t4','cpu')
            cmd=['bash','kaggle.sh',device,tag,f'kg_{job}.py',str(sec)]
        else:
            assert provider in ('20118','20108','0780','auto')
            cmd=['bash','launch.sh',provider,device,tag,f'job_{job}.py',str(sec)]
        print('WAVE_ROUTE',provider,device,tag,flush=True)
        rc=subprocess.run(cmd).returncode
        state=lifecycle(tag)
        assert not state['owned_remaining']
        if not rc:
            assert state['return_code']==0
            print('WAVE_ACCEPTED',tag,flush=True);return 0
        if provider=='kaggle':
            if state.get('refused')!='SaveKernel 429':return rc
        else:
            log=(HERE/'runs'/tag/'run.log').read_text()
            if 'Session READY' in log or not any(s in log for s in ('Allocation refused','HTTP 503 while allocating')):return rc
        print('WAVE_REFUSED',tag,flush=True)
    print('WAVE_CAPACITY_EXHAUSTED',flush=True)
    return 1

if __name__=='__main__':raise SystemExit(handoff([a.split(':') for a in sys.argv[1:]]))
