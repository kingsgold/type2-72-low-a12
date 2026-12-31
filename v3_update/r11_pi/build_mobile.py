"""Package one bounded mobile-constituent wave. Never upload project directories."""
import argparse,json
from collect import run_data,HERE
from bundle import sources,pack,stage
from build_lp import lp_source


def main():
    p=argparse.ArgumentParser();p.add_argument('base');p.add_argument('--seconds',type=int,default=4800)
    p.add_argument('--limit',type=int,default=1500000);p.add_argument('--rng',type=int,default=721127)
    p.add_argument('--include-lp',action='store_true',help='Only if the separate bound job did not return')
    p.add_argument('--cover-from',help='Prepend a zero-cost graph cover using verified LP rows')
    p.add_argument('--census',help='Include any further verified tuple census witnesses')
    p.add_argument('--host',action='store_true',help='Build a separate bounded CPU-only host job')
    args=p.parse_args();assert 30<=args.seconds<=(16000 if args.include_lp else 16500) and 1<=args.limit<=10000000
    data=run_data(args.base);bank=data['table']['bins'];seeds=data['split']
    parents=[];profiles=set()
    for i,s in enumerate(seeds):
        if s['c']!=12:continue
        pair=[b for b in bank if b[0]==i]; assert len(pair)==2 and pair[0][1]==11
        # Deliberately diversify the input queue, not a proof of code equivalence.
        profile=json.dumps([b[4] for b in pair],sort_keys=True)
        if profile in profiles:continue
        assert pair[1][1]==12
        parents.append(dict(source=s['source'],split=i,e=s['e'],pure=s['pure'],min11=pair[0][3],bank12=pair[1][2:]))
        profiles.add(profile)
    assert parents
    f=sources()
    for name in ('frames.cu','movable.h','mobile.py'):f[name]=(HERE/name).read_text()
    if args.host:
        for name in ('cpu_scan.h','host_frames.cpp'):f[name]=(HERE/name).read_text()
    extra=list(data.get('result',{}).get('saved',[]))
    if args.census:
        audit=json.loads((HERE/f'lead_audit/census_{args.census}.json').read_text())
        assert audit['all_passed'] and audit['base']==args.base
        extra.extend(json.loads((HERE/z['file']).read_text()) for z in audit['new_verified'])
    prior=json.loads(f['prior.json']);prior['refs'].extend(dict(A12=x['A12'],rows=x['rows']) for x in extra)
    f['prior.json']=json.dumps(prior,separators=(',',':'))
    f['motion.json']=json.dumps(dict(parents=parents,prior_wl=[x['wl_hash'] for x in extra],**vars(args)))
    print('motion parents',len(parents),'limit',args.limit,'seconds',args.seconds)
    entry='combine.py'; budget=args.seconds+1600
    if args.include_lp:
        f.update(lp_source(args.base));entry='sprint.py';budget=args.seconds+3000
        f[entry]="""import subprocess
subprocess.run(['python3','-u','-B','frame_lp.py'],check=True,timeout=1650)
subprocess.run(['python3','-u','-B','combine.py'],check=True,timeout=RUNTIME)
""".replace('RUNTIME',str(args.seconds+1300))
    if args.cover_from:
        from build_cover import cover_source
        assert not args.include_lp
        f.update(cover_source(args.base,args.cover_from))
        f['sprint.py']="""import subprocess
subprocess.run(['python3','-u','-B','zero_cover.py'],check=True,timeout=120)
subprocess.run(['python3','-u','-B','combine.py'],check=True,timeout=RUNTIME)
""".replace('RUNTIME',str(budget))
        entry='sprint.py';budget+=160
    stem='host' if args.host else 'motion'
    pack(f,HERE/f'job_{stem}.py',entry,budget)
    stage(f'job_{stem}.py',f'kg_{stem}.py',budget)

if __name__=='__main__':main()
