"""Private single-slug Kaggle submit gate, executed by kaggle.sh under its lock."""
from pathlib import Path
import json,random,subprocess,sys,time

def main():
    directory=Path(sys.argv[1]);args=sys.argv[2:]
    assert args[0]=='run' and '--no-internet' in args and '--public' not in args
    assert args[args.index('--slug')+1]=='code72-r11pi'
    prev=Path('runs/kg01/submit.log')
    state=Path('runs/kaggle-backoff.json')
    if state.exists():
        last=json.loads(state.read_text())
    else:
        last={'count':1,'ts':prev.stat().st_mtime} if prev.exists() and '429 Client Error' in prev.read_text() else {'count':0,'ts':0}
    rng=random.SystemRandom()
    for attempt in range(4):
        stage=last['count']; delay=(0,90,180,300)[min(stage,3)]
        not_before=last['ts']+delay
        jitter=rng.randint(30,90)
        seconds=max(not_before-time.time(),0)+jitter
        print('KAGGLE_GATE',attempt,'backoff_floor',delay,'jitter',jitter,flush=True)
        time.sleep(seconds)  # mandatory pre-submit throttling, never a poll loop
        path=directory/f'try{attempt}.log'
        with path.open('x') as out:
            p=subprocess.run(['kaggle-wrap',*args],stdout=out,stderr=subprocess.STDOUT)
        result=path.read_text()
        (directory/'submit.log').write_text(result)
        limited='SaveKernel' in result and '429 Client Error' in result
        last={'count':stage+1 if limited else 0,'ts':time.time()}
        state.write_text(json.dumps(last)+'\n')
        if not limited or stage>=3:return p.returncode
        print('SAVEKERNEL_RATE_LIMIT',last['count'],flush=True)
    return 1

def colab_backoff():
    runs=Path('runs')
    stamps=[p for p in runs.glob('*/rc') if not (p.parent/'dry.txt').exists()]
    if not stamps:return
    stamp=max(stamps,key=lambda p:p.stat().st_mtime)
    if stamp.read_text().strip()=='0':return
    log=stamp.parent/'run.log'
    if not log.exists() or '503 while allocating' not in log.read_text():return
    delay=random.SystemRandom().randint(30,60)
    seconds=max(0,stamp.stat().st_mtime+delay-time.time())
    print('COLAB_503_BACKOFF',delay,'remaining',round(seconds,1),flush=True)
    if seconds:time.sleep(seconds)

if __name__=='__main__':
    if sys.argv[1:]==['--colab']:colab_backoff()
    else:raise SystemExit(main())
