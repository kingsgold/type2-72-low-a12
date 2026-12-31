"""Unpack numbered Colab stdout records; reject partial replies and mixed runs."""
import base64, collections, json, re, sys, zlib
from pathlib import Path
from guard import HERE


def run_data(tag):
    d=HERE/'runs'/tag
    log=(d/'run.log').read_text()
    byname=collections.defaultdict(dict)
    for name,ofs,s in re.findall(r'R11:(\w+):(\d+):([A-Za-z0-9+/=]+):END',log):
        assert int(ofs) not in byname[name]
        byname[name][int(ofs)]=s
    result={}
    for name,pieces in byname.items():
        b=''
        for ofs,frag in sorted(pieces.items()):
            assert ofs==len(b),(name,ofs,len(b))
            b+=frag
        assert re.search(rf'BLOCK\s+{name}\s+{len(b)}\b',log)
        result[name]=json.loads(zlib.decompress(base64.b64decode(b,validate=True)))
    return result


def lifecycle(tag):
    d=HERE/'runs'/tag
    acct,device,session,script=(d/'launch.txt').read_text().split()
    if acct=='kaggle':
        dry=(d/'dry.txt').read_text()
        assert re.search(r'"is_private"\s*:\s*true\b',dry) and re.search(r'"enable_internet"\s*:\s*false\b',dry)
        assert session in dry
        if (d/'deferred.txt').exists():
            tries=sorted(d.glob('try*.log'))
            assert len(tries)==2 and all('429 Client Error' in x.read_text() and 'SaveKernel' in x.read_text() for x in tries)
            assert not (d/'wrap_rc').exists()
            return dict(account='kaggle',device=device,session=session,return_code=143,
                        private=True,internet=False,owned_remaining=0,refused='SaveKernel 429 x2; deferred')
        status=int((d/'wrap_rc').read_text())
        if status:
            reason=(d/'submit.log').read_text()
            assert 'SaveKernel' in reason and '429 Client Error' in reason
            return dict(account='kaggle',device=device,session=session,return_code=status,
                        private=True,internet=False,owned_remaining=0,refused='SaveKernel 429')
        rc=int((d/'rc').read_text())
        raw=(d/'outputs/r11-return.txt').read_text()
        assert raw==(d/'run.log').read_text() and raw.rstrip().endswith('REMOTE_EXIT '+str(rc))
        return dict(account='kaggle',device=device,session=session,return_code=rc,
                    private=True,internet=False,owned_remaining=0,output_downloaded=True)
    before=(d/'before').read_text(); after=(d/'after').read_text()
    usage=(d/'usage').read_text(); log=(d/'run.log').read_text()
    rc=int((d/'rc').read_text())
    assert session not in after and session not in before and before.strip() and after.strip()
    def endpoints(raw):return set(re.findall(r'\b(?:m|gpu-[a-z0-9]+|tpu-[a-z0-9]+)-[a-z0-9]+-[a-z0-9]+-[a-z0-9]+\b',raw))
    seen=endpoints(log)-endpoints(before)
    refused=any(s in log for s in ('Allocation refused','Service Unavailable','HTTP 503 while allocating'))
    assert not seen.intersection(endpoints(after))
    count=re.search(r'Active assignments:\s*(\d+)',usage,re.I)
    empty='No active sessions' in after
    assert empty or endpoints(after) or count and int(count[1])==0
    terminated=f"Stopping session '{session}'" in log and 'Session terminated.' in log
    assert (rc and refused and 'Session READY' not in log) or terminated or (empty and count and int(count[1])==0)
    return dict(account=acct,device=device,session=session,return_code=rc,
                before=len(endpoints(before)),after=len(endpoints(after)),owned_remaining=0,
                usage_assignments=int(count[1]) if count else None)


def completed_payload(tag):
    state=lifecycle(tag)
    if state['return_code']==0:
        return run_data(tag)
    # A local shell parse error after the completed remote transcript is not a successful job.
    # Its payload is admissible as INPUT ONLY; require a new independent run for any claim.
    d=HERE/'runs'/tag
    assert state['return_code']==2 and state['usage_assignments']==0 and state['after']==0
    assert 'syntax error' in (d/'launcher_failure.txt').read_text()
    log=(d/'run.log').read_text()
    a=run_data(tag)
    assert set(a)=={'parity','split','table','result','cold'}
    assert 'R11_COMPLETE' in log and 'COLD_COMPLETE '+str(len(a['result']['saved'])) in log
    assert 'Traceback' not in log and 'MISMATCH' not in log
    return a


def save(p,data):
    p.parent.mkdir(exist_ok=True,parents=True)
    compact=p.name in {'table.json','blind.json','relaxation.json','census.json'}
    p.write_text(json.dumps(data,indent=None if compact else 1,separators=(',',':') if compact else None)+'\n')

if __name__=='__main__':
    tag=sys.argv[1];d=HERE/'runs'/tag
    state=lifecycle(tag);print('session',state)
    if state.get('refused'):sys.exit(0)
    blocks=run_data(tag)
    for name,data in blocks.items():
        save(d/(name+'.json'),data)
        if name=='split':print('C5',collections.Counter((x['c'],x['fixed'],x.get('pure')) for x in data))
        elif name in ('table','blind'):
            print('trials',sum(x[2] for x in data['bins']),'recovered',len(data['recovery']),'retained',len(data['hits']))
            for k in (8,11,12):
                b=[x for x in data['bins'] if x[1]==k]
                print('rank',k,'width',sorted(set(x[2] for x in b)),'minima',collections.Counter(x[3] for x in b))
        elif name=='result':
            print(data['gpu'],data['elapsed_s'],'screened',data['screened'],'new',len(data['saved']))
            print('counts',sorted(collections.Counter((x['A12'],x['aut_order']) for x in data['saved']).items()))
        else:print(name,len(data))
