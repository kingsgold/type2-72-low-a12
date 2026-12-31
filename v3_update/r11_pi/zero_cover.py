"""Cloud only: build an explicit non-clique certificate for each residual cost vector."""
import base64,collections,json
from pathlib import Path
from seeds import span
from remote import emit
from zero_check import verify_record


def produce(z):
    index={x:i for i,x in enumerate(z)}
    neighbors=[{index[x^y] for y in z if x^y in index} for x in z]
    data=bytearray();counts=collections.Counter()
    def fill(avail,k):
        counts[k]+=1
        if len(avail)<k:return
        if k<=1:raise ValueError('counterexample to the clique exclusion')
        # First-fit assign whole independent sets in order of descending degree.
        left=avail.copy();colors={}
        order=sorted(avail,key=lambda i:(-len(neighbors[i]&avail),i))
        for c in range(1,k):
            allowed=left.copy()
            for i in order:
                if i in allowed:
                    colors[i]=c;left.remove(i);allowed.difference_update(neighbors[i])
            if not left:break
        data.extend(colors.get(i,0) for i in sorted(avail))
        active=avail.copy()
        for i in sorted(left):
            active.remove(i);fill(active&neighbors[i],k-1)
    fill(set(range(len(z))),11)
    return base64.b64encode(data).decode(),dict(counts)


def anchor(f):
    table={}
    for w in span(f):
        y=w>>12
        if y.bit_count()==2:
            x=w&4095;x=min(x,x^4095)
            assert table.setdefault(y,x)==x
    assert len(set(table.values()))==len(table)==66
    return [table[2048|(1<<j)] for j in range(11)]


def main():
    request=json.loads(Path('cover.json').read_text());records=[]
    for x in request:
        delta=x['delta'];z=[t for t,d in zip((i for i in range(2048) if i.bit_count()%4==2),delta,strict=True) if not d]
        assert len(z)==330
        data,nodes=produce(z)
        rec=dict(colors=data,nodes=nodes,anchor=anchor(x['f']),source=x['ids'][0])
        summary=verify_record(rec,delta,x['f'])
        print('COVER_PROVED',rec['source'],len(x['ids']),summary,flush=True)
        records.append(rec)
    emit('cover',records);print('COVER_COMPLETE',len(records),flush=True)

if __name__=='__main__':main()
