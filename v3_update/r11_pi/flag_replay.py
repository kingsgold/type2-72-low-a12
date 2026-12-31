"""Cloud CPU: independent exact incidence bounds for the 151 fixed witnesses.
No WL hash or automorphism option is requested from the extractor.
"""
from collections import Counter
import json,subprocess
from pathlib import Path
from remote import checked,emit,extract
from seeds import rref


def colors(values):
    ids={x:i for i,x in enumerate(sorted(set(values)))}
    return [ids[x] for x in values]


class Incidence:
    def __init__(self,rows,words):
        self.rows=[int(x[::-1],2) for x in rows]
        assert len(words)==len(set(words)) and len(rref(self.rows))==len(self.rows)==36
        assert all(w.bit_count()==12 and 0<w<1<<72 and all(not (w&r).bit_count()%2 for r in self.rows) for w in words)
        self.points=[[j for j in range(72) if w>>j&1] for w in words]
        self.inc=[[] for _ in range(72)]
        for i,s in enumerate(self.points):
            for j in s:self.inc[j].append(i)
        masks=[sum(1<<i for i in s) for s in self.inc]
        assert all(x.bit_count()*6==len(words) for x in masks)
        self.co=[[ (x&y).bit_count() for y in masks] for x in masks]
        self.inter=[]
        for w in words:
            cnt=Counter((w&v).bit_count() for v in words)
            assert set(cnt)<={0,2,4,6,12} and cnt[12]==1
            self.inter.append(tuple(cnt[j] for j in (0,2,4,6)))
        self.word_color=colors(self.inter)
        self.n=[sum(x[j] for x in self.inter)//2 for j in range(4)]

    def cells(self,pins):
        # Color IDs are ranks of complete integer tuples, never digests. The
        # coloring is canonical relative to an ordered list of pinned points.
        col=[0]*72
        for i,j in enumerate(pins,1):col[j]=i
        wc=self.word_color
        while True:
            prev=len(set(col)),len(set(wc))
            wc=colors([(wc[i],tuple(sorted(col[j] for j in s))) for i,s in enumerate(self.points)])
            col=colors([(col[j],tuple(sorted(zip(col,self.co[j]))),tuple(sorted(wc[x] for x in self.inc[j]))) for j in range(72)])
            sizes=len(set(col)),len(set(wc))
            if sizes==prev:break
        block=[[] for _ in range(sizes[0])]
        for i,k in enumerate(col):block[k].append(i)
        return block

    def chain(self):
        pins=[];factors=[];upper=1
        while True:
            cells=self.cells(pins)
            if len(cells)==72:return dict(points=pins,factors=factors,upper=upper)
            part=min((c for c in cells if len(c)>1),key=lambda c:(len(c),c[0]))
            pins.append(part[0]);factors.append(len(part));upper*=len(part)

    def exact(self):
        # Only used for a loose bound. Exhaust the images of one base. A
        # discrete pair of partitions leaves at most one coordinate map; its
        # Gram tests against the self-dual row space decide membership.
        levels=[];pins=[]
        while True:
            cells=self.cells(pins);levels.append(cells)
            if len(cells)==72:break
            pins.append(min((c for c in cells if len(c)>1),key=lambda c:(len(c),c[0]))[0])
        stats=Counter();maps=set()
        def visit(path):
            stats['nodes']+=1
            if stats['nodes']>30000:raise RuntimeError('flag tree budget exceeded')
            k=len(path);src=levels[k];dst=self.cells(path)
            if list(map(len,src))!=list(map(len,dst)):
                stats['size_rejections']+=1;return
            if k<len(pins):
                block=next(i for i,s in enumerate(src) if pins[k] in s)
                for y in dst[block]:visit(path+[y])
                return
            image=[0]*72
            for (a,),(b,) in zip(src,dst,strict=True):image[a]=b
            assert sorted(image)==list(range(72)) and [image[x] for x in pins]==path
            for w in self.rows:
                y=sum(1<<j for i,j in enumerate(image) if w>>i&1)
                if any((y&r).bit_count()%2 for r in self.rows):
                    stats['gram_rejections']+=1;return
            assert tuple(image) not in maps
            maps.add(tuple(image));stats['accepted']+=1
        visit([])
        return dict(stats,pins=pins,order=len(maps))


def main():
    cases=json.loads(Path('flags.json').read_text())
    checked(['g++','-std=c++20','-O3','-march=native','extract.cpp','-o','extract'])
    reports=[]
    for i,case in enumerate(cases):
        raw=extract(case['rows'],False);assert raw['A12']==case['A12'] and not raw['A4'] and not raw['A8']
        words=sorted(int(x['word'][::-1],2) for x in raw['w12'])
        assert len(words)==case['A12']
        inc=Incidence(case['rows'],words);assert inc.n==case['N0246']
        chain=inc.chain();grp=case['aut_order']
        assert chain['upper']%grp==0
        row=dict(index=i,rank=len(rref(words)),chain=chain,order=grp)
        if chain['upper']!=grp or case['pair_upper'] is None:
            row['exact']=inc.exact();assert row['exact']['order']==grp
        if case['pair_upper'] is None:
            row['words']=[format(w,'018x') for w in words]
        reports.append(row)
        if i%50==0:print('FLAGS',i+1,'of',len(cases),flush=True)
    emit('flags',reports)
    print('FLAGS_COMPLETE',len(reports),flush=True)

if __name__=='__main__':main()
