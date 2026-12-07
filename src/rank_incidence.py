"""Rank cyclic neighbourhoods for the exceptional vertices using integer subset histograms."""
import csv, math, random
from itertools import combinations
from collections import Counter
from functools import lru_cache
from pathlib import Path

def cyclic_neighborhoods(p, offsets, count):
    return [sum(1<<((j+s)%p) for s in offsets) for j in range(count)]

def histogram(p, neighbors):
    h=len(neighbors)
    forbid=[sum(1<<j for j,y in enumerate(neighbors) if y>>i&1) for i in range(p)]
    blocked=[0]*(1<<p)
    counts=Counter()
    for chosen in range(1<<p):
        if chosen:
            bit=chosen & -chosen
            blocked[chosen]=blocked[chosen^bit]|forbid[bit.bit_length()-1]
        counts[(chosen.bit_count(),h-blocked[chosen].bit_count())]+=1
    return tuple((i,j,n) for (i,j),n in counts.items())

@lru_cache(None)
def moments(c,x):
    y=1+x
    U=1-y**(-c)
    ud=c*x*y**(-c-1)/U
    uv=ud-c*(c+1)*x*x*y**(-c-2)/U-ud**2
    H=1+x/y
    hd=x/y**2/H
    hv=hd-2*x*x/y**3/H-hd**2
    return U,ud,uv,H,hd,hv

def ranking_score(hist,p,c,x):
    U,ud,uv,H,hd,hv=moments(c,x)
    z=ex=ex2=0.0
    for i,j,n in hist:
        w=n*U**i*H**j
        mean=i*ud+j*hd
        z+=w
        ex+=w*mean
        ex2+=w*(i*uv+j*hv+mean**2)
    m=ex/z
    v=ex2/z-m*m
    b=math.log(z)/math.log(H)
    size=p*c+b
    dif=b*hd-m
    var=size*x/(1+x)**2+(v+b*hv)/2
    return 4*var*size/dif**2 if dif>0 else math.inf,b

def design_set(p,d,rng):
    out={tuple(range(d))}
    avail=list(range(1,p))
    for _ in range(5): out.add(tuple(sorted((0,*rng.sample(avail,d-1)))))
    return sorted(out)
def main():
    rng=random.Random(731019)
    rows=[]
    for p in [7,9,11,12,13,15]:
        for d in range(3,min(p,8)):
            for offsets in design_set(p,d,rng):
                for h in sorted(set([p//2,3*p//4,p])):
                    hist=histogram(p,cyclic_neighborhoods(p,offsets,h))
                    for c in (4,5):
                        for x in (0.6875,0.75,0.8125,0.875,0.9375,1.0,1.125):
                            est,b=ranking_score(hist,p,c,x)
                            rows.append((est,p,c,d,h,offsets,x,b))
    base=Path(__file__).resolve().parents[1]
    with (base/'data/incidence_ranking.tsv').open('w') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['estimate','p','c','degree','h','offsets','tilt','high_per_module'])
        for row in sorted(rows): w.writerow(row)
    for name,setrows in [('unit',[r for r in rows if r[6]==1]),('all tilts',rows)]:
        print(name,len(setrows),'rows (ranking only)')
        for r in sorted(setrows)[:4]: print(r)
if __name__=='__main__':
    main()
