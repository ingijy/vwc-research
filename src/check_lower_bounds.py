"""Exact arithmetic and small graph stress checks for the double-counting proof."""
from fractions import Fraction
from itertools import combinations, permutations
from collections import Counter
from math import comb

def check_graph(n,edges):
    ne=[0]*n
    for u,v in edges:
        ne[u]|=1<<v;ne[v]|=1<<u
    if 0 in ne:return False
    independent=[]
    for mask in range(1<<n):
        seen=0
        for v in range(n):
            if mask>>v&1:seen|=ne[v]
        if not mask&seen:
            free=((1<<n)-1) & ~(seen|mask)
            independent.append((mask,free))
            if free==0 and mask.bit_count()!=n//2:
                return False
    m=n//2
    hist=Counter(mask.bit_count() for mask,y in independent)
    for k in range(1,m):
        q=m-k+1
        ordered=degree=points=0
        for mask,free in independent:
            if mask.bit_count()!=k-1:continue
            d=free.bit_count()
            assert q<=d<=2*q
            e=sum((free&~(ne[v]|(1<<v))).bit_count() for v in range(n) if free>>v&1)
            assert e<=d*d-3*d+2*q<=(q-1)*(3*d-2*q)
            ordered+=e;degree+=d;points+=1
        assert points==hist[k-1] and degree==k*hist[k] and ordered==k*(k+1)*hist[k+1]
        assert 8*(k+1)*q*hist[k-1]*hist[k+1]<9*k*(q-1)*hist[k]**2
    return True

def small_census():
    for n in [2,4,6]:
        pairs=list(combinations(range(n),2));pos={e:j for j,e in enumerate(pairs)}
        perms=list(permutations(range(n)))
        seen=set();classes=good=labelled=0
        for mask in range(1<<len(pairs)):
            if mask in seen:continue
            classes+=1
            e=[x for j,x in enumerate(pairs) if mask>>j&1]
            orbit={sum(1<<pos[tuple(sorted((f[u],f[v])))] for u,v in e) for f in perms}
            seen.update(orbit)
            if check_graph(n,e):good+=1;labelled+=len(orbit)
        assert len(seen)==1<<len(pairs)
        print('all simple graph classes',n,classes,'VWC classes',good,'labelled VWC',labelled)

def algebra():
    for q in range(2,48):
        for d in range(q,2*q+1):
            assert (q-1)*(3*d-2*q) - (d*d-3*d+2*q)==(d-q)*(2*q-d)
        for den in [1,2,5]:
            for num in range(q*den,2*q*den+1):
                x=Fraction(num,den)
                assert 9*x*x-8*q*(3*x-2*q)==(3*x-4*q)**2
    for m in range(2,36):
        ds=[k for k in range(1,m) if k*(m-k)>8*(m+1)]
        if m<=33:assert not ds
        min_quad=min(6*k*k-(7*m+1)*k+2*m*(m+1) for k in range(1,m))
        assert min_quad>=0
        if m>=32:print('m',m,'indices beyond 9/8 LC criterion',ds,'minimum no-rise quadratic',min_quad)
    for k in range(1,36):
        assert 6*k*k-239*k+2380==(k-20)*(6*k-119)
        assert 6*k*k-246*k+2520==6*(k-20)*(k-21)
    print('identity and threshold checks passed')
if __name__=='__main__':
    small_census()
    algebra()
