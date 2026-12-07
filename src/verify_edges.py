"""Independent verifier. Reads only explicit vertices, edges and a proposed coefficient vector.
Uses only Python's standard library. It does not import the construction or search code."""
import argparse, json
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path

@lru_cache(None)
def binpoly(n,weight=1):
    return tuple(comb(n,k)*weight**k for k in range(n+1))

def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            out[i+j]+=v*w
    return tuple(out)

def powpoly(v,n):
    out=(1,)
    while n:
        if n%2:out=mul(out,v)
        n//=2
        if n:v=mul(v,v)
    return out

def components(vertices, adj):
    rem=set(vertices)
    out=[]
    while rem:
        first=rem.pop()
        part={first}
        todo=[first]
        while todo:
            v=todo.pop()
            for w in adj[v]:
                if w in rem:
                    rem.remove(w)
                    todo.append(w)
                    part.add(w)
        out.append(part)
    return out

def require(ok,what):
    if not ok:raise ValueError(what)

def check_field(certificate, key, value):
    require(key in certificate, f"missing certificate field: {key}")
    require(json.dumps(certificate[key], sort_keys=True) == json.dumps(value, sort_keys=True),
            f"certificate differs at {key}")

def run(folder):
    vertices=list(map(int,(folder/'vertices.txt').read_text().split()))
    n=len(vertices); m=n//2
    require(vertices==list(range(n)) and n==2*m,'vertex labels')
    graph=[set() for _ in vertices]
    ecount=0
    for line in (folder/'edges.tsv').read_text().splitlines():
        u,v=map(int,line.split())
        require(0<=u<m<=v<n and v not in graph[u],'simple graph and two colour classes')
        graph[u].add(v); graph[v].add(u); ecount+=1
    require(len(components(vertices,graph))==1,'connectedness')
    require(all(m+i in graph[i] for i in range(m)),'specified perfect matching')
    # Reflexive, transitive relation iRj iff {i,m+j} is an edge.
    rows=[sum(1<<(j-m) for j in graph[i]) for i in range(m)]
    for i in range(m):
        require(all((rows[j-m] & ~rows[i])==0 for j in graph[i]),'transitivity')
    # Certificate of well-coveredness: a maximal set missing both matched vertices
    # would contain m+j and k with iRj and kRi, hence the edge {k,m+j}.
    leaves=[i for i in range(m) if len(graph[i])==1]
    centers={next(iter(graph[i])) for i in leaves}
    require(len(centers)==len(leaves),'distinct private leaves')
    low=set(range(m))-set(leaves)
    require(low,'nonempty lower side')
    universal={v for v in centers if low<=graph[v]}
    special=centers-universal
    require(bool(universal),'nonempty complete join separator')
    core=set(vertices)-set(leaves)-centers
    blocks=components(core,graph)
    bicliques=[]
    for block in blocks:
        x=block & low
        y=block-x
        require(len(x)==len(y)>0 and all(y==graph[i]&core for i in x),'balanced complete biclique')
        bicliques.append((x,y))
    sizes=[len(x) for x,y in bicliques]
    require(len(set(sizes))==1,'uniform biclique size for this verifier')
    c=sizes[0]
    # Incidence of an exceptional centre with lower bicliques, extracted from the edge list.
    ordered=sorted(special)
    p=len(blocks)
    inc=[set() for _ in range(p+len(ordered))]
    for j,v in enumerate(ordered):
        for i,(x,_) in enumerate(bicliques):
            intersection=x & graph[v]
            require(not intersection or intersection==x,'whole-biclique neighbourhood')
            if intersection:
                inc[i].add(p+j)
                inc[p+j].add(i)
    basic=tuple(1 if k==0 else 2*comb(c,k) for k in range(c+1))
    @lru_cache(None)
    def local_term(w,z):
        return mul(binpoly(w),powpoly(basic,z))
    def local(part):
        ids=sorted(i for i in part if i<p)
        high=sorted(j for j in part if j>=p)
        block_id={v:k for k,v in enumerate(ids)}
        neighbors=[sum(1<<block_id[i] for i in inc[v]) for v in high]
        h=len(high); qty=len(ids)
        # Select subsets on the high side, opposite to the discovery formula.
        # Only the cardinality and the number of blocked lower bicliques affect the count.
        counts=Counter()
        masks=[0]*(1<<h)
        for sub in range(1<<h):
            if sub:
                t=sub & -sub
                masks[sub]=masks[sub^t]|neighbors[t.bit_length()-1]
            counts[(sub.bit_count(),masks[sub].bit_count())]+=1
        ans=[0]*(c*qty+h+1)
        for (j,blocked),num in counts.items():
            poly=local_term(h-j+c*blocked,qty-blocked)
            for k,w in enumerate(poly):ans[k+j]+=num*w
        return tuple(ans),1<<h,(qty,h)
    u=len(universal); h=len(special); b=len(leaves)
    # No ordinary centre chosen. Its private leaf can then be freely selected.
    zero=binpoly(u)
    hist=Counter(); subsets=0
    for part in components(range(len(inc)),inc):
        pol,work,shape=local(part)
        zero=mul(zero,pol)
        hist[shape]+=1;subsets+=work
    # At least one ordinary centre chosen. Every lower X is unavailable.
    # Count choices by number of chosen ordinary centres, using positive binomial coefficients.
    ordinary=[0]*(u+1)
    for j in range(1,u+1):
        ways=comb(u,j)
        for z,coef in enumerate(binpoly(u-j)): ordinary[j+z]+=ways*coef
    positive=mul(mul(binpoly(len(low)),binpoly(h,2)),ordinary)
    require(len(positive)==len(zero)==m+1,'polynomial degree')
    s=[z+w for z,w in zip(zero,positive,strict=True)]
    require(s[0]==1 and s[1]==n and s[2]==comb(n,2)-ecount and s[-1]>0,'low degrees and independence number')
    proposed=json.loads((folder/'certificate.json').read_text())
    check_field(proposed, 'coefficients', s)
    lc=[k for k in range(1,m) if s[k-1]*s[k+1]>s[k]**2]
    valleys=[k for k in range(1,m) if s[k-1]>s[k]<s[k+1]]
    check_field(proposed, 'lc_failures', lc)
    check_field(proposed, 'strict_dips', valleys)
    # Once a decrease has occurred any later increase precludes weak unimodality.
    descended=False
    is_unimodal=True
    for a0,b0 in zip(s,s[1:]):
        if a0>b0:descended=True
        if descended and a0<b0:is_unimodal=False
    # Generic sample graphs may have a minimal certificate. The two named
    # release witnesses carry the complete certificate and an explicit claim.
    claimed_rank = {"witness_lc": 324, "witness_unimodal": 369}.get(folder.name)
    if folder.name == "witness_lc":
        require(m == 683 and claimed_rank in lc and is_unimodal, "release log-concavity claim")
    elif folder.name == "witness_unimodal":
        require(m == 695 and not is_unimodal and claimed_rank in valleys, "release unimodality claim")
    maximum = max(s)
    fields = {"order": n, "edges": ecount, "alpha": m, "unimodal_allowing_plateaus": is_unimodal,
              "global_maxima": [j for j, value in enumerate(s) if value == maximum]}
    if claimed_rank is not None or "local" in proposed:
        at = claimed_rank if claimed_rank is not None else proposed["local"]["index"]
        require(type(at) is int and 1 <= at < m, "local index must be internal")
        left, middle, right = s[at - 1:at + 2]
        fields["local"] = {"index": at, "s_previous": left, "s_at": middle, "s_next": right,
                           "lc_defect": left * right - middle * middle,
                           "left_minus_center": left - middle, "right_minus_center": right - middle}
    for key, value in fields.items():
        if claimed_rank is not None or key in proposed:
            check_field(proposed, key, value)
    print('weak unimodality',is_unimodal)
    print('WITNESS',folder.name,'vertices',n,'edges',ecount,'alpha',m)
    print('simple bipartite connected; perfect matching size',m,'all',ecount,'relation edges tested for transitivity')
    print('bicliques',p,'size',c,'ordinary centres',u,'exceptional centres',h)
    print('independent component shapes (lower blocks, upper centres):',sorted(hist.items()),'upper-subset cases across components',subsets)
    print('matched every coefficient:',len(s),'LC failures',lc,'strict dips',valleys)
    return s

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('folders',nargs='+',type=Path)
    args=parser.parse_args()
    for folder in args.folders:run(folder)
