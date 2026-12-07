"""Construct a graph and its polynomial, conditioning on the occupied lower X-blocks."""
from collections import Counter
from functools import lru_cache
from math import comb
from phase_polynomials import multiply, product_powers

def module_histogram(p, neighborhoods):
    masks=[sum(1<<v for v in subset) for subset in neighborhoods]
    return Counter((chosen.bit_count(),sum(not (chosen & s) for s in masks))
                   for chosen in range(1<<p))

@lru_cache(None)
def module_polynomial(c,p,neighborhoods):
    h=len(neighborhoods)
    hist=module_histogram(p,neighborhoods)
    active=[comb(c,j) for j in range(1,c+1)] # ((1+x)^c-1)/x
    out=[0]*(c*p+h+1)
    for (i,free),multiplicity in hist.items():
        vec=product_general([([1,1],c*(p-i)+h-free),(active,i),([1,2],free)])
        for k,n in enumerate(vec):
            out[k+i]+=multiplicity*n
    return tuple(out)

def product_general(factors):
    # Active/constant term may be c rather than 1; ordinary schoolbook powering.
    p=[1]
    for f,exp in factors:
        cur=f
        while exp:
            if exp & 1: p=multiply(p,cur)
            exp//=2
            if exp: cur=multiply(cur,cur)
    return p

def parsed_modules(spec):
    for mod in spec['modules']:
        p=mod['p']
        nei=tuple(tuple(v) for v in mod['neighbors'])
        assert p>=1 and all(len(set(g))==len(g) and all(0<=k<p for k in g) for g in nei)
        assert mod['copies']>=1
        yield p,nei,mod['copies']

def phases(spec):
    c,a,b=spec['c'],spec['a'],spec['b']
    modules=list(parsed_modules(spec))
    rem=a-sum(p*r for p,nei,r in modules)
    h=sum(len(nei)*r for p,nei,r in modules)
    u=b-h
    assert rem>=0 and u>0 and c>=1
    factors=[([1,1],u),([1]+[2*comb(c,j) for j in range(1,c+1)],rem)]
    for p,nei,r in modules:
        factors.append((module_polynomial(c,p,nei),r))
    low=product_powers(factors)
    high=product_powers([([1,1],c*a),([1,2],b)])
    overlap=product_powers([([1,1],c*a+u),([1,2],h)])
    assert len(low)==len(high)==len(overlap)==c*a+b+1
    return [l-o for l,o in zip(low,overlap,strict=True)],high

def polynomial(spec):
    left, right=phases(spec)
    return [l+r for l,r in zip(left,right,strict=True)]

def graph_edges(spec):
    c,a,b=spec['c'],spec['a'],spec['b']
    ca=c*a
    m=ca+b
    for z in range(a):
        for i in range(c*z,c*(z+1)):
            for j in range(c*z,c*(z+1)):
                yield i,m+j
    for j in range(b):
        yield ca+j,m+ca+j
    sid=offset=0
    for p,nei,r in parsed_modules(spec):
        for _ in range(r):
            for blocks in nei:
                for block in blocks:
                    for i in range(c*(offset+block),c*(offset+block+1)):
                        yield i,m+ca+sid
                sid+=1
            offset+=p
    for j in range(sid,b):
        for i in range(ca):
            yield i,m+ca+j
