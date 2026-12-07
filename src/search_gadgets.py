"""Search exact coefficients after adding bounded bipartite block gadgets to both join arms."""
import argparse
from functools import lru_cache
from math import comb
from pathlib import Path
import csv
from phase_polynomials import multiply, product_powers

def ypower(n):
    return [comb(n,j) for j in range(n+1)]

def gadget_pool(hmax):
    # (label, polynomial). E = no pairs, Tn = K_n,n, U = disjoint union, J = ordinal sum.
    pool = [[('E',(1,))]]
    for h in range(1,hmax+1):
        items = {}
        unit = tuple([1]+[2*comb(h,j) for j in range(1,h+1)])
        items[unit]=f'T{h}'
        for i in range(1,h//2+1):
            j=h-i
            yi,yj,yh=ypower(i),ypower(j),ypower(h)
            for an,a in pool[i]:
                for bn,b in pool[j]:
                    items.setdefault(tuple(multiply(a,b)),f'U({an},{bn})')
                    z=tuple(x+y-t for x,y,t in zip(multiply(a,yj),multiply(b,yi),yh,strict=True))
                    items.setdefault(z,f'J({an},{bn})')
        pool.append([(name,coeff) for coeff,name in items.items()])
    return pool

def window_product(vec, small, lo, hi):
    return [sum(b*vec[k-j] for j,b in enumerate(small)) for k in range(lo,hi+1)]

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--max-gadget',type=int,default=7)
    parser.add_argument('--min-m',type=int,default=689)
    parser.add_argument('--max-m',type=int,default=704)
    args=parser.parse_args()
    pool=gadget_pool(args.max_gadget)
    print('distinct candidate polynomials by number of pairs:',[len(s) for s in pool],flush=True)
    best={}
    folder=Path(__file__).resolve().parents[1]
    with (folder/'data/gadget_scan.tsv').open('w') as out:
        log=csv.writer(out,delimiter='\t',lineterminator='\n')
        log.writerow(['m','candidates','lc_hits','dip_hits','first_lc','first_dip'])
        for m in range(args.min_m, args.max_m+1):
            lo, hi=m//2-6, (11*m)//20+4 # indices checked are lo+1,...,hi-1
            @lru_cache(None)
            def bulk(a,b,h):
                return product_powers([([1,1],m-4*a-b-h),([1,8,12,8,2],a),([1,2],b)])
            @lru_cache(None)
            def shaped(a,b,h,idx):
                return window_product(bulk(a,b,h),pool[h][idx][1],lo,hi)
            common=ypower(m)[lo:hi+1]
            hits=[0,0]
            first=['','']
            cnt=0
            for ha in range(args.max_gadget+1):
                for hb in range(args.max_gadget+1-ha):
                    for a in range(119,128):
                        b=m-4*a-ha-hb
                        neg=[tuple(v-z for v,z in zip(shaped(0,b,hb,ib),common,strict=True)) for ib in range(len(pool[hb]))]
                        for ia,(an,_) in enumerate(pool[ha]):
                            al=shaped(a,0,ha,ia)
                            for ib,(bn,_) in enumerate(pool[hb]):
                                cnt+=1
                                vec=[v+w for v,w in zip(al,neg[ib],strict=True)]
                                lc=next((k for k in range(1,len(vec)-1) if vec[k]*vec[k]<vec[k-1]*vec[k+1]),None)
                                if lc is None: continue
                                uni=next((k for k in range(1,len(vec)-1) if vec[k-1]>vec[k]<vec[k+1]),None)
                                for j,idx in enumerate([lc,uni]):
                                    if idx is None: continue
                                    hits[j]+=1
                                    if not first[j]:
                                        p=(m,a,b,an,bn,lo+idx)
                                        first[j]=str(p)
                                        if j not in best:
                                            best[j]=p
                                            print('first '+['lc','valley'][j],p,flush=True)
            log.writerow([m,cnt,*hits,*first])
            out.flush()
            print('alpha',m,'candidates',cnt,'hit counts',hits,flush=True)
            shaped.cache_clear()
            bulk.cache_clear()
    print('first successes in window and parameter box',best)
if __name__=='__main__':
    main()
