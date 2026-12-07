"""Tune three exceptional upper vertices. Distinct local polynomials are grouped by union sizes."""
from bisect import bisect_left,bisect_right
from itertools import combinations_with_replacement
from functools import lru_cache
from math import log
from pathlib import Path
import csv,json
from construction import module_histogram,module_polynomial, polynomial
from phase_polynomials import product_powers,failures

def shapes(pmax=8):
    options={}
    V=31/16
    for p in range(1,pmax+1):
        for rows in combinations_with_replacement(range(1,8),p):
            if (not all(any(row & (1<<j) for row in rows) for j in range(3))):continue
            union=[sum(bool(t&r) for r in rows) for t in range(1,8)]
            # Terms with equal-size T have the same polynomial when union size agrees.
            sig=tuple(sorted(union[i] for i in (0,1,3)))+tuple(sorted(union[i] for i in (2,4,5)))+(p,)
            if sig not in options:
                gain=1+sum(0.5/V**i for i in sig[:3])+sum(0.25/V**i for i in sig[3:6])+0.125/V**p
                options[sig]=(log(gain),sig,rows)
    return sorted(options.values())

def divide(p,d):
    out=[]
    for k in range(len(p)-len(d)+1):
        out.append(p[k]-sum(d[j]*out[k-j] for j in range(1,min(k+1,len(d)))))
    return out

def times_y4(p):
    r=list(p)
    for _ in range(4):r=[r[0]]+[a+b for a,b in zip(r,r[1:])]+[r[-1]]
    return r

def neighbourhoods(p,h,offsets):
    return tuple(tuple(sorted((j+d)%p for d in offsets)) for j in range(h))
def main():
    root=Path(__file__).resolve().parents[1]
    shapeset=shapes()
    vals=[s for s,k,r in shapeset]
    print('three-centre polynomial signatures',len(shapeset),flush=True)
    regular=[(13,neighbourhoods(13,6,(0,2,5,6,8))),(15,neighbourhoods(15,7,(0,1,5,8,10)))]
    baseg=[(4,((0,1,2,3),)),(3,((0,1,2),))]
    @lru_cache(None)
    def value(p,nb):
        return sum(n*(15/16)**i*(3/2)**j for (i,j),n in module_histogram(p,nb).items())
    V=31/16;H=1.5;B=[1,8,12,8,2]
    smallest=None
    with (root/'data/local_scan.tsv').open('w') as f:
        logrow=csv.writer(f,delimiter='\t',lineterminator='\n')
        logrow.writerow(['m','backgrounds','exact_edits_in_window','dip_hits','first'])
        for m in range(687,696):
            win0=(53*m)//100-5;win1=(53*m)//100+5
            bg=hits=cnt=0;first=None;seen=set()
            for gp,gn in regular:
                for lp,ln in baseg:
                    for a in range(121,125):
                        b=m-4*a
                        for r in range(a//gp+1):
                            for s in range(0,(a-r*gp-8)//lp+1):
                                rem=a-r*gp-s*lp
                                mods=tuple((p,n,w) for p,n,w in [(gp,gn,r),(lp,ln,s)] if w)
                                if (a,mods) in seen: continue
                                seen.add((a,mods))
                                h=sum(len(n)*w for p,n,w in mods)
                                logr=rem*log(V)+sum(w*log(value(p,n)) for p,n,w in mods)-b*log(H)
                                left=bisect_left(vals,-logr-0.017)
                                right=bisect_right(vals,-logr+0.017)
                                if left>=right: continue
                                bg+=1
                                low=product_powers([([1,1],b-h),(B,rem)]+[(module_polynomial(4,p,n),w) for p,n,w in mods])
                                bare=product_powers([([1,1],4*a),([1,2],b)])
                                overlap=product_powers([([1,1],4*a+b-h-3),([1,2],h+3)])
                                v=[u+v-w for u,v,w in zip(low,bare,overlap,strict=True)]
                                D=lambda v:tuple(v[k]-v[k-1] for k in range(win0,win1+2))
                                const=D(v)
                                table={}
                                lt=low
                                for t in range(1,9):
                                    lt=times_y4(divide(lt,B))
                                    tmp=lt
                                    for j in range(1,4):
                                        tmp=divide(tmp,[1,1])
                                        table[j,t]=D([0]*j+tmp)
                                for _,sig,rows in shapeset[left:right]:
                                    cnt+=1
                                    terms=[table[1,t] for t in sig[:3]]+[table[2,t] for t in sig[3:6]]+[table[3,sig[-1]]]
                                    ds=[sum(vs) for vs in zip(const,*terms,strict=True)]
                                    dip=next((i+win0 for i in range(len(ds)-1) if ds[i]<0<ds[i+1]),None)
                                    if dip is None:continue
                                    hits+=1
                                    if first is None:
                                        first=(a,gp,r,lp,s,rows,dip)
                                        print('first strict dip',m,first,flush=True)
                                    if smallest is None:
                                        specs=[dict(p=p,neighbors=n,copies=w) for p,n,w in mods]
                                        nei=tuple(tuple(i for i,v in enumerate(rows) if v&(1<<j)) for j in range(3))
                                        specs.append(dict(p=len(rows),neighbors=nei,copies=1))
                                        sp=dict(c=4,a=a,b=b,modules=specs)
                                        vals_full=polynomial(sp)
                                        lcs,dips=failures(vals_full)
                                        assert dip in dips
                                        smallest={'m':m,'spec':sp,'indices':dips}
            print(m,'backgrounds',bg,'exact local modifications',cnt,'strict dips',hits,flush=True)
            logrow.writerow([m,bg,cnt,hits,first]);f.flush()
    (root/'data/local_best.json').write_text(json.dumps(smallest,indent=2)+'\n')
if __name__=='__main__':
    main()
