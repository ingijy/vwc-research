"""Replace some full join neighbourhoods by disjoint sets of low blocks.
A height score and an artificial multiplier filter shortlist designs; every sign test is integral."""
import csv, math
from functools import lru_cache
from pathlib import Path
from phase_polynomials import product_powers
from search_rectangles import terms
from check_amplitude import intervals

def main():
    folder=Path(__file__).resolve().parents[1]
    with (folder/'data/distributed_scan.tsv').open('w') as out:
        log=csv.writer(out,delimiter='\t',lineterminator='\n')
        log.writerow(['alpha','shortlisted','strict_dips','first_dip'])
        for m in range(687,705):
            term=terms(m,4)
            lo,hi=(53*m)//100-7,(53*m)//100+7
            @lru_cache(None)
            def cell(d,j):
                p=product_powers([([1,1],m-4*d-j),([1,8,12,8,2],d)])
                return tuple(p[k-j]-p[k-j-1] for k in range(lo,hi+2))
            @lru_cache(None)
            def hd(b):
                p=term(0,b)
                return tuple(p[k]-p[k-1] for k in range(lo,hi+2))
            count=hits=0
            first=None
            for a in range(119,127):
                b=m-4*a
                iv=intervals(term(a,0),term(0,b),term(0,0))
                if not iv: continue
                low=math.log(float(min(row[1] for row in iv)))-0.075
                high=math.log(float(max(row[2] for row in iv)))+0.075
                if high<0 or low>3.0: continue
                for l in range(1,12):
                    w=math.log1p(0.5/(31/16)**l)
                    for g in range(l+1,min(14,l+4)):
                        v=math.log1p(0.5/(31/16)**g)
                        for r in range(min(38,a//l)+1):
                            for s in range(min(38-r,(a-l*r)//g)+1):
                                if not (low<=w*r+v*s<=high): continue
                                if r+s==0: continue
                                if s==0 and g!=l+1: continue
                                if r==0: continue
                                count+=1
                                diff=[u-vv for u,vv in zip(hd(b),hd(r+s),strict=True)]
                                for i in range(r+1):
                                    ci=math.comb(r,i)
                                    for j in range(s+1):
                                        mult=ci*math.comb(s,j)
                                        co=cell(a-l*i-g*j,i+j)
                                        for k,z in enumerate(co):
                                            diff[k]+=mult*z
                                k=next((n for n in range(len(diff)-1) if diff[n]<0<diff[n+1]),None)
                                if k is not None:
                                    hits+=1
                                    if first is None:
                                        first=(m,a,b,l,r,g,s,lo+k)
                                        print('first dip at this alpha',first,flush=True)
            log.writerow([m,count,hits,first])
            out.flush()
            print('alpha',m,'shortlisted',count,'dip hits',hits,flush=True)
            cell.cache_clear()
            hd.cache_clear()
if __name__=='__main__':
    main()
