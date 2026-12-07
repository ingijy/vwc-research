"""Full-vector, exact scan of many disjoint single-exception modules."""
from pathlib import Path
from functools import lru_cache
from math import comb
import csv
from phase_polynomials import product_powers, failures, valley_ends
from search_rectangles import terms
def main():
    base=Path(__file__).resolve().parents[1]
    with (base/'data/module_lc_scan.tsv').open('w') as out:
        log=csv.writer(out,delimiter='\t',lineterminator='\n')
        log.writerow(['alpha','parameter_tuples','lc_hits','valley_hits','first_lc','first_valley',
                      'nonunimodal_hits','first_nonunimodal'])
        for m in range(679,696):
            term=terms(m,4)
            @lru_cache(maxsize=900)
            def cell(d,j):
                return [0]*j+product_powers([([1,1],m-4*d-j),([1,8,12,8,2],d)])
            cnt=0
            hits=[0,0,0]
            first=['','','']
            for l in range(2,7):
                for a in range(115,126):
                    b=m-4*a
                    maxr=a//l
                    for r in sorted(set([maxr//2,2*maxr//3]+list(range(maxr-6,maxr+1)))):
                        cnt+=1
                        s=[p-q for p,q in zip(term(0,b),term(0,r),strict=True)]
                        for j in range(r+1):
                            mult=comb(r,j)
                            s=[v+mult*w for v,w in zip(s,cell(a-l*j,j),strict=True)]
                        lc, dips = failures(s)
                        for h,ks in enumerate((lc, dips, valley_ends(s))):
                            if ks:
                                hits[h]+=1
                                if not first[h]:
                                    first[h]=str((m,a,b,l,r,ks))
                                    print('first at alpha', ['lc','dip','nonunimodal'][h],first[h],flush=True)
            log.writerow([m,cnt,*hits[:2],*first[:2],hits[2],first[2]])
            out.flush()
            print('alpha',m,'complete vectors',cnt,'hits',hits,flush=True)
            cell.cache_clear()
if __name__=='__main__':
    main()
