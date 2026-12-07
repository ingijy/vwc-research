"""Two rectangle perturbations at the two ends of a complete block join, exact valley search."""
from pathlib import Path
from functools import lru_cache
import csv
from search_rectangles import terms

def main():
    folder=Path(__file__).resolve().parents[1]
    with (folder/'data/staircase_scan.tsv').open('w') as out:
        log=csv.writer(out,delimiter='\t',lineterminator='\n')
        log.writerow(['alpha','parameter_encodings','strict_dips','first_witness','k_min','k_max'])
        for m in range(697,705):
            lo,hi=(53*m)//100-8,(53*m)//100+8
            cnt=hits=0
            first=None
            term=terms(m,4)
            @lru_cache(None)
            def diff(d,e):
                v=term(d,e)
                return tuple(v[k]-v[k-1] for k in range(lo,hi+2))
            @lru_cache(None)
            def corr(d,e):
                return tuple(a-b-c+z for a,b,c,z in
                             zip(diff(d,e),diff(d,0),diff(0,e),diff(0,0),strict=True))
            for a in range(122,127):
                b=m-4*a
                pure=tuple(l+h-c for l,h,c in zip(diff(a,0),diff(0,b),diff(0,0),strict=True))
                high=[(i,b-j) for i in range(1,6) for j in range(1,17)]
                low=[(a-j,i) for i in range(1,6) for j in range(1,17)]
                ranges=[(high,low,True),(high,high,False),(low,low,False)]
                for left,right,mixed in ranges:
                    for d,e in left:
                        fixed=tuple(p+c for p,c in zip(pure,corr(d,e),strict=True))
                        for f,g in right:
                            if d>=f or e<=g: continue
                            forms=['nested']
                            if mixed and d+f<=a and e+g<=b:
                                forms.append('disjoint')
                            v=corr(f,g)
                            for form in forms:
                                cnt+=1
                                if form=='nested':
                                    overlap=corr(d,g)
                                    ds=[x+y-z for x,y,z in zip(fixed,v,overlap,strict=True)]
                                else:
                                    ds=[x+y for x,y in zip(fixed,v,strict=True)]
                                k=next((i for i in range(len(ds)-1) if ds[i]<0<ds[i+1]),None)
                                if k is not None:
                                    hits+=1
                                    if first is None:
                                        first=(m,a,b,d,e,f,g,form,lo+k)
                                        print('first dip at this alpha',first,flush=True)
            log.writerow([m,cnt,hits,first,lo,hi])
            out.flush()
            print('alpha',m,'design encodings',cnt,'strict-dip hits',hits,flush=True)
            diff.cache_clear()
            corr.cache_clear()
if __name__=='__main__':
    main()
