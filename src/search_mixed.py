"""Use the phase heights at x=1 to target mixed modules; certify every retained graph exactly."""
import ast,csv,json,math
from functools import lru_cache
from pathlib import Path
from construction import module_histogram,phases
from phase_polynomials import failures, valley_ends

def main():
    root=Path(__file__).resolve().parents[1]
    rows=list(csv.DictReader((root/'data/incidence_ranking.tsv').open(),delimiter='\t'))
    designs=[]
    for row in rows:
        if float(row['tilt'])!=1:continue
        p,h=int(row['p']),int(row['h'])
        ds=ast.literal_eval(row['offsets'])
        if row['c']!='4' or (p,h) in {(pp,hh) for pp,hh,dd in designs}:continue
        designs.append((p,h,ds))
        if len(designs)==6:break
    V,H=31/16,3/2
    best=None;total=0
    with (root/'data/mixed_scan.tsv').open('w') as f:
        log=csv.writer(f,delimiter='\t',lineterminator='\n')
        log.writerow(['m','tuples_evaluated','strict_dip_hits','first',
                      'nonunimodal_hits','first_nonunimodal'])
        for m in range(686,696):
            cnt=hits=0;first=None
            nonunimodal_hits = 0
            first_nonunimodal = None
            for p,h,offsets in designs:
                neigh=tuple(tuple(sorted((j+d)%p for d in offsets)) for j in range(h))
                hist=module_histogram(p,neigh)
                z=sum(q*(15/16)**i*H**j for (i,j),q in hist.items())
                for a in range(121,126):
                    b=m-4*a
                    for r in range(1,a//p+1):
                        for l in (2,3,4,5,6):
                            for s in range(0 if l==2 else 1,(a-r*p)//l+1):
                                rem=a-r*p-s*l
                                logrho=rem*math.log(V)+r*math.log(z)+s*math.log(V**l+0.5)-b*math.log(H)
                                if abs(logrho)>0.065:continue
                                cnt+=1
                                mods=[{'p':p,'neighbors':neigh,'copies':r}]
                                if s:mods.append({'p':l,'neighbors':[tuple(range(l))],'copies':s})
                                spec={'c':4,'a':a,'b':b,'modules':mods}
                                left,right=phases(spec)
                                v=[x+y for x,y in zip(left,right,strict=True)]
                                _,dips=failures(v)
                                ends = valley_ends(v)
                                if ends:
                                    nonunimodal_hits += 1
                                    if first_nonunimodal is None:
                                        first_nonunimodal = (p,h,offsets,a,b,r,l,s,ends)
                                if dips:
                                    hits+=1
                                    if first is None:
                                        first=(p,h,offsets,a,b,r,l,s,dips)
                                        print('first strict dip',m,first,flush=True)
                                    if best is None:
                                        best=dict(m=m,spec=spec,indices=dips,offsets=offsets)
            total+=cnt
            log.writerow([m,cnt,hits,first,nonunimodal_hits,first_nonunimodal])
            f.flush()
            print(m,'exact candidates',cnt,'strict dips',hits,flush=True)
    (root/'data/mixed_best.json').write_text(json.dumps(best,indent=2)+'\n')
    print('total',total)
if __name__=='__main__':
    main()
