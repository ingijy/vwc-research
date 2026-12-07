"""Exact full polynomials for shortlisted cyclic modules; sizes are scanned by linear updates."""
import ast, csv, json
from pathlib import Path
from phase_polynomials import failures, valley_ends
from construction import phases

def extend(v, linear):
    return [v[0]]+[b+linear*a for a,b in zip(v,v[1:])]+[linear*v[-1]]
def main():
    root=Path(__file__).resolve().parents[1]
    with (root/'data/incidence_ranking.tsv').open() as f:
        inp=list(csv.DictReader(f,delimiter='\t'))
    choose=[]
    for filt in [lambda r:True,lambda r:r['tilt']=='1.0',lambda r:int(r['p'])<=11,lambda r:int(r['p'])<=11 and r['tilt']=='1.0']:
        count=0
        local=set()
        for row in inp:
            if not filt(row):continue
            key=(int(row['p']),int(row['c']),int(row['h']),ast.literal_eval(row['offsets']))
            if key in local:continue
            local.add(key)
            if key not in choose:choose.append(key)
            count+=1
            if count==6:break
    mlo,mhi=673,698
    best=[None,None]
    total=0
    with (root/'data/incidence_scan.tsv').open('w') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['p','c','h','offsets','a','copies','m_lo','m_hi','first_lc_m','first_dip_m',
                    'nonunimodal_hits','first_nonunimodal_m','first_valley_end'])
        for p,c,h,offsets in choose:
            nei=[sorted((j+s)%p for s in offsets) for j in range(h)]
            for a in range(115,126):
                for copies in (a//p-1,a//p):
                    b=mlo-c*a
                    if b<=h*copies:continue
                    mod={'p':p,'copies':copies,'neighbors':nei}
                    sp={'c':c,'a':a,'b':b,'modules':[mod]}
                    left,right=phases(sp)
                    first=[None,None]
                    nonunimodal_hits = 0
                    first_nonunimodal = (None, None)
                    for m in range(mlo,mhi+1):
                        total+=1
                        s=[v+x for v,x in zip(left,right,strict=True)]
                        ends = valley_ends(s)
                        if ends:
                            nonunimodal_hits += 1
                            if nonunimodal_hits == 1:
                                first_nonunimodal = (m, ends[0])
                        for j,ks in enumerate(failures(s)):
                            if not ks: continue
                            if first[j] is None:first[j]=m
                            if best[j] is None or m<best[j]['m']:
                                best[j]={'m':m,'spec':dict(sp,b=m-c*a),'indices':ks,'offsets':offsets}
                                print('improved',['lc','dip'][j],m,'a',a,'copies',copies,'p,h,D',p,h,offsets,'k',ks,flush=True)
                        left=extend(left,1)
                        right=extend(right,2)
                    w.writerow([p,c,h,offsets,a,copies,mlo,mhi,*first,
                                nonunimodal_hits,*first_nonunimodal])
            print('finished',(p,c,h,offsets),'complete vectors',total,flush=True)
    (root/'data/incidence_best.json').write_text(json.dumps(best,indent=2)+'\n')
    print('exact graph parameter vectors',total)
if __name__=='__main__':
    main()
