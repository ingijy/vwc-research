"""Exact scan with a bounded number of altered bicliques; one row per parameter tuple."""
import csv
from pathlib import Path
from phase_polynomials import coefficients, failures, valley_ends

def main():
    base = Path(__file__).resolve().parents[1]
    rows = 0
    best = {'lc':None,'valley':None,'nonunimodal':None}
    with (base/'data/nearby_scan.tsv').open('w') as out:
        table = csv.writer(out, delimiter='\t', lineterminator='\n')
        table.writerow(['alpha','n3','n4','n5','singles','first_lc','first_valley','first_valley_end'])
        for m in range(685,706):
            for c in [3,5]:
                for other in range(0 if c==3 else 1,5):
                    for a in range(118-other,129-other):
                        b=m-c*other-4*a
                        if b<1: continue
                        counts = {4:a, c:other}
                        vector = coefficients(counts,b)
                        lc, uni = failures(vector)
                        ends = valley_ends(vector)
                        rows+=1
                        table.writerow([m,counts.get(3,0),a,counts.get(5,0),b,lc[0] if lc else '',uni[0] if uni else '',next(iter(ends), '')])
                        for key,idx in [('lc',lc),('valley',uni),('nonunimodal',ends)]:
                            if idx and best[key] is None:
                                best[key]=(m,counts,b,idx)
                                print('first',key,best[key],flush=True)
    print('exact parameter tuples',rows)
    print('minima in this search box',best)

if __name__ == '__main__':
    main()
