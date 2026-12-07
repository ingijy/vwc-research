"""Exact search after removing one rectangle of join relations at the block level."""
import argparse
import csv
from functools import lru_cache
from math import comb
from pathlib import Path
from phase_polynomials import product_powers, failures, valley_ends

def terms(m,c):
    biclique = [1] + [2*comb(c,k) for k in range(1,c+1)]
    @lru_cache(maxsize=200)
    def term(d,e):
        padding=m-c*d-e
        if padding<0: raise ValueError('negative padding')
        return product_powers([([1,1],padding),(biclique,d),([1,2],e)])
    return term

def selected(c,a,b):
    for lg in range(1,8):
        for sg in range(1,5):
            yield a-lg,sg
            yield sg,b-lg

def rectangle_vector(term,a,b,d,e):
    return [p+q+r-s-t for p,q,r,s,t in
            zip(term(a,0),term(0,b),term(d,e),term(d,0),term(0,e),strict=True)]

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--min-m',type=int,default=689)
    parser.add_argument('--max-m',type=int,default=704)
    args=parser.parse_args()
    base=Path(__file__).resolve().parents[1]
    best={}
    rows=0
    c=4
    with (base/'data/rectangle_scan.tsv').open('w') as out:
        log=csv.writer(out,delimiter='\t',lineterminator='\n')
        log.writerow(['alpha','c','a','b','d','e','first_lc','first_valley','first_valley_end'])
        for m in range(args.min_m,args.max_m+1):
            term=terms(m,c)
            for a in range(119,129):
                b=m-c*a
                for d,e in sorted(set(selected(c,a,b))):
                    vec=rectangle_vector(term,a,b,d,e)
                    lc, uni=failures(vec)
                    ends=valley_ends(vec)
                    rows+=1
                    log.writerow([m,c,a,b,d,e,lc[0] if lc else '',uni[0] if uni else '',next(iter(ends), '')])
                    for name,ks in [('lc',lc),('valley',uni),('nonunimodal',ends)]:
                        if ks and name not in best:
                            best[name]=(m,c,a,b,d,e,ks)
                            print('first',name,best[name],flush=True)
            print('scanned alpha',m,'cumulative designs',rows,flush=True)
    print('first successful parameters by alpha in this box',best)
if __name__=='__main__':
    main()
