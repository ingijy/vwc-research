"""Saddle-point rankings for repeated complete submodules. All reported witnesses use integers."""
import math
from rank_blocks import metrics

def positive_sum(a,ma,va,b,mb,vb):
    A,B=math.exp(a),math.exp(b)
    Z=A+B-1
    m=(A*ma+B*mb)/Z
    v=(A*(va+ma*ma)+B*(vb+mb*mb))/Z-m*m
    return math.log(Z),m,v

def estimate(c,l,h,x):
    av,am,aa=metrics((c,),x)
    bv,bm,bb=metrics((1,),x)
    z,za,zz=positive_sum(l*av,l*am,l*aa,h*bv,h*bm,h*bb)
    b=z/bv
    pairs=c*l+b
    d=b*bm-za
    var=pairs*x/(1+x)**2+(zz+b*bb)/2
    return 4*var*pairs/(d*d) if d>0.01 else math.inf,b
if __name__=='__main__':
    for xs in [[1],[i/16 for i in range(5,35)]]:
        rows=[]
        for c in range(2,8):
            for l in range(1,20):
                for h in range(0,min(22,2*l)):
                    rows.append(min((estimate(c,l,h,x)[0],c,l,h,x,estimate(c,l,h,x)[1]) for x in xs))
        print('best configurations (heuristic)')
        for line in sorted(rows)[:12]: print(tuple(round(i,5) for i in line))
