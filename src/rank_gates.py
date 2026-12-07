"""Heuristic ranking of two layers of gates with private leaves; not a certificate."""
import math
from itertools import product

def metrics(c, d, x):
    # c matching pairs in one gate class; d singleton leaf classes.
    y = 1+x
    t = x/y
    h = 1+t
    hp = y**-2
    hpp = -2/y**3
    u = 1-y**(-c)
    up = c*y**(-c-1)
    upp = -c*(c+1)*y**(-c-2)
    z = 1+u*h**(-d)
    zp = h**(-d)*(up-u*d*hp/h)
    zpp = h**(-d)*(upp-2*d*up*hp/h + u*(d*(d+1)*(hp/h)**2-d*hpp/h))
    w = x*zp/z
    v = w + x*x*zpp/z-w*w
    mean_h = x*hp/h
    var_h = mean_h+x*x*hpp/h-mean_h**2
    return math.log(z), w, v, d*var_h
def rank(xs):
    designs=list(product(range(1,10),range(0,11)))
    best={}
    for x in xs:
        met={p:metrics(*p,x) for p in designs}
        for p in designs:
            for q in designs:
                a,ma,va,commonA=met[p]
                b,mb,vb,commonB=met[q]
                r=a/b
                diff=r*mb-ma
                if diff <= 1e-9: continue
                size=sum(p)+r*sum(q)
                var=size*x/(1+x)**2+commonA+r*commonB+(va+r*vb)/2
                estimate=4*var*size/diff**2
                if (p,q) not in best or estimate<best[p,q][0]:
                    best[p,q]=(estimate,x,r)
    return sorted((v[0],p,q,v[1],v[2]) for (p,q),v in best.items())[:12]
if __name__=='__main__':
    for xs in [[1],[i/16 for i in range(1,65)]+[5,6,8]]:
        for est,p,q,x,r in rank(xs):
            print(f'alpha_est={est:.3f} low={p} high={q} tilt={x:g} b/a={r:.4f}')
