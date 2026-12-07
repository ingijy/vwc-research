"""Determine exact intervals of artificial phase multipliers permitting a strict dip.
The parameter is a search diagnostic only; arbitrary multipliers are not graphs."""
from fractions import Fraction
from search_rectangles import terms
def intervals(left, right, common):
    dif_l=[y-x for x,y in zip(left,left[1:])]
    aux=[x-y for x,y in zip(right,common,strict=True)]
    dif_r=[y-x for x,y in zip(aux,aux[1:])]
    out=[]
    for k in range(1,len(left)-1):
        if not (dif_l[k-1]<0 and dif_l[k]<0 and dif_r[k-1]>0 and dif_r[k]>0): continue
        lo=Fraction(dif_r[k-1],-dif_l[k-1])
        hi=Fraction(dif_r[k],-dif_l[k])
        if lo<hi:
            out.append((k,lo,hi))
    return out
if __name__=='__main__':
    for m in [689,693,697,698,699,700,701,702,703,704]:
        term=terms(m,4)
        for a in range(120,126):
            b=m-4*a
            iv=intervals(term(a,0),term(0,b),term(0,0))
            if iv:
                # Display rounded decimal endpoints only here, after the exact interval test.
                print(m,a,b,iv[0][0],iv[-1][0],f'{float(min(x[1] for x in iv)):.7g}',f'{float(max(x[2] for x in iv)):.7g}')
