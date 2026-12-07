"""Exact coefficient methods for a join of biclique blocks and a matching."""
from math import comb

def multiply(left, right):
    out = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i+j] += a*b
    return out

def product_powers(factors):
    """Coefficients from D P' = N P, where P = product F^a, D = product F."""
    factors = [(f,a) for f,a in factors if a]
    den, num, degree = [1], [0], 0
    for f, power in factors:
        nd = multiply(num, f)
        term = multiply(den, [power*j*f[j] for j in range(1,len(f))])
        for j,val in enumerate(term):
            nd[j] += val
        num, den = nd, multiply(den, f)
        degree += (len(f)-1)*power
    assert den[0] == 1
    terms = [(num[j-1],den[j]) for j in range(1,len(den))]
    p = [1]
    for k in range(1,degree+1):
        value = sum((a-(k-j)*b)*p[k-j] for j,(a,b) in enumerate(terms[:k],1))
        coef, rem = divmod(value,k)
        if rem: raise ArithmeticError((k,value))
        p.append(coef)
    return p

def coefficients(blocks, b):
    size = sum(c*a for c,a in blocks.items())
    m = size+b
    low = product_powers([([1,1],b)] + [([1]+[2*comb(c,j) for j in range(1,c+1)],a) for c,a in sorted(blocks.items())])
    high = product_powers([([1,1],size),([1,2],b)])
    common = product_powers([([1,1],m)])
    return [l+h-o for l,h,o in zip(low,high,common,strict=True)]

def failures(coeffs):
    lc = [k for k in range(1,len(coeffs)-1) if coeffs[k]*coeffs[k] < coeffs[k-1]*coeffs[k+1]]
    valleys = [k for k in range(1,len(coeffs)-1) if coeffs[k-1] > coeffs[k] < coeffs[k+1]]
    return lc, valleys


def valley_ends(coeffs):
    """Right endpoint of each valley, including a flat bottom of any length."""
    ends = []
    descending = False
    for k in range(1, len(coeffs)):
        if coeffs[k] < coeffs[k - 1]:
            descending = True
        elif coeffs[k] > coeffs[k - 1]:
            if descending:
                ends.append(k - 1)
            descending = False
    return ends
