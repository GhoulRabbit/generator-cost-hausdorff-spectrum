"""Finite tests for The generator cost of a full Hausdorff spectrum.
Python 3.10+ with the standard library. No files or network access required.
These are regression checks, not a proof of the infinite statements.
"""
from fractions import Fraction as F
from itertools import product

def require(test):
    if not test:
        raise ArithmeticError("finite identity failed")

class Truncation:
    """Fp[t] / t^n, ascending coefficients."""
    def __init__(self, p, n):
        self.p, self.n = p, n
        self.zero = (0,)*n
        self.one = self.mono(0)

    def mono(self, i):
        return tuple(int(i == j) for j in range(self.n))

    def add(self, a, b):
        return tuple((i+j) % self.p for i,j in zip(a,b))

    def neg(self, a):
        return tuple((-i) % self.p for i in a)

    def mul(self, a, b):
        c = [0]*self.n
        for i,ai in enumerate(a):
            if ai:
                for j,bj in enumerate(b[:self.n-i]):
                    c[i+j] += ai*bj
        return tuple(i % self.p for i in c)

    def val(self, a):
        return next((i for i,x in enumerate(a) if x), self.n)

    def L(self, bits, z):
        ans, term = z,z
        for bit in bits:
            term = self.mul(term,z)
            if bit:
                ans = self.add(ans,term)
        return ans

    def W(self, bits, y):
        x, yy = self.zero, self.mul(y,y)
        for _ in range(self.n+1):
            new = self.add(yy,self.mul(y,self.L(bits,x)))
            if x == new:
                return x
            x = new
        raise ArithmeticError("iteration failed")

    def mate(self, bits, y):
        return self.neg(self.add(y,self.L(bits,self.W(bits,y))))

    def value(self, power_series, y):
        z = self.zero
        for a in reversed(power_series):
            z = self.mul(z,y)
            z = ((z[0]+a) % self.p,)+z[1:]
        return z

def contacts():
    words = list(product(range(2),repeat=5))
    total = 0
    for p in (2,3,5,7):
        R = Truncation(p,20)
        a = R.mono(1)
        W = {l:R.W(l,a) for l in words}
        delta = 2 if p == 2 else 1
        for l in words:
            b = R.mate(l,a)
            require(R.val(R.add(b,R.neg(a))) == delta)
            require(R.mate(l,b) == a)
            for m in words:
                h = next((i+2 for i,(x,y) in enumerate(zip(l,m)) if x!=y),R.n)
                # Evaluate the power series W_m computed at t by composition.
                z = R.value(W[m],b)
                got = R.val(R.add(z,R.neg(W[m])))
                require(got == min(R.n,2*h+delta))
                total += 1
    return total

def rank(p, vectors):
    pivots = {}
    for row in vectors:
        for j,x in enumerate(row):
            if x % p == 0:
                continue
            if j not in pivots:
                inv = pow(x,-1,p)
                pivots[j] = [(t*inv)%p for t in row]
                break
            row[:] = [(t-x*b)%p for t,b in zip(row,pivots[j])]
    return len(pivots)

def image_rank(R, values, lengths, q, h, s):
    def rows():
        terms = [R.one for _ in values]
        for _ in range(s):
            for e in range(h):
                for r in range(e,max(lengths),q):
                    v = []
                    for z,n in zip(terms,lengths):
                        v.extend(([0]*r+list(z))[:n])
                    yield v
            terms = [R.mul(a,b) for a,b in zip(terms,values)]
    return rank(R.p,rows())

def modules():
    total = 0
    for p in (2,3,5):
        for q in (1,p):
            R = Truncation(p,82)
            a = R.mono(q)
            l = (0,1)
            b = R.mate(l,a)
            hs = [a,b,R.mono(2*q)]
            for m in (l,(1,0),(0,0)):
                z = [R.W(m,x) for x in hs]
                for h in sorted({1,q}):
                    for ns in ((76,55,69),(62,31,44),(51,48,23)):
                        if m == l:
                            # Matching interpolation values identify two truncations.
                            r = image_rank(R,z[:2],ns[:2],q,h,3)
                            require(r == sum(i%q<h for i in range(ns[0])))
                        else:
                            r = image_rank(R,z,ns,q,h,3)
                            lower = 0
                            for i,n in enumerate(ns):
                                loss = sum(R.val(R.add(z[i],R.neg(z[j])))
                                           for j in range(3) if j!=i)
                                lower += sum(x%q<h for x in range(loss,n))
                            require(lower <= r <= sum(sum(i%q<h for i in range(n)) for n in ns))
                        total += 1
    return total

def bounds():
    total = 0
    for k in range(2,41):
        for a in (F(1,k*k),F(1,4*k-1),F(1,2**(k+1))):
            main = 1-k*a
            require(main >= a and (k-1)*a/(1+a) <= F(1,4))
            for s in range(3,k+4):
                claimed = max(0,k+2-s)*a/(1+a)
                for v in (F(0),a/2,a,2*a,main,2*main):
                    lengths = sorted([main]+k*[a]+[v],reverse=True)
                    loss = sum(lengths[s:])/(1+v)
                    require(loss <= claimed and (v!=a or loss == claimed))
                    # For a rank-one translation, truncation to t^j bounds
                    # the image by s*j plus the surviving tails.
                    j = lengths[min(s-1,len(lengths)-1)] if s<=len(lengths) else 0
                    require(s*j+sum(max(0,u-j) for u in lengths) == sum(lengths[:s]))
                    total += 1
    for r in range(1,201):
        best = max(F(k-r,k*k+1) for k in range(2,4*r+10))
        require(best == F(r,4*r*r+1) < F(1,r+3))
    return total

def small_values():
    total = 0
    for p in (2,3,5,7,11,13,17,19):
        for n in range(1,1000):
            x = F(n,2000)
            q = 1
            while 2*q*x < 2:
                q *= p
            h = int(2*q*x)
            require(2 <= h <= 2*p-1 and h < q)
            theta = 1-q*x/h
            require(F(1,4) < theta <= F(1,2))
            require(F(h,q)*(1-theta) == x and 1+3*h <= 6*p-2)
            total += 1
    return total

if __name__ == "__main__":
    print("Exact series contact checks:",contacts())
    print("Truncated module rank checks:",modules())
    print("Transition length checks:",bounds())
    print("Integer maxima for r = 1,...,200: passed")
    print("Small-dimension parameter checks:",small_values())
    print("All finite checks passed.")
