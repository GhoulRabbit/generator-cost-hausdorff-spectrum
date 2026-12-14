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


def mass_tests():
    """Enumerate every word at each tested height and reduce the actual columns."""
    count = 0
    for m in range(5):
        for n in range(9):
            for p in (2,3,5):
                for pattern in (0,0b10011011,0b11111111):
                    bits = [(pattern >> i) & 1 for i in range(n)]
                    gain = 0
                    for v in product((0,1),repeat=n):
                        columns = [[int(i == j) for j in range(n+1)] for i in range(m+1)]
                        lamp = [0]+[(v[i] - (bits[i-m] if i>=m else 0))%p
                                    for i in range(n)]
                        diff = rank(p,columns+[lamp])-min(n+1,m+1)
                        require(diff == int(n>m and tuple(v[m:])!=tuple(bits[:n-m])))
                        if diff:
                            gain += F(1+v[-1],4**n)
                        count += 1
                    expected = F(0)
                    if n>m:
                        expected = F(3,2**(n+1))-F(2**m*(1+bits[n-m-1]),4**n)
                    require(gain == expected)
    return count

def location_tests():
    count = 0
    marks = (0,1,3,7,15,31)
    for k in (63,64,81,121,125,127):
        occupied = [{(i+a)%k for a in marks} for i in range(k)]
        for i,j in product(range(k),repeat=2):
            if i!=j:
                require(len(occupied[i]&occupied[j])<=1)
                count += 1
        for i in range(k):
            # Both commutators are supported solely at the prescribed site.
            for q in marks[4:]:
                require(occupied[i]&occupied[(i-q)%k] == {i})
            targets = (i,(i+16)%k)
            touched = {(j-a)%k for j in targets for a in marks[:4]}
            require(len(touched)==8)
            for j in range(k):
                if j in targets:
                    continue
                numbers = [a for a in marks[:4] if (j-a)%k not in touched]
                require(len(numbers)>=3)
                count += 1
    return count

def slot_tests():
    """Use exact rational endpoints, including the small-dimension grid boundaries."""
    count = 0
    for p in (2,3,5,7,11,23,89):
        d0=1
        while d0<40:
            d0 *= p
        for x in ([F(j,700) for j in range(1,700)]+
                  [1-F(1,2**j) for j in (4,10,42,100,300)]+
                  [F(1,2**j) for j in (4,10,42,100,300)]):
            if x < F(7,11):
                for start in (10,14):
                    d=1
                    while d<=max(80,2*start/(11*x)):
                        d*=p
                    w=F(11,2)*d*x
                    j=(w-10)//4
                    require(j>=int(start==14) and j+12<=d and 2*j+12<=140*p+12)
                    require(F(5,2)<=(w-4*j)/4<=F(7,2))
                    count+=1
            else:
                d=d0
                r=1
                w=F(11,2)*d*(1-x)
                while r*d>w:
                    r*=F(1,2)
                require(r*d<=w<=2*r*d)
                j=(w/r-F(3,4)*d-F(39,4))//F(9,4)
                require(0<=j<=d-9)
                b=w/r-3*j-F(3,4)*(d-9-j)
                require(F(33,2)<=b<=F(39,2))
                count+=1
    return count

def coupled_tests():
    """Compute a finite block directly, including unequal precisions and a tilt.

    Use two sites with x-weights 1,p, the first translation multiplying
    by (1+t^weight)(1+u)^c, and a second nilpotent action given by
    multiplication by (1+u)^z.  Input columns have t-degree below weight.
    A common Y translation at exponent q acts by a power of the first
    operator for q large enough. The chosen terminal length is a common
    multiple, so the truncated rank has no endpoint error.
    """
    from math import comb
    from random import Random
    rng=Random(12303)
    count=0
    for p in (2,3,5):
        weights=(1,p)
        for h in (1,2,3):
            L=p
            while L//p<h:
                L*=p
            for c,z in [((1,0),(0,0)),((1,1),(1,0)),((0,1),(1,1)),((2,1),(2,1))]:
                def step(v,op):
                    w={}
                    for (i,t,u),a in v.items():
                        for j in range(h-u):
                            b=comb((c if op==0 else z)[i],j) * a
                            for shift in ([0,weights[i]] if op==0 else [0]):
                                if shift==0 and j==0:
                                    continue
                                if t+shift<L:
                                    pos=i,t+shift,u+j
                                    w[pos]=(w.get(pos,0)+b)%p
                    return {a:v for a,v in w.items() if v}

                def dim(vs,ranges):
                    cols=[(i,t,u) for i,l in enumerate(ranges) for t in range(l) for u in range(h)]
                    return rank(p,([v.get(key,0) for key in cols] for v in vs))

                for size in range(1,5):
                    vs=[]
                    for _ in range(size):
                        v={(i,t,u):rng.randrange(p) for i,w in enumerate(weights)
                           for t in range(w) for u in range(h)}
                        for _ in range(h):
                            vs.append(v)
                            v=step(v,1)
                    r1=dim(vs,(1,))
                    r2=dim(vs,weights)
                    expect=(L-L//p)*r1+(L//p)*r2
                    rows=[]
                    for v in vs:
                        for _ in range(L+h):
                            if not v:
                                break
                            rows.append(v)
                            v=step(v,0)
                        require(not v)
                    require(dim(rows,(L,L))==expect)
                    count+=1
    return count

def prefix_tests():
    """Random nilpotent shift orbits. Search all heights, including the cutoff."""
    from math import comb
    from random import Random
    rng=Random(87291)
    count=0
    for p in (2,3,5):
        for d in (1,2,3):
            for h in range(2,9):
                for s in range(1,9):
                    for a,b in ((0,0),(1,1),(1,0),(p,1),(p,p)):
                        cols=[[rng.randrange(p) for _ in range(2*d*h)] for _ in range(s)]
                        def step(v):
                            return [sum(comb(a if r<d else b,i)*v[r*h+j-i]
                                        for i in range(1,j+1))%p
                                    for r in range(2*d) for j in range(h)]
                        vs=[]
                        for v in cols:
                            for _ in range(h):
                                vs.append(v)
                                v=step(v)
                        def gets(m):
                            return rank(p,([v[r*h+j] for r in range(2*d) for j in range(m)]
                                           for v in vs)) == 2*d*m
                        require(gets(h) == gets(min(h,s//d+1)))
                        count+=1
    return count

if __name__ == "__main__":
    print("Exact series contact checks:",contacts())
    print("Truncated module rank checks:",modules())
    print("Transition length checks:",bounds())
    print("Integer maxima for r = 1,...,200: passed")
    print("Small-dimension parameter checks:",small_values())
    print("Suffix-test ranks:",mass_tests())
    print("Cyclic support comparisons:",location_tests())
    print("Rational slot placements:",slot_tests())
    print("Coupled truncation ranks:",coupled_tests())
    print("Simultaneous nilpotent cuts:",prefix_tests())
    print("All finite checks passed.")

