"""Recompute all polynomial certificates with exact rational arithmetic."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from collections import defaultdict


class Polynomial(dict):
    def __add__(self, other):
        out = defaultdict(Q, self)
        for key, val in poly(other).items():
            out[key] += val
        return Polynomial((k, v) for k, v in out.items() if v)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial((k, -v) for k, v in self.items())

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        out = defaultdict(Q)
        for ka, va in self.items():
            for kb, vb in poly(other).items():
                out[tuple(s+t for s, t in zip(ka, kb))] += va*vb
        return Polynomial((k, v) for k, v in out.items() if v)

    __rmul__ = __mul__

    def __truediv__(self, value):
        return self * Q(1, value)

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        out = poly(1)
        for _ in range(n):
            out = out*self
        return out


def poly(x):
    return x if isinstance(x, Polynomial) else Polynomial({(0, 0, 0): Q(x)})


def certify(label, p):
    degrees = tuple(map(max, zip(*p))) if p else (0, 0, 0)
    coefficients = []
    for index in product(*(range(n+1) for n in degrees)):
        total = Q(0)
        for powers, val in p.items():
            for j, k, n in zip(powers, index, degrees):
                if j > k:
                    break
                val *= comb(n-j, k-j)
            else:
                total += val
        assert total >= 0, (label, index, total)
        coefficients.append(total)
    print(f"{label}: degrees {degrees}, {len(coefficients)} coefficients, "
          f"{coefficients.count(0)} zero, minimum {min(coefficients)}")


c = Q(11, 10)
M, X, U = (Polynomial({key: Q(1)}) for key in [(1,0,0), (0,1,0), (0,0,1)])


def parameters(shape):
    m = [M/3, (M+2)/6, (M+2)/6, (M+1)/2][shape]
    a = c/6*(1-2*m) if shape < 3 else 0
    q = Q(403,500) + (Q(3,4)*(Q(1,3)-m) if shape == 0 else 0)
    return m, a, q


def row(t, z):
    h = t+c*(1-3*t+2*z)/6
    b = (1-z)/3
    return h, lambda x: 2*x+c*(b-x+x**2)


def box(shape, X):
    m, a, q = parameters(shape)
    s = 1-m
    x = [m*X, (s-m)*X, s-m+(3*m-1)*X, s*X][shape]
    if shape == 0:
        t, z, v = m, m**2, 0
    else:
        base = m*(s-m) if shape != 3 else 0
        l = base + (U*(x*(s-x)-base) if shape > 1 else 0)
        v = x*(s-x)-l if shape > 1 else 0
        tail = s**2-2*l
        t = m**2+tail
        z = m**3+(m if shape != 3 else s)*tail
    h, P = row(t, z)
    d = x*P(x)+(2-c+2*c*x)*v
    n = x*(P(x)-2*x)*(1+x)+(2*(1-x)-c*(1+x)*(1-2*x))*v
    return 2*h*(n+a*(1-x)*d)-q*(1-x)*d*(2*h-m*P(m)-d)


def curve(shape):
    m, a, q = parameters(shape)
    t = m if shape == 0 else 2*m**2+(1-2*m)**2
    h, P = row(t, m*t)
    p = P(m)
    lo, hi, d, e = [(Q(169,270), Q(49,60), Q(43,20), Q(913,1000)),
                    (Q(1,2), Q(169,270), Q(139,125), Q(773,1000))][shape]
    residuals = [4*h*(1-lo)-p**2, p**2-4*h*(1-hi),
                 (4*h-2*m*p)*(1-a)-(4*h-p**2),
                 4*h*q-(1-a)**2*(4*h*e+d*(4*h*(1-lo)-p**2))]
    for i, p in enumerate(residuals):
        certify(f"curve {shape}.{i}", p)


if __name__ == "__main__":
    for j in (0, 1):
        curve(j)
        certify(f"box {j} left", box(j, 4*X/5))
        certify(f"box {j} right", box(j, (4+X)/5))
    for j in (2, 3):
        certify(f"box {j}", box(j, X))


def exp_upper(x):
    from math import factorial
    y = x / 16
    assert abs(y) <= 1
    taylor = sum(y**k/factorial(k) for k in range(10))
    return (taylor + Q(11, 10)*y**10/factorial(10))**16


if __name__ == "__main__":
    for x, lower in [(Q(1,2), -693148), (Q(101,270), -983302), (Q(11,60), -1696450),
                     (Q(7,10), -356675), (Q(3,10), -1203973)]:
        lo, hi = Q(lower, 10**6), Q(lower+1, 10**6)
        assert exp_upper(lo) <= x and x*exp_upper(-hi) <= 1
        print(f"log({x}) in [{lo}, {hi}]")
