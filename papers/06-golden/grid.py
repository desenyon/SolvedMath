"""Rational interval certificate for all k >= 1024."""
from fractions import Fraction as Q


def require(condition):
    if not condition:
        raise ArithmeticError("grid certificate failed")


def certify():
    eps = Q(1, 1024)
    E = [(Q(j, 8), Q(j+1, 8)) for j in range(8)]

    def J(i):
        return ((3-E[i][1]-E[i+8][1])/2, (3-E[i][0]-E[i+8][0])/2)

    for j in range(8, 65):
        a, b = Q(j, 8), Q(j+1, 8)
        candidates = []
        if a <= Q(2619, 1000)+eps:
            candidates.append((1-Q(238, 1000)*(b-1)-2*eps,
                               1-Q(236, 1000)*(a-1)+eps))
        for i in range(8, j-8):
            low, high = J(i)
            if Q(i, 4)+low <= b and Q(i+1, 4)+high+2*eps >= a:
                candidates.append((low-eps, high))
        require(candidates and all(a <= b for a, b in candidates))
        E.append((min(x for x, _ in candidates), max(y for _, y in candidates)))
    lo = min(J(i)[0] for i in range(12, 57))
    hi = max(J(i)[1] for i in range(12, 57))
    require(Q(13, 20) < lo == Q(42591, 64000))
    require(Q(17, 20) > hi == Q(53893, 64000))
    print("Rational interval calculation passed:", lo, hi)


if __name__ == "__main__":
    certify()
