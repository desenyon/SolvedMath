"""Run with Python 3.9+. Integer-only certificates for the unit-weight shifts."""
from math import isqrt

COUNTS = (
    1, 12, 15, 61, 100, 99, 364, 541,
    726, 580, 2483, 1309, 4660, 2973, 3106, 6290,
    6638, 8920, 21636, 19252, 11015, 19289, 46259, 16848,
    53037, 39012, 60383, 48733, 115886, 26260, 57344, 66055,
)


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def golden(k):
    return (isqrt(5 * (k+1)**2) - k - 1) // 2


def omitted(k, size):
    """Direct construction by skipping sums already used."""
    used = set()
    b = []
    x = 1
    result = []
    for i in range(size):
        while len(b) <= i+k:
            while x in used:
                x += 1
            b.append(x)
            x += 1
        a = b[i] + b[i+k]
        require(a > b[-1] and a not in used)
        used.add(a)
        result.append(a - 3*i - 2)
    return result


def children(w, k):
    """Reconstruct F one step at a time, tracking the downward steps."""
    f = [w[0]]
    for x, z in zip(w, w[1:]):
        require(abs(z-x) <= 1)
        f.append(x-1)
        for _ in range(1+z-x):
            f.append(f[-1]+1)
        require(f[-1] == z)
    require(len(f) == 2*(len(w)-1)+1+w[-1]-w[0])
    # The parity alternates at every step, so every quotient is integral.
    trial = bytes((3*k-x-z)//2 for x, z in zip(f, f[k:]))
    for j in range(2+w[1]-w[0]):
        yield trial[j:j+len(w)]


def certify(k, expected):
    lower = 2 if k == 4 else golden(k)
    r = 2*k - lower + 2
    initial = bytes(omitted(k, max(25, r+k)))
    require(initial[0] == k and initial[k] == golden(k))
    if k == 4:
        require(initial.index(2) == 20)
    stack = [initial[i:i+r+1] for i in range(k)]
    seen = set(stack)
    while stack:
        w = stack.pop()
        require(len(w) == r+1 and min(w) >= lower and max(w) <= k)
        for child in children(w, k):
            if child not in seen:
                seen.add(child)
                stack.append(child)
                require(len(seen) <= expected)
    require(len(seen) == expected)
    print(f"k={k:2d}  blocks={len(seen):6d}  min={lower+2}  max={k+2}")


if __name__ == "__main__":
    for shift, count in enumerate(COUNTS, 1):
        certify(shift, count)
    print("All 32 closures verified.", sum(COUNTS), "blocks in total.")
    # These further spot checks do not enter the proof for large shifts.
    for shift in range(33, 257):
        y = omitted(shift, 32*shift)
        require(min(y) == golden(shift) and max(y) == shift)
    print("Prefix checks passed for k=33 through 256.")
