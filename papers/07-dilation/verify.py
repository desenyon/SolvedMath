"""Independent checks of the dilation formulas. Uses only integer arithmetic."""


def pair(h, k, last):
    """Compute B through index last by the original least-unused rule."""
    a, b = [], []
    i, x = 0, 1
    while len(b) <= last:
        if i < len(a) and x == a[i]:
            i += 1
        else:
            b.append(x)
            if (len(b) - 1) % k == 0:
                a.append(b[len(a)*h] + b[-1])
        x += 1
    return a, b


def require(ok):
    if not ok:
        raise ArithmeticError("Verification failed")


def check(h, k):
    q = h+k
    # Include a full set of r for m through q^2, containing the proof's witnesses.
    nmax = q*(q*q+1)
    tmax = 2*q+3
    a, b = pair(h, k, tmax*(nmax-1))
    z = [x-(q+1)*i-2 for i, x in enumerate(a)]
    require(set(z) == {0, 1})
    for n, bit in enumerate(z):
        r = h*n % q
        if r == 1:
            want = 1 - z[h*n//q]
        elif r == q-1:
            want = 1 - z[k*n//q]
        else:
            want = int(r != 0)
        require(bit == want)
    require({x-y for x,y in zip(a[1:], a)} == {q, q+1, q+2})
    require({q*x-(q+1)*i for i, x in enumerate(b)} == set(range(q-1, 2*q)))
    for t in range(1, tmax+1):
        values = {t*b[i] - b[t*i] for i in range(nmax)}
        if t == 1:
            require(values == {0})
        elif t <= q:
            require(values == set(range(t-2, 2*t-1)))
        elif t == q+1:
            if h == 1 or (h == 2 and k%2 == 1):
                require(values == set(range(t-3, 2*t-1)))
            else:
                require(2*t-3 not in values and {2*t-2, 2*t-4} <= values)
        else:
            require(t-2 not in values and min(values) < t-2 < max(values))
    return tmax


if __name__ == "__main__":
    count = total = 0
    for q in range(3, 21):
        for h in range(1, (q+1)//2):
            total += check(h, q-h)
            count += 1
    print(count, "pairs checked against direct construction")
    print(total, "multiplier tests passed")
    a, b = pair(1, 2, 9)
    require([2*b[n]-b[2*n] for n in range(5)] == [1,2,2,1,0])
