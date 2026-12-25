"""Exact diagnostics for the two sign matrices. Python 3 standard library."""
from itertools import product
from math import factorial, prod
from functools import lru_cache


def snap(active, columns):
    """Assign a subset of the active rows to distinct columns."""
    values = [1] + [0]*((1 << active)-1)
    for col in columns:
        for mask in range(len(values)-1, 0, -1):
            values[mask] += sum(a*values[mask ^ (1 << i)]
                                for i, a in enumerate(col) if (mask >> i) & 1)
    return values


def permanent(columns):
    """Direct subset expansion on every row."""
    return snap(len(columns), columns)[-1]


def matrices(k, h, word, parity):
    L = 4*len(word)
    aux = []
    for i in range(k):
        for v in product([1, -1], repeat=k):
            if v[i]*prod(v) == parity:
                aux.extend([v]*(1 << i))
    free = k+h-(L+1)-len(aux)
    assert free >= k-1 and L <= h
    aux.extend([(1,)*k]*free)
    path = []
    for j in range(L+1):
        head = (tuple((-1)**j*a for a in word[j//2]) if j < 2*len(word)
                else ((-1,)*k if j % 2 == 0 else (1,)*k))
        path.append(head+tuple(-1 if i < L and i <= j <= i+1 else 1 for i in range(h)))
    return [col+(1,)*h for col in aux], path


@lru_cache(None)
def passive(h, remaining):
    """Subset expansion with identical all-positive columns collected last."""
    r = len(remaining)
    return snap(r, zip(*remaining))[-1]*factorial(h-r)


def grouped(k, h, aux, path):
    # Choose the subset of path columns matched to active rows.
    left = snap(k, [col[:k] for col in aux])
    out = 0
    for mask in range(1 << len(path)):
        size = mask.bit_count()
        if size > k:
            continue
        selected = [c[:k] for j, c in enumerate(path) if mask >> j & 1]
        unused = tuple(c[k:] for j, c in enumerate(path) if not (mask >> j & 1))
        right = snap(k, selected)
        factor = sum(v * left[km ^ ((1 << k)-1)] for km, v in enumerate(right)
                     if km.bit_count() == size)
        if factor:
            out += factor * passive(h, unused)
    return out


@lru_cache(None)
def path_count(h, m):
    if m < 2:
        return factorial(h)
    return path_count(h, m-1)-2*path_count(h-1, m-2)


def prediction(k, h, word):
    coef = 4*(-2)**(k-2)*factorial(k-2)
    return coef*sum(sum((1 << i)*u for i, u in enumerate(v))*(-2)**(4*j+1)
                    * path_count(h-4*j-1, 8*len(word)-8*j-3)
                    for j, v in enumerate(word))


def test(k, h, b, direct=False):
    results = set()
    offset = None
    for word in product(product([1, -1], repeat=k), repeat=b):
        diff = 0
        for parity in [1, -1]:
            aux, path = matrices(k, h, word, parity)
            value = grouped(k, h, aux, path)
            if direct:
                assert value == permanent(aux+path)
            diff += parity*value
        results.add(diff)
        check = diff-prediction(k, h, word)
        if offset is None:
            offset = check
        assert check == offset
    assert len(results) == 1 << (k*b)
    print(f"n={k+h}, k={k}, b={b}, {len(results)} distinct differences, "
          f"common offset verified, direct comparison {direct}", flush=True)


if __name__ == "__main__":
    test(2, 10, 1, True)
    test(2, 14, 2, True)
    test(3, 100, 2)
    test(4, 180, 1)
    test(5, 520, 1)
