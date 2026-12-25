"""Direct finite Boolean evaluations, separate from the formal proof."""
from itertools import combinations
from math import comb


def check(k, m):
    base = comb(2*k, k)
    width = 2*k*m
    tags = [1 << (width+j) for j in range(base+2)]
    left, right = tags[-2:]
    alphabet = [sum(1 << i for i in t) for t in combinations(range(2*k), k)]

    def address(t):
        result = 0
        for j in range(m):
            t, a = divmod(t, base)
            result |= alphabet[(a-t) % base] << (2*k*j)
        return result

    cols, rows, previous = [], [], 0
    for t in range(base**m):
        data = address(t)
        start, stop = tags[t % base], tags[(t+1) % base]
        cols.extend([data | tag for tag in (start, left, right, stop)])
        rows.extend([data | previous | start, data | start | left,
                     data | start | right, data | left | right | stop])
        previous = data
    assert len(set(cols)) == len(cols) == len(set(rows))
    assert all(mask.bit_count() == k*m+1 for mask in cols)
    c = []
    for i, row in enumerate(rows):
        hits = [j for j, mask in enumerate(cols) if row & mask == mask]
        assert hits[-1] == i
        c.append((i == 0) - sum(c[j] for j in hits[:-1]))
    last = sum(v for mask, v in zip(cols, c) if cols[-1] & mask == mask)
    assert abs(last) == 2**(base**m)
    print(f'k={k} m={m} n={width+base+2} d={k*m+1} rows={len(rows)} '
          f'log2_abs_response={abs(last).bit_length()-1} OK')


if __name__ == '__main__':
    for params in [(1, 1), (1, 2), (1, 6), (2, 1), (2, 3), (3, 2), (4, 1)]:
        check(*params)
