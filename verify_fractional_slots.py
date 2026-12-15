"""Audit the scaled copy construction and the fixed-length obstruction."""

from itertools import pairwise, product

PARENT = [0, 0, 0, 0, 2, 2, 4, 3, 3, 5, 4, 6, 11, 12, 8, 13, 13, 9]
A = [0, 17, 16, 15, 2, 3, 14, 4, 5, 12, 10, 7, 1, 6, 1, 9, 8, 11]
B = [0, 17, 16, 15, 2, 3, 14, 4, 5, 12, 10, 7, 13, 8, 9, 11, 6, 13]
F = [0, 17, 16, 15, 2, 3, 14, 4, 5, 12, 9, 6, 8, 13, 1, 10, 7, 11]

H = [0, 17, 16, 15, 2, 3, 14, 5, 11, 12, 13, 7, 1, 6, 10, 9, 8, 4]


def lengths(f):
    return [abs(f[i] - f[PARENT[i]]) for i in range(1, len(f))]


def fixed():
    assert sorted(A + B) == sorted(list(range(18)) * 2)
    assert lengths(A) == lengths(B) == list(range(17, 0, -1))
    assert sorted(F) == list(range(18))
    assert sorted(lengths(F)) == list(range(1, 18))
    assert sum(x != y for x, y in zip(lengths(A), lengths(F))) == 4
    assert sorted(H) == list(range(18))
    assert sorted(lengths(H)) == list(range(1, 18))
    hh = [18] + lengths(H)
    assert [i for i in range(1, 18) if hh[i] != 18 - i] == [7, 8, 10, 14, 17]
    assert all(hh[i] < hh[PARENT[i]] for i in range(1, 18))
    for signs in product([-1, 1], repeat=16):
        f = [0, 17]
        for i, k in enumerate(signs, 2):
            f.append(f[PARENT[i]] + k * (18 - i))
        assert not (min(f) == 0 and max(f) == 17 and len(set(f)) == 18)


def pack(b, k, expand=False):
    s = k
    w = (b + 1) * s
    q = 3 * w
    S = s + q
    c = 104 * w
    M = b * c + 52 * w
    midpoint = M // 2

    def depth(x):
        return min(x, M - x)

    def spoke(i, j):
        return i + j * (c + 3 * i)

    # Each protected slot uses a path or the degree-three gadget.
    edges = []
    slots = {}
    protected = set()

    def path(vertices):
        edges.extend(pairwise(vertices))

    path([x for i in range(S) for x in (i, M - i)])
    a = 6 * w - 4
    for i in range(q):
        a += 4
        if a - 1 - i in slots:
            a += 1
        assert a - 1 - i not in slots
        slots[a] = a
        protected.add(a)
        edges.append((s + i, a))

    def walecki(j):
        return j // 2 if j % 2 == 0 else b - j // 2

    aa = list(range(M + 1))
    bb = list(aa)
    for i in range(s):
        for j in range(1, b + 1):
            t = spoke(i, j)
            assert depth(t) not in slots
            slots[depth(t)] = t
            protected.add(t)
        if expand:
            assert b == 17
            vv = [spoke(i, 17 - z) for z in F]
            for t, x, y in zip(vv, A, B):
                aa[t] = spoke(i, 17 - x)
                bb[t] = spoke(i, 17 - y)
            edges.extend((vv[u], vv[PARENT[u]]) for u in range(1, 18))
        else:
            path([spoke(i, walecki(j)) for j in range(b + 1)])
    old = {x for pair in edges for x in pair}
    D = {abs(x - y) for x, y in edges}
    assert len(old) == len(edges) + 1 and len(D) == len(edges)
    avail = [M - d for d in range(M, 0, -1) if d not in D]
    groups = {}
    ends = {}
    prev = -1
    k0 = 0
    for z in range(S, midpoint + 1):
        vac = [x for x in ([z, M - z] if z < midpoint else [z]) if x not in old]
        assert vac
        E = [h - z for h in avail[k0 : k0 + len(vac)]]
        assert prev <= E[0] <= E[-1] < midpoint
        assert E[-1] <= z and E[0] < z
        prev = E[-1]
        k0 += len(vac)
        groups[z] = (vac, E)
        for t, e in enumerate(E):
            ends.setdefault(e, []).append((z, t))
    assert k0 == len(avail)
    # Choose the side of the host for slots of pairs. Zero is low.
    choose = {}

    def request(z, t, side):
        assert len(groups[z][0]) == 2
        value = t ^ side
        assert choose.setdefault(z, value) == value

    for e, uses in ends.items():
        assert len(uses) <= 3
        if e == S - 1 or e in slots:
            target = 0 if e == S - 1 else int(slots[e] > midpoint)
            for z, t in uses:
                if len(groups[z][0]) == 2:
                    request(z, t, target ^ 1)
                else:
                    raise AssertionError("singleton at protected depth")
    for e, uses in ends.items():
        if len(uses) == 3 and e not in slots:
            (z0, t0), (z1, _t1), (z2, t2) = uses
            assert len(groups[z1][0]) == 1
            singlehigh = groups[z1][0][0] < midpoint
            z, t = (z0, t0) if z0 not in choose else (z2, t2)
            assert z not in choose
            request(z, t, int(not singlehigh))
    touches = 0
    used = set(old)
    for z, (vac, E) in groups.items():
        if len(vac) == 2 and not choose.get(z, 0):
            vac = vac[::-1]
        for x, e in zip(vac, E):
            y = M - e if x <= midpoint else e
            assert y not in protected and y in used
            used.add(x)
            touches += int(y in old)
            edges.append((x, y))
    assert len(edges) == M
    deg = [0] * (M + 1)
    parent = list(range(M + 1))

    def rep(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for x, y in edges:
        deg[x] += 1
        deg[y] += 1
        i, j = rep(x), rep(y)
        assert i != j
        parent[i] = j
    assert min(deg) >= 1 and max(deg) <= 3
    assert sorted(abs(x - y) for x, y in edges) == list(range(1, M + 1))
    if expand:
        assert sorted(aa + bb) == [i // 2 for i in range(2 * M + 2)]
        one = [abs(aa[x] - aa[y]) for x, y in edges]
        two = [abs(bb[x] - bb[y]) for x, y in edges]
        assert one == two and sorted(one) == list(range(1, M + 1))
        assert sum(d != abs(x - y) for d, (x, y) in zip(one, edges)) == 4 * k
    # Check descending lengths on all rooted paths by traversal.
    adj = [[] for _ in range(M + 1)]
    for x, y in edges:
        adj[x].append(y)
        adj[y].append(x)
    seen = {0}
    queue = [(0, M + 1)]
    while queue:
        v, incoming = queue.pop()
        for u in adj[v]:
            if u not in seen:
                d = abs(aa[v] - aa[u])
                assert d < incoming
                seen.add(u)
                queue.append((u, d))
    assert len(seen) == M + 1
    assert touches == 1
    return M, touches


def main():
    fixed()
    count = total = hits = 0
    for b in [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 16, 17, 18]:
        for k in [1, 2, 3] if b != 17 else [1, 2, 3, 5]:
            m, c = pack(b, k, b == 17)
            count += 1
            total += m
            hits += c
    print(count, total, hits)


if __name__ == "__main__":
    main()
