"""Finite audit of the two order laws. Run without python -O."""

from collections import Counter
from itertools import combinations, permutations
from math import comb, factorial, prod

from helpers import trees_up_to


def oriented(n, edges, root):
    adj = [[] for _ in range(n)]
    for x, y in edges:
        adj[x].append(y)
        adj[y].append(x)
    order = [root]
    parent = [None] * n
    ancestors = [() for _ in range(n)]
    child = [[] for _ in range(n)]
    for x in order:
        for y in adj[x]:
            if y != parent[x]:
                order.append(y)
                parent[y] = x
                ancestors[y] = ancestors[x] + (x,)
                child[x].append(y)
    return order, parent, ancestors, child


def audit(n, edges, root, stats):
    m = n - 1
    order, parent, ancestors, child = oriented(n, edges, root)
    free = order[1:]
    sizes = [1] * n
    for v in reversed(free):
        sizes[parent[v]] += sizes[v]
    plus = [len(a) % 2 == 1 for a in ancestors]
    pins = child[root]
    scopes = [(ancestors[v] + (v,))[1:] + tuple(child[v]) for v in order]
    pairs = list(combinations(free, 2))

    scale = 1 << (2 * m)
    charge = {
        (a, b): 2 * min(a, b) * scale
        - sum(comb(i + j, i) * (scale >> (i + j)) for i in range(a) for j in range(b))
        for a in range(m + 1)
        for b in range(m + 1)
    }
    loss = {b: [0] * len(pairs) for b in pins}
    cost = Counter()

    def sample(vertex):
        counts = Counter()
        laws = {b: [Counter() for _ in scopes] for b in pins}
        sep = {b: [0] * len(pairs) for b in pins}
        row = [0] * n
        for perm in permutations(range(1, n)):
            for v, t in zip(free, perm):
                row[v] = t
            if vertex:
                if any(
                    (row[v] > row[w]) != plus[v] for w in free for v in ancestors[w]
                ):
                    continue
                f = row
                d = [0] * n
                for v in free:
                    d[v] = abs(f[v] - f[parent[v]])
            else:
                if any(row[v] >= row[parent[v]] for v in free if parent[v] != root):
                    continue
                d = row
                f = [0] * n
                for v in free:
                    f[v] = f[parent[v]] + (d[v] if plus[v] else -d[v])
            assert min(f) == 0 and max(f) == m and min(d[v] for v in free) >= 1
            assert all(d[v] < d[parent[v]] for v in free if parent[v] != root)
            assert all(
                (f[v] - f[parent[v]]) == (d[v] if plus[v] else -d[v]) for v in free
            )
            b = d.index(m)
            assert f.index(m) == b and b in pins
            counts[b] += 1
            for scope, C in zip(scopes, laws[b]):
                C[tuple(d[i] for i in scope)] += 1
            if vertex:
                l = sorted(d[1:] if root == 0 else d[:root] + d[root + 1 :])
                c = sum((t - k) ** 2 for k, t in enumerate(l, 1))
                assert c == sum((sum(t <= k for t in l) - k) ** 2 for k in range(1, n))
                cost[b] += c
            S = sep[b]
            for i, (v, w) in enumerate(pairs):
                S[i] += abs(d[v] - d[w])
                if vertex:
                    lo = min(f[v], f[parent[v]])
                    low = min(f[w], f[parent[w]])
                    overlap = max(0, min(lo + d[v], low + d[w]) - max(lo, low))
                    loss[b][i] += charge[d[v] - overlap, d[w] - overlap]
        return counts, laws, sep

    cv, lv, sv = sample(True)
    ce, le, se = sample(False)
    assert cv == ce and lv == le
    assert sum(cv.values()) * prod(sizes[v] for v in free) == factorial(m)
    stats["roots"] += 1
    stats["orders_each"] += sum(cv.values())
    for b in pins:
        assert cv[b] * prod(sizes[v] for v in free if v != b) == factorial(m - 1)
        assert sum(loss[b]) == cost[b] * scale
        assert all(
            loss[b][i] == (se[b][i] - sv[b][i]) * scale for i in range(len(pairs))
        )
        stats["squared_cost"] += cost[b]
        stats["pins"] += 1
        stats["joint_histograms"] += n
    for b in [None] + pins:
        for i, (v, w) in enumerate(pairs):
            comparable = v in ancestors[w] or w in ancestors[v]
            equal = comparable or parent[v] == parent[w] or b in (v, w)
            delta = sum(se[c][i] - sv[c][i] for c in (pins if b is None else [b]))
            assert delta >= 0 and (delta == 0) == equal, (
                n,
                edges,
                root,
                b,
                v,
                w,
                delta,
            )
            stats["equal" if equal else "strict"] += 1


def sharpness():
    for m in range(4, 51):
        for x, y in permutations(range(1, m), 2):
            leaves = [i for i in range(1, m) if i not in (x, y)]
            h = Counter([m, y, m - x] + [abs(i - x) for i in leaves])
            if x < min(leaves):
                target = Counter(range(1, m + 1))
                target[y] += 1
                target[m - 1 if y == 1 else y - 1] -= 1
                assert h == target
            if m >= 5:
                assert len(h) < m


def obstruction():
    edges = [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (6, 9)]
    f = [0, 7, 8, 9, 1, 3, 6, 5, 2, 4]
    assert sorted(f) == list(range(10))
    assert sorted(abs(f[x] - f[y]) for x, y in edges) == list(range(1, 10))
    count = 0
    reversed_orders = Counter()
    # Orbit representatives under permuting arms.
    for root in (0, 1, 4, 7):
        order, parent, ancestors, _ = oriented(10, edges, root)

        def search(i, f, d, order=order, parent=parent, ancestors=ancestors):
            nonlocal count
            if i == 10:
                count += 1
                assert len(set(f.values())) < 10
                for v in d:
                    if d[v] > 2 or v in parent:
                        continue
                    g = dict(f)
                    g[v] = 2 * f[parent[v]] - f[v]
                    if set(g.values()) == set(range(10)):
                        reversed_orders[d[v]] += 1
                        assert sorted(abs(g[x] - g[y]) for x, y in edges) == list(
                            range(1, 10)
                        )
                return
            v = order[i]
            p = parent[v]
            for t in range(1, d[p]):
                if t in d.values():
                    continue
                f[v] = f[p] + (t if len(ancestors[v]) % 2 else -t)
                d[v] = t
                search(i + 1, f, d)
                del d[v], f[v]

        search(1, {root: 0}, {root: 10})
    assert count == 2600 and reversed_orders == Counter({2: 8})
    return count


PURE_FAILURES = [
    [0, 0, 1, 2, 0, 4, 5, 0, 7, 8],
    [0, 0, 1, 2, 1, 4, 0, 6, 7, 6, 9],
    [0, 0, 1, 2, 1, 4, 0, 6, 7, 7, 7, 7],
    [0, 0, 1, 2, 3, 4, 3, 6, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 2, 3, 4, 4, 4, 4, 0, 9, 10, 11, 12, 13, 14, 13, 16],
]


GRACIOUS = [
    [2, 9, 0, 8, 7, 1, 5, 4, 3, 6],
    [0, 10, 1, 4, 6, 7, 8, 2, 9, 3, 5],
    [0, 11, 1, 9, 2, 8, 5, 3, 10, 7, 6, 4],
    [0, 14, 3, 11, 1, 2, 8, 10, 13, 12, 9, 7, 6, 5, 4],
    [0, 17, 9, 11, 5, 12, 8, 6, 10, 16, 1, 15, 2, 14, 4, 13, 3, 7],
]


def check_gracious(p, f):
    assert sorted(f) == list(range(len(p)))
    sign = [1]
    d = []
    for i in range(1, len(p)):
        sign.append(-sign[p[i]])
        d.append(sign[p[i]] * (f[i] - f[p[i]]))
    assert sorted(d) == list(range(1, len(p)))


def check_exception(parents):
    """Count all injective decreasing orders by sign exception, on named vertices."""
    n = len(parents)
    g = [[] for _ in range(n)]
    for v in range(1, n):
        p = parents[v]
        g[v].append(p)
        g[p].append(v)
    counts = Counter()

    def grow(frontier, used, d, defect, scale=1):
        if not frontier:
            assert d == 0 and len(used) == n
            counts[defect] += scale
            return
        seen = set()
        for i, (v, base, s) in enumerate(frontier):
            mult = 1
            # The base identifies the parent since current ranks are distinct.
            # Unplaced leaf children there are interchangeable.
            if len(g[v]) == 1:
                if base in seen:
                    continue
                seen.add(base)
                mult = sum(h == base and len(g[w]) == 1 for w, h, _ in frontier)
            for wrong in range(1 + int(not defect and d <= 2 and len(g[v]) == 1)):
                x = base + (1 - 2 * wrong) * s * d
                if x < 0 or x >= n or x in used:
                    continue
                new = frontier[:i] + frontier[i + 1 :]
                new.extend((w, x, -s) for w in g[v] if w not in marked)
                marked.add(v)
                used.add(x)
                grow(new, used, d - 1, d if wrong else defect, scale * mult)
                marked.remove(v)
                used.remove(x)

    for o in range(n):
        marked = {o}
        grow([(v, 0, 1) for v in g[o]], {0}, n - 1, 0)
    return counts


def main():
    stats = Counter()
    for n, trees in trees_up_to(8):
        if n < 2:
            continue
        for edges in trees:
            for root in range(n):
                audit(n, edges, root, stats)
        stats["shapes"] += len(trees)
    print(dict(stats))
    sharpness()
    print("Sharp family through m=50. Obstructed edge orders:", obstruction())
    for p, f in zip(PURE_FAILURES, GRACIOUS, strict=True):
        check_gracious(p, f)
    counts = [check_exception(p) for p in PURE_FAILURES]
    assert [tuple(c[d] for d in (0, 1, 2)) for c in counts] == [
        (0, 0, 12),
        (0, 64, 128),
        (0, 1728, 864),
        (0, 745920, 342720),
        (0, 1152, 1056),
    ]
    print(
        "Exceptional shapes and named reversals:",
        [(len(p), dict(c)) for p, c in zip(PURE_FAILURES, counts)],
    )


if __name__ == "__main__":
    main()
