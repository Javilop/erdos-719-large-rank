"""Finite cross-checks for the logarithmic supplement. Run with Python 3.10+."""
from itertools import combinations
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run without -O so that all tests are enabled.")


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b


def occupancy():
    # Exhaust all labelled triangle-free graphs through six vertices.
    graphs = fibres = 0
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        for g in range(1 << len(pairs)):
            nb = [0]*n
            for i in bits(g):
                a, b = pairs[i]
                if nb[a] & nb[b]:
                    break
                nb[a] |= 1 << b
                nb[b] |= 1 << a
            else:
                graphs += 1
                stable = [s for s in range(1 << n) if all(not s & nb[i] for i in bits(s))]
                for v in range(n):
                    outside = {}
                    for s in stable:
                        boundary = s & ~(nb[v] | (1 << v))
                        outside.setdefault(boundary, []).append(s)
                    for b, fam in outside.items():
                        # Count completions and the total occupancy of the neighbours.
                        j = sum(not (b & nb[i]) for i in bits(nb[v]))
                        assert len(fam) == 1 + (1 << j)
                        assert sum((s >> v) & 1 for s in fam) == 1
                        assert 2*sum((s & nb[v]).bit_count() for s in fam) == j*(1 << j)
                        fibres += 1
    assert graphs == 1+1+2+7+41+388+5789
    print(f"Triangle-free graphs: {graphs}. Independent-set fibres: {fibres}.")


def geometry():
    pairs = triples = 0
    for k in range(3, 9):
        n = k + 4
        vertices = [sum(1 << x for x in a) for a in combinations(range(n), k)]
        nb = {a: {b for b in vertices if (a & b).bit_count() == k-1} for a in vertices}
        for a in vertices:
            for b in nb[a]:
                if a >= b:
                    continue
                pairs += 1
                common = nb[a] & nb[b]
                face, union = a & b, a | b
                through = {c for c in common if face & c == face}
                inside = {c for c in common if c & ~union == 0}
                assert through.isdisjoint(inside) and through | inside == common
                assert len(inside) == k-1 and len(through) == n-k-1
                triples += len(common)
    print(f"Touching pairs: {pairs}. Pairs with a specified common neighbour: {triples}.")


def estimates():
    # Worst-order checks at the minimal k for each cutoff. No floating point.
    L = 4096
    cutoffs = [*range(64, 385), 512, 640, 1024, 2048]
    for t in cutoffs:
        A = 1 << (3*t)
        D = A*t//4
        k = 1 << (16*t)
        sq = 1 << (8*t)
        assert t**4 <= 1 << t and k-1 >= t**5
        assert t*(1 << (2*t)) <= D
        p = Q(A*t*L**(t-1), k)
        assert p == Q(t, L*(1 << t)) < 1
        shared = Q(1, 32) + Q(A*t**3, k) + 2*t*t*p
        triangles = (D//4)*(Q(D, 4*k) + Q(A*t**3, k*k))
        assert shared <= Q(1, 16) and triangles <= Q(1, 16)
        assert 2*(1 - shared - triangles - Q(1, 4)) >= Q(5, 4)
        assert k >= 64*A*t and 1+(t-1)*(16*t) <= 2*t*sq
        assert 64*A*t*t + 64*A*t*(2*t*sq) <= 192*A*t*t*sq
        assert 128*192*A*t*t <= sq
        assert Q(32+32*2*(t-1), L) <= Q(t, 64)
    assert Q(1, 16)*(Q(1, 4)-Q(1, 64)) == Q(15, 1024)
    print(f"Exact loss, deletion and truncation checks: {len(cutoffs)} cutoffs.")


def marks():
    for h, u, a, b in [(16, 2, Q(6), Q(35, 4)), (32, 1, Q(35, 4), Q(18))]:
        assert 2*h*u == 64
        for j in range(257):
            x = a+(b-a)*j/256
            epsilon = x/(h-x)**2
            assert Q(1, 64) <= epsilon <= Q(1, 5)
            assert u*x*(1-3*epsilon) >= Q(83, 10)
    assert Q(83, 10)*Q(255, 256) > Q(33, 4)
    assert Q(33, 4)*Q(63, 64) >= Q(81, 10)
    assert Q(81, 20)*Q(127, 128) > 4
    print("Explicit marking rates: 514 rational evaluations and the final budget.")


if __name__ == "__main__":
    occupancy()
    geometry()
    estimates()
    marks()
