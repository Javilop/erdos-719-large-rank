"""Reproducible spot checks for the paper. No search data or float arithmetic."""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--axioms", type=Path)
opts = parser.parse_args()
if opts.axioms:
    names = {"normalize", "conditional_sum", "isolation", "rounding"}
    pattern = r"'SuperSauer\.(\w+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]"
    lines = [line.strip() for line in opts.axioms.read_text().splitlines() if line.strip()]
    assert len(lines) == len(names)
    assert all(re.fullmatch(pattern, line) for line in lines), lines
    assert {re.fullmatch(pattern, line)[1] for line in lines} == names
    print("All four axiom reports match.")
    raise SystemExit

imports = set()
for file in sorted((root / "formal").glob("*.lean")):
    source = file.read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", source), file
    imports.update(re.findall(r"^import (Mathlib\.\S+)", source, re.M))
assert sorted(imports) == (root / "formal/MathlibModules.txt").read_text().splitlines()

# Independent finite checks for the two local counts in Lemma 3.
pairs = external = 0
for k in range(3, 8):
    n = k + 4
    def layer(j):
        return [sum(1 << i for i in c) for c in combinations(range(n), j)]
    sets = layer(k)
    faces = layer(k - 1)
    near = {c: {d for d in sets if (c & d).bit_count() >= k - 1} for c in sets}
    for c, d in combinations(sets, 2):
        if d not in near[c]:
            assert len(near[c] & near[d]) <= 4
            pairs += 1
    for c in sets:
        for f in faces:
            if f & c != f:
                assert sum(f & d == f for d in near[c]) <= 2
                external += 1
print(f"Geometry: {pairs} packing pairs and {external} external incidences.")

# Exact test of truncation and level costs, with x=k^(t-1) included.
trials = 0
for t in [2, 3, 4, 5, 6, 8, 11, 16, 24, 32, 48, 64]:
    for L in (1024*t, 3072*t):
        minimum = L ** (t + 2)
        for k in (minimum, minimum + 1, 23 * minimum + 7):
            q = Q(t, k)
            x0 = k**(t-1)
            D = Q(x0, 16*t)
            ext = L*k*D
            assert 2 <= D < ext and 0 < q < 1
            assert 2*t*x0/D == 32*t**2
            assert 2*k*x0/ext == Q(32*t, L)
            levels = (x0-1).bit_length()
            assert (32*t**2 + 32*t*levels)**2 <= (96*t**2)**2 * k < k**2
            assert Q(32*t, L) + Q(64*t*(t-1), L) <= Q(64*t*t, L)
            assert 4*comb(t, 2)*Q(2*t, L**3) < Q(1, 16)
            cases = [(k, Q(x0))]
            for j in sorted({0, 1, t-2, t-1, t, 2*t-3, 2*t-2, 5*(t-1)+1}):
                a = 2 ** (j // (t-1))
                cases.extend([(a, Q(2**j)), (a, Q(2**(j+1)) - Q(1, 37))])
            for a, x in cases:
                s = q / (L * a)
                assert 1 <= a**(t-1) <= x
                assert 2*s/x * k*x*L*a/(16*t) == Q(1, 8)
                assert 2/x * t*x/(16*t) == Q(1, 8)
                assert 2/x * t*k*q*q <= Q(1, 8)
                for b in sorted({2, (t+2)//2, t}):
                    coin = 2*s/x * (L*a)**b
                    assert 0 < coin <= Q(2*t, L**3) < 1
                    assert coin * s**b == 2*s/x * q**b
                    trials += 1
print(f"Exact normalization, truncation and level checks: {trials} parameter tuples.")

# Test the simultaneous marking bound with exactly d marked faces.
samples = 0
for k in range(3, 14):
    for d in range(k):
        marks = [sum(1 << i for i in c) for c in combinations(range(k), d)]
        for b in range(1, k+1):
            required = (1 << b) - 1
            joint = Q(sum(required & x == required for x in marks), len(marks))
            assert joint == Q(comb(d, b), comb(k, b)) <= Q(d,k)**b
            if b > d:
                assert not joint
            samples += 1
print(f"Exact joint marking checks: {samples} triples (k,d,b).")
