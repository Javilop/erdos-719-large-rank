# The Erdős–Sauer decomposition problem in all sufficiently large ranks

**Javi Lopez · 17 December 2026** · [Article](paper.pdf) · [Source](paper.tex) · [Verification runs](https://github.com/Javilop/erdos-719-large-rank/actions/workflows/lean.yml)

For all sufficiently large $r$ and **every** $n$, any $r$-graph on $n$ vertices admits a partition into single edges and simplices with at most the simplex Turán number of parts. This is a partial result on [Erdős #719](https://www.erdosproblems.com/719). It leaves the ranks below the threshold outside its scope.

The main estimate applies to an arbitrary family of $k$-sets. If $m$ is the maximum size of a face-disjoint packing and $\tau$ the minimum size of a face cover, then for every fixed $0<c<1/4$ and all sufficiently large $k$,

$$\tau\ \le\ \left(k-c\frac{\log k}{\log\log k}\right)m.$$

## Quantitative supplement

[A logarithmic saving for integral face covers](logarithm.pdf) · [Source](logarithm.tex)

For every positive integer $d$ the supplement proves

$$k\ge 2^{1024d} \quad\Longrightarrow\quad \tau\le (k+2-3d)m.$$

This supplies an explicit, very large threshold for #719. If $k=r+1$ meets the condition, we save at least $3(d-1)m$ parts compared with the simplex Turán number, where $m$ counts a largest edge-disjoint packing of simplices. The asymptotic saving in the face-cover estimate is at least $(15/1024-o(1))\log_2 k$ per packing member. The key change is to retain a triangle-free conflict graph from the sample and extract an independent set in it.

**Verification of the supplement.** The proof is in the seven-page note. Lean proves the new explicit marking lemma, [Lemma 7](formal/FixedCap.lean), using [two cutoffs](formal/CutEndpoints.lean). The [exact checks](ci/logarithm.py) test the new estimates and count the possible common neighbours of touching sets and the independent-set completions on small graphs. The Lean proofs of the main article below do not certify the full logarithmic improvement.

## Main article

1. An inclusion-maximal subfamily subject to weighted degree limits lets us truncate before doing the dyadic reduction. The bound on purchase cost no longer involves the initial weight.
2. Instead of independent deletions we use a random relabelling of a hypergraph with a local cap, using [Pikhurko, Yang and Zhu, Corollary 1.4](https://arxiv.org/abs/2610.11757). Every set above the contact cutoff automatically keeps a face. Within a single set, hypergeometric bounds give all the joint estimates needed below the cutoff.

See Sections 2–5 of the article for the argument and Section 6 for its relation to the [earlier superpolynomial range](https://github.com/Javilop/erdos-719-superpolynomial).

## Main article verification

**Both theorems of the main article have complete Lean proofs in [Full.lean](formal/Full.lean).** The article cites the local density bound of Pikhurko, Yang and Zhu. For the formal proof we give a [finite-field construction](AFFINE.md) adapted to the range we need. [AffineDensity.lean](formal/AffineDensity.lean) proves the input used in [Transfer.lean](formal/Transfer.lean). Neither final theorem assumes a density bound.

| Result | Lean declaration | Scope |
| --- | --- | --- |
| Sampling | [Light.heavy](formal/Heavy.lean) | Unconditional Lemma 3 |
| Capacity truncation and costs | [reduce_all](formal/Budget.lean) | Unconditional Lemma 4 |
| Exchangeability | [Cap.joint_le](formal/Joint.lean) | All specified faces in a single set |
| Cover for any supplied cap | [finite_cover](formal/Reduction.lean) | Unconditional finite reduction in Lemma 5 |
| Finite-field construction | [affine_all](formal/AffineAll.lean) | All finite ground sets, explicit parameters |
| Local density estimate | [density_input](formal/AffineDensity.lean) | The precise input to the transfer proof |
| Theorem 1 | [face_cover_large_rank](formal/Full.lean) | Unconditional, all finite families in large rank |
| Corollary 2 | [erdos_719_large_rank](formal/Full.lean) | Unconditional, all orders in large rank |

The audit compares five definitions and the restricted conclusion against a pinned version of Formal Conjectures, checks 67 axiom reports, rejects six changes that break the proofs and replays the kernel with fresh imports. The comparison checks the quantifiers of the final result separately from the axiom reports. The audit entry point [Audit.lean](formal/Audit.lean) imports the two final theorems.

[Exact checks](ci/check.py) independently enumerate small instances of the two packing geometry counts, test the parameter bounds including the truncation scale and enumerate the marking probabilities on a single set. They complement the formal proofs of the general estimates.

## Reproduction

Run in a fresh checkout with Python 3.10 or later, Git, Bash and Elan. The toolchain is Lean 4.33.1 with the Mathlib revision in the lockfile. The fetch script is for a checkout with no packages installed.

```bash
sha256sum --check SHA256SUMS
python3 -B ci/check.py
python3 -B ci/logarithm.py
python3 -B ci/upstream.py --upstream
export MATHLIB_NO_CACHE_ON_UPDATE=1
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/upstream.py --axioms ../axioms.txt
lake env leanchecker --fresh -v Audit
cd ..
python3 -B ci/negative.py
```

On macOS use `shasum -a 256 -c SHA256SUMS`. To typeset both texts run `tectonic paper.tex` and `tectonic logarithm.tex`. Both use TeX Gyre Pagella.

## Attribution and licensing

OpenAI Codex was used extensively to develop the argument, search for related work, test estimates, write code and prepare the manuscript under Javi Lopez's direction. See [sources](THIRD-PARTY-NOTICES.md), [MIT for original code](LICENSE) and [CC BY 4.0 for both articles](LICENSE-DATA).
