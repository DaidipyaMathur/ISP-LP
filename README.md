# Invariant Subspace Problem for $L^p(\mathbb{N} \times [0, 1), \mathbb{C})$ ($1 < p < \infty$)

A Lean 4 formalization proving that for every $1 < p < \infty$, the Banach space
$L^p(\mathbb{N} \times [0, 1), \mathbb{C})$ admits a bounded linear operator with no
non-trivial closed invariant subspaces, together with the $p = 2$ consequences for
$\ell^2(\mathbb{N}, \mathbb{C})$ and separable infinite-dimensional complex Hilbert spaces.
Link to the main paper: https://arxiv.org/abs/2612.12033

## Main Theorems

Defined in `Statement.lean` (importing Mathlib only) and proved in `Solution.lean`:

* `Solution.allLp : Statement.AllLp` — For every $1 < p < \infty$, there exists a bounded
  operator $T$ on $L^p(\mathbb{N} \times [0, 1), \mathbb{C})$ whose only closed invariant
  subspaces are $\bot$ and $\top$.
* `Solution.onL2 : Statement.OnL2` — Existence of such an operator on $\ell^2(\mathbb{N}, \mathbb{C})$.
* `Solution.not_ISP : ¬ Statement.ISP` — Negative resolution of `Statement.ISP`.
* `Solution.hilbert_space_form : Statement.HilbertSpaceForm` — Existential Hilbert space form.

## Repository Structure

* `Statement.lean` — Standalone definitions and theorem statements (Mathlib only).
* `Challenge.lean` — Unproved theorem signatures for independent checking (e.g., Comparator).
* `Solution.lean` — Top-level proofs connecting `Minimal.Main` to `Statement.lean`.
* `Minimal/` — Core tower construction, limit operator, $L^p$ cell embedding, and $L^q$ duality.

[![Lean CI](https://github.com/DaidipyaMathur/ISP-LP/actions/workflows/ci.yml/badge.svg)](https://github.com/DaidipyaMathur/ISP-LP/actions/workflows/ci.yml)

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000064.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000064)

## Referee Verification

Requires [elan](https://github.com/leanprover/elan). From the repository root:

```bash
# 1. Fetch prebuilt Mathlib oleans matching lake-manifest.json
lake exe cache get

# 2. Build the full proof
lake build Solution

# 3. Verify no sorry / admit / custom axioms in the proof files
grep -rnE '\b(sorry|admit|axiom)\b' Minimal/ Statement.lean Solution.lean
