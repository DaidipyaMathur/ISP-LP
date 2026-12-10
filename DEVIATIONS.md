# Deviations Between the Paper and the Lean 4 Formalization

This document records the differences between the manuscript and the Lean 4 formalization.

## 1. Scope of Formalization
- **Formally verified in Lean 4:**
  - The main theorem on $L^p(\mathbb{N} \times [0,1), \mathbb{C})$ for all $1 < p < \infty$, including $\|T\| \le 1$, quasinilpotency, and absence of non-trivial closed invariant subspaces (`Statement.AllLp`).
  - The Hilbert-space consequences on $\ell^2(\mathbb{N}, \mathbb{C})$ (`Statement.OnL2`), the existential Hilbert-space form (`Statement.HilbertSpaceForm`), and the negation of the invariant subspace problem (`¬ Statement.ISP`).
  - Non-vacuity and falsifiability checks (`LpSpace_not_finiteDimensional`, `LpSpace_separable`, `L2_not_finiteDimensional`, `id_has_nontrivial_invariant`).
- **Paper-only (not formalized):**
  - The standard isometric isomorphism $L^p(\mathbb{N} \times [0,1), \mathbb{C}) \cong L^p([0,1], \mathbb{C})$.
  - The real-space corollaries on $L^p(\Omega, \mathbb{R})$ and $\ell^2(\mathbb{N}, \mathbb{R})$, which rely on Runge's theorem and the Riesz–Dunford holomorphic functional calculus.

## 2. Quasinilpotency
- **Statement (`Statement.lean`):** `IsQuasinilpotent T` is stated directly as the spectral-radius limit
  `Filter.Tendsto (fun k : ℕ => ‖T ^ k‖ ^ ((k : ℝ)⁻¹)) Filter.atTop (nhds 0)`
  rather than via $\sigma(T) = \{0\}$.
- **Proof (`Minimal/Limit.lean`, `Tower.quasinilpotent`):** Rather than invoking Gelfand's spectral radius formula to pass from the subsequence $\|T^{q_n}\|^{1/q_n} \to 0$ to the full sequence $\|T^k\|^{1/k} \to 0$, the Lean proof uses an elementary division-with-remainder argument ($k = m q_n + r$, $0 \le r < q_n$) together with $\|T\| \le 1$, yielding $\|T^k\|^{1/k} \le 2^{-q_n / 2}$ for all $k \ge q_n$.
- **Decay parameter (`Minimal/Construction.lean`, `Level.exists_next`):** $\tau_{n+1}$ is chosen as
  $$\min\!\left(\frac{\tau_n}{2},\; \frac{2^{-(n+3)}\mu_{\min,n}}{24 L_n},\; \frac{2^{-q_n^2}}{2 q_n}\right),$$
  with $q_n$ tracked in `Tower` via `Module.finrank ℂ (K n)` (equal to `Level.q` by `block.finrank_eq`).

## 3. Proof-Level Simplifications
- **Fibers (`Minimal/Tower.lean`, `Tower.fibers`):** Instead of explicitly counting good and bad sign strings $s \in \{\pm\}^k$, the formalization establishes the pointwise inequality
  $$\operatorname{Re}\bigl((W^s w)(A_s V^s v)\bigr) \ge \mu\bigl(1 - 8^p \|V^s v - a\|^p - 8^q \|W^s w - b\|^q\bigr)$$
  for all $s$ (good and bad alike) and averages over $s$, with approximation tolerance $1/32$ and fiber threshold $1/8$.
- **Abstract limit interface (`Minimal/Limit.lean`):** The limit construction, intertwining bounds, quasinilpotency, and `no_invariant_subspace` are proved abstractly for any Banach space $X$ admitting compatible isometric embeddings and norm-1 retractions (`IsEmbed`), then instantiated for `LpSpace p` in `Minimal/Main.lean`.
