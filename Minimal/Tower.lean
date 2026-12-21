/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Modifications Copyright (c) 2026 Daidipya Mathur.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Minimal.Blocks

@[expose] public section

/-!
# The tower (what the Construction delivers), and the steps "Fibers" and "Splitting"
(paper, §4 "The construction" and §5 "Proof of the theorem")

This file is written against an abstract record `Tower` of what the paper's Construction (§4) produces:
spaces `K_n` with operators `T_n`, the embeddings `K_n ⊂ K_{n+1}`, the maps `V⁻_{n+1}, V⁺_{n+1}`,
the constants `τ_n, µ_n, L_n = L(T_n), γ_{n+1} = 24 L_n τ_{n+1}`, and, as further fields of the record
(hypotheses for this file, all proved for the actual construction in `Minimal.Construction`): the paper's
Lemma 3.2 (a) in the form of the two consequences the proof uses (`‖T_{n+1} b − T_n b‖ ≤ τ_{n+1}‖b‖`
for `b ∈ K_n` and `‖p(T_{n+1})‖ ≤ ‖p(T_n)‖ + (Σ i|c_i|) τ_{n+1}`), (b) Reach, (c) Split in bilinear form,
the identity `V±_m b = b` and inequality (3), the paper's bookkeeping `τ_0 = µ_0 = 1`, `τ_{n+1} ≤ τ_n/2`,
`γ_{n+1} ≤ 2^{−n−3} µ_k` for every `k ≤ n` (i.e. `≤ 2^{−n−3} min(µ_0, …, µ_n)`), `‖T_n‖ + τ_{n+1} ≤ 1`,
and `dim K_n < dim K_{n+1}` (used to make the closed union of the `K_n` infinite-dimensional).  `Minimal.Construction`
builds such a record from Lemma 3.2; `Minimal.Limit` embeds the `K_n` in `ℓ²`, builds `T` and finishes the proof.  Here:

Paper, §5, Fibers (condensed): "For s ∈ {±}^{N−n} let V^s = V^{s_{n+1}}_{n+1} ⋯ V^{s_N}_N : K_N → K_n, and let E_s be
the mean over s. By (3), E_s‖V^s v − a‖² = E_s‖V^s(v − a)‖² ≤ 1/64, so ‖V^s v − a‖ ≥ ¼ for at most a
quarter of the s; likewise for w, b. For the remaining s (at least half), ‖V^s v‖ ≤ 5/4 and
‖V⁻_n V^s v‖ ≥ 7/8 − √2/4 > ½, likewise for w with V⁺_n, so Reach gives A_s ∈ I₁(T_n) with
Re⟨A_s V^s v, V^s w⟩ ≥ µ. Put A_s = 0 otherwise. Then C = E_s (V^s)* A_s V^s has Re⟨Cv, w⟩ ≥ µ/2."

Paper, §5, Splitting (condensed): "For any family A_s ∈ I₁(T_n) there is A ∈ I₁(T_N) with
‖A − C‖ ≤ ρ_N := Σ_{n<m≤N} γ_m. For N = n take A = C. For N > n, sort by s_N:
C = C₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ C₊ with C± of the same form at level N − 1. Replacing C± by the A± ∈ I₁(T_{N−1}) given by induction
costs max± ‖A± − C±‖ ≤ ρ_{N−1}, and Split gives A = G at a further cost γ_N."

Lean (namespace `IspMinimal.Tower`, for a tower `𝔗`, a base level `b` and a height `k`, so that
the paper's `n` is `b` and `N` is `b + k`; sign strings are `s : Fin k → Bool`, `true = +`, index `0` the
top level):
* `up b k : K b → K (b + k)` the composite embedding; `Vs b k s : K (b + k) →L K b` the map `V^s`;
  `Vs_up`: `V^s a = a` for `a ∈ K_b`; `sum_norm_sq_Vs_le`: `E_s ‖V^s u‖² ≤ ‖u‖²` (from (3)).
* `sep n B₊ B₋ = ½((V⁺)* B₊ V⁺ + (V⁻)* B₋ V⁻)`, the operator `B₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ B₊` on `K_{n+1}` written
  without coordinates; `Cop b k A` the operator `C = E_s (V^s)* A_s V^s`, *defined* by the recursion
  "sort by s_N" (the top sign) and shown to have the averaging formula in `inner_Cop`.
* `splitting`: the paper's Splitting, with `rho b k = Σ_{j<k} γ_{b+1+j}`.
* `fibers`: the paper's Fibers: given `a, b ∈ K_b`… (here the base data are called `a0 b0 : K b`, and
  `v w` live in `K (b + 1 + k)`), the family `A_s` with `Re⟪w, C v⟫ ≥ µ_{b+1}/2`.  The counting
  ("at most a quarter … at least half") is done through the pointwise inequality
  `Re⟨A_s V^s v, V^s w⟩ ≥ µ(1 − 16‖V^s v − a‖² − 16‖V^s w − b‖²)`, which holds for good and bad `s`
  alike and averages to `≥ µ(1 − ¼ − ¼)`; this is the same estimate as the paper's count.
-/

open Polynomial Module

noncomputable section

namespace IspMinimal

/-- What the paper's Construction delivers (see the file header).  Indexing: `V n` embeds `K n` in
`K (n+1)`; `Vm n`, `Vp n` are `V⁻_{n+1}, V⁺_{n+1} : K_{n+1} → K_n`; `τ n`, `μ n` are `τ_n, µ_n`; the paper's
`γ_{n+1} = 24 L_n τ_{n+1}` is `24 * Lconst (T n) * τ (n + 1)` (see `Tower.gam`). -/
structure Tower where
  p : ℝ
  q : ℝ
  [hp : Fact (1 < p)]
  hpq : p.HolderConjugate q
  /-- the spaces `K_n` -/
  K : ℕ → Type
  [nacg : ∀ n, NormedAddCommGroup (K n)]
  [ns : ∀ n, NormedSpace ℂ (K n)]
  [fd : ∀ n, FiniteDimensional ℂ (K n)]
  /-- the operators `T_n` -/
  T : ∀ n, K n →L[ℂ] K n
  /-- the isometric embedding `K_n ⊂ K_{n+1}` -/
  V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)
  /-- `V⁻_{n+1} : K_{n+1} → K_n` -/
  Vm : ∀ n, K (n + 1) →L[ℂ] K n
  /-- `V⁺_{n+1} : K_{n+1} → K_n` -/
  Vp : ∀ n, K (n + 1) →L[ℂ] K n
  /-- the dual isometric embedding `K_n* ⊂ K_{n+1}*` -/
  Vdual : ∀ n, StrongDual ℂ (K n) →ₗᵢ[ℂ] StrongDual ℂ (K (n + 1))
  /-- `W⁻_{n+1} : K_{n+1}* → K_n*` -/
  Wm : ∀ n, StrongDual ℂ (K (n + 1)) →L[ℂ] StrongDual ℂ (K n)
  /-- `W⁺_{n+1} : K_{n+1}* → K_n*` -/
  Wp : ∀ n, StrongDual ℂ (K (n + 1)) →L[ℂ] StrongDual ℂ (K n)
  τ : ℕ → ℝ
  μ : ℕ → ℝ
  τ_pos : ∀ n, 0 < τ n
  μ_pos : ∀ n, 0 < μ n
  /-- Paper: `τ_0 = 1` -/
  τ_zero : τ 0 = 1
  /-- Paper: `µ_0 = 1` -/
  μ_zero : μ 0 = 1
  /-- Paper: "choose … 0 < τ_{n+1} ≤ τ_n/2" -/
  τ_half : ∀ n, τ (n + 1) ≤ τ n / 2
  /-- Paper: "γ_{n+1} := 24 L_n τ_{n+1} ≤ 2^{−n−3} min(µ_0, …, µ_n)" -/
  γ_le : ∀ n k, k ≤ n → 24 * Lconst (T n) * τ (n + 1) ≤ (1 / 2) ^ (n + 3) * μ k
  /-- Paper, §4: "‖T_n‖ + τ_{n+1} ≤ Σ_{1≤m≤n+1} τ_m < 1" -/
  norm_T : ∀ n, ‖T n‖ + τ (n + 1) ≤ 1
  /-- from Lemma 3.2(a), `‖S − t ⊗ 1‖ ≤ τ` applied to the embedded `b`: `‖T_{n+1} b − T_n b‖ ≤ τ_{n+1} ‖b‖`, `b ∈ K_n` -/
  inter : ∀ n (v : K n), ‖T (n + 1) (V n v) - V n (T n v)‖ ≤ τ (n + 1) * ‖v‖
  /-- from Lemma 3.2(a) and (1): `‖p(T_{n+1})‖ ≤ ‖p(T_n ⊗ 1)‖ + (Σ i|c_i|)‖T_{n+1} − T_n ⊗ 1‖` -/
  aeval_le : ∀ n (f : ℂ[X]), ‖aeval (T (n + 1)) f‖ ≤ ‖aeval (T n) f‖ + ell f * τ (n + 1)
  /-- Paper (3): `V⁻_m b = b` for `b ∈ K_{m−1}` -/
  Vm_V : ∀ n (b : K n), Vm n (V n b) = b
  /-- Paper (3): `V⁺_m b = b` for `b ∈ K_{m−1}` -/
  Vp_V : ∀ n (b : K n), Vp n (V n b) = b
  /-- Dual of (3): `W⁻_m b = b` for `b ∈ K_{m−1}*` -/
  Wm_Vdual : ∀ n (b : StrongDual ℂ (K n)), Wm n (Vdual n b) = b
  /-- Dual of (3): `W⁺_m b = b` for `b ∈ K_{m−1}*` -/
  Wp_Vdual : ∀ n (b : StrongDual ℂ (K n)), Wp n (Vdual n b) = b
  /-- Paper (3): `½ Σ± ‖V±_m v‖^p ≤ ‖v‖^p` -/
  pyth : ∀ n (v : K (n + 1)), (‖Vm n v‖ ^ p + ‖Vp n v‖ ^ p) / 2 ≤ ‖v‖ ^ p
  /-- Dual of (3): `½ Σ± ‖W±_m w‖^q ≤ ‖w‖^q` -/
  pyth_dual : ∀ n (w : StrongDual ℂ (K (n + 1))),
    (‖Wm n w‖ ^ q + ‖Wp n w‖ ^ q) / 2 ≤ ‖w‖ ^ q
  /-- Paper, Lemma 3.2(b) Reach, for the block `(K_{n+1}, T_{n+1})` with constant `µ_{n+1}` -/
  reach : ∀ n (v : K (n + 1)) (w : StrongDual ℂ (K (n + 1))),
    ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vm n v‖ → 1 / 2 ≤ ‖Wp n w‖ →
    ∃ A ∈ I1 (T (n + 1)), μ (n + 1) ≤ (w (A v)).re
  /-- The block-diagonal operator `B₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ B₊` on `K_{n+1}` -/
  sep : ∀ n, (K n →L[ℂ] K n) → (K n →L[ℂ] K n) → (K (n + 1) →L[ℂ] K (n + 1))
  sep_sub : ∀ n Bp Bm Cp Cm, sep n Bp Bm - sep n Cp Cm = sep n (Bp - Cp) (Bm - Cm)
  norm_sep_le : ∀ n Bp Bm {M : ℝ}, ‖Bp‖ ≤ M → ‖Bm‖ ≤ M → ‖sep n Bp Bm‖ ≤ M
  eval_sep : ∀ n Bp Bm (v : K (n + 1)) (w : StrongDual ℂ (K (n + 1))),
    w (sep n Bp Bm v) = (Wp n w (Bp (Vp n v)) + Wm n w (Bm (Vm n v))) / 2
  /-- Paper, Lemma 3.2(c) Split, from `(K_n, T_n)` to `(K_{n+1}, T_{n+1})` with constant `24 L_n τ_{n+1}` -/
  split_op : ∀ n (Ap Am : K n →L[ℂ] K n), Ap ∈ I1 (T n) → Am ∈ I1 (T n) →
    ∃ G ∈ I1 (T (n + 1)), ‖G - sep n Ap Am‖ ≤ 24 * Lconst (T n) * τ (n + 1)
  /-- `dim K_n < dim K_{n+1}` -/
  rank_lt : ∀ n, finrank ℂ (K n) < finrank ℂ (K (n + 1))
  /-- `T_n^{q_n} = 0` where `q_n = dim K_n`. -/
  T_nilp : ∀ n, (T n) ^ (finrank ℂ (K n)) = 0
  /-- Quasinilpotency decay: `τ_{n+1} ≤ 2^{-q_n^2} / (2 q_n)` where `q_n = dim K_n`. -/
  τ_quasinilp : ∀ n,
    τ (n + 1) ≤ (1 / 2 : ℝ) ^ ((finrank ℂ (K n)) ^ 2) / (2 * (finrank ℂ (K n) : ℝ))

attribute [instance] Tower.hp Tower.nacg Tower.ns Tower.fd

namespace Tower

variable (𝔗 : Tower)

instance (n : ℕ) : CompleteSpace (𝔗.K n) := FiniteDimensional.complete ℂ _

/-- The paper's `γ_m`: `γ_0 = 0` (unused) and `γ_{n+1} = 24 L_n τ_{n+1}`. -/
def gam : ℕ → ℝ
  | 0 => 0
  | n + 1 => 24 * Lconst (𝔗.T n) * 𝔗.τ (n + 1)

theorem gam_succ (n : ℕ) : 𝔗.gam (n + 1) = 24 * Lconst (𝔗.T n) * 𝔗.τ (n + 1) := rfl

theorem gam_nonneg (m : ℕ) : 0 ≤ 𝔗.gam m := by
  cases m with
  | zero => exact le_rfl
  | succ n =>
    rw [gam_succ]
    have := one_le_Lconst (𝔗.T n)
    have := 𝔗.τ_pos (n + 1)
    positivity

theorem norm_T_le_one (n : ℕ) : ‖𝔗.T n‖ ≤ 1 := by
  linarith [𝔗.norm_T n, 𝔗.τ_pos (n + 1)]

theorem τ_le_pow (n : ℕ) : 𝔗.τ n ≤ (1 / 2) ^ n := by
  induction n with
  | zero => rw [𝔗.τ_zero]; norm_num
  | succ n ih => have := 𝔗.τ_half n; rw [pow_succ]; linarith

/-- `γ_{n+1} ≤ 2^{−n−3} µ_0 ≤ 1/8`. -/
theorem gam_le (n : ℕ) : 𝔗.gam (n + 1) ≤ 1 / 8 := by
  have h := 𝔗.γ_le n 0 (Nat.zero_le n)
  rw [𝔗.μ_zero, mul_one, ← gam_succ] at h
  exact h.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ n + 3)).trans
    (by norm_num))

/-- Paper (2): "Σ_{m>n} γ_m ≤ µ_n/4", in the finite form `Σ_{j<k} γ_{n+1+j} ≤ µ_n/4 · (1 − 2^{−k})`… we only
need `Σ_{j<k} γ_{n+1+j} ≤ µ_n (¼ − 2^{−k−2})`. -/
theorem sum_gam_le (n k : ℕ) :
    ∑ j ∈ Finset.range k, 𝔗.gam (n + 1 + j) ≤ 𝔗.μ n * (1 / 4 - (1 / 2) ^ (k + 2)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h := 𝔗.γ_le (n + k) n (by omega)
    rw [← gam_succ, show n + k + 1 = n + 1 + k by ring] at h
    have h2 : (1 / 2 : ℝ) ^ (n + k + 3) * 𝔗.μ n ≤ (1 / 2) ^ (k + 1 + 2) * 𝔗.μ n :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        (𝔗.μ_pos n).le
    have e2 : (1 / 2 : ℝ) ^ (k + 2) = 2 * (1 / 2) ^ (k + 1 + 2) := by ring
    rw [e2] at ih
    linarith

/-! ### The composite embeddings and the maps `V^s` -/

/-- `K_b ⊂ K_{b+k}`: the composite of the embeddings. -/
def up (b : ℕ) : ∀ k : ℕ, 𝔗.K b → 𝔗.K (b + k)
  | 0 => id
  | k + 1 => fun a => 𝔗.V (b + k) (up b k a)

theorem up_succ (b k : ℕ) (a : 𝔗.K b) : 𝔗.up b (k + 1) a = 𝔗.V (b + k) (𝔗.up b k a) := rfl

theorem norm_up (b k : ℕ) (a : 𝔗.K b) : ‖𝔗.up b k a‖ = ‖a‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ, LinearIsometry.norm_map, ih]

theorem up_sub (b k : ℕ) (a a' : 𝔗.K b) : 𝔗.up b k (a - a') = 𝔗.up b k a - 𝔗.up b k a' := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ, up_succ, up_succ, ih, map_sub]

/-- `V^{±}_{n+1}` according to a sign: `true ↦ V⁺`, `false ↦ V⁻`. -/
def W (n : ℕ) : Bool → (𝔗.K (n + 1) →L[ℂ] 𝔗.K n)
  | true => 𝔗.Vp n
  | false => 𝔗.Vm n

theorem W_V (n : ℕ) (c : Bool) (b : 𝔗.K n) : 𝔗.W n c (𝔗.V n b) = b := by
  cases c
  · exact 𝔗.Vm_V n b
  · exact 𝔗.Vp_V n b

/-- Paper: `V^s = V^{s_{n+1}}_{n+1} ⋯ V^{s_N}_N : K_N → K_n`, for `s : Fin k → Bool` (index `0` = top level
`N = b + k`). -/
def Vs (b : ℕ) : ∀ k : ℕ, (Fin k → Bool) → (𝔗.K (b + k) →L[ℂ] 𝔗.K b)
  | 0, _ => ContinuousLinearMap.id ℂ _
  | k + 1, s => Vs b k (Fin.tail s) ∘L 𝔗.W (b + k) (s 0)

theorem Vs_succ_apply (b k : ℕ) (s : Fin (k + 1) → Bool) (v : 𝔗.K (b + k + 1)) :
    𝔗.Vs b (k + 1) s v = 𝔗.Vs b k (Fin.tail s) (𝔗.W (b + k) (s 0) v) := rfl

theorem Vs_cons_apply (b k : ℕ) (c : Bool) (s : Fin k → Bool) (v : 𝔗.K (b + k + 1)) :
    𝔗.Vs b (k + 1) (Fin.cons c s) v = 𝔗.Vs b k s (𝔗.W (b + k) c v) := by
  rw [Vs_succ_apply, Fin.tail_cons, Fin.cons_zero]

/-- Paper: `V^s a = a` for `a ∈ K_n` (from `V±_m b = b`). -/
theorem Vs_up (b k : ℕ) (s : Fin k → Bool) (a : 𝔗.K b) : 𝔗.Vs b k s (𝔗.up b k a) = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Vs_succ_apply, up_succ, W_V, ih]

/-- Sums over sign strings of length `k + 1` split by the top sign. -/
theorem sum_cons {M : Type} [AddCommMonoid M] (k : ℕ) (f : (Fin (k + 1) → Bool) → M) :
    ∑ s, f s = ∑ s : Fin k → Bool, f (Fin.cons true s) + ∑ s : Fin k → Bool, f (Fin.cons false s) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) (fun p => f (Fin.cons p.1 p.2)) f
    (fun p => rfl), Fintype.sum_prod_type, Fintype.sum_bool]

theorem card_signs (k : ℕ) : (Fintype.card (Fin k → Bool) : ℝ) = 2 ^ k := by
  simp

/-! ### Dual embeddings `upDual`, `Wdual`, `Ws`, and norm/rpow bounds -/

/-- `StrongDual ℂ (K_b) ⊂ StrongDual ℂ (K_{b+k})`: the composite of the dual embeddings. -/
def upDual (b : ℕ) : ∀ k : ℕ, StrongDual ℂ (𝔗.K b) → StrongDual ℂ (𝔗.K (b + k))
  | 0 => id
  | k + 1 => fun a => 𝔗.Vdual (b + k) (upDual b k a)

theorem upDual_succ (b k : ℕ) (a : StrongDual ℂ (𝔗.K b)) :
    𝔗.upDual b (k + 1) a = 𝔗.Vdual (b + k) (𝔗.upDual b k a) := rfl

theorem norm_upDual (b k : ℕ) (a : StrongDual ℂ (𝔗.K b)) : ‖𝔗.upDual b k a‖ = ‖a‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [upDual_succ, LinearIsometry.norm_map, ih]

theorem upDual_sub (b k : ℕ) (a a' : StrongDual ℂ (𝔗.K b)) :
    𝔗.upDual b k (a - a') = 𝔗.upDual b k a - 𝔗.upDual b k a' := by
  induction k with
  | zero => rfl
  | succ k ih => rw [upDual_succ, upDual_succ, upDual_succ, ih, map_sub]

/-- `W^{±}_{n+1}` according to a sign: `true ↦ W⁺`, `false ↦ W⁻`. -/
def Wdual (n : ℕ) : Bool → (StrongDual ℂ (𝔗.K (n + 1)) →L[ℂ] StrongDual ℂ (𝔗.K n))
  | true => 𝔗.Wp n
  | false => 𝔗.Wm n

theorem Wdual_Vdual (n : ℕ) (c : Bool) (b : StrongDual ℂ (𝔗.K n)) :
    𝔗.Wdual n c (𝔗.Vdual n b) = b := by
  cases c
  · exact 𝔗.Wm_Vdual n b
  · exact 𝔗.Wp_Vdual n b

/-- `W^s : StrongDual ℂ (K_N) → StrongDual ℂ (K_n)`, for `s : Fin k → Bool` (index `0` = top level
`N = b + k`). -/
def Ws (b : ℕ) : ∀ k : ℕ, (Fin k → Bool) → (StrongDual ℂ (𝔗.K (b + k)) →L[ℂ] StrongDual ℂ (𝔗.K b))
  | 0, _ => ContinuousLinearMap.id ℂ _
  | k + 1, s => Ws b k (Fin.tail s) ∘L 𝔗.Wdual (b + k) (s 0)

theorem Ws_succ_apply (b k : ℕ) (s : Fin (k + 1) → Bool) (w : StrongDual ℂ (𝔗.K (b + k + 1))) :
    𝔗.Ws b (k + 1) s w = 𝔗.Ws b k (Fin.tail s) (𝔗.Wdual (b + k) (s 0) w) := rfl

theorem Ws_cons_apply (b k : ℕ) (c : Bool) (s : Fin k → Bool)
    (w : StrongDual ℂ (𝔗.K (b + k + 1))) :
    𝔗.Ws b (k + 1) (Fin.cons c s) w = 𝔗.Ws b k s (𝔗.Wdual (b + k) c w) := by
  rw [Ws_succ_apply, Fin.tail_cons, Fin.cons_zero]

theorem Ws_upDual (b k : ℕ) (s : Fin k → Bool) (a : StrongDual ℂ (𝔗.K b)) :
    𝔗.Ws b k s (𝔗.upDual b k a) = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Ws_succ_apply, upDual_succ, Wdual_Vdual, ih]

/-- Applying (3) level by level: `Σ_s ‖V^s u‖^p ≤ 2^k ‖u‖^p`. -/
theorem sum_norm_rpow_Vs_le (b k : ℕ) (u : 𝔗.K (b + k)) :
    ∑ s : Fin k → Bool, ‖𝔗.Vs b k s u‖ ^ 𝔗.p ≤ 2 ^ k * ‖u‖ ^ 𝔗.p := by
  induction k with
  | zero => simp [Vs]
  | succ k ih =>
    rw [sum_cons]
    simp only [Vs_cons_apply, W]
    have h1 := ih (𝔗.Vp (b + k) u)
    have h2 := ih (𝔗.Vm (b + k) u)
    have h3 := 𝔗.pyth (b + k) u
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ k)
    rw [pow_succ]
    linarith

/-- Dual of `sum_norm_rpow_Vs_le`: `Σ_s ‖W^s w‖^q ≤ 2^k ‖w‖^q`. -/
theorem sum_norm_rpow_Ws_le (b k : ℕ) (w : StrongDual ℂ (𝔗.K (b + k))) :
    ∑ s : Fin k → Bool, ‖𝔗.Ws b k s w‖ ^ 𝔗.q ≤ 2 ^ k * ‖w‖ ^ 𝔗.q := by
  induction k with
  | zero => simp [Ws]
  | succ k ih =>
    rw [sum_cons]
    simp only [Ws_cons_apply, Wdual]
    have h1 := ih (𝔗.Wp (b + k) w)
    have h2 := ih (𝔗.Wm (b + k) w)
    have h3 := 𝔗.pyth_dual (b + k) w
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ k)
    rw [pow_succ]
    linarith

private theorem le_two_mul_of_rpow_le {r a b : ℝ} (hr : 1 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ r ≤ 2 * b ^ r) : a ≤ 2 * b := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr.le
  have hle : a ^ r ≤ (2 * b) ^ r := by
    rw [Real.mul_rpow (by norm_num) hb]
    exact h.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hb r))
  exact (Real.rpow_le_rpow_iff ha (by positivity) (by linarith)).mp hle

/-- `‖V⁻ u‖ ≤ 2 ‖u‖`, from (3) and `1 < p`. -/
theorem norm_Vm_le (n : ℕ) (u : 𝔗.K (n + 1)) : ‖𝔗.Vm n u‖ ≤ 2 * ‖u‖ := by
  refine le_two_mul_of_rpow_le 𝔗.hp.out (norm_nonneg _) (norm_nonneg _) ?_
  have h := 𝔗.pyth n u
  have hp0 : 0 ≤ ‖𝔗.Vp n u‖ ^ 𝔗.p := Real.rpow_nonneg (norm_nonneg _) _
  linarith

/-- `‖V⁺ u‖ ≤ 2 ‖u‖`, from (3) and `1 < p`. -/
theorem norm_Vp_le (n : ℕ) (u : 𝔗.K (n + 1)) : ‖𝔗.Vp n u‖ ≤ 2 * ‖u‖ := by
  refine le_two_mul_of_rpow_le 𝔗.hp.out (norm_nonneg _) (norm_nonneg _) ?_
  have h := 𝔗.pyth n u
  have hp0 : 0 ≤ ‖𝔗.Vm n u‖ ^ 𝔗.p := Real.rpow_nonneg (norm_nonneg _) _
  linarith

/-- `‖W⁻ w‖ ≤ 2 ‖w‖`, from `pyth_dual` and `1 < q`. -/
theorem norm_Wm_le (n : ℕ) (w : StrongDual ℂ (𝔗.K (n + 1))) : ‖𝔗.Wm n w‖ ≤ 2 * ‖w‖ := by
  refine le_two_mul_of_rpow_le 𝔗.hpq.symm.lt (norm_nonneg _) (norm_nonneg _) ?_
  have h := 𝔗.pyth_dual n w
  have hq0 : 0 ≤ ‖𝔗.Wp n w‖ ^ 𝔗.q := Real.rpow_nonneg (norm_nonneg _) _
  linarith

/-- `‖W⁺ w‖ ≤ 2 ‖w‖`, from `pyth_dual` and `1 < q`. -/
theorem norm_Wp_le (n : ℕ) (w : StrongDual ℂ (𝔗.K (n + 1))) : ‖𝔗.Wp n w‖ ≤ 2 * ‖w‖ := by
  refine le_two_mul_of_rpow_le 𝔗.hpq.symm.lt (norm_nonneg _) (norm_nonneg _) ?_
  have h := 𝔗.pyth_dual n w
  have hq0 : 0 ≤ ‖𝔗.Wm n w‖ ^ 𝔗.q := Real.rpow_nonneg (norm_nonneg _) _
  linarith

/-! ### `C = E_s (V^s)* A_s V^s` via `sep`, and Splitting -/

/-- `Cop b k A` is defined by "sort by s_N": `C = C₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ C₊` with `C±` at height `k`.
The averaging formula is `eval_Cop`. -/
def Cop (b : ℕ) : ∀ k : ℕ, ((Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b)) → (𝔗.K (b + k) →L[ℂ] 𝔗.K (b + k))
  | 0, A => A Fin.elim0
  | k + 1, A => 𝔗.sep (b + k) (Cop b k fun s => A (Fin.cons true s))
      (Cop b k fun s => A (Fin.cons false s))

/-- Pairing formula for `Cop`: `w (C v) = 2^{−k} Σ_s W^s w (A_s (V^s v))`. -/
theorem eval_Cop (b k : ℕ) (A : (Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b))
    (v : 𝔗.K (b + k)) (w : StrongDual ℂ (𝔗.K (b + k))) :
    w (𝔗.Cop b k A v) = (∑ s, 𝔗.Ws b k s w (A s (𝔗.Vs b k s v))) / 2 ^ k := by
  induction k with
  | zero =>
    simp only [Cop, Ws, Vs, pow_zero, div_one, ContinuousLinearMap.id_apply]
    rw [Fintype.sum_unique]
    rfl
  | succ k ih =>
    simp only [Cop]
    refine (𝔗.eval_sep (b + k) _ _ v w).trans ?_
    rw [ih, ih, sum_cons]
    simp only [Ws_cons_apply, Vs_cons_apply, Wdual, W]
    rw [pow_succ]
    field_simp

/-- Paper: `ρ_N := Σ_{n<m≤N} γ_m` with `n = b`, `N = b + k`: `rho b k = Σ_{j<k} γ_{b+1+j}`. -/
def rho (b k : ℕ) : ℝ := ∑ j ∈ Finset.range k, 𝔗.gam (b + 1 + j)

theorem rho_zero (b : ℕ) : 𝔗.rho b 0 = 0 := by simp [rho]

theorem rho_succ (b k : ℕ) : 𝔗.rho b (k + 1) = 𝔗.rho b k + 𝔗.gam (b + k + 1) := by
  rw [rho, Finset.sum_range_succ, show b + 1 + k = b + k + 1 by ring]; rfl

/-- **Splitting** (paper): for any family `A_s ∈ I₁(T_n)` there is `A ∈ I₁(T_N)` with
`‖A − C‖ ≤ ρ_N`. -/
theorem splitting (b k : ℕ) (A : (Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b))
    (hA : ∀ s, A s ∈ I1 (𝔗.T b)) :
    ∃ A' ∈ I1 (𝔗.T (b + k)), ‖A' - 𝔗.Cop b k A‖ ≤ 𝔗.rho b k := by
  induction k with
  | zero =>
    -- "For N = n take A = C."
    exact ⟨A Fin.elim0, hA _, by simp [Cop, rho_zero]⟩
  | succ k ih =>
    -- "sort by s_N: … C = C₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ C₊ with C± of the same form at level N − 1"
    obtain ⟨Ap, hAp, hp⟩ := ih (fun s => A (Fin.cons true s)) (fun s => hA _)
    obtain ⟨Am, hAm, hm⟩ := ih (fun s => A (Fin.cons false s)) (fun s => hA _)
    -- "Split costs γ_N"
    obtain ⟨G, hG, hG'⟩ := 𝔗.split_op (b + k) Ap Am hAp hAm
    refine ⟨G, hG, ?_⟩
    -- "Replacing C± by A± costs max ‖A± − C±‖ ≤ ρ_{N−1}"
    have h1 : ‖𝔗.sep (b + k) Ap Am - 𝔗.Cop b (k + 1) A‖ ≤ 𝔗.rho b k := by
      simp only [Cop]
      rw [sep_sub]
      exact 𝔗.norm_sep_le _ _ _ hp hm
    rw [rho_succ]
    calc ‖G - 𝔗.Cop b (k + 1) A‖
        = ‖(G - 𝔗.sep (b + k) Ap Am) + (𝔗.sep (b + k) Ap Am - 𝔗.Cop b (k + 1) A)‖ := by
          congr 1; abel
      _ ≤ ‖G - 𝔗.sep (b + k) Ap Am‖ + ‖𝔗.sep (b + k) Ap Am - 𝔗.Cop b (k + 1) A‖ := norm_add_le _ _
      _ ≤ 𝔗.gam (b + k + 1) + 𝔗.rho b k := add_le_add hG' h1
      _ = 𝔗.rho b k + 𝔗.gam (b + k + 1) := add_comm _ _

/-! ### Fibers -/

private theorem mul_eight_rpow_le {r c : ℝ} (hr : 1 < r) (hc : 0 ≤ c)
    {S : ℝ} (hS : S ≤ c * (1 / 32 : ℝ) ^ r) :
    8 ^ r * S ≤ c * (1 / 4) := by
  have h1 : 8 ^ r * S ≤ c * (8 * (1 / 32 : ℝ)) ^ r := by
    calc 8 ^ r * S ≤ 8 ^ r * (c * (1 / 32 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg (by norm_num) r)
      _ = c * (8 ^ r * (1 / 32 : ℝ) ^ r) := by ring
      _ = c * (8 * (1 / 32 : ℝ)) ^ r := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]
  rw [show (8 : ℝ) * (1 / 32) = 1 / 4 by norm_num] at h1
  have h14 : (1 / 4 : ℝ) ^ r ≤ 1 / 4 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hr.le
  exact h1.trans (mul_le_mul_of_nonneg_left h14 hc)

/-- **Fibers** (paper).  Base level `b` (the paper's `n − 1`), so Reach is used for the block
`K_{b+1} = K_b^D` with constant `µ_{b+1}`; height `k`, so `N = b + 1 + k`; `a0 ∈ K_b`,
`b0 ∈ StrongDual ℂ (K_b)` with `7/8 ≤ ‖a0‖, ‖b0‖ ≤ 1`; `v ∈ K_N`, `w ∈ StrongDual ℂ (K_N)` with
`‖v − up a0‖, ‖w − upDual b0‖ ≤ 1/32`.  Conclusion: a family `A_s ∈ I₁(T_{b+1})`
whose averaged operator `C` has `Re(w(Cv)) ≥ µ_{b+1}/2`. -/
theorem fibers (b k : ℕ) (a0 : 𝔗.K b) (b0 : StrongDual ℂ (𝔗.K b))
    (ha1 : ‖a0‖ ≤ 1) (ha2 : 7 / 8 ≤ ‖a0‖)
    (hb1 : ‖b0‖ ≤ 1) (hb2 : 7 / 8 ≤ ‖b0‖)
    (v : 𝔗.K (b + 1 + k)) (w : StrongDual ℂ (𝔗.K (b + 1 + k)))
    (hv : ‖v - 𝔗.up (b + 1) k (𝔗.V b a0)‖ ≤ 1 / 32)
    (hw : ‖w - 𝔗.upDual (b + 1) k (𝔗.Vdual b b0)‖ ≤ 1 / 32) :
    ∃ A : (Fin k → Bool) → (𝔗.K (b + 1) →L[ℂ] 𝔗.K (b + 1)),
      (∀ s, A s ∈ I1 (𝔗.T (b + 1))) ∧ 𝔗.μ (b + 1) / 2 ≤ (w (𝔗.Cop (b + 1) k A v)).re := by
  classical
  set a := 𝔗.V b a0 with ha_def
  set bb := 𝔗.Vdual b b0 with hb_def
  set μ := 𝔗.μ (b + 1) with hμ_def
  have hμ : 0 < μ := 𝔗.μ_pos _
  have hna : ‖a‖ = ‖a0‖ := (𝔗.V b).norm_map a0
  have hnb : ‖bb‖ = ‖b0‖ := (𝔗.Vdual b).norm_map b0
  -- the good sign strings
  let good : (Fin k → Bool) → Prop := fun s =>
    ‖𝔗.Vs (b + 1) k s v - a‖ < 1 / 8 ∧ ‖𝔗.Ws (b + 1) k s w - bb‖ < 1 / 8
  -- "Reach gives A_s ∈ I₁(T_n) with Re(W^s w (A_s V^s v)) ≥ µ"
  have hgood : ∀ s, good s → ∃ As ∈ I1 (𝔗.T (b + 1)),
      μ ≤ (𝔗.Ws (b + 1) k s w (As (𝔗.Vs (b + 1) k s v))).re := by
    rintro s ⟨h1, h2⟩
    refine 𝔗.reach b _ _ ?_ ?_ ?_ ?_
    · -- ‖V^s v‖ ≤ 9/8 ≤ 2
      have := norm_le_norm_add_norm_sub' (𝔗.Vs (b + 1) k s v) a
      linarith
    · have := norm_le_norm_add_norm_sub' (𝔗.Ws (b + 1) k s w) bb
      linarith
    · -- ‖V⁻ V^s v‖ ≥ ‖V⁻ a‖ − 2/8 = ‖a0‖ − 1/4 ≥ 7/8 − 1/4 > 1/2
      have e1 : 𝔗.Vm b (𝔗.Vs (b + 1) k s v) = a0 + 𝔗.Vm b (𝔗.Vs (b + 1) k s v - a) := by
        rw [map_sub, ha_def, 𝔗.Vm_V]; abel
      have e2 := 𝔗.norm_Vm_le b (𝔗.Vs (b + 1) k s v - a)
      have e3 := norm_sub_norm_le a0 (-(𝔗.Vm b (𝔗.Vs (b + 1) k s v - a)))
      rw [sub_neg_eq_add, ← e1, norm_neg] at e3
      linarith
    · have e1 : 𝔗.Wp b (𝔗.Ws (b + 1) k s w) = b0 + 𝔗.Wp b (𝔗.Ws (b + 1) k s w - bb) := by
        rw [map_sub, hb_def, 𝔗.Wp_Vdual]; abel
      have e2 := 𝔗.norm_Wp_le b (𝔗.Ws (b + 1) k s w - bb)
      have e3 := norm_sub_norm_le b0 (-(𝔗.Wp b (𝔗.Ws (b + 1) k s w - bb)))
      rw [sub_neg_eq_add, ← e1, norm_neg] at e3
      linarith
  -- "Put A_s = 0 otherwise."
  let A : (Fin k → Bool) → (𝔗.K (b + 1) →L[ℂ] 𝔗.K (b + 1)) := fun s =>
    if h : good s then Classical.choose (hgood s h) else 0
  have hA : ∀ s, A s ∈ I1 (𝔗.T (b + 1)) := by
    intro s
    by_cases h : good s
    · simp only [A, h, ↓reduceDIte]; exact (Classical.choose_spec (hgood s h)).1
    · simp only [A, h, ↓reduceDIte]; exact zero_mem_I1 _
  refine ⟨A, hA, ?_⟩
  -- pointwise: Re(W^s w (A_s V^s v)) ≥ µ (1 − 8^p ‖V^s v − a‖^p − 8^q ‖W^s w − b‖^q)
  have hpt : ∀ s, μ * (1 - 8 ^ 𝔗.p * ‖𝔗.Vs (b + 1) k s v - a‖ ^ 𝔗.p -
        8 ^ 𝔗.q * ‖𝔗.Ws (b + 1) k s w - bb‖ ^ 𝔗.q)
      ≤ (𝔗.Ws (b + 1) k s w (A s (𝔗.Vs (b + 1) k s v))).re := by
    intro s
    have hp0 : 0 ≤ 8 ^ 𝔗.p * ‖𝔗.Vs (b + 1) k s v - a‖ ^ 𝔗.p :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hq0 : 0 ≤ 8 ^ 𝔗.q * ‖𝔗.Ws (b + 1) k s w - bb‖ ^ 𝔗.q :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (norm_nonneg _) _)
    by_cases h : good s
    · simp only [A, h, ↓reduceDIte]
      refine le_trans ?_ (Classical.choose_spec (hgood s h)).2
      nlinarith
    · simp only [A, h, ↓reduceDIte, ContinuousLinearMap.zero_apply, map_zero, Complex.zero_re]
      -- one of the two distances is ≥ 1/8
      rcases not_and_or.mp h with h1 | h1 <;> rw [not_lt] at h1
      · have hle : (1 / 8 : ℝ) ^ 𝔗.p ≤ ‖𝔗.Vs (b + 1) k s v - a‖ ^ 𝔗.p :=
          Real.rpow_le_rpow (by norm_num) h1 𝔗.hpq.nonneg
        have h8 : (1 : ℝ) ≤ 8 ^ 𝔗.p * ‖𝔗.Vs (b + 1) k s v - a‖ ^ 𝔗.p := by
          have := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) 𝔗.p)
          rw [← Real.mul_rpow (by norm_num) (by norm_num),
            show (8 : ℝ) * (1 / 8) = 1 by norm_num, Real.one_rpow] at this
          exact this
        nlinarith
      · have hle : (1 / 8 : ℝ) ^ 𝔗.q ≤ ‖𝔗.Ws (b + 1) k s w - bb‖ ^ 𝔗.q :=
          Real.rpow_le_rpow (by norm_num) h1 𝔗.hpq.symm.nonneg
        have h8 : (1 : ℝ) ≤ 8 ^ 𝔗.q * ‖𝔗.Ws (b + 1) k s w - bb‖ ^ 𝔗.q := by
          have := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) 𝔗.q)
          rw [← Real.mul_rpow (by norm_num) (by norm_num),
            show (8 : ℝ) * (1 / 8) = 1 by norm_num, Real.one_rpow] at this
          exact this
        nlinarith
  have hva : 8 ^ 𝔗.p * ∑ s : Fin k → Bool, ‖𝔗.Vs (b + 1) k s v - a‖ ^ 𝔗.p ≤ 2 ^ k * (1 / 4) := by
    have e : ∀ s, 𝔗.Vs (b + 1) k s v - a = 𝔗.Vs (b + 1) k s (v - 𝔗.up (b + 1) k a) := by
      intro s; rw [map_sub, Vs_up]
    simp only [e]
    exact mul_eight_rpow_le 𝔗.hp.out (by positivity) ((𝔗.sum_norm_rpow_Vs_le (b + 1) k _).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hv 𝔗.hpq.nonneg) (by positivity)))
  have hwb : 8 ^ 𝔗.q * ∑ s : Fin k → Bool, ‖𝔗.Ws (b + 1) k s w - bb‖ ^ 𝔗.q ≤ 2 ^ k * (1 / 4) := by
    have e : ∀ s, 𝔗.Ws (b + 1) k s w - bb = 𝔗.Ws (b + 1) k s (w - 𝔗.upDual (b + 1) k bb) := by
      intro s; rw [map_sub, Ws_upDual]
    simp only [e]
    exact mul_eight_rpow_le 𝔗.hpq.symm.lt (by positivity) ((𝔗.sum_norm_rpow_Ws_le (b + 1) k _).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hw 𝔗.hpq.symm.nonneg) (by positivity)))
  -- average
  rw [eval_Cop, Complex.div_re, Complex.re_sum]
  have h2k : (2 : ℂ) ^ k = ((2 ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [h2k, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
  simp only [mul_zero, zero_div, add_zero]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hpt s
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [nsmul_eq_mul, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_one] at hsum
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have pa := mul_le_mul_of_nonneg_left hva hμ.le
  have pb := mul_le_mul_of_nonneg_left hwb hμ.le
  have h1 : μ * 2 ^ k / 2 ≤ ∑ s, (𝔗.Ws (b + 1) k s w (A s (𝔗.Vs (b + 1) k s v))).re := by
    linarith
  rw [le_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
  linarith

end Tower

end IspMinimal
