/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Modifications Copyright (c) 2026 Daidipya Mathur.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Minimal.Lemma2
public import Minimal.Tower

@[expose] public section

/-!
# Construction  (paper, §4 "The construction")

Paper, §4 (condensed): "Let K_0 = ℂ, T_0 = 0, τ_0 = µ_0 = 1. Given the block (K_n, T_n) and µ_0, …, µ_n, choose
L_n = L(T_n), then 0 < τ_{n+1} ≤ τ_n/2 with γ_{n+1} := 24 L_n τ_{n+1} ≤ 2^{−n−3} min(µ_0, …, µ_n), then, by
Lemma 3.2, K_{n+1} = K_n^D, T_{n+1} = S, µ_{n+1} = µ. The hypothesis of Lemma 3.2 holds at each step by induction:
‖T_n‖ + τ_{n+1} ≤ Σ_{1≤m≤n+1} τ_m < 1. For m > n, γ_m ≤ 2^{−m−2} µ_n, so Σ_{m>n} γ_m ≤ µ_n/4. (2)
Embed K_{m−1} ⊂ K_m isometrically by b ↦ ([b]_0 + [b]_{D−1})/√2; then
V±_m b = b (b ∈ K_{m−1}), ½ Σ± ‖V±_m v‖² = ‖v_0‖² + ‖v_{D−1}‖² ≤ ‖v‖² (v ∈ K_m). (3)"

Lean: `baseLevel` is `(ℂ, 0)` with `τ_0 = µ_0 = 1`; `Level.exists_next` performs one step of the recursion
(choosing `τ_{n+1} = min(τ_n/2, 2^{−n−3} min(µ_0..µ_n) / (24 L_n))` and applying `lemma2`); `levelSeq`
iterates it with `Classical.choice`; `tower` packages the result as an `IspMinimal.Tower`, verifying each of
that record's fields from Lemma 3.2 and the identities of `Minimal.Slots` (`Vminus_Vmap`, `pyth_V`,
`inner_sepOp_V`, …).  The invariant carried through the recursion is `‖T_n‖ + τ_n ≤ 1` together with the
running minimum `µmin_n = min(µ_0, …, µ_n)`.
-/

open Polynomial Module

noncomputable section

namespace IspMinimal

/-- One level `(K_n, T_n)` of the recursion with its constants `τ_n, µ_n` and the running minimum
`µmin_n = min(µ_0, …, µ_n)`; invariant `‖T_n‖ + τ_n ≤ 1`. -/
structure Level where
  K : Type
  [nacg : NormedAddCommGroup K]
  [ns : NormedSpace ℂ K]
  [fd : FiniteDimensional ℂ K]
  T : K →L[ℂ] K
  q : ℕ
  one_le_q : 1 ≤ q
  block : IsBlock T q
  τ : ℝ
  μ : ℝ
  μmin : ℝ
  τ_pos : 0 < τ
  μ_pos : 0 < μ
  μmin_pos : 0 < μmin
  μmin_le : μmin ≤ μ
  norm_T : ‖T‖ + τ ≤ 1

attribute [instance] Level.nacg Level.ns Level.fd

/-- Paper: "K_0 = ℂ, T_0 = 0, τ_0 = µ_0 = 1". -/
def baseLevel : Level where
  K := ℂ
  T := 0
  q := 1
  one_le_q := le_rfl
  block := by
    refine isBlock_of_cyclic (x0 := (1 : ℂ)) (Module.finrank_self ℂ) (by simp) fun ξ => ⟨C ξ, ?_⟩
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
    simp
  τ := 1
  μ := 1
  μmin := 1
  τ_pos := one_pos
  μ_pos := one_pos
  μmin_pos := one_pos
  μmin_le := le_rfl
  norm_T := by simp

/-- The data joining level `n` to level `n + 1`: the embeddings, `V∓`, `W∓`, and the conclusions of
Lemma 3.2 with `τ = τ_{n+1}`, plus the paper's choice of `τ_{n+1}`. -/
structure Link (p q : ℝ) [Fact (1 < p)] (n : ℕ) (a b : Level) where
  V : a.K →ₗᵢ[ℂ] b.K
  Vm : b.K →L[ℂ] a.K
  Vp : b.K →L[ℂ] a.K
  Vdual : StrongDual ℂ a.K →ₗᵢ[ℂ] StrongDual ℂ b.K
  Wm : StrongDual ℂ b.K →L[ℂ] StrongDual ℂ a.K
  Wp : StrongDual ℂ b.K →L[ℂ] StrongDual ℂ a.K
  τ_half : b.τ ≤ a.τ / 2
  γ_le : 24 * Lconst a.T * b.τ ≤ (1 / 2) ^ (n + 3) * a.μmin
  τ_quasinilp : b.τ ≤ (1 / 2 : ℝ) ^ ((finrank ℂ a.K) ^ 2) / (2 * (finrank ℂ a.K : ℝ))
  μmin_eq : b.μmin = min a.μmin b.μ
  inter : ∀ v : a.K, ‖b.T (V v) - V (a.T v)‖ ≤ b.τ * ‖v‖
  aeval_le : ∀ f : ℂ[X], ‖aeval b.T f‖ ≤ ‖aeval a.T f‖ + ell f * b.τ
  Vm_V : ∀ v : a.K, Vm (V v) = v
  Vp_V : ∀ v : a.K, Vp (V v) = v
  Wm_Vdual : ∀ w : StrongDual ℂ a.K, Wm (Vdual w) = w
  Wp_Vdual : ∀ w : StrongDual ℂ a.K, Wp (Vdual w) = w
  pyth : ∀ v : b.K, (‖Vm v‖ ^ p + ‖Vp v‖ ^ p) / 2 ≤ ‖v‖ ^ p
  pyth_dual : ∀ w : StrongDual ℂ b.K, (‖Wm w‖ ^ q + ‖Wp w‖ ^ q) / 2 ≤ ‖w‖ ^ q
  reach : ∀ (v : b.K) (w : StrongDual ℂ b.K),
    ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vm v‖ → 1 / 2 ≤ ‖Wp w‖ →
    ∃ A ∈ I1 b.T, b.μ ≤ (w (A v)).re
  sep : (a.K →L[ℂ] a.K) → (a.K →L[ℂ] a.K) → (b.K →L[ℂ] b.K)
  sep_sub : ∀ Bp Bm Cp Cm, sep Bp Bm - sep Cp Cm = sep (Bp - Cp) (Bm - Cm)
  norm_sep_le : ∀ Bp Bm {M : ℝ}, ‖Bp‖ ≤ M → ‖Bm‖ ≤ M → ‖sep Bp Bm‖ ≤ M
  eval_sep : ∀ Bp Bm (v : b.K) (w : StrongDual ℂ b.K),
    w (sep Bp Bm v) = (Wp w (Bp (Vp v)) + Wm w (Bm (Vm v))) / 2
  split_op : ∀ Ap Am : a.K →L[ℂ] a.K, Ap ∈ I1 a.T → Am ∈ I1 a.T →
    ∃ G ∈ I1 b.T, ‖G - sep Ap Am‖ ≤ 24 * Lconst a.T * b.τ
  rank_lt : finrank ℂ a.K < finrank ℂ b.K
  d : ℕ
  two_le_d : 2 ≤ d
  equiv : b.K ≃ₗᵢ[ℂ] Pw p d a.K
  V_eq : ∀ v : a.K, equiv (V v) = Vmap p d a.K v
  Vdual_eq : ∀ (β : StrongDual ℂ a.K) (u : b.K), Vdual β u = Wmap p q d a.K β (equiv u)

/-- Paper, §4: "Given the block (K_n, T_n) … choose … τ_{n+1} … then, by Lemma 3.2, K_{n+1} = K_n^D,
T_{n+1} = S, µ_{n+1} = µ. The hypothesis of Lemma 3.2 holds at each step by induction." -/
theorem Level.exists_next (p q : ℝ) [Fact (1 < p)] (hpq : p.HolderConjugate q) (a : Level) (n : ℕ) :
    Nonempty (Σ b : Level, Link p q n a b) := by

  have hL := one_le_Lconst a.T
  have hτ := a.τ_pos
  have hμ := a.μmin_pos
  -- "choose … 0 < τ_{n+1} ≤ τ_n/2 with 24 L_n τ_{n+1} ≤ 2^{−n−3} min(µ_0..µ_n)"
  have hqa : (1 : ℝ) ≤ (finrank ℂ a.K : ℝ) := by
    rw [a.block.finrank_eq]; exact_mod_cast a.one_le_q
  set τ' : ℝ :=
    min (min (a.τ / 2) ((1 / 2) ^ (n + 3) * a.μmin / (24 * Lconst a.T)))
        ((1 / 2 : ℝ) ^ ((finrank ℂ a.K) ^ 2) / (2 * (finrank ℂ a.K : ℝ))) with hτ'
  have hτ'0 : 0 < τ' := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hτ'1 : τ' ≤ a.τ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ'2 : 24 * Lconst a.T * τ' ≤ (1 / 2) ^ (n + 3) * a.μmin := by
    have : τ' ≤ (1 / 2) ^ (n + 3) * a.μmin / (24 * Lconst a.T) :=
      (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hτ'3 : τ' ≤ (1 / 2 : ℝ) ^ ((finrank ℂ a.K) ^ 2) / (2 * (finrank ℂ a.K : ℝ)) :=
    min_le_right _ _
  have hn : ‖a.T‖ + τ' ≤ 1 := by linarith [a.norm_T]
  -- Lemma 3.2
  obtain ⟨d, hd2, S, μ', hμ', hblock, ha, hS1, hreach, hsplit⟩ :=
    lemma2 hpq a.T a.q a.block a.one_le_q τ' hτ'0 hn
  have hd1 : 1 ≤ d := by omega
  have ht1 : ‖a.T‖ ≤ 1 := by linarith
  have hx1 : ‖lift p d a.T‖ ≤ 1 := (norm_lift_le _).trans ht1
  let b : Level :=
    { K := Pw p d a.K, T := S, q := a.q * (d + 1), one_le_q := by nlinarith [a.one_le_q]
      block := hblock, τ := τ', μ := μ', μmin := min a.μmin μ', τ_pos := hτ'0, μ_pos := hμ'
      μmin_pos := lt_min hμ hμ', μmin_le := min_le_right _ _
      norm_T := by
        have := norm_le_norm_add_norm_sub' S (lift p d a.T)
        have := norm_lift_le (p := p) (d := d) a.T
        linarith [a.norm_T] }
  refine ⟨⟨b,
    { V := ⟨(Vmap p d a.K).toLinearMap, norm_Vmap hd1⟩
      Vm := Vminus p d a.K
      Vp := Vplus p d a.K
      Vdual := ⟨(Wmap p q d a.K).toLinearMap, norm_Wmap hd1 hpq⟩
      Wm := Wminus p q d a.K
      Wp := Wplus p q d a.K
      τ_half := hτ'1
      γ_le := hτ'2
      τ_quasinilp := hτ'3
      μmin_eq := rfl
      inter := fun v => by
        change ‖S (Vmap p d a.K v) - Vmap p d a.K (a.T v)‖ ≤ τ' * ‖v‖
        rw [← lift_Vmap, ← sub_apply]
        refine ((S - lift p d a.T).le_opNorm _).trans ?_
        rw [norm_Vmap hd1]
        exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      aeval_le := fun f => by
        have h1 := norm_le_norm_add_norm_sub' (aeval S f) (aeval (lift p d a.T) f)
        have h2 := norm_aeval_sub_le S (lift p d a.T) hS1 hx1 f
        have h3 : ‖aeval (lift p d a.T) f‖ ≤ ‖aeval a.T f‖ := by
          rw [aeval_lift]; exact norm_lift_le _
        have h4 := mul_le_mul_of_nonneg_left ha (ell_nonneg f)
        change ‖aeval S f‖ ≤ ‖aeval a.T f‖ + ell f * τ'
        linarith
      Vm_V := fun v => Vminus_Vmap hd1 v
      Vp_V := fun v => Vplus_Vmap hd1 v
      Wm_Vdual := fun w => Wminus_Wmap hd1 w
      Wp_Vdual := fun w => Wplus_Wmap hd1 w
      pyth := fun v => pyth_V hd1 v
      pyth_dual := fun w => pyth_W hd1 hpq w
      reach := hreach
      sep := sepOp p d
      sep_sub := fun Bp Bm Cp Cm => (sepOp_sub Bp Bm Cp Cm).symm
      norm_sep_le := fun Bp Bm {_M} hBp hBm => norm_sepOp_le Bp Bm _ hBp hBm
      eval_sep := fun Bp Bm v w => eval_sepOp_VW hd1 hpq Bp Bm v w
      split_op := hsplit
      rank_lt := by
        change finrank ℂ a.K < finrank ℂ (Pw p d a.K)
        rw [finrank_Pw, a.block.finrank_eq]
        nlinarith [a.one_le_q]
      d := d
      two_le_d := hd2
      equiv := LinearIsometryEquiv.refl ℂ (Pw p d a.K)
      V_eq := fun _ => rfl
      Vdual_eq := fun _ _ => rfl }⟩⟩


/-- The levels, by recursion with choice. -/
def levelSeq (p q : ℝ) [Fact (1 < p)] (hpq : p.HolderConjugate q) : ℕ → Level
  | 0 => baseLevel
  | n + 1 => (Classical.choice ((levelSeq p q hpq n).exists_next p q hpq n)).1

/-- The links between consecutive levels. -/
def linkSeq (p q : ℝ) [Fact (1 < p)] (hpq : p.HolderConjugate q) (n : ℕ) :
    Link p q n (levelSeq p q hpq n) (levelSeq p q hpq (n + 1)) :=
  (Classical.choice ((levelSeq p q hpq n).exists_next p q hpq n)).2

theorem μmin_le_μ (p q : ℝ) [Fact (1 < p)] (hpq : p.HolderConjugate q) (k n : ℕ) (h : k ≤ n) :
    (levelSeq p q hpq n).μmin ≤ (levelSeq p q hpq k).μ := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp h
    exact (levelSeq p q hpq 0).μmin_le
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h1 | rfl
    · have : (levelSeq p q hpq (n + 1)).μmin =
          min (levelSeq p q hpq n).μmin (levelSeq p q hpq (n + 1)).μ :=
        (linkSeq p q hpq n).μmin_eq
      rw [this]
      exact (min_le_left _ _).trans (ih (Nat.lt_succ_iff.mp h1))
    · exact (levelSeq p q hpq (n + 1)).μmin_le

/-- **The Construction** of the paper, packaged as a `Tower` (see `Minimal/Tower.lean`). -/
def tower (p q : ℝ) [Fact (1 < p)] (hpq : p.HolderConjugate q) : Tower where
  p := p
  q := q
  hpq := hpq
  K := fun n => (levelSeq p q hpq n).K
  T := fun n => (levelSeq p q hpq n).T
  V := fun n => (linkSeq p q hpq n).V
  Vm := fun n => (linkSeq p q hpq n).Vm
  Vp := fun n => (linkSeq p q hpq n).Vp
  Vdual := fun n => (linkSeq p q hpq n).Vdual
  Wm := fun n => (linkSeq p q hpq n).Wm
  Wp := fun n => (linkSeq p q hpq n).Wp
  τ := fun n => (levelSeq p q hpq n).τ
  μ := fun n => (levelSeq p q hpq n).μ
  τ_pos := fun n => (levelSeq p q hpq n).τ_pos
  μ_pos := fun n => (levelSeq p q hpq n).μ_pos
  τ_zero := rfl
  μ_zero := rfl
  τ_half := fun n => (linkSeq p q hpq n).τ_half
  γ_le := fun n k hk => (linkSeq p q hpq n).γ_le.trans
    (mul_le_mul_of_nonneg_left (μmin_le_μ p q hpq k n hk) (by positivity))
  norm_T := fun n => by
    have := (levelSeq p q hpq n).norm_T
    have := (linkSeq p q hpq n).τ_half
    have := (levelSeq p q hpq (n + 1)).τ_pos
    linarith
  inter := fun n => (linkSeq p q hpq n).inter
  aeval_le := fun n => (linkSeq p q hpq n).aeval_le
  Vm_V := fun n => (linkSeq p q hpq n).Vm_V
  Vp_V := fun n => (linkSeq p q hpq n).Vp_V
  Wm_Vdual := fun n => (linkSeq p q hpq n).Wm_Vdual
  Wp_Vdual := fun n => (linkSeq p q hpq n).Wp_Vdual
  pyth := fun n => (linkSeq p q hpq n).pyth
  pyth_dual := fun n => (linkSeq p q hpq n).pyth_dual
  reach := fun n => (linkSeq p q hpq n).reach
  sep := fun n => (linkSeq p q hpq n).sep
  sep_sub := fun n => (linkSeq p q hpq n).sep_sub
  norm_sep_le := fun n => (linkSeq p q hpq n).norm_sep_le
  eval_sep := fun n => (linkSeq p q hpq n).eval_sep
  split_op := fun n => (linkSeq p q hpq n).split_op
  rank_lt := fun n => (linkSeq p q hpq n).rank_lt
  T_nilp := fun n => by
    rw [(levelSeq p q hpq n).block.finrank_eq]
    obtain ⟨x0, hcyc, hann⟩ := (levelSeq p q hpq n).block
    ext ξ
    obtain ⟨f, rfl⟩ := hcyc ξ
    change ((levelSeq p q hpq n).T ^ (levelSeq p q hpq n).q *
      aeval (levelSeq p q hpq n).T f) x0 = 0
    have hmul : (levelSeq p q hpq n).T ^ (levelSeq p q hpq n).q *
        aeval (levelSeq p q hpq n).T f =
        aeval (levelSeq p q hpq n).T (X ^ (levelSeq p q hpq n).q * f) := by
      rw [map_mul, map_pow, aeval_X]
    rw [hmul]
    exact (hann _).mpr (dvd_mul_right _ _)
  τ_quasinilp := fun n => (linkSeq p q hpq n).τ_quasinilp

theorem exists_tower (p q : ℝ) [Fact (1 < p)] (hpq : p.HolderConjugate q) : Nonempty Tower :=
  ⟨tower p q hpq⟩

end IspMinimal
