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
# Notation on `K^D`  (paper, §2, last paragraph)

Paper, §2 (condensed): "On K^D write v = (v_0, …, v_{D−1}), [b]_j for b in slot j, V⁻v = √2 v_0, V⁺v = √2 v_{D−1},
and E₋, E₊ for the projections onto the first and last slot."

Lean: `Pw p d K` is the Hilbert sum of `D = d + 1` copies of `K` (`PiLp 2`), slots indexed by
`Fin (d + 1)`, slot `0` first and `Fin.last d` last.  `prj j` is `v ↦ v_j`, `sing j` is `b ↦ [b]_j`,
`coord A` is the block-diagonal operator `(A_j)_j`, `lift d A = A ⊗ 1`, `shift` is `[b]_j ↦ [b]_{j+1}`,
`Vminus = √2 • prj 0`, `Vplus = √2 • prj (Fin.last d)`, `Eminus`/`Eplus` the slot projections as
operators on `Pw p d K`, `Vmap b = ([b]_0 + [b]_{D−1})/√2` (the embedding `K ⊂ K^D` of the
Construction), and `sepOp d Ap Am = Am ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ Ap` (the operator `A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊` of
Lemma 3.2(c); mind the argument order: plus first).
-/

open Polynomial Module

noncomputable section

namespace IspMinimal

/-- The Hilbert sum of `d + 1` copies of `K`: the paper's `K^D` with `D = d + 1`. -/
abbrev Pw (p : ℝ) (d : ℕ) (K : Type) : Type :=
  PiLp (ENNReal.ofReal p) (fun _ : Fin (d + 1) => K)

section Next

instance fact_one_le_ofReal {p : ℝ} [hp : Fact (1 < p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.out.le⟩

variable {p : ℝ} [hp : Fact (1 < p)] {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] {d : ℕ}

/-- `v ↦ v_j`. -/
def prj (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (t : Fin (d + 1)) : Pw p d K →L[ℂ] K :=
  PiLp.proj (ENNReal.ofReal p) (fun _ : Fin (d + 1) => K) t

/-- An operator into `Pw p d K` from its coordinates. -/
def mkPi {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : Fin (d + 1) → E →L[ℂ] K) : E →L[ℂ] Pw p d K :=
  ((PiLp.continuousLinearEquiv (ENNReal.ofReal p) ℂ (fun _ : Fin (d + 1) => K)).symm :
      (Fin (d + 1) → K) →L[ℂ] Pw p d K) ∘L ContinuousLinearMap.pi B

/-- `b ↦ [b]_j`: `b` in slot `j`. -/
def sing (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (t : Fin (d + 1)) : K →L[ℂ] Pw p d K :=
  mkPi (fun s => if s = t then ContinuousLinearMap.id ℂ K else 0)

/-- The block-diagonal operator `(coord p A v)_j = A_j v_j`. -/
def coord (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (A : Fin (d + 1) → K →L[ℂ] K) :
    Pw p d K →L[ℂ] Pw p d K :=
  mkPi (fun t => A t ∘L prj p t)

/-- `A ⊗ 1`: `A` in every slot. -/
def lift (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (d : ℕ) (A : K →L[ℂ] K) :
    Pw p d K →L[ℂ] Pw p d K :=
  coord p (fun _ => A)

/-- The slot shift `(shift p d K v)_0 = 0`, `(shift p d K v)_{j+1} = v_j` (so `[b]_j ↦ [b]_{j+1}`,
`[b]_{D-1} ↦ 0`). -/
def shift (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (d : ℕ) (K : Type) [NormedAddCommGroup K]
    [NormedSpace ℂ K] : Pw p d K →L[ℂ] Pw p d K :=
  mkPi (fun t => Fin.cases 0 (fun s : Fin d => prj p s.castSucc) t)

/-- The scalar `2 ^ (-1 / p)` as a complex number. -/
def ipow2p (p : ℝ) : ℂ := (((2 : ℝ) ^ (1 / p))⁻¹ : ℝ)

/-- The scalar `2 ^ (1 / p)` as a complex number. -/
def pow2p (p : ℝ) : ℂ := ((2 : ℝ) ^ (1 / p) : ℝ)

/-- The scalar `2 ^ (1 / q)` as a complex number. -/
def pow2q (q : ℝ) : ℂ := ((2 : ℝ) ^ (1 / q) : ℝ)

/-- The scalar `2 ^ (-1 / q)` as a complex number. -/
def ipow2q (q : ℝ) : ℂ := (((2 : ℝ) ^ (1 / q))⁻¹ : ℝ)

/-- `V⁻ v = 2^(1/p) v_0`. -/
def Vminus (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (d : ℕ) (K : Type)
    [NormedAddCommGroup K] [NormedSpace ℂ K] : Pw p d K →L[ℂ] K :=
  pow2p p • prj p 0

/-- `V⁺ v = 2^(1/p) v_{D−1}`. -/
def Vplus (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (d : ℕ) (K : Type)
    [NormedAddCommGroup K] [NormedSpace ℂ K] : Pw p d K →L[ℂ] K :=
  pow2p p • prj p (Fin.last d)

/-- The Construction's embedding `b ↦ ([b]_0 + [b]_{D−1}) / 2^(1/p)`. -/
def Vmap (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (d : ℕ) (K : Type)
    [NormedAddCommGroup K] [NormedSpace ℂ K] : K →L[ℂ] Pw p d K :=
  ipow2p p • (sing p 0 + sing p (Fin.last d))
/-- Paper: `E₋`, the projection onto the first slot. -/
def Eminus (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (d : ℕ) (K : Type) [NormedAddCommGroup K]
    [NormedSpace ℂ K] : Pw p d K →L[ℂ] Pw p d K :=
  coord p (fun t => if t = 0 then 1 else 0)

/-- Paper: `E₊`, the projection onto the last slot. -/
def Eplus (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (d : ℕ) (K : Type) [NormedAddCommGroup K]
    [NormedSpace ℂ K] : Pw p d K →L[ℂ] Pw p d K :=
  coord p (fun t => if t = Fin.last d then 1 else 0)

/-- `Am ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ Ap`: `Ap` in the last slot, `Am` in slot `0`, zero elsewhere. -/
def sepOp (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (d : ℕ) (Ap Am : K →L[ℂ] K) :
    Pw p d K →L[ℂ] Pw p d K :=
  coord p (fun t => if t = Fin.last d then Ap else if t = 0 then Am else 0)

def Wminus (p q : ℝ) [Fact (1 < p)] (d : ℕ) (K : Type)
    [NormedAddCommGroup K] [NormedSpace ℂ K] :
    StrongDual ℂ (Pw p d K) →L[ℂ] StrongDual ℂ K :=
  pow2q q • (ContinuousLinearMap.compL ℂ K (Pw p d K) ℂ).flip (sing p 0)

def Wplus (p q : ℝ) [Fact (1 < p)] (d : ℕ) (K : Type)
    [NormedAddCommGroup K] [NormedSpace ℂ K] :
    StrongDual ℂ (Pw p d K) →L[ℂ] StrongDual ℂ K :=
  pow2q q • (ContinuousLinearMap.compL ℂ K (Pw p d K) ℂ).flip (sing p (Fin.last d))

@[simp] theorem Wminus_apply {q : ℝ} (ζ : StrongDual ℂ (Pw p d K)) (v : K) :
    Wminus p q d K ζ v = pow2q q * ζ (sing p 0 v) := rfl

@[simp] theorem Wplus_apply {q : ℝ} (ζ : StrongDual ℂ (Pw p d K)) (v : K) :
    Wplus p q d K ζ v = pow2q q * ζ (sing p (Fin.last d) v) := rfl

/-- Dual embedding `β ↦ (β ∘ prj 0 + β ∘ prj (Fin.last d)) / 2^(1/q)`. -/
def Wmap (p q : ℝ) [Fact (1 < p)] (d : ℕ) (K : Type)
    [NormedAddCommGroup K] [NormedSpace ℂ K] :
    StrongDual ℂ K →L[ℂ] StrongDual ℂ (Pw p d K) :=
  ipow2q q • ((ContinuousLinearMap.compL ℂ (Pw p d K) K ℂ).flip (prj p 0) +
    (ContinuousLinearMap.compL ℂ (Pw p d K) K ℂ).flip (prj p (Fin.last d)))

@[simp] theorem Wmap_apply {q : ℝ} (β : StrongDual ℂ K) (ξ : Pw p d K) :
    Wmap p q d K β ξ = ipow2q q * (β (ξ 0) + β (ξ (Fin.last d))) := rfl

@[simp] theorem prj_apply (t : Fin (d + 1)) (ξ : Pw p d K) : prj p t ξ = ξ t := rfl

@[simp] theorem mkPi_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : Fin (d + 1) → E →L[ℂ] K) (x : E) (t : Fin (d + 1)) :
    (mkPi B x : Pw p d K) t = B t x := rfl

theorem sing_apply (t s : Fin (d + 1)) (v : K) : sing p t v s = if s = t then v else 0 := by
  unfold sing
  rw [mkPi_apply]
  split_ifs <;> rfl

@[simp] theorem sing_apply_self (t : Fin (d + 1)) (v : K) : sing p t v t = v := by
  simp [sing_apply]

theorem sing_apply_ne {t s : Fin (d + 1)} (h : s ≠ t) (v : K) : sing p t v s = 0 := by
  simp [sing_apply, h]

@[simp] theorem coord_apply (A : Fin (d + 1) → K →L[ℂ] K) (ξ : Pw p d K) (t : Fin (d + 1)) :
    coord p A ξ t = A t (ξ t) := rfl

@[simp] theorem lift_apply (A : K →L[ℂ] K) (ξ : Pw p d K) (t : Fin (d + 1)) :
    lift p d A ξ t = A (ξ t) := rfl

@[simp] theorem shift_apply_zero (ξ : Pw p d K) : shift p d K ξ 0 = 0 := rfl

@[simp] theorem shift_apply_succ (ξ : Pw p d K) (s : Fin d) :
    shift p d K ξ s.succ = ξ s.castSucc := rfl

theorem Vmap_apply (v : K) (t : Fin (d + 1)) :
    Vmap p d K v t = ipow2p p • (sing p 0 v t + sing p (Fin.last d) v t) := rfl

@[simp] theorem Vminus_apply (ξ : Pw p d K) : Vminus p d K ξ = pow2p p • ξ 0 := rfl

@[simp] theorem Vplus_apply (ξ : Pw p d K) : Vplus p d K ξ = pow2p p • ξ (Fin.last d) := rfl

theorem coord_mul (A B : Fin (d + 1) → K →L[ℂ] K) :
    coord p A * coord p B = coord p (fun t => A t * B t) := rfl

theorem coord_add (A B : Fin (d + 1) → K →L[ℂ] K) :
    coord p A + coord p B = coord p (fun t => A t + B t) := rfl

theorem coord_sub (A B : Fin (d + 1) → K →L[ℂ] K) :
    coord p A - coord p B = coord p (fun t => A t - B t) := rfl

theorem coord_smul (a : ℂ) (A : Fin (d + 1) → K →L[ℂ] K) :
    a • coord p A = coord p (fun t => a • A t) := rfl

theorem coord_congr {A B : Fin (d + 1) → K →L[ℂ] K} (h : ∀ t, A t = B t) :
    coord p A = coord p B := by
  rw [show A = B from funext h]

theorem lift_mul (A B : K →L[ℂ] K) : lift p d (A * B) = lift p d A * lift p d B := rfl

theorem lift_one : lift p d (1 : K →L[ℂ] K) = 1 := rfl

theorem lift_zero : lift p d (0 : K →L[ℂ] K) = 0 := rfl

theorem lift_sub (A B : K →L[ℂ] K) : lift p d (A - B) = lift p d A - lift p d B := rfl

theorem lift_pow (A : K →L[ℂ] K) (n : ℕ) : lift p d A ^ n = lift p d (A ^ n) := by
  induction n with
  | zero => simp [lift_one]
  | succ n ih => rw [pow_succ, pow_succ, ih, lift_mul]

theorem aeval_lift (A : K →L[ℂ] K) (f : ℂ[X]) :
    aeval (lift p d A) f = lift p d (aeval A f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg]
    rfl
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, lift_pow, ← Algebra.smul_def, ← Algebra.smul_def]
    rfl

/-! ### Norms and inner products on `Pw p d K` -/

theorem zero_ne_last (hd : 1 ≤ d) : (0 : Fin (d + 1)) ≠ Fin.last d := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

omit [NormedSpace ℂ K] in
theorem norm_rpow_Pw {p : ℝ} [hp : Fact (1 < p)] (ξ : Pw p d K) :
    ‖ξ‖ ^ p = ∑ t, ‖ξ t‖ ^ p := by
  have hp0 : 0 < p := by linarith [hp.out]
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hp0), htoReal,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hp0.ne', Real.rpow_one]

-- The following proof tracks that of `le_of_rpow_le_sq` in Mathlib,
-- Mathlib/Algebra/Order/Ring/Abs.lean:
--   Copyright (c) 2016 Jeremy Avigad. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Jeremy Avigad, Leonardo de Moura, Mario Carneiro
theorem le_of_rpow_le {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ p ≤ b ^ p) : a ≤ b :=
  (Real.rpow_le_rpow_iff ha hb hp).mp h

theorem norm_ipow2p (p : ℝ) : ‖ipow2p p‖ = ((2 : ℝ) ^ (1 / p))⁻¹ := by
  unfold ipow2p
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem norm_ipow2p_rpow {p : ℝ} (hp : p ≠ 0) : ‖ipow2p p‖ ^ p = 1 / 2 := by
  rw [norm_ipow2p, Real.inv_rpow (by positivity), ← Real.rpow_mul (by norm_num),
    one_div_mul_cancel hp, Real.rpow_one, one_div]

theorem norm_pow2p (p : ℝ) : ‖pow2p p‖ = (2 : ℝ) ^ (1 / p) := by
  unfold pow2p
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem norm_pow2p_rpow {p : ℝ} (hp : p ≠ 0) : ‖pow2p p‖ ^ p = 2 := by
  rw [norm_pow2p, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hp, Real.rpow_one]

theorem norm_pow2q (q : ℝ) : ‖pow2q q‖ = (2 : ℝ) ^ (1 / q) := by
  unfold pow2q
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem norm_pow2q_rpow {q : ℝ} (hq : q ≠ 0) : ‖pow2q q‖ ^ q = 2 := by
  rw [norm_pow2q, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hq, Real.rpow_one]

theorem pow2p_mul_ipow2p (p : ℝ) : pow2p p * ipow2p p = 1 := by
  unfold pow2p ipow2p
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity)]
  simp

theorem pow2q_mul_pow2p {p q : ℝ} (hpq : p.HolderConjugate q) :
    pow2q q * pow2p p = 2 := by
  unfold pow2q pow2p
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num),
    one_div, one_div, add_comm, hpq.inv_add_inv_eq_one, Real.rpow_one]
  norm_num

theorem norm_ipow2q (q : ℝ) : ‖ipow2q q‖ = ((2 : ℝ) ^ (1 / q))⁻¹ := by
  unfold ipow2q
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem pow2q_mul_ipow2q (q : ℝ) : pow2q q * ipow2q q = 1 := by
  unfold pow2q ipow2q
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity)]
  simp

theorem ipow2q_mul_ipow2p {p q : ℝ} (hpq : p.HolderConjugate q) :
    ipow2q q * ipow2p p = (2 : ℂ)⁻¹ := by
  unfold ipow2q ipow2p
  rw [← Complex.ofReal_mul, ← mul_inv, ← Real.rpow_add (by norm_num),
    one_div, one_div, add_comm, hpq.inv_add_inv_eq_one, Real.rpow_one]
  norm_num


omit hp in
theorem finrank_Pw [FiniteDimensional ℂ K] : finrank ℂ (Pw p d K) = finrank ℂ K * (d + 1) := by
  rw [(WithLp.linearEquiv (ENNReal.ofReal p) ℂ (Fin (d + 1) → K)).finrank_eq, Module.finrank_pi_fintype]
  simp [mul_comm]

omit [NormedSpace ℂ K] in
theorem norm_apply_le (ξ : Pw p d K) (t : Fin (d + 1)) : ‖ξ t‖ ≤ ‖ξ‖ :=
  PiLp.norm_apply_le ξ t

theorem norm_coord_le (A : Fin (d + 1) → K →L[ℂ] K) (C : ℝ) (hA : ∀ t, ‖A t‖ ≤ C) :
    ‖coord p A‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hA 0)
  have hp0 : 0 < p := by linarith [hp.out]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun ξ => ?_
  refine le_of_rpow_le hp0 (norm_nonneg _) (by positivity) ?_
  rw [Real.mul_rpow hC (norm_nonneg _), norm_rpow_Pw, norm_rpow_Pw, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [coord_apply, ← Real.mul_rpow hC (norm_nonneg _)]
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
  exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA t) (norm_nonneg _))

theorem norm_lift_le (A : K →L[ℂ] K) : ‖lift p d A‖ ≤ ‖A‖ :=
  norm_coord_le _ _ fun _ => le_rfl

theorem norm_shift_le : ‖shift p d K‖ ≤ 1 := by
  have hp0 : 0 < p := by linarith [hp.out]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  refine le_of_rpow_le hp0 (norm_nonneg _) (by positivity) ?_
  rw [one_mul, norm_rpow_Pw, norm_rpow_Pw, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [shift_apply_zero, shift_apply_succ, norm_zero, Real.zero_rpow hp0.ne']
  have := Real.rpow_nonneg (norm_nonneg (ξ (Fin.last d))) p
  linarith

theorem norm_prj_le (t : Fin (d + 1)) : ‖(prj p t : Pw p d K →L[ℂ] K)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
    rw [one_mul]; exact norm_apply_le ξ t

theorem norm_sing (t : Fin (d + 1)) (v : K) : ‖(sing p t v : Pw p d K)‖ = ‖v‖ := by
  have hp_ne : p ≠ 0 := by linarith [hp.out]
  refine (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp_ne).mp ?_
  rw [norm_rpow_Pw, Finset.sum_eq_single t]
  · rw [sing_apply_self]
  · intro s _ hs
    rw [sing_apply_ne hs, norm_zero, Real.zero_rpow hp_ne]
  · intro h
    exact absurd (Finset.mem_univ t) h

theorem Vmap_apply_zero (hd : 1 ≤ d) (v : K) : Vmap p d K v 0 = ipow2p p • v := by
  rw [Vmap_apply, sing_apply_self, sing_apply_ne (zero_ne_last hd), add_zero]

theorem Vmap_apply_last (hd : 1 ≤ d) (v : K) : Vmap p d K v (Fin.last d) = ipow2p p • v := by
  rw [Vmap_apply, sing_apply_self, sing_apply_ne (zero_ne_last hd).symm, zero_add]

theorem Vmap_apply_ne {t : Fin (d + 1)} (h0 : t ≠ 0) (hl : t ≠ Fin.last d) (v : K) :
    Vmap p d K v t = 0 := by
  rw [Vmap_apply, sing_apply_ne h0, sing_apply_ne hl]
  simp

/-- The embedding `b ↦ ([b]_0 + [b]_{D−1})/√2` is an isometry (`D ≥ 2`). -/
theorem norm_Vmap (hd : 1 ≤ d) (v : K) : ‖Vmap p d K v‖ = ‖v‖ := by
  have hp_ne : p ≠ 0 := by linarith [hp.out]
  refine (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp_ne).mp ?_
  rw [norm_rpow_Pw, Finset.sum_eq_add_of_mem 0 (Fin.last d) (Finset.mem_univ _)
    (Finset.mem_univ _) (zero_ne_last hd)]
  · rw [Vmap_apply_zero hd, Vmap_apply_last hd, norm_smul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_ipow2p_rpow hp_ne]
    ring
  · intro c _ hc
    rw [Vmap_apply_ne hc.1 hc.2, norm_zero, Real.zero_rpow hp_ne]

/-- Paper (3), first part: `V⁻ b = b` for `b` in the image of the embedding. -/
theorem Vminus_Vmap (hd : 1 ≤ d) (v : K) : Vminus p d K (Vmap p d K v) = v := by
  rw [Vminus_apply, Vmap_apply_zero hd, smul_smul, pow2p_mul_ipow2p p, one_smul]

/-- Paper (3), first part: `V⁺ b = b` for `b` in the image of the embedding. -/
theorem Vplus_Vmap (hd : 1 ≤ d) (v : K) : Vplus p d K (Vmap p d K v) = v := by
  rw [Vplus_apply, Vmap_apply_last hd, smul_smul, pow2p_mul_ipow2p p, one_smul]

theorem lift_Vmap (A : K →L[ℂ] K) (v : K) : lift p d A (Vmap p d K v) = Vmap p d K (A v) := by
  refine PiLp.ext fun t => ?_
  rw [lift_apply, Vmap_apply, Vmap_apply]
  simp only [sing_apply, map_smul, map_add]
  split_ifs <;> simp

omit [NormedSpace ℂ K] in
theorem pyth_last_zero (hd : 1 ≤ d) (ξ : Pw p d K) :
    ‖ξ (Fin.last d)‖ ^ p + ‖ξ 0‖ ^ p ≤ ‖ξ‖ ^ p := by
  rw [norm_rpow_Pw, ← Finset.sum_pair (f := fun t => ‖ξ t‖ ^ p) (zero_ne_last hd).symm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

/-- Paper (3), second part: `½ (‖V⁻ v‖² + ‖V⁺ v‖²) ≤ ‖v‖²`. -/
theorem pyth_V (hd : 1 ≤ d) (ξ : Pw p d K) :
    (‖Vminus p d K ξ‖ ^ p + ‖Vplus p d K ξ‖ ^ p) / 2 ≤ ‖ξ‖ ^ p := by
  have hp_ne : p ≠ 0 := by linarith [hp.out]
  rw [Vminus_apply, Vplus_apply, norm_smul, norm_smul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_pow2p_rpow hp_ne]
  have := pyth_last_zero hd ξ
  linarith

theorem norm_sepOp_le (Sp Sm : K →L[ℂ] K) (M : ℝ) (hSp : ‖Sp‖ ≤ M) (hm : ‖Sm‖ ≤ M) :
    ‖sepOp p d Sp Sm‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hSp
  refine norm_coord_le _ _ fun t => ?_
  split_ifs
  · exact hSp
  · exact hm
  · rwa [norm_zero]


theorem sepOp_add (Ap Am Bp Bm : K →L[ℂ] K) :
    sepOp p d (Ap + Bp) (Am + Bm) = sepOp p d Ap Am + sepOp p d Bp Bm := by
  unfold sepOp
  rw [coord_add]
  refine coord_congr fun t => ?_
  split_ifs <;> simp

theorem sepOp_sub (Ap Am Bp Bm : K →L[ℂ] K) :
    sepOp p d (Ap - Bp) (Am - Bm) = sepOp p d Ap Am - sepOp p d Bp Bm := by
  unfold sepOp
  rw [coord_sub]
  refine coord_congr fun t => ?_
  split_ifs <;> simp

theorem sepOp_smul (a : ℂ) (Ap Am : K →L[ℂ] K) :
    sepOp p d (a • Ap) (a • Am) = a • sepOp p d Ap Am := by
  unfold sepOp
  rw [coord_smul]
  refine coord_congr fun t => ?_
  split_ifs <;> simp

theorem sepOp_apply_eq_add (hd : 1 ≤ d) (Sp Sm : K →L[ℂ] K) (ξ : Pw p d K) :
    sepOp p d Sp Sm ξ =
      sing p (Fin.last d) (Sp (ξ (Fin.last d))) + sing p 0 (Sm (ξ 0)) := by
  refine PiLp.ext fun t => ?_
  simp only [sepOp, coord_apply, PiLp.add_apply, sing_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) (zero_ne_last hd).symm
  · simp [h1]
  · simp [*]
  · simp

theorem eval_sepOp_VW {q : ℝ} (hd : 1 ≤ d) (hpq : p.HolderConjugate q)
    (Sp Sm : K →L[ℂ] K) (ξ : Pw p d K) (ζ : StrongDual ℂ (Pw p d K)) :
    ζ (sepOp p d Sp Sm ξ) =
      (Wplus p q d K ζ (Sp (Vplus p d K ξ)) +
       Wminus p q d K ζ (Sm (Vminus p d K ξ))) / 2 := by
  rw [sepOp_apply_eq_add hd, map_add]
  simp only [Wplus_apply, Wminus_apply, Vplus_apply, Vminus_apply, map_smul, smul_eq_mul]
  have h2 : pow2q q * pow2p p = 2 := pow2q_mul_pow2p hpq
  linear_combination -(h2 / 2) * ζ (sing p (Fin.last d) (Sp (ξ (Fin.last d))))
    - (h2 / 2) * ζ (sing p 0 (Sm (ξ 0)))

theorem Wminus_Wmap {q : ℝ} (hd : 1 ≤ d) (β : StrongDual ℂ K) :
    Wminus p q d K (Wmap p q d K β) = β := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [Wminus_apply, Wmap_apply, sing_apply_self, sing_apply_ne (zero_ne_last hd).symm,
    map_zero, add_zero, ← mul_assoc, pow2q_mul_ipow2q, one_mul]

theorem Wplus_Wmap {q : ℝ} (hd : 1 ≤ d) (β : StrongDual ℂ K) :
    Wplus p q d K (Wmap p q d K β) = β := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [Wplus_apply, Wmap_apply, sing_apply_ne (zero_ne_last hd), sing_apply_self,
    map_zero, zero_add, ← mul_assoc, pow2q_mul_ipow2q, one_mul]

theorem Wmap_Vmap {q : ℝ} (hd : 1 ≤ d) (hpq : p.HolderConjugate q) (β : StrongDual ℂ K)
    (v : K) : Wmap p q d K β (Vmap p d K v) = β v := by
  rw [Wmap_apply, Vmap_apply_zero hd, Vmap_apply_last hd, map_smul, smul_eq_mul, ← two_mul]
  calc ipow2q q * (2 * (ipow2p p * β v)) = 2 * (ipow2q q * ipow2p p) * β v := by ring
    _ = 2 * (2 : ℂ)⁻¹ * β v := by rw [ipow2q_mul_ipow2p hpq]
    _ = β v := by rw [mul_inv_cancel₀ (by norm_num), one_mul]

theorem norm_Wmap {q : ℝ} (hd : 1 ≤ d) (hpq : p.HolderConjugate q) (β : StrongDual ℂ K) :
    ‖Wmap p q d K β‖ = ‖β‖ := by
  refine le_antisymm ?_ (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ => ?_
    rw [Wmap_apply, norm_mul, norm_ipow2q]
    have h1 : ‖β (ξ 0) + β (ξ (Fin.last d))‖ ≤ ‖β‖ * (‖ξ 0‖ + ‖ξ (Fin.last d)‖) := by
      refine (norm_add_le _ _).trans ?_
      have ha := β.le_opNorm (ξ 0)
      have hb := β.le_opNorm (ξ (Fin.last d))
      linarith
    have h2 : ‖ξ 0‖ + ‖ξ (Fin.last d)‖ ≤ ‖ξ‖ * (2 : ℝ) ^ (1 / q) := by
      let f : Bool → ℝ := fun b => if b then ‖ξ 0‖ else ‖ξ (Fin.last d)‖
      have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset Bool) hpq
        (f := f) (g := fun _ => (1 : ℝ))
        (fun b _ => by cases b <;> simp [f])
        (fun _ _ => zero_le_one)
      simp only [Fintype.sum_bool, f, ↓reduceIte, Bool.false_eq_true, mul_one,
        Real.one_rpow] at hholder
      norm_num at hholder
      have hpyth : ‖ξ 0‖ ^ p + ‖ξ (Fin.last d)‖ ^ p ≤ ‖ξ‖ ^ p := by
        rw [add_comm]
        exact pyth_last_zero hd ξ
      have hnorm : (‖ξ 0‖ ^ p + ‖ξ (Fin.last d)‖ ^ p) ^ p⁻¹ ≤ ‖ξ‖ := by
        have hle := Real.rpow_le_rpow
          (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
          hpyth (inv_nonneg.mpr hpq.pos.le)
        rwa [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hpq.ne_zero, Real.rpow_one] at hle
      rw [one_div]
      exact hholder.trans (mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg (by norm_num) _))
    calc ((2 : ℝ) ^ (1 / q))⁻¹ * ‖β (ξ 0) + β (ξ (Fin.last d))‖
        ≤ ((2 : ℝ) ^ (1 / q))⁻¹ * (‖β‖ * (‖ξ 0‖ + ‖ξ (Fin.last d)‖)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((2 : ℝ) ^ (1 / q))⁻¹ * (‖β‖ * (‖ξ‖ * (2 : ℝ) ^ (1 / q))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity)
      _ = (((2 : ℝ) ^ (1 / q))⁻¹ * (2 : ℝ) ^ (1 / q)) * (‖β‖ * ‖ξ‖) := by ring
      _ = ‖β‖ * ‖ξ‖ := by rw [inv_mul_cancel₀ (by positivity), one_mul]
  · calc ‖β v‖ = ‖Wmap p q d K β (Vmap p d K v)‖ := by rw [Wmap_Vmap hd hpq]
      _ ≤ ‖Wmap p q d K β‖ * ‖Vmap p d K v‖ := (Wmap p q d K β).le_opNorm _
      _ = ‖Wmap p q d K β‖ * ‖v‖ := by rw [norm_Vmap hd]

private theorem dual_opNorm_rpow_le {q : ℝ} (hq : 0 < q) (f : StrongDual ℂ K) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ z : K, ‖z‖ ≤ 1 → ‖f z‖ ^ q ≤ B) : ‖f‖ ^ q ≤ B := by
  have hle : ‖f‖ ≤ B ^ (1 / q) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    by_cases h0 : z = 0
    · simp [h0, Real.rpow_nonneg hB (1 / q)]
    · have hz : 0 < ‖z‖ := norm_pos_iff.mpr h0
      have h1 : ‖((‖z‖⁻¹ : ℝ) : ℂ) • z‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hz.ne']
      have hfq := hf (((‖z‖⁻¹ : ℝ) : ℂ) • z) h1
      rw [map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at hfq
      have h2 := Real.rpow_le_rpow (by positivity) hfq (one_div_nonneg.mpr hq.le)
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq.ne', Real.rpow_one] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hz.le
      rw [← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul, mul_comm] at h3
      exact h3
  have h3 := Real.rpow_le_rpow (norm_nonneg _) hle hq.le
  rwa [← Real.rpow_mul hB, one_div_mul_cancel hq.ne', Real.rpow_one] at h3

theorem pyth_W {q : ℝ} (hd : 1 ≤ d) (hpq : p.HolderConjugate q)
    (ζ : StrongDual ℂ (Pw p d K)) :
    (‖Wminus p q d K ζ‖ ^ q + ‖Wplus p q d K ζ‖ ^ q) / 2 ≤ ‖ζ‖ ^ q := by
  let Lm : StrongDual ℂ K := ζ.comp (sing p 0)
  let Lp : StrongDual ℂ K := ζ.comp (sing p (Fin.last d))
  have hWm : Wminus p q d K ζ = pow2q q • Lm := ContinuousLinearMap.ext fun v => by simp [Lm]
  have hWp : Wplus p q d K ζ = pow2q q • Lp := ContinuousLinearMap.ext fun v => by simp [Lp]
  rw [hWm, hWp, norm_smul, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_pow2q_rpow hpq.symm.ne_zero]
  suffices h : ‖Lm‖ ^ q + ‖Lp‖ ^ q ≤ ‖ζ‖ ^ q by linarith
  have hpt : ∀ (x y : K), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖Lm x‖ ^ q + ‖Lp y‖ ^ q ≤ ‖ζ‖ ^ q := by
    intro x y hx hy
    let unitAlign : ℂ → ℂ := fun z => if z = 0 then 0 else (‖z‖ : ℂ) / z
    have hAlignNorm : ∀ z, ‖unitAlign z‖ ≤ 1 := fun z => by
      by_cases hz : z = 0
      · simp [unitAlign, hz]
      · simp [unitAlign, hz, div_self (norm_ne_zero_iff.mpr hz)]
    have hAlignMul : ∀ z, unitAlign z * z = (‖z‖ : ℂ) := fun z => by
      by_cases hz : z = 0
      · simp [unitAlign, hz]
      · simp [unitAlign, hz, div_mul_cancel₀ _ hz]
    have hpowq : ∀ a : ℝ, 0 ≤ a → a ^ (q - 1) * a = a ^ q := fun a ha => by
      by_cases ha0 : a = 0
      · simp [ha0, Real.zero_rpow hpq.symm.ne_zero]
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        conv_lhs => rhs; rw [← Real.rpow_one a]
        rw [← Real.rpow_add hap, sub_add_cancel]
    have hqp : (q - 1) * p = q := by
      have := hpq.inv_add_inv_eq_one
      have hp0 : p ≠ 0 := hpq.pos.ne'
      have hq0 : q ≠ 0 := hpq.symm.pos.ne'
      field_simp at this
      linarith
    let u : K := (((‖Lm x‖ ^ (q - 1) : ℝ) : ℂ) * unitAlign (Lm x)) • x
    let v : K := (((‖Lp y‖ ^ (q - 1) : ℝ) : ℂ) * unitAlign (Lp y)) • y
    let ξ : Pw p d K := sing p 0 u + sing p (Fin.last d) v
    have hLmu : Lm u = ((‖Lm x‖ ^ q : ℝ) : ℂ) := by
      simp only [u, map_smul, smul_eq_mul, mul_assoc, hAlignMul, ← Complex.ofReal_mul,
        hpowq _ (norm_nonneg _)]
    have hLpv : Lp v = ((‖Lp y‖ ^ q : ℝ) : ℂ) := by
      simp only [v, map_smul, smul_eq_mul, mul_assoc, hAlignMul, ← Complex.ofReal_mul,
        hpowq _ (norm_nonneg _)]
    have hup : ‖u‖ ^ p ≤ ‖Lm x‖ ^ q := by
      have hu_norm : ‖u‖ ≤ ‖Lm x‖ ^ (q - 1) := by
        rw [norm_smul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        calc ‖Lm x‖ ^ (q - 1) * ‖unitAlign (Lm x)‖ * ‖x‖
            ≤ ‖Lm x‖ ^ (q - 1) * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hAlignNorm _)
                (Real.rpow_nonneg (norm_nonneg _) _)) hx (norm_nonneg _) (by positivity)
          _ = ‖Lm x‖ ^ (q - 1) := by ring
      calc ‖u‖ ^ p ≤ (‖Lm x‖ ^ (q - 1)) ^ p := Real.rpow_le_rpow (norm_nonneg _) hu_norm hpq.nonneg
        _ = ‖Lm x‖ ^ q := by rw [← Real.rpow_mul (norm_nonneg _), hqp]
    have hvp : ‖v‖ ^ p ≤ ‖Lp y‖ ^ q := by
      have hv_norm : ‖v‖ ≤ ‖Lp y‖ ^ (q - 1) := by
        rw [norm_smul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        calc ‖Lp y‖ ^ (q - 1) * ‖unitAlign (Lp y)‖ * ‖y‖
            ≤ ‖Lp y‖ ^ (q - 1) * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hAlignNorm _)
                (Real.rpow_nonneg (norm_nonneg _) _)) hy (norm_nonneg _) (by positivity)
          _ = ‖Lp y‖ ^ (q - 1) := by ring
      calc ‖v‖ ^ p ≤ (‖Lp y‖ ^ (q - 1)) ^ p := Real.rpow_le_rpow (norm_nonneg _) hv_norm hpq.nonneg
        _ = ‖Lp y‖ ^ q := by rw [← Real.rpow_mul (norm_nonneg _), hqp]
    have hξp : ‖ξ‖ ^ p = ‖u‖ ^ p + ‖v‖ ^ p := by
      have hp_ne : p ≠ 0 := hpq.ne_zero
      rw [norm_rpow_Pw, Finset.sum_eq_add_of_mem 0 (Fin.last d) (Finset.mem_univ _)
        (Finset.mem_univ _) (zero_ne_last hd)]
      · simp [ξ, sing_apply, zero_ne_last hd, (zero_ne_last hd).symm]
      · intro c _ hc
        simp [ξ, sing_apply, hc.1, hc.2, Real.zero_rpow hp_ne]
    set S : ℝ := ‖Lm x‖ ^ q + ‖Lp y‖ ^ q
    have hS : 0 ≤ S := add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
    by_cases hS0 : S = 0
    · rw [hS0]; exact Real.rpow_nonneg (norm_nonneg _) _
    · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
      have hξ_le : ‖ξ‖ ≤ S ^ (1 / p) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
          (by rw [hξp]; exact add_le_add hup hvp : ‖ξ‖ ^ p ≤ S) hpq.one_div_nonneg
        rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hpq.ne_zero, Real.rpow_one] at h1
      have hζξ : ζ ξ = (S : ℂ) := by
        change ζ (sing p 0 u + sing p (Fin.last d) v) = _
        rw [map_add]
        change Lm u + Lp v = _
        rw [hLmu, hLpv, ← Complex.ofReal_add]
      have hbound : S ≤ ‖ζ‖ * S ^ (1 / p) := by
        calc S = ‖(S : ℂ)‖ := (Real.norm_of_nonneg hS).symm.trans (Complex.norm_real S).symm
          _ = ‖ζ ξ‖ := by rw [hζξ]
          _ ≤ ‖ζ‖ * ‖ξ‖ := ζ.le_opNorm ξ
          _ ≤ ‖ζ‖ * S ^ (1 / p) := mul_le_mul_of_nonneg_left hξ_le (norm_nonneg _)
      have hsplitS : S = S ^ (1 / q) * S ^ (1 / p) := by
        rw [← Real.rpow_add hSpos, one_div, one_div, add_comm, hpq.inv_add_inv_eq_one,
          Real.rpow_one]
      have hSq : S ^ (1 / q) ≤ ‖ζ‖ := by
        nth_rw 1 [hsplitS] at hbound
        exact le_of_mul_le_mul_right hbound (Real.rpow_pos_of_pos hSpos _)
      have hfin := Real.rpow_le_rpow (Real.rpow_nonneg hS _) hSq hpq.symm.nonneg
      rwa [← Real.rpow_mul hS, one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one] at hfin
  have hLp_bound : ∀ x : K, ‖x‖ ≤ 1 → ‖Lm x‖ ^ q + ‖Lp‖ ^ q ≤ ‖ζ‖ ^ q := by
    intro x hx
    have hBx : 0 ≤ ‖ζ‖ ^ q - ‖Lm x‖ ^ q := by
      have := hpt x 0 hx (by simp)
      simp only [map_zero, norm_zero, Real.zero_rpow hpq.symm.ne_zero, add_zero] at this
      linarith
    have := dual_opNorm_rpow_le hpq.symm.pos Lp hBx fun y hy => by linarith [hpt x y hx hy]
    linarith
  have hB : 0 ≤ ‖ζ‖ ^ q - ‖Lp‖ ^ q := by
    have := hLp_bound 0 (by simp)
    simp only [map_zero, norm_zero, Real.zero_rpow hpq.symm.ne_zero, zero_add] at this
    linarith
  have hLm_bound := dual_opNorm_rpow_le hpq.symm.pos Lm hB fun x hx => by
    linarith [hLp_bound x hx]
  linarith

end Next

end IspMinimal
