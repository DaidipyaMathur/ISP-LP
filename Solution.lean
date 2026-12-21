/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Modifications Copyright (c) 2026 Daidipya Mathur.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Statement
public import Minimal.Main

@[expose] public section

/-!
# Proofs of the statements, each from the corresponding theorem of the development (`Minimal/Main.lean`)
-/

namespace Solution

open Statement

/-- Full `L^p` theorem (`1 < p < ∞`), normalized to `‖T‖ ≤ 1`. -/
theorem allLp : AllLp := fun p hp => by
  have : Fact (1 < p) := ⟨hp⟩
  exact IspMinimal.exists_no_invariant_subspace p

/-- Transport `IspMinimal.LpSpace 2` to `L²(μΩ)` (which carries Mathlib's `InnerProductSpace`). -/
private abbrev L2Ω : Type := MeasureTheory.Lp ℂ 2 IspMinimal.μΩ

private theorem h2_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num

private theorem L2Ω_no_inv :
    ∃ T : L2Ω →L[ℂ] L2Ω, ‖T‖ ≤ 1 ∧ IsQuasinilpotent T ∧ ∀ M : Submodule ℂ L2Ω,
      IsClosed (M : Set L2Ω) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤ := by
  have h : ∀ (r : ENNReal) [Fact (1 ≤ r)], r = ENNReal.ofReal 2 →
      ∃ T : MeasureTheory.Lp ℂ r IspMinimal.μΩ →L[ℂ] MeasureTheory.Lp ℂ r IspMinimal.μΩ,
        ‖T‖ ≤ 1 ∧ IsQuasinilpotent T ∧
        ∀ M : Submodule ℂ (MeasureTheory.Lp ℂ r IspMinimal.μΩ),
          IsClosed (M : Set (MeasureTheory.Lp ℂ r IspMinimal.μΩ)) →
          (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤ := by
    rintro r _ rfl
    have : Fact ((1 : ℝ) < 2) := ⟨by norm_num⟩
    exact IspMinimal.exists_no_invariant_subspace 2
  exact h 2 h2_eq.symm

private theorem L2Ω_separable : TopologicalSpace.SeparableSpace L2Ω := by
  have h : ∀ (r : ENNReal) [Fact (1 ≤ r)], r = ENNReal.ofReal 2 →
      TopologicalSpace.SeparableSpace (MeasureTheory.Lp ℂ r IspMinimal.μΩ) := by
    rintro r _ rfl
    have : Fact ((1 : ℝ) < 2) := ⟨by norm_num⟩
    exact IspMinimal.LpSpace_separable 2
  exact h 2 h2_eq.symm

private theorem L2Ω_not_finiteDimensional : ¬ FiniteDimensional ℂ L2Ω := by
  have h : ∀ (r : ENNReal) [Fact (1 ≤ r)], r = ENNReal.ofReal 2 →
      ¬ FiniteDimensional ℂ (MeasureTheory.Lp ℂ r IspMinimal.μΩ) := by
    rintro r _ rfl
    have : Fact ((1 : ℝ) < 2) := ⟨by norm_num⟩
    exact IspMinimal.LpSpace_not_finiteDimensional 2
  exact h 2 h2_eq.symm

/-- The existential Hilbert space form. -/
theorem hilbert_space_form : HilbertSpaceForm :=
  ⟨L2Ω, inferInstance, inferInstance, inferInstance,
    L2Ω_separable, L2Ω_not_finiteDimensional, L2Ω_no_inv⟩

/-- The invariant subspace problem, as posed in `Statement.ISP`, has a negative answer. -/
theorem not_ISP : ¬ ISP := by
  intro h
  obtain ⟨T, -, -, hT⟩ := L2Ω_no_inv
  have := L2Ω_separable
  obtain ⟨M, h1, h2, h3, h4⟩ := h L2Ω L2Ω_not_finiteDimensional T
  rcases hT M h1 h4 with h | h
  · exact h2 h
  · exact h3 h

/-- Reindex `ℓ²(ι, ℂ)` along `eι : ι ≃ ℕ` without unfolding `Statement.L2` during `whnf`. -/
private noncomputable def reindexLp {ι : Type*} (eι : ι ≃ ℕ) :
    lp (fun _ : ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  let h2pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  { toLinearEquiv :=
      { toFun := fun f =>
          ⟨fun n => f (eι.symm n),
            (memℓp_gen_iff h2pos).mpr
              (eι.symm.summable_iff.mpr ((memℓp_gen_iff h2pos).mp (lp.memℓp f)))⟩
        invFun := fun f =>
          ⟨fun i => f (eι i),
            (memℓp_gen_iff h2pos).mpr
              (eι.summable_iff.mpr ((memℓp_gen_iff h2pos).mp (lp.memℓp f)))⟩
        map_add' := fun _ _ => by ext n; rfl
        map_smul' := fun _ _ => by ext n; rfl
        left_inv := fun f => by ext i; simp
        right_inv := fun f => by ext n; simp }
    norm_map' := fun f => by
      dsimp only [LinearEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [lp.norm_eq_tsum_rpow h2pos, lp.norm_eq_tsum_rpow h2pos]
      congr 1
      exact eι.symm.tsum_eq (fun i => ‖f i‖ ^ (2 : ENNReal).toReal) }

/-- Theorem 1.1, on `ℓ²(ℕ, ℂ)`, via a Hilbert basis isomorphism `L²(μΩ) ≃ₗᵢ ℓ²(ℕ, ℂ)`. -/
theorem onL2 : OnL2 := by
  have := L2Ω_separable
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ L2Ω
  have : Countable ι := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense L2Ω
    have hdist : ∀ i j : ι, i ≠ j → 1 < dist (b i) (b j) := fun i j hij => by
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.2 hij, map_zero, mul_zero, sub_zero,
          b.orthonormal.1 i, b.orthonormal.1 j]
        norm_num
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (b i - b j)]
    have hpick : ∀ i : ι, ∃ d : D, dist (b i) d < 1 / 2 := fun i => by
      obtain ⟨d, hd_ball, hd_D⟩ :=
        hDd.inter_open_nonempty (Metric.ball (b i) (1 / 2)) Metric.isOpen_ball
          ⟨b i, Metric.mem_ball_self (by norm_num)⟩
      exact ⟨⟨d, hd_D⟩, by simpa [Metric.mem_ball, dist_comm] using hd_ball⟩
    choose f hf using hpick
    have hinj : Function.Injective f := fun i j hij => by
      by_contra hne
      have h1 := hdist i j hne
      have h2 := dist_triangle (b i) (f i) (b j)
      have h3 : dist (b i) (f i) < 1 / 2 := hf i
      have h4 : dist (f i : L2Ω) (b j) < 1 / 2 := by rw [hij, dist_comm]; exact hf j
      linarith
    have : Countable D := hDc.to_subtype
    exact hinj.countable
  have : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    have hcl : IsClosed (Submodule.span ℂ (Set.range b) : Set L2Ω) :=
      Submodule.closed_of_finiteDimensional _
    have htop : Submodule.span ℂ (Set.range b) = ⊤ := by
      have h1 : (Submodule.span ℂ (Set.range b) : Set L2Ω) = Set.univ := by
        rw [← hcl.closure_eq]
        exact congrArg SetLike.coe b.dense_span
      exact SetLike.coe_injective h1
    exact L2Ω_not_finiteDimensional
      (((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv).finiteDimensional)
  let eι : ι ≃ ℕ := Nonempty.some (Cardinal.eq.mp (by
    rw [Cardinal.mk_nat]
    exact le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk ι)))
  let e : L2Ω ≃ₗᵢ[ℂ] L2 := b.repr.trans (reindexLp eι)
  obtain ⟨T, hTnorm, hTqn, hT⟩ := L2Ω_no_inv
  let E := e.toContinuousLinearEquiv.toContinuousLinearMap
  let Einv := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let S : L2 →L[ℂ] L2 := E ∘L T ∘L Einv
  have hconj_norm : ∀ A : L2Ω →L[ℂ] L2Ω, ‖E ∘L A ∘L Einv‖ ≤ ‖A‖ := fun A =>
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => by
      change ‖e (A (e.symm x))‖ ≤ ‖A‖ * ‖x‖
      rw [e.norm_map, ← e.symm.norm_map x]
      exact A.le_opNorm (e.symm x)
  have hS_pow : ∀ k : ℕ, S ^ k = E ∘L (T ^ k) ∘L Einv := fun k => by
    induction k with
    | zero => ext x; simp [E, Einv]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext x
      simp [S, E, Einv]
  have hS_norm : ‖S‖ ≤ 1 := (hconj_norm T).trans hTnorm
  have hS_qn : IsQuasinilpotent S := by
    refine squeeze_zero (fun k => Real.rpow_nonneg (norm_nonneg _) _) (fun k => ?_) hTqn
    rw [hS_pow k]
    exact Real.rpow_le_rpow (norm_nonneg _) (hconj_norm (T ^ k)) (by positivity)
  refine ⟨S, hS_norm, hS_qn, fun M hM hinv => ?_⟩
  let N : Submodule ℂ L2Ω := M.comap e.toLinearMap
  have hN_closed : IsClosed (N : Set L2Ω) := hM.preimage e.continuous
  have hN_inv : ∀ x ∈ N, T x ∈ N := fun x hx => by
    change e (T x) ∈ M
    rw [← e.symm_apply_apply x]
    exact hinv (e x) hx
  rcases hT N hN_closed hN_inv with hbot | htop
  · left
    ext y
    simp only [Submodule.mem_bot]
    constructor
    · intro hy
      have hmemN : e.symm y ∈ N := by
        change e (e.symm y) ∈ M
        rwa [e.apply_symm_apply]
      rw [hbot, Submodule.mem_bot] at hmemN
      calc y = e (e.symm y) := (e.apply_symm_apply y).symm
        _ = e 0 := by rw [hmemN]
        _ = 0 := map_zero e
    · rintro rfl; exact M.zero_mem
  · right
    ext y
    simp only [Submodule.mem_top, iff_true]
    have hmemN : e.symm y ∈ N := by rw [htop]; trivial
    change e (e.symm y) ∈ M at hmemN
    rwa [e.apply_symm_apply] at hmemN

private theorem L2Ω_equiv_L2 : Nonempty (L2Ω ≃ₗᵢ[ℂ] L2) := by
  have := L2Ω_separable
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ L2Ω
  have : Countable ι := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense L2Ω
    have hdist : ∀ i j : ι, i ≠ j → 1 < dist (b i) (b j) := fun i j hij => by
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.2 hij, map_zero, mul_zero, sub_zero,
          b.orthonormal.1 i, b.orthonormal.1 j]
        norm_num
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (b i - b j)]
    have hpick : ∀ i : ι, ∃ d : D, dist (b i) d < 1 / 2 := fun i => by
      obtain ⟨d, hd_ball, hd_D⟩ :=
        hDd.inter_open_nonempty (Metric.ball (b i) (1 / 2)) Metric.isOpen_ball
          ⟨b i, Metric.mem_ball_self (by norm_num)⟩
      exact ⟨⟨d, hd_D⟩, by simpa [Metric.mem_ball, dist_comm] using hd_ball⟩
    choose f hf using hpick
    have hinj : Function.Injective f := fun i j hij => by
      by_contra hne
      have h1 := hdist i j hne
      have h2 := dist_triangle (b i) (f i) (b j)
      have h3 : dist (b i) (f i) < 1 / 2 := hf i
      have h4 : dist (f i : L2Ω) (b j) < 1 / 2 := by rw [hij, dist_comm]; exact hf j
      linarith
    have : Countable D := hDc.to_subtype
    exact hinj.countable
  have : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    have hcl : IsClosed (Submodule.span ℂ (Set.range b) : Set L2Ω) :=
      Submodule.closed_of_finiteDimensional _
    have htop : Submodule.span ℂ (Set.range b) = ⊤ := by
      have h1 : (Submodule.span ℂ (Set.range b) : Set L2Ω) = Set.univ := by
        rw [← hcl.closure_eq]
        exact congrArg SetLike.coe b.dense_span
      exact SetLike.coe_injective h1
    exact L2Ω_not_finiteDimensional
      (((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv).finiteDimensional)
  obtain ⟨eι⟩ : Nonempty (ι ≃ ℕ) := Cardinal.eq.mp (by
    rw [Cardinal.mk_nat]
    exact le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk ι))
  have h2pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hmem : ∀ (f : lp (fun _ : ι => ℂ) 2), Memℓp (fun n => f (eι.symm n)) 2 := fun f => by
    rw [memℓp_gen_iff h2pos]
    exact eι.symm.summable_iff.mpr ((memℓp_gen_iff h2pos).mp f.2)
  have hmem_inv : ∀ (f : L2), Memℓp (fun i => f (eι i)) 2 := fun f => by
    rw [memℓp_gen_iff h2pos]
    exact (eι.summable_iff (f := fun n => ‖f n‖ ^ (2 : ENNReal).toReal)).mpr
      ((memℓp_gen_iff h2pos).mp f.2)
  let eLp : lp (fun _ : ι => ℂ) 2 ≃ₗᵢ[ℂ] L2 :=
    { toLinearEquiv :=
        { toFun := fun f => ⟨fun n => f (eι.symm n), hmem f⟩
          invFun := fun f => ⟨fun i => f (eι i), hmem_inv f⟩
          map_add' := fun _ _ => by ext n; rfl
          map_smul' := fun _ _ => by ext n; rfl
          left_inv := fun f => by ext i; simp
          right_inv := fun f => by ext n; simp }
      norm_map' := fun f => by
        change ‖(⟨fun n => f (eι.symm n), hmem f⟩ : L2)‖ = ‖f‖
        rw [lp.norm_eq_tsum_rpow h2pos, lp.norm_eq_tsum_rpow h2pos]
        congr 1
        exact eι.symm.tsum_eq (fun i => ‖f i‖ ^ (2 : ENNReal).toReal) }
  exact ⟨b.repr.trans eLp⟩

/-- Non-vacuity: `L^p(ℕ × [0, 1), ℂ)` is infinite-dimensional for `1 < p < ∞`. -/
theorem LpSpace_not_finiteDimensional (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ¬ FiniteDimensional ℂ (LpSpace p) :=
  have : Fact (1 < p) := ⟨hp⟩
  IspMinimal.LpSpace_not_finiteDimensional p

/-- `L^p(ℕ × [0, 1), ℂ)` is separable for `1 < p < ∞`. -/
theorem LpSpace_separable (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    TopologicalSpace.SeparableSpace (LpSpace p) :=
  have : Fact (1 < p) := ⟨hp⟩
  IspMinimal.LpSpace_separable p

/-- Non-vacuity: `ℓ²(ℕ, ℂ)` is infinite-dimensional. -/
theorem L2_not_finiteDimensional : ¬ FiniteDimensional ℂ L2 := by
  obtain ⟨e⟩ := L2Ω_equiv_L2
  intro h
  exact L2Ω_not_finiteDimensional e.symm.toLinearEquiv.finiteDimensional

/-- Falsifiability: the invariance predicate fails for the identity operator on `ℓ²(ℕ, ℂ)`. -/
theorem id_has_nontrivial_invariant :
    ¬ (∀ M : Submodule ℂ L2, IsClosed (M : Set L2) →
      (∀ x ∈ M, (ContinuousLinearMap.id ℂ L2) x ∈ M) → M = ⊥ ∨ M = ⊤) := by
  intro h
  let v : L2 := lp.single 2 (0 : ℕ) (1 : ℂ)
  let w : L2 := lp.single 2 (1 : ℕ) (1 : ℂ)
  let M : Submodule ℂ L2 := Submodule.span ℂ {v}
  have : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v)
  have hcl : IsClosed (M : Set L2) := Submodule.closed_of_finiteDimensional M
  rcases h M hcl (fun x hx => hx) with hbot | htop
  · have hv : v ∈ M := Submodule.subset_span (Set.mem_singleton v)
    rw [hbot, Submodule.mem_bot] at hv
    have h0 := congrArg (fun f : L2 => f 0) hv
    simp [v] at h0
  · have hw : w ∈ M := by rw [htop]; trivial
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, hc⟩ := hw
    have h1 := congrArg (fun f : L2 => f 1) hc
    simp [v, w] at h1

end Solution
