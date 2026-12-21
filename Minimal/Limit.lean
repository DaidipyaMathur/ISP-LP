/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Modifications Copyright (c) 2026 Daidipya Mathur.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Minimal.Tower

@[expose] public section

open Polynomial Module Filter Topology

noncomputable section

namespace IspMinimal

/-! ### Compatible embeddings with norm-1 retractions -/

section Embed

/-- Compatible isometric embeddings `J n : K n → X` with norm-1 retractions `R n : X → K n`
whose projections `P_n = J_n ∘ R_n` converge strongly on `X` and `X*`. -/
structure IsEmbed {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)] [∀ n, NormedSpace ℂ (K n)]
    (V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1))
    (Vdual : ∀ n, StrongDual ℂ (K n) →ₗᵢ[ℂ] StrongDual ℂ (K (n + 1)))
    (J : ∀ n, K n →ₗᵢ[ℂ] X) (R : ∀ n, X →L[ℂ] K n) : Prop where
  comp : ∀ n (v : K n), J (n + 1) (V n v) = J n v
  retract : ∀ n (v : K n), R n (J n v) = v
  norm_R : ∀ n, ‖R n‖ ≤ 1
  proj_comp : ∀ n (x : X), R n (J (n + 1) (R (n + 1) x)) = R n x
  comp_dual : ∀ n (β : StrongDual ℂ (K n)) (u : K (n + 1)),
    β (R n (J (n + 1) u)) = Vdual n β u
  dense : ∀ (x : X) (δ : ℝ), 0 < δ → ∃ N, ∀ n, N ≤ n → ∃ v : K n, ‖x - J n v‖ ≤ δ
  dense_dual : ∀ ζ : StrongDual ℂ X,
    Tendsto (fun n => ‖ζ - ζ.comp ((J n).toContinuousLinearMap ∘L R n)‖) atTop (𝓝 0)

end Embed

/-! ### Projections `P_n = J_n ∘ R_n` and their duals -/

section Proj

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The projection `P_n = J_n ∘ R_n : X → X`. -/
def proj (J : E →ₗᵢ[ℂ] X) (R : X →L[ℂ] E) : X →L[ℂ] X :=
  J.toContinuousLinearMap ∘L R

/-- The dual projection `P_n* : X* → X*`, `ζ ↦ ζ ∘ P_n`. -/
def projDual (J : E →ₗᵢ[ℂ] X) (R : X →L[ℂ] E) (ζ : StrongDual ℂ X) : StrongDual ℂ X :=
  ζ.comp (proj J R)

theorem norm_proj_eq (J : E →ₗᵢ[ℂ] X) (R : X →L[ℂ] E) (x : X) :
    ‖proj J R x‖ = ‖R x‖ := J.norm_map _

theorem norm_proj_le (J : E →ₗᵢ[ℂ] X) (R : X →L[ℂ] E) (hR : ‖R‖ ≤ 1) (x : X) :
    ‖proj J R x‖ ≤ ‖x‖ := by
  rw [norm_proj_eq]
  simpa using R.le_of_opNorm_le hR x

theorem norm_sub_proj_le (J : E →ₗᵢ[ℂ] X) (R : X →L[ℂ] E)
    (hret : ∀ v, R (J v) = v) (hR : ‖R‖ ≤ 1) (x : X) (u : E) :
    ‖x - proj J R x‖ ≤ 2 * ‖x - J u‖ := by
  have h : x - proj J R x = (x - J u) - proj J R (x - J u) := by
    simp only [map_sub, proj, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, hret]
    abel
  rw [h]
  have h1 := norm_sub_le (x - J u) (proj J R (x - J u))
  have h2 := norm_proj_le J R hR (x - J u)
  linarith

end Proj

/-! ### The limit operator -/

namespace Tower

variable (𝔗 : Tower) {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private theorem τ_tendsto : Tendsto (fun n => 𝔗.τ (n + 1)) atTop (𝓝 0) := by
  have hle : ∀ n, 𝔗.τ (n + 1) ≤ (1 / 2) ^ (n + 1) := fun n => 𝔗.τ_le_pow (n + 1)
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
  exact squeeze_zero (fun n => (𝔗.τ_pos _).le) hle hlim

omit [CompleteSpace X] in
private theorem exists_up' (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] X) (R : ∀ n, X →L[ℂ] 𝔗.K n)
    (hJ : IsEmbed 𝔗.V 𝔗.Vdual J R) (n : ℕ) (v : 𝔗.K n) (m : ℕ) (hm : n ≤ m) :
    ∃ w : 𝔗.K m, J m w = J n v ∧
      ‖J m (𝔗.T m w) - J n (𝔗.T n v)‖ ≤ (2 * 𝔗.τ (n + 1) - 2 * 𝔗.τ (m + 1)) * ‖v‖ := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨v, rfl, by simp⟩
  | succ m hm ih =>
    obtain ⟨w, hw, hb⟩ := ih
    refine ⟨𝔗.V m w, by rw [hJ.comp, hw], ?_⟩
    have hnorm : ‖w‖ = ‖v‖ := by
      rw [← (J m).norm_map w, hw, (J n).norm_map]
    have h1 : ‖J (m + 1) (𝔗.T (m + 1) (𝔗.V m w)) - J m (𝔗.T m w)‖ ≤ 𝔗.τ (m + 1) * ‖v‖ := by
      rw [← hJ.comp m (𝔗.T m w), ← map_sub, LinearIsometry.norm_map, ← hnorm]
      exact 𝔗.inter m w
    have h2 := norm_sub_le_norm_sub_add_norm_sub (J (m + 1) (𝔗.T (m + 1) (𝔗.V m w)))
      (J m (𝔗.T m w)) (J n (𝔗.T n v))
    have h3 : 2 * 𝔗.τ (m + 1 + 1) * ‖v‖ ≤ 𝔗.τ (m + 1) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (by linarith [𝔗.τ_half (m + 1)]) (norm_nonneg v)
    linarith

omit [CompleteSpace X] in
private theorem exists_compress (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] X) (R : ∀ n, X →L[ℂ] 𝔗.K n)
    (hJ : IsEmbed 𝔗.V 𝔗.Vdual J R) (n : ℕ) :
    ∃ A : X →L[ℂ] X, (∀ x, ‖A x‖ ≤ ‖x‖) ∧ ∀ v, A (J n v) = J n (𝔗.T n v) := by
  refine ⟨(J n).toContinuousLinearMap ∘L 𝔗.T n ∘L R n, ?_, ?_⟩
  · intro x
    have h3 := (𝔗.T n).le_of_opNorm_le (𝔗.norm_T_le_one n) (R n x)
    have h2 := (R n).le_of_opNorm_le (hJ.norm_R n) x
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map]
    linarith
  · intro v
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      hJ.retract]

theorem exists_limit_op (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] X) (R : ∀ n, X →L[ℂ] 𝔗.K n)
    (hJ : IsEmbed 𝔗.V 𝔗.Vdual J R) :
    ∃ T : X →L[ℂ] X, ‖T‖ ≤ 1 ∧
      ∀ n (v : 𝔗.K n), ‖T (J n v) - J n (𝔗.T n v)‖ ≤ 2 * 𝔗.τ (n + 1) * ‖v‖ := by
  choose A hA hAJ using 𝔗.exists_compress J R hJ
  have key : ∀ n (v : 𝔗.K n) m, n ≤ m →
      ‖A m (J n v) - J n (𝔗.T n v)‖ ≤ 2 * 𝔗.τ (n + 1) * ‖v‖ := by
    intro n v m hm
    obtain ⟨w, hw, hb⟩ := 𝔗.exists_up' J R hJ n v m hm
    rw [← hw, hAJ]
    have : 0 ≤ 𝔗.τ (m + 1) * ‖v‖ := mul_nonneg (𝔗.τ_pos _).le (norm_nonneg v)
    linarith
  have hC : ∀ x, CauchySeq (fun m => A m x) := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := hJ.dense x (ε / 3) (by linarith)
    have hs : Tendsto (fun n => 2 * 𝔗.τ (n + 1) * (‖x‖ + ε / 3)) atTop (𝓝 0) := by
      simpa using (𝔗.τ_tendsto.const_mul 2).mul_const (‖x‖ + ε / 3)
    obtain ⟨n, hn1, hn2⟩ :=
      ((hs.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by linarith))).and
        (eventually_ge_atTop N)).exists
    obtain ⟨v, hv⟩ := hN n hn2
    refine ⟨n, fun m hm => ?_⟩
    have hvn : ‖v‖ ≤ ‖x‖ + ε / 3 := by
      rw [← (J n).norm_map v]
      have := norm_sub_norm_le (J n v) x
      rw [norm_sub_rev] at this
      linarith
    have h1 := key n v m hm
    have h2 := hA m (x - J n v)
    have h3 := hA n (x - J n v)
    have h4 : 2 * 𝔗.τ (n + 1) * ‖v‖ ≤ 2 * 𝔗.τ (n + 1) * (‖x‖ + ε / 3) :=
      mul_le_mul_of_nonneg_left hvn (by linarith [𝔗.τ_pos (n + 1)])
    have h5 : A m x - A n x =
        A m (x - J n v) + (A m (J n v) - J n (𝔗.T n v)) - A n (x - J n v) := by
      rw [map_sub, map_sub, hAJ]; abel
    rw [dist_eq_norm, h5]
    have h6 := norm_sub_le (A m (x - J n v) + (A m (J n v) - J n (𝔗.T n v))) (A n (x - J n v))
    have h7 := norm_add_le (A m (x - J n v)) (A m (J n v) - J n (𝔗.T n v))
    linarith
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hC x)
  let L : X →ₗ[ℂ] X :=
    { toFun := f
      map_add' := fun x y => by
        refine tendsto_nhds_unique (hf (x + y)) ?_
        simpa only [map_add] using (hf x).add (hf y)
      map_smul' := fun a x => by
        refine tendsto_nhds_unique (hf (a • x)) ?_
        simpa only [map_smul, RingHom.id_apply] using (hf x).const_smul a }
  have hL : ∀ x, ‖L x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul]
    exact le_of_tendsto' (hf x).norm (fun m => hA m x)
  refine ⟨L.mkContinuous 1 hL, L.mkContinuous_norm_le zero_le_one hL, fun n v => ?_⟩
  refine le_of_tendsto ((hf (J n v)).sub_const (J n (𝔗.T n v))).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm using key n v m hm

private theorem aeval_chain (f : ℂ[X]) (n m : ℕ) (hm : n ≤ m) :
    ‖aeval (𝔗.T m) f‖ ≤
      ‖aeval (𝔗.T n) f‖ + 2 * (ell f * 𝔗.τ (n + 1)) - 2 * (ell f * 𝔗.τ (m + 1)) := by
  induction m, hm using Nat.le_induction with
  | base => linarith
  | succ m hm ih =>
    have h1 := 𝔗.aeval_le m f
    have h2 : ell f * 𝔗.τ (m + 1 + 1) ≤ ell f * (𝔗.τ (m + 1) / 2) :=
      mul_le_mul_of_nonneg_left (𝔗.τ_half (m + 1)) (ell_nonneg f)
    linarith

structure IsLimit (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] X) (T : X →L[ℂ] X) : Prop where
  norm_le : ‖T‖ ≤ 1
  aeval_inter : ∀ n (f : ℂ[X]) (v : 𝔗.K n),
    ‖aeval T f (J n v) - J n (aeval (𝔗.T n) f v)‖ ≤ 2 * (ell f * 𝔗.τ (n + 1)) * ‖v‖
  aeval_norm : ∀ n (f : ℂ[X]), ‖aeval T f‖ ≤ ‖aeval (𝔗.T n) f‖ + 2 * (ell f * 𝔗.τ (n + 1))


omit [CompleteSpace X] in
theorem isLimit_of_inter (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] X) (R : ∀ n, X →L[ℂ] 𝔗.K n)
    (hJ : IsEmbed 𝔗.V 𝔗.Vdual J R) (T : X →L[ℂ] X) (hT : ‖T‖ ≤ 1)
    (hi : ∀ n (v : 𝔗.K n), ‖T (J n v) - J n (𝔗.T n v)‖ ≤ 2 * 𝔗.τ (n + 1) * ‖v‖) :
    𝔗.IsLimit J T := by
  have hinter : ∀ n (f : ℂ[X]) (v : 𝔗.K n),
      ‖aeval T f (J n v) - J n (aeval (𝔗.T n) f v)‖ ≤ 2 * (ell f * 𝔗.τ (n + 1)) * ‖v‖ := by
    intro n f v
    have h1 : ‖T ∘L (J n).toContinuousLinearMap - (J n).toContinuousLinearMap ∘L 𝔗.T n‖ ≤
        2 * 𝔗.τ (n + 1) :=
      ContinuousLinearMap.opNorm_le_bound _ (by linarith [𝔗.τ_pos (n + 1)]) (fun w => hi n w)
    have h2 := norm_aeval_intertwine T (𝔗.T n) (J n).toContinuousLinearMap hT
      (𝔗.norm_T_le_one n) f
    have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (ell_nonneg f))
    have h4 := ContinuousLinearMap.le_of_opNorm_le _ h3 v
    calc _ ≤ ell f * (2 * 𝔗.τ (n + 1)) * ‖v‖ := h4
      _ = _ := by ring
  refine ⟨hT, hinter, fun n f => ?_⟩
  set C := ‖aeval (𝔗.T n) f‖ + 2 * (ell f * 𝔗.τ (n + 1)) with hCdef
  have hC : 0 ≤ C := by
    have := mul_nonneg (ell_nonneg f) (𝔗.τ_pos (n + 1)).le
    have := norm_nonneg (aeval (𝔗.T n) f)
    linarith
  have hlev : ∀ m, n ≤ m → ∀ v : 𝔗.K m, ‖aeval T f (J m v)‖ ≤ C * ‖J m v‖ := by
    intro m hm v
    have h1 := hinter m f v
    have h2 := ContinuousLinearMap.le_of_opNorm_le _ (𝔗.aeval_chain f n m hm) v
    have h3 := norm_sub_norm_le (aeval T f (J m v)) (J m (aeval (𝔗.T m) f v))
    rw [LinearIsometry.norm_map] at h3 ⊢
    rw [← hCdef] at h2
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun x => ?_)
  have hclosed : IsClosed {x : X | ‖aeval T f x‖ ≤ C * ‖x‖} :=
    isClosed_le (aeval T f).continuous.norm (continuous_const.mul continuous_norm)
  have hx : x ∈ closure {x : X | ‖aeval T f x‖ ≤ C * ‖x‖} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hJ.dense x (ε / 2) (by linarith)
    obtain ⟨v, hv⟩ := hN (max N n) (le_max_left _ _)
    refine ⟨J _ v, hlev _ (le_max_right _ _) v, ?_⟩
    rw [dist_eq_norm]
    linarith
  rwa [hclosed.closure_eq] at hx

theorem exists_limit (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] X) (R : ∀ n, X →L[ℂ] 𝔗.K n)
    (hJ : IsEmbed 𝔗.V 𝔗.Vdual J R) :
    ∃ T : X →L[ℂ] X, 𝔗.IsLimit J T := by
  obtain ⟨T, hT, hi⟩ := 𝔗.exists_limit_op J R hJ
  exact ⟨T, 𝔗.isLimit_of_inter J R hJ T hT hi⟩

/-! ### The Limit step and the Theorem -/

omit [CompleteSpace X] in
theorem J_up (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] X) (R : ∀ n, X →L[ℂ] 𝔗.K n)
    (hJ : IsEmbed 𝔗.V 𝔗.Vdual J R) (n k : ℕ) (v : 𝔗.K n) :
    J (n + k) (𝔗.up n k v) = J n v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ]; exact (hJ.comp (n + k) _).trans ih

omit [CompleteSpace X] in
theorem R_J_up (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] X) (R : ∀ n, X →L[ℂ] 𝔗.K n)
    (hJ : IsEmbed 𝔗.V 𝔗.Vdual J R) (n k : ℕ) (v : 𝔗.K n) :
    R (n + k) (J n v) = 𝔗.up n k v := by
  rw [← 𝔗.J_up J R hJ n k v, hJ.retract]

omit [CompleteSpace X] in
theorem R_proj_ge (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] X) (R : ∀ n, X →L[ℂ] 𝔗.K n)
    (hJ : IsEmbed 𝔗.V 𝔗.Vdual J R) (b k : ℕ) (x : X) :
    R b (J (b + k) (R (b + k) x)) = R b x := by
  induction k generalizing x with
  | zero => exact hJ.retract b (R b x)
  | succ k ih =>
    rw [show b + (k + 1) = (b + k) + 1 by ring]
    rw [← ih (J (b + k + 1) (R (b + k + 1) x)), hJ.proj_comp (b + k) x, ih x]

omit [CompleteSpace X] in
theorem projDual_comp_J (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] X) (R : ∀ n, X →L[ℂ] 𝔗.K n)
    (hJ : IsEmbed 𝔗.V 𝔗.Vdual J R) (ζ : StrongDual ℂ X) (b k : ℕ) :
    (projDual (J b) (R b) ζ).comp (J (b + 1 + k)).toContinuousLinearMap =
      𝔗.upDual (b + 1) k (𝔗.Vdual b (ζ.comp (J b).toContinuousLinearMap)) := by
  induction k with
  | zero =>
    ext u
    exact hJ.comp_dual b (ζ.comp (J b).toContinuousLinearMap) u
  | succ k ih =>
    ext u
    have h1 : R b (J (b + 1 + (k + 1)) u) =
        R b (J (b + 1 + k) (R (b + 1 + k) (J (b + 1 + (k + 1)) u))) := by
      set x := J (b + 1 + (k + 1)) u
      have := (𝔗.R_proj_ge J R hJ b (1 + k) x).symm
      rwa [← add_assoc] at this
    change ζ (J b (R b (J (b + 1 + (k + 1)) u))) = _
    rw [h1]
    have h2 := DFunLike.congr_fun ih (R (b + 1 + k) (J (b + 1 + (k + 1)) u))
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h2
    change (projDual (J b) (R b) ζ) (J (b + 1 + k) (R (b + 1 + k) (J (b + 1 + (k + 1)) u))) = _
    rw [h2]
    exact hJ.comp_dual (b + 1 + k) _ u

omit [CompleteSpace X] in
theorem proj_tendsto (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] X) (R : ∀ n, X →L[ℂ] 𝔗.K n)
    (hJ : IsEmbed 𝔗.V 𝔗.Vdual J R) (x : X) :
    Tendsto (fun N => ‖x - proj (J N) (R N) x‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hJ.dense x (ε / 4) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, hv⟩ := hN n hn
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  have h1 := norm_sub_proj_le (J n) (R n) (hJ.retract n) (hJ.norm_R n) x v
  linarith

omit [CompleteSpace X] in
private theorem aeval_mem (T : X →L[ℂ] X) (M : Submodule ℂ X) (hinv : ∀ x ∈ M, T x ∈ M)
    (f : ℂ[X]) (x : X) (hx : x ∈ M) : aeval T f x ∈ M := by
  have hpow : ∀ j : ℕ, (T ^ j) x ∈ M := by
    intro j
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [pow_succ']
      exact hinv _ ih
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add]
    exact M.add_mem hf hg
  | monomial j a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact M.smul_mem a (hpow j)

omit [CompleteSpace X] in
private theorem exists_unit (M : Submodule ℂ X) (h : M ≠ ⊥) : ∃ x ∈ M, ‖x‖ = 1 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, M.smul_mem _ hx, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hpos).le,
    inv_mul_cancel₀ hpos.ne']

omit [CompleteSpace X] in
private theorem exists_unit_dual_vanishing (M : Submodule ℂ X) (hM : IsClosed (M : Set X))
    (htop : M ≠ ⊤) : ∃ ζ : StrongDual ℂ X, ‖ζ‖ = 1 ∧ ∀ x ∈ M, ζ x = 0 := by
  have : IsClosed (M : Set X) := hM
  obtain ⟨y, hy⟩ : ∃ y : X, y ∉ M := by
    by_contra h
    push Not at h
    exact htop (eq_top_iff.mpr fun x _ => h x)
  have hyq : (Submodule.Quotient.mk y : X ⧸ M) ≠ 0 := by
    rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
  obtain ⟨g, _, hgy⟩ :=
    exists_dual_vector ℂ (Submodule.Quotient.mk y : X ⧸ M) (norm_ne_zero_iff.mpr hyq)
  let qmap : X →L[ℂ] X ⧸ M := ⟨M.mkQ, continuous_quotient_mk'⟩
  have hqmap : ∀ x : X, qmap x = Submodule.Quotient.mk x := fun _ => rfl
  let ζ₀ : StrongDual ℂ X := g.comp qmap
  have hζ₀_ne : ζ₀ ≠ 0 := by
    intro h0
    have := DFunLike.congr_fun h0 y
    simp only [ζ₀, ContinuousLinearMap.comp_apply, hqmap, zero_apply] at this
    rw [hgy] at this
    exact norm_ne_zero_iff.mpr hyq (Complex.ofReal_eq_zero.mp this)
  have hpos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr hζ₀_ne
  refine ⟨((‖ζ₀‖⁻¹ : ℝ) : ℂ) • ζ₀, ?_, fun x hx => ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hpos).le,
      inv_mul_cancel₀ hpos.ne']
  · simp only [smul_apply, ζ₀, ContinuousLinearMap.comp_apply, hqmap,
      (Submodule.Quotient.mk_eq_zero M).mpr hx, map_zero, smul_zero]

omit [CompleteSpace X] in
/-- **Limit step** (Banach-space version), with `1 / 32` matching `Tower.fibers`. -/
theorem limit_step (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] X) (R : ∀ n, X →L[ℂ] 𝔗.K n)
    (hJ : IsEmbed 𝔗.V 𝔗.Vdual J R) (T : X →L[ℂ] X) (hT : 𝔗.IsLimit J T)
    (ξ : X) (ζ : StrongDual ℂ X) (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1)
    (horth : ∀ q : ℂ[X], ζ (aeval T q ξ) = 0) (b : ℕ)
    (hb1 : ‖ξ - proj (J b) (R b) ξ‖ ≤ 1 / 32)
    (hb2 : ‖ζ - projDual (J b) (R b) ζ‖ ≤ 1 / 32) (k : ℕ) :
    𝔗.μ (b + 1) / 4 ≤
      2 * (‖ξ - proj (J (b + 1 + k)) (R (b + 1 + k)) ξ‖ +
           ‖ζ - projDual (J (b + 1 + k)) (R (b + 1 + k)) ζ‖) := by
  have hR_le : ∀ n x, ‖R n x‖ ≤ ‖x‖ := fun n x => by
    simpa using (R n).le_of_opNorm_le (hJ.norm_R n) x
  let a0 : 𝔗.K b := R b ξ
  let b0 : StrongDual ℂ (𝔗.K b) := ζ.comp (J b).toContinuousLinearMap
  set N := b + 1 + k
  let v : 𝔗.K (N) := R (N) ξ
  let w : StrongDual ℂ (𝔗.K (N)) := ζ.comp (J (N)).toContinuousLinearMap
  have hcomp_le : ∀ n (φ : StrongDual ℂ X), ‖φ.comp (J n).toContinuousLinearMap‖ ≤ ‖φ‖ := by
    intro n φ
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
    simpa [(J n).norm_map] using φ.le_opNorm (J n u)
  have ha1 : ‖a0‖ ≤ 1 := (hR_le b ξ).trans hξ.le
  have hb1' : ‖b0‖ ≤ 1 := (hcomp_le b ζ).trans hζ.le
  have ha2 : 7 / 8 ≤ ‖a0‖ := by
    have := norm_sub_norm_le ξ (ξ - proj (J b) (R b) ξ)
    rw [sub_sub_cancel, norm_proj_eq, hξ] at this
    linarith
  have hb2' : 7 / 8 ≤ ‖b0‖ := by
    have hpd : ‖projDual (J b) (R b) ζ‖ ≤ ‖b0‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      exact (b0.le_opNorm (R b x)).trans
        (mul_le_mul_of_nonneg_left (hR_le b x) (norm_nonneg _))
    have := norm_sub_norm_le ζ (ζ - projDual (J b) (R b) ζ)
    rw [sub_sub_cancel, hζ] at this
    linarith
  have hv1 : ‖v‖ ≤ 1 := (hR_le _ ξ).trans hξ.le
  have hw1 : ‖w‖ ≤ 1 := (hcomp_le _ ζ).trans hζ.le
  have hup : R (b + 1 + k) (proj (J b) (R b) ξ) = 𝔗.up (b + 1) k (𝔗.V b a0) := by
    change R (b + 1 + k) (J b a0) = _
    rw [← hJ.comp b, 𝔗.R_J_up J R hJ (b + 1) k]
  have hva : ‖v - 𝔗.up (b + 1) k (𝔗.V b a0)‖ ≤ 1 / 32 := by
    rw [← hup, ← map_sub]
    exact (hR_le _ _).trans hb1
  have hwb : ‖w - 𝔗.upDual (b + 1) k (𝔗.Vdual b b0)‖ ≤ 1 / 32 := by
    rw [← 𝔗.projDual_comp_J J R hJ ζ b k, ← ContinuousLinearMap.sub_comp]
    exact (hcomp_le _ _).trans hb2
  -- Fibers & Splitting
  obtain ⟨A, hA, hC⟩ := 𝔗.fibers b k a0 b0 ha1 ha2 hb1' hb2' v w hva hwb
  obtain ⟨A', hA', hAC⟩ := 𝔗.splitting (b + 1) k A hA
  obtain ⟨f, hf, hfL⟩ := (Lconst_spec (𝔗.T (b + 1 + k))).2 A' hA'
  have hellq : ell (Polynomial.X ^ 2 * f) ≤ 2 * Lconst (𝔗.T (b + 1 + k)) :=
    (ell_X2_mul_le f).trans (by linarith)
  have hγ : 2 * (ell (Polynomial.X ^ 2 * f) * 𝔗.τ (b + 1 + k + 1)) ≤ 𝔗.gam (b + 1 + k + 1) := by
    rw [gam_succ]
    have h1 := mul_le_mul_of_nonneg_right hellq (𝔗.τ_pos (b + 1 + k + 1)).le
    have h2 : 0 ≤ Lconst (𝔗.T (b + 1 + k)) * 𝔗.τ (b + 1 + k + 1) :=
      mul_nonneg (by linarith [one_le_Lconst (𝔗.T (b + 1 + k))]) (𝔗.τ_pos _).le
    linarith
  have hγ1 := 𝔗.gam_le (b + 1 + k)
  have hqT : ‖aeval T (Polynomial.X ^ 2 * f)‖ ≤ 2 := by
    have h1 := hT.aeval_norm (b + 1 + k) (Polynomial.X ^ 2 * f)
    rw [← hf] at h1
    linarith [hA'.2]
  have hinter := hT.aeval_inter (b + 1 + k) (Polynomial.X ^ 2 * f) v
  rw [← hf] at hinter
  set Q := aeval T (Polynomial.X ^ 2 * f)
  have hid : ζ (Q ξ) =
      (ζ - projDual (J N) (R N) ζ) (Q ξ) +
      (projDual (J N) (R N) ζ) (Q (ξ - proj (J N) (R N) ξ)) +
      (projDual (J N) (R N) ζ) (Q (J N v) - J N (A' v)) +
      w ((A' - 𝔗.Cop (b + 1) k A) v) +
      w (𝔗.Cop (b + 1) k A v) := by
    have hpdA : (projDual (J N) (R N) ζ) (J N (A' v)) = w (A' v) := by
      simp only [projDual, proj, w, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, hJ.retract]
    simp only [ContinuousLinearMap.sub_apply, map_sub, hpdA]
    change ζ (Q ξ) = (ζ (Q ξ) - (projDual (J N) (R N) ζ) (Q ξ)) +
      ((projDual (J N) (R N) ζ) (Q ξ) - (projDual (J N) (R N) ζ) (Q (J N v))) +
      ((projDual (J N) (R N) ζ) (Q (J N v)) - w (A' v)) +
      (w (A' v) - w (𝔗.Cop (b + 1) k A v)) + w (𝔗.Cop (b + 1) k A v)
    ring
  have hpd_norm : ‖projDual (J N) (R N) ζ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    change ‖ζ (proj (J N) (R N) x)‖ ≤ 1 * ‖x‖
    have h1 := ζ.le_of_opNorm_le hζ.le (proj (J N) (R N) x)
    have h2 := norm_proj_le (J N) (R N) (hJ.norm_R N) x
    linarith
  have e1 : ‖(ζ - projDual (J N) (R N) ζ) (Q ξ)‖ ≤ ‖ζ - projDual (J N) (R N) ζ‖ * 2 := by
    refine ((ζ - projDual (J N) (R N) ζ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have := Q.le_of_opNorm_le hqT ξ
    rwa [hξ, mul_one] at this
  have e2 : ‖(projDual (J N) (R N) ζ) (Q (ξ - proj (J N) (R N) ξ))‖ ≤
      1 * (2 * ‖ξ - proj (J N) (R N) ξ‖) := by
    refine ((projDual (J N) (R N) ζ).le_of_opNorm_le hpd_norm _).trans ?_
    simp only [one_mul]
    exact Q.le_of_opNorm_le hqT _
  have e3 : ‖(projDual (J N) (R N) ζ) (Q (J N v) - J N (A' v))‖ ≤
      1 * (𝔗.gam (N + 1) * 1) := by
    refine ((projDual (J N) (R N) ζ).le_of_opNorm_le hpd_norm _).trans ?_
    simp only [one_mul]
    exact hinter.trans (mul_le_mul hγ hv1 (norm_nonneg _) (𝔗.gam_nonneg _))
  have e4 : ‖w ((A' - 𝔗.Cop (b + 1) k A) v)‖ ≤ 1 * (𝔗.rho (b + 1) k * 1) := by
    refine (w.le_of_opNorm_le hw1 _).trans ?_
    simp only [one_mul]
    exact ((A' - 𝔗.Cop (b + 1) k A).le_opNorm _).trans
      (mul_le_mul hAC hv1 (norm_nonneg _) ((norm_nonneg _).trans hAC))
  have hρ : 𝔗.rho (b + 1) k + 𝔗.gam (N + 1) ≤ 𝔗.μ (b + 1) / 4 := by
    have h := 𝔗.sum_gam_le (b + 1) (k + 1)
    rw [Finset.sum_range_succ, show b + 1 + 1 + k = N + 1 by omega] at h
    have : (0 : ℝ) < (1 / 2) ^ (k + 1 + 2) := by positivity
    rw [rho]
    nlinarith [𝔗.μ_pos (b + 1)]
  have h0 := horth (Polynomial.X ^ 2 * f)
  rw [hid] at h0
  have hre := congrArg Complex.re h0
  rw [Complex.zero_re, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re] at hre
  have r1 := Complex.abs_re_le_norm ((ζ - projDual (J N) (R N) ζ) (Q ξ))
  have r2 := Complex.abs_re_le_norm ((projDual (J N) (R N) ζ) (Q (ξ - proj (J N) (R N) ξ)))
  have r3 := Complex.abs_re_le_norm ((projDual (J N) (R N) ζ) (Q (J N v) - J N (A' v)))
  have r4 := Complex.abs_re_le_norm (w ((A' - 𝔗.Cop (b + 1) k A) v))
  rw [abs_le] at r1 r2 r3 r4
  linarith [r1.1, r2.1, r3.1, r4.1]

omit [CompleteSpace X] in
/-- **The Theorem, for any tower and any Banach space `X` admitting `IsEmbed`**. -/
theorem no_invariant_subspace (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] X) (R : ∀ n, X →L[ℂ] 𝔗.K n)
    (hJ : IsEmbed 𝔗.V 𝔗.Vdual J R) (T : X →L[ℂ] X) (hT : 𝔗.IsLimit J T)
    (M : Submodule ℂ X) (hM : IsClosed (M : Set X))
    (hinv : ∀ x ∈ M, T x ∈ M) : M = ⊥ ∨ M = ⊤ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hbot, htop⟩ := hcon
  obtain ⟨ξ, hξM, hξ⟩ := exists_unit M hbot
  obtain ⟨ζ, hζ, hζM⟩ := exists_unit_dual_vanishing M hM htop
  have hq : ∀ q : ℂ[X], ζ (aeval T q ξ) = 0 := fun q => hζM _ (aeval_mem T M hinv q ξ hξM)
  have h1 := 𝔗.proj_tendsto J R hJ ξ
  have h2 := hJ.dense_dual ζ
  obtain ⟨b, hb⟩ := ((h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))).and
    (h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)))).exists
  have hμ := 𝔗.μ_pos (b + 1)
  have hshift : Tendsto (fun k : ℕ => b + 1 + k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by omega⟩
  have h3 : Tendsto (fun k =>
      2 * (‖ξ - proj (J (b + 1 + k)) (R (b + 1 + k)) ξ‖ +
           ‖ζ - projDual (J (b + 1 + k)) (R (b + 1 + k)) ζ‖)) atTop (𝓝 0) := by
    have := ((h1.comp hshift).add (h2.comp hshift)).const_mul 2
    simpa [Function.comp_def, projDual, proj] using this
  have h4 := ge_of_tendsto' h3 fun k => 𝔗.limit_step J R hJ T hT ξ ζ hξ hζ hq b hb.1.le hb.2.le k
  linarith

omit [CompleteSpace X] in
theorem norm_pow_finrank_le (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] X) (T : X →L[ℂ] X) (hT : 𝔗.IsLimit J T)
    (n : ℕ) (hn : 1 ≤ finrank ℂ (𝔗.K n)) :
    ‖T ^ (finrank ℂ (𝔗.K n))‖ ≤ (1 / 2 : ℝ) ^ ((finrank ℂ (𝔗.K n)) ^ 2) := by
  set qn := finrank ℂ (𝔗.K n)
  have h1 := hT.aeval_norm n (Polynomial.X ^ qn)
  rw [map_pow, aeval_X, map_pow, aeval_X, 𝔗.T_nilp n, norm_zero, zero_add] at h1
  have hell : ell (Polynomial.X ^ qn : ℂ[X]) = (qn : ℝ) := by
    simp [ell]
  rw [hell] at h1
  have hτ := 𝔗.τ_quasinilp n
  have hqpos : (0 : ℝ) < 2 * (qn : ℝ) := by positivity
  rw [le_div_iff₀ hqpos] at hτ
  linarith

omit [CompleteSpace X] in
/-- **Quasinilpotency**: `‖T^k‖^(1/k) → 0` as `k → ∞`. -/
theorem quasinilpotent (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] X) (T : X →L[ℂ] X) (hT : 𝔗.IsLimit J T) :
    Tendsto (fun k : ℕ => ‖T ^ k‖ ^ ((k : ℝ)⁻¹)) atTop (𝓝 0) := by
  have hrank : ∀ n, n ≤ finrank ℂ (𝔗.K n) := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (𝔗.rank_lt n))
  have hTpow : ∀ j : ℕ, ‖T ^ j‖ ≤ 1 := by
    intro j
    induction j with
    | zero => exact ContinuousLinearMap.norm_id_le
    | succ j ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans (by nlinarith [hT.norm_le, norm_nonneg (T ^ j)])
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  set n := max N 1
  set qn := finrank ℂ (𝔗.K n)
  have hqn_ge_n : n ≤ qn := hrank n
  have hqn_pos : 1 ≤ qn := le_trans (le_max_right N 1) hqn_ge_n
  have hTq : ‖T ^ qn‖ ≤ (1 / 2 : ℝ) ^ (qn ^ 2) := 𝔗.norm_pow_finrank_le J T hT n hqn_pos
  refine ⟨qn, fun k hk => ?_⟩
  rw [dist_zero_right, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  set m := k / qn
  set r := k % qn
  have hm1 : 1 ≤ m := Nat.div_pos hk (by omega)
  have hkr : k = qn * m + r := (Nat.div_add_mod k qn).symm
  have hrlt : r < qn := Nat.mod_lt k (by omega)
  have hTk : ‖T ^ k‖ ≤ (1 / 2 : ℝ) ^ (qn ^ 2 * m) := by
    calc ‖T ^ k‖ = ‖(T ^ qn) ^ m * T ^ r‖ := by rw [hkr, pow_add, pow_mul]
      _ ≤ ‖(T ^ qn) ^ m‖ * ‖T ^ r‖ := norm_mul_le _ _
      _ ≤ ‖T ^ qn‖ ^ m * 1 :=
        mul_le_mul (norm_pow_le' _ (by omega)) (hTpow r) (norm_nonneg _)
          (pow_nonneg (norm_nonneg _) _)
      _ ≤ ((1 / 2 : ℝ) ^ (qn ^ 2)) ^ m * 1 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hTq m) zero_le_one
      _ = (1 / 2 : ℝ) ^ (qn ^ 2 * m) := by rw [mul_one, ← pow_mul]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : (n : ℝ) / 2 ≤ ((qn ^ 2 * m : ℕ) : ℝ) * (k : ℝ)⁻¹ := by
    rw [le_mul_inv_iff₀ hkpos]
    have h1 : (k : ℝ) ≤ 2 * (qn : ℝ) * (m : ℝ) := by
      have : k ≤ 2 * qn * m := by nlinarith
      exact_mod_cast this
    have h2 : (n : ℝ) ≤ (qn : ℝ) := by exact_mod_cast hqn_ge_n
    push_cast
    nlinarith
  calc ‖T ^ k‖ ^ ((k : ℝ)⁻¹)
      ≤ ((1 / 2 : ℝ) ^ (qn ^ 2 * m)) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (norm_nonneg _) hTk (inv_nonneg.mpr hkpos.le)
    _ = (1 / 2 : ℝ) ^ (((qn ^ 2 * m : ℕ) : ℝ) * (k : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    _ ≤ (1 / 2 : ℝ) ^ ((n : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
    _ = ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    _ < ε := by
        have := hN n (le_max_left N 1)
        rwa [dist_zero_right, Real.norm_of_nonneg (by positivity)] at this

end Tower

end IspMinimal
