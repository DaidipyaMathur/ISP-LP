/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Modifications Copyright (c) 2026 Daidipya Mathur.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Minimal.Construction
public import Minimal.Limit
public import Minimal.EmbedLp

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace IspMinimal

/-- Every `LpSpace p` (`1 < p`) carries a bounded operator with no nontrivial closed invariant
subspaces. -/
theorem exists_no_invariant_subspace (p : ℝ) [hp : Fact (1 < p)] :
    ∃ T : LpSpace p →L[ℂ] LpSpace p,
      ‖T‖ ≤ 1 ∧
      Filter.Tendsto (fun k : ℕ => ‖T ^ k‖ ^ ((k : ℝ)⁻¹)) Filter.atTop (nhds 0) ∧
      ∀ M : Submodule ℂ (LpSpace p),
        IsClosed (M : Set (LpSpace p)) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤ := by
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp.out
  let 𝔗 := tower p (Real.conjExponent p) hpq
  obtain ⟨J, R, hJ⟩ := exists_embed p (Real.conjExponent p) hpq
  obtain ⟨T, hT⟩ := 𝔗.exists_limit J R hJ
  exact ⟨T, hT.norm_le, 𝔗.quasinilpotent J T hT, 𝔗.no_invariant_subspace J R hJ T hT⟩

/-- `LpSpace p` is separable (countable union of finite-dimensional tower ranges is dense). -/
theorem LpSpace_separable (p : ℝ) [hp : Fact (1 < p)] :
    TopologicalSpace.SeparableSpace (LpSpace p) := by
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp.out
  let q := Real.conjExponent p
  have hsep_n : ∀ n, TopologicalSpace.IsSeparable (Set.range (J_tower p q hpq n)) := fun n => by
    let D := towerEmbedData p q hpq n
    let f : (D.ι → ℂ) → LpSpace p := fun v => J_cell p D.F (WithLp.toLp (ENNReal.ofReal p) v)
    have hcont : Continuous f :=
      (J_cell p D.F).continuous.comp (PiLp.continuous_toLp (ENNReal.ofReal p) _)
    have hrange : Set.range (J_tower p q hpq n) = Set.range f := by
      ext x
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨(D.e v).ofLp, rfl⟩
      · rintro ⟨v, rfl⟩
        refine ⟨D.e.symm (WithLp.toLp (ENNReal.ofReal p) v), ?_⟩
        change J_cell p D.F (D.e (D.e.symm (WithLp.toLp (ENNReal.ofReal p) v))) = _
        rw [LinearIsometryEquiv.apply_symm_apply]
    rw [hrange, ← Set.image_univ]
    exact (TopologicalSpace.isSeparable_univ_iff.mpr inferInstance).image hcont
  have hsep_union : TopologicalSpace.IsSeparable (⋃ n, Set.range (J_tower p q hpq n)) :=
    TopologicalSpace.isSeparable_iUnion.mpr hsep_n
  have hdense : Dense (⋃ n, Set.range (J_tower p q hpq n)) := by
    rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨N, hN⟩ := tower_dense p q hpq x (ε / 2) (half_pos hε)
    obtain ⟨v, hv⟩ := hN N le_rfl
    refine ⟨J_tower p q hpq N v, ?_, Set.mem_iUnion.mpr ⟨N, v, rfl⟩⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    linarith
  rw [← TopologicalSpace.isSeparable_univ_iff, ← hdense.closure_eq]
  exact hsep_union.closure

/-- `LpSpace p` is infinite-dimensional (the row indicators `cellInd p (Cell.fresh r)` are
linearly independent). -/
theorem LpSpace_not_finiteDimensional (p : ℝ) [hp : Fact (1 < p)] :
    ¬ FiniteDimensional ℂ (LpSpace p) := by
  intro hfin
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp.out
  let q := Real.conjExponent p
  have hli : LinearIndependent ℂ (fun r : ℕ => cellInd p (Cell.fresh r)) := by
    rw [linearIndependent_iff']
    intro s c hsum r hr
    have h0 := congrArg (cellAvg p q hpq (Cell.fresh r)) hsum
    rw [map_zero, map_sum, Finset.sum_eq_single r] at h0
    · simpa [map_smul, cellAvg_cellInd_self] using h0
    · intro k _ hkr
      rw [map_smul, cellAvg_cellInd_disjoint p q hpq
        (Cell.disjoint_of_ne_row (by simpa [Cell.fresh] using hkr.symm)), smul_zero]
    · intro h; exact (h hr).elim
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

/-- Existential form: there is a separable infinite-dimensional complex Banach space carrying a
bounded operator with no nontrivial closed invariant subspaces. -/
theorem «theorem» :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
      TopologicalSpace.SeparableSpace X ∧ ¬ FiniteDimensional ℂ X ∧
      ∃ T : X →L[ℂ] X, ∀ M : Submodule ℂ X,
        IsClosed (M : Set X) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤ := by
  have : Fact ((1 : ℝ) < 2) := ⟨by norm_num⟩
  obtain ⟨T, -, -, hT⟩ := exists_no_invariant_subspace 2
  exact ⟨LpSpace 2, inferInstance, inferInstance, inferInstance,
    LpSpace_separable 2, LpSpace_not_finiteDimensional 2, T, hT⟩

end IspMinimal

#print axioms IspMinimal.exists_no_invariant_subspace
#print axioms IspMinimal.theorem
