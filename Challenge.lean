/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Modifications Copyright (c) 2026 Daidipya Mathur.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib

@[expose] public section

/-! What is claimed: the definitions of `Statement.lean` and the theorems of `Solution.lean`,
with `sorry` in place of their proofs, for standalone checking and Comparator.
This file imports `Mathlib` alone. Nothing imports this file. -/

namespace Statement

/-- The concrete Banach space `L^p(ℕ × [0, 1), ℂ)`. -/
abbrev LpSpace (p : ℝ) : Type :=
  MeasureTheory.Lp ℂ (ENNReal.ofReal p)
    ((MeasureTheory.Measure.count : MeasureTheory.Measure ℕ).prod
      (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)))

/-- An operator `T` is quasinilpotent if its spectral radius is zero: `‖T^k‖^(1/k) → 0`. -/
def IsQuasinilpotent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E) : Prop :=
  Filter.Tendsto (fun k : ℕ => ‖T ^ k‖ ^ ((k : ℝ)⁻¹)) Filter.atTop (nhds 0)

/-- On `L^p(ℕ × [0, 1), ℂ)` there is a quasinilpotent bounded operator of norm at most `1`
whose only closed invariant subspaces are `⊥` and `⊤`. -/
def OnLp (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] : Prop :=
  ∃ T : LpSpace p →L[ℂ] LpSpace p, ‖T‖ ≤ 1 ∧ IsQuasinilpotent T ∧
    ∀ M : Submodule ℂ (LpSpace p),
      IsClosed (M : Set (LpSpace p)) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

/-- Full `L^p` theorem: `OnLp p` holds for every `1 < p < ∞`. -/
def AllLp : Prop :=
  ∀ (p : ℝ) (hp : 1 < p),
    have : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
    OnLp p

/-- The Hilbert space of square-summable complex sequences. -/
abbrev L2 : Type := ↥(lp (fun _ : ℕ => ℂ) 2)

/-- On `ℓ²(ℕ, ℂ)` there is a bounded operator whose only closed invariant subspaces
are `⊥` and `⊤`. -/
def OnL2 : Prop :=
  ∃ T : L2 →L[ℂ] L2, ‖T‖ ≤ 1 ∧ IsQuasinilpotent T ∧
    ∀ M : Submodule ℂ L2,
      IsClosed (M : Set L2) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

/-- The invariant subspace problem as usually posed: every bounded operator on every separable
infinite-dimensional complex Hilbert space has a closed invariant subspace other than `{0}` and the
whole space. -/
def ISP : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M

/-- Existential form: some separable infinite-dimensional complex Hilbert space carries such an operator. -/
def HilbertSpaceForm : Prop :=
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H ∧
      ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧ IsQuasinilpotent T ∧ ∀ M : Submodule ℂ H,
        IsClosed (M : Set H) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

end Statement

namespace Solution

open Statement

theorem allLp : AllLp := by
  sorry

theorem onL2 : OnL2 := by
  sorry

theorem not_ISP : ¬ ISP := by
  sorry

theorem hilbert_space_form : HilbertSpaceForm := by
  sorry

theorem LpSpace_not_finiteDimensional (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ¬ FiniteDimensional ℂ (LpSpace p) := by
  sorry

theorem LpSpace_separable (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    TopologicalSpace.SeparableSpace (LpSpace p) := by
  sorry

theorem L2_not_finiteDimensional : ¬ FiniteDimensional ℂ L2 := by
  sorry

theorem id_has_nontrivial_invariant :
    ¬ (∀ M : Submodule ℂ L2, IsClosed (M : Set L2) →
      (∀ x ∈ M, (ContinuousLinearMap.id ℂ L2) x ∈ M) → M = ⊥ ∨ M = ⊤) := by
  sorry

end Solution
