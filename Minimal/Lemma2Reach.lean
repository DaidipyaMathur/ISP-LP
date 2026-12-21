/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Modifications Copyright (c) 2026 Daidipya Mathur.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Minimal.Lemma2Setup

@[expose] public section

open Polynomial Module

noncomputable section

namespace IspMinimal

section Qual

variable {p : ℝ} [Fact (1 < p)] {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
  [FiniteDimensional ℂ K] {d : ℕ}

/-- Algebraic half of Reach: `v_0 ≠ 0`, `ζ` nonzero on the last slot ⇒ some `A ∈ S²ℂ[S]` has
`ζ (A v) ≠ 0`. -/
theorem qual_reach (T : K →L[ℂ] K) (q : ℕ) (hT0 : T ^ q = 0) (hq : 1 ≤ q) (hd : 2 * q ≤ d)
    (u : Fin (d + 1) → ℂ) (η ε : ℂ) (S : Pw p d K →L[ℂ] Pw p d K) (hB : IsBlock S (q * (d + 1)))
    (hpow : S ^ q = ε • yOp T u η) (ξ : Pw p d K) (ζ : StrongDual ℂ (Pw p d K))
    (hξ : ξ 0 ≠ 0) (hζ : ∃ b : K, ζ (sing p (Fin.last d) b) ≠ 0) :
    ∃ A ∈ Alg2 S, ζ (A ξ) ≠ 0 := by
  have : IsScalarTower ℂ (Pw p d K →L[ℂ] Pw p d K) (Pw p d K →L[ℂ] Pw p d K) :=
    ⟨fun _ _ _ => by ext v; simp⟩
  have : SMulCommClass ℂ (Pw p d K →L[ℂ] Pw p d K) (Pw p d K →L[ℂ] Pw p d K) :=
    ⟨fun _ _ _ => by ext v; simp⟩
  have hk : S ^ (q * q) = ε ^ q • yOp T u η ^ q := by
    rw [pow_mul, hpow, _root_.smul_pow]
  have hqd : 2 * (q * q) + 1 ≤ q * (d + 1) := by
    have := Nat.mul_le_mul_left q hd
    nlinarith
  obtain ⟨b, hb⟩ := hζ
  obtain ⟨A, hA, hAξ⟩ := hB.reach (q * q) hqd ξ
    (sing p (Fin.last d) b)
    (fun w hw => hξ (by
      rw [← hw, hk, _root_.smul_apply, PiLp.smul_apply,
        yOp_pow_apply_zero T q hT0, smul_zero]))
    (by rw [hk, _root_.smul_apply, yOp_pow_sing_last T q hT0, smul_zero])
  refine ⟨A, hA, ?_⟩
  rwa [hAξ]

end Qual

section Compact

private theorem rescale_phase {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T S : E →L[ℂ] E} (hS : S ∈ Alg2 T) {ξ : E} {η : StrongDual ℂ E} (hw : η (S ξ) ≠ 0) :
    ∃ S' ∈ I1 T, 0 < (η (S' ξ)).re := by
  set w := η (S ξ) with hwdef
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hS0 : 0 < ‖S‖ := by
    refine norm_pos_iff.2 ?_
    rintro rfl
    exact hw (by simp [hwdef])
  have hr : 0 < (‖w‖ * ‖S‖)⁻¹ := by positivity
  refine ⟨((((‖w‖ * ‖S‖)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) w) • S, ⟨smul_mem_Alg2 _ hS, ?_⟩, ?_⟩
  · rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg hr.le]
    apply le_of_eq
    field_simp
  · rw [_root_.smul_apply, map_smul, smul_eq_mul, ← hwdef, mul_assoc,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity

/-- Compactness half of Reach for a general finite-dimensional `E` and its dual `StrongDual ℂ E`. -/
theorem reach_of_qual {E F₁ F₂ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (T : E →L[ℂ] E) (Pm : E →L[ℂ] F₁) (Pp : StrongDual ℂ E →L[ℂ] F₂)
    (h : ∀ (ξ : E) (η : StrongDual ℂ E), Pm ξ ≠ 0 → Pp η ≠ 0 → ∃ S ∈ Alg2 T, η (S ξ) ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (ξ : E) (η : StrongDual ℂ E),
      ‖ξ‖ ≤ 2 → ‖η‖ ≤ 2 → 1 / 2 ≤ ‖Pm ξ‖ → 1 / 2 ≤ ‖Pp η‖ →
      ∃ S ∈ I1 T, μ ≤ (η (S ξ)).re := by
  have := FiniteDimensional.proper ℂ E
  have := FiniteDimensional.proper ℂ (StrongDual ℂ E)
  let A : Set (E × StrongDual ℂ E) :=
    (Metric.closedBall (0 : E) 2 ×ˢ Metric.closedBall (0 : StrongDual ℂ E) 2) ∩
    ({z | 1 / 2 ≤ ‖Pm z.1‖} ∩ {z | 1 / 2 ≤ ‖Pp z.2‖})
  have hA : IsCompact A := by
    refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)
  let U : ℕ → Set (E × StrongDual ℂ E) := fun n =>
    {z | ∃ S ∈ I1 T, 1 / ((n : ℝ) + 1) < (z.2 (S z.1)).re}
  have hUo : ∀ n, IsOpen (U n) := by
    intro n
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨S, hS, hz⟩
    refine ⟨{z | 1 / ((n : ℝ) + 1) < (z.2 (S z.1)).re}, fun y hy => ⟨S, hS, hy⟩, ?_, hz⟩
    have hcont : Continuous (fun z : E × StrongDual ℂ E => (z.2 (S z.1)).re) :=
      Complex.continuous_re.comp
        (isBoundedBilinearMap_apply.continuous.comp
          (continuous_snd.prodMk (S.continuous.comp continuous_fst)))
    exact isOpen_lt continuous_const hcont
  have hmono : Monotone U := by
    rintro m n hmn z ⟨S, hS, hz⟩
    exact ⟨S, hS, lt_of_le_of_lt (Nat.one_div_le_one_div hmn) hz⟩
  have hcov : A ⊆ ⋃ n, U n := by
    rintro z ⟨-, h1, h2⟩
    have h1' : Pm z.1 ≠ 0 := by
      intro h0
      simp only [Set.mem_ofPred_eq, h0, norm_zero] at h1
      linarith
    have h2' : Pp z.2 ≠ 0 := by
      intro h0
      have : (1 / 2 : ℝ) ≤ ‖Pp z.2‖ := h2
      rw [h0, norm_zero] at this
      linarith
    obtain ⟨S, hS, hw⟩ := h _ _ h1' h2'
    obtain ⟨S', hS', hpos⟩ := rescale_phase hS hw
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.2 ⟨n, S', hS', hn'⟩
  obtain ⟨n, hn⟩ := hA.elim_directed_cover U hUo hcov hmono.directed_le
  refine ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, fun ξ η hξ hη h1 h2 => ?_⟩
  obtain ⟨S, hS, hlt⟩ :=
    hn (show (ξ, η) ∈ A from ⟨⟨by simpa using hξ, by simpa using hη⟩, h1, h2⟩)
  exact ⟨S, hS, hlt.le⟩
