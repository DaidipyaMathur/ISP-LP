/-
Copyright (c) 2026 Daidipya Mathur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Minimal.Construction
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Minimal.Limit
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace IspMinimal

/-! ### Measure space `Ω = ℕ × [0, 1)` and `L^p(Ω)` -/

/-- The underlying space `ℕ × ℝ` carrying `count × (volume|_{[0,1)})`. -/
abbrev Ω : Type := ℕ × ℝ

/-- The product measure `count × (volume.restrict [0, 1))`. -/
def μΩ : Measure Ω :=
  Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1))

/-- The concrete Banach space `L^p(ℕ × [0, 1), ℂ)`. -/
abbrev LpSpace (p : ℝ) : Type :=
  Lp ℂ (ENNReal.ofReal p) μΩ

/-! ### Dyadic cells `{row} × [a, b)` -/

/-- A dyadic cell `{row} × [a, b)` inside `ℕ × [0, 1)`. -/
structure Cell where
  row : ℕ
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  hab : a < b
  hb : b ≤ 1

namespace Cell

/-- The measurable subset `{row} × [a, b)` of `Ω`. -/
def set (c : Cell) : Set Ω :=
  {c.row} ×ˢ Ico c.a c.b

/-- The length `b - a` of the cell. -/
def len (c : Cell) : ℝ := c.b - c.a

theorem len_pos (c : Cell) : 0 < c.len := sub_pos.mpr c.hab

theorem len_nonneg (c : Cell) : 0 ≤ c.len := c.len_pos.le

theorem measurableSet (c : Cell) : MeasurableSet c.set :=
  (MeasurableSet.singleton c.row).prod measurableSet_Ico

theorem measure_eq (c : Cell) : μΩ c.set = ENNReal.ofReal c.len := by
  have hsub : Ico c.a c.b ⊆ Ico (0 : ℝ) 1 :=
    Ico_subset_Ico c.ha c.hb
  rw [μΩ, set, Measure.prod_prod, Measure.count_singleton, one_mul,
    Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hsub,
    Real.volume_Ico, len]

theorem measure_ne_top (c : Cell) : μΩ c.set ≠ ⊤ := by
  rw [c.measure_eq]
  exact ENNReal.ofReal_ne_top

theorem measure_pos (c : Cell) : 0 < μΩ c.set := by
  rw [c.measure_eq]
  exact ENNReal.ofReal_pos.mpr c.len_pos

/-- Left half `{row} × [a, (a+b)/2)`. -/
def left (c : Cell) : Cell where
  row := c.row
  a := c.a
  b := (c.a + c.b) / 2
  ha := c.ha
  hab := by linarith [c.hab]
  hb := by linarith [c.hab, c.hb]

/-- Right half `{row} × [(a+b)/2, b)`. -/
def right (c : Cell) : Cell where
  row := c.row
  a := (c.a + c.b) / 2
  b := c.b
  ha := by linarith [c.ha, c.hab]
  hab := by linarith [c.hab]
  hb := c.hb

/-- Fresh full row `{k} × [0, 1)`. -/
def fresh (k : ℕ) : Cell where
  row := k
  a := 0
  b := 1
  ha := le_rfl
  hab := zero_lt_one
  hb := le_rfl

theorem left_len (c : Cell) : c.left.len = c.len / 2 := by
  simp only [left, len]; ring

theorem right_len (c : Cell) : c.right.len = c.len / 2 := by
  simp only [right, len]; ring

theorem fresh_len (k : ℕ) : (fresh k).len = 1 := by
  simp [fresh, len]

theorem left_union_right (c : Cell) : c.left.set ∪ c.right.set = c.set := by
  ext ⟨r, x⟩
  simp only [set, left, right, mem_union, mem_prod, mem_singleton_iff, mem_Ico]
  constructor
  · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
    · exact ⟨rfl, h1, by linarith [c.hab]⟩
    · exact ⟨rfl, by linarith [c.hab], h2⟩
  · rintro ⟨rfl, h1, h2⟩
    by_cases hx : x < (c.a + c.b) / 2
    · exact Or.inl ⟨rfl, h1, hx⟩
    · exact Or.inr ⟨rfl, not_lt.mp hx, h2⟩

theorem disjoint_left_right (c : Cell) : Disjoint c.left.set c.right.set := by
  rw [Set.disjoint_left]
  rintro ⟨r, x⟩ ⟨_, _, h1⟩ ⟨_, h2, _⟩
  dsimp only [left, right] at h1 h2
  linarith

theorem left_subset (c : Cell) : c.left.set ⊆ c.set := by
  rw [← c.left_union_right]; exact subset_union_left

theorem right_subset (c : Cell) : c.right.set ⊆ c.set := by
  rw [← c.left_union_right]; exact subset_union_right

theorem disjoint_of_ne_row {c₁ c₂ : Cell} (h : c₁.row ≠ c₂.row) :
    Disjoint c₁.set c₂.set := by
  rw [Set.disjoint_left]
  rintro ⟨r, x⟩ ⟨h1, _⟩ ⟨h2, _⟩
  simp only [mem_singleton_iff] at h1 h2
  exact h (h1.symm.trans h2)

end Cell

/-! ### Disjoint cell families and one step of bisection + fresh row allocation -/

/-- A finite family of pairwise disjoint cells using only rows `< nextRow`. -/
structure CellFamily (ι : Type) [Fintype ι] where
  cell : ι → Cell
  nextRow : ℕ
  row_lt : ∀ i, (cell i).row < nextRow
  disjoint : Pairwise fun i j => Disjoint (cell i).set (cell j).set

/-- Base family for `K 0 = ℂ`: a single cell `{0} × [0, 1)`. -/
def baseCellFamily : CellFamily Unit where
  cell := fun _ => Cell.fresh 0
  nextRow := 1
  row_lt := fun _ => zero_lt_one
  disjoint := fun _ _ h => (h rfl).elim

/-- One step of the cell tree: given a family for `K n` and `d ≥ 1`, produce a family for
`Pw p d (K n)` indexed by `Fin (d + 1) × ι`:
- slot `0` gets `left`,
- slot `Fin.last d` gets `right`,
- middle slots `1 .. d - 1` get fresh contiguous rows starting at `F.nextRow`. -/
def CellFamily.step {ι : Type} [Fintype ι] [DecidableEq ι] (F : CellFamily ι) (d : ℕ) (hd : 1 ≤ d) :
    CellFamily (Fin (d + 1) × ι) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let m : ℕ := Fintype.card ι
  refine
    { cell := fun ⟨t, i⟩ =>
        if t = 0 then (F.cell i).left
        else if t = Fin.last d then (F.cell i).right
        else Cell.fresh (F.nextRow + (t.val - 1) * m + (e i).val)
      nextRow := F.nextRow + (d - 1) * m
      row_lt := ?_
      disjoint := ?_ }
  · rintro ⟨t, i⟩
    dsimp only
    split_ifs with h0 hl
    · exact (F.row_lt i).trans_le (Nat.le_add_right _ _)
    · exact (F.row_lt i).trans_le (Nat.le_add_right _ _)
    · have ht1 : 1 ≤ t.val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
      have htd : t.val < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp t.isLt)
        (fun h => hl (Fin.ext h))
      have hle : (t.val - 1) * m + (e i).val < (d - 1) * m := by
        have h1 : t.val - 1 + 1 ≤ d - 1 := by omega
        have h2 : (t.val - 1) * m + m ≤ (d - 1) * m := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right m h1
        have h3 : (e i).val < m := (e i).isLt
        omega
      dsimp only [Cell.fresh]
      omega
  · rintro ⟨t₁, i₁⟩ ⟨t₂, i₂⟩ hne
    have hzero_ne_last : (0 : Fin (d + 1)) ≠ Fin.last d := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    dsimp only
    split_ifs with h10 h20 h2l h1l h20' h2l' h20'' h2l''
    · -- both 0
      have hi : i₁ ≠ i₂ := fun hi => hne (by subst h10 h20 hi; rfl)
      exact (F.disjoint hi).mono (F.cell i₁).left_subset (F.cell i₂).left_subset
    · -- 0 and last
      by_cases hi : i₁ = i₂
      · subst hi; exact (F.cell i₁).disjoint_left_right
      · exact (F.disjoint hi).mono (F.cell i₁).left_subset (F.cell i₂).right_subset
    · -- 0 and middle
      exact Cell.disjoint_of_ne_row (by
        have := F.row_lt i₁; dsimp only [Cell.left, Cell.fresh]; omega)
    · -- last and 0
      by_cases hi : i₁ = i₂
      · subst hi; exact (F.cell i₁).disjoint_left_right.symm
      · exact (F.disjoint hi).mono (F.cell i₁).right_subset (F.cell i₂).left_subset
    · -- both last
      have hi : i₁ ≠ i₂ := fun hi => hne (by subst h1l h2l' hi; rfl)
      exact (F.disjoint hi).mono (F.cell i₁).right_subset (F.cell i₂).right_subset
    · -- last and middle
      exact Cell.disjoint_of_ne_row (by
        have := F.row_lt i₁; dsimp only [Cell.right, Cell.fresh]; omega)
    · -- middle and 0
      exact Cell.disjoint_of_ne_row (by
        have := F.row_lt i₂; dsimp only [Cell.left, Cell.fresh]; omega)
    · -- middle and last
      exact Cell.disjoint_of_ne_row (by
        have := F.row_lt i₂; dsimp only [Cell.right, Cell.fresh]; omega)
    · -- both middle
      refine Cell.disjoint_of_ne_row ?_
      dsimp only [Cell.fresh]
      intro heq
      have h1 : (t₁.val - 1) * m + (e i₁).val = (t₂.val - 1) * m + (e i₂).val := by omega
      have hdiv := congrArg (· / m) h1
      have hmod := congrArg (· % m) h1
      have hm : 0 < m := Fin.pos (e i₁)
      have ht1 : 1 ≤ t₁.val := Nat.pos_of_ne_zero (fun h => h10 (Fin.ext h))
      have ht2 : 1 ≤ t₂.val := Nat.pos_of_ne_zero (fun h => h20'' (Fin.ext h))
      have h1 : (t₁.val - 1) * m + (e i₁).val = (t₂.val - 1) * m + (e i₂).val := by omega
      have ht_val : t₁.val = t₂.val := by
        by_contra hne_t
        rcases lt_or_gt_of_ne hne_t with hlt | hgt
        · have : (t₁.val - 1 + 1) * m ≤ (t₂.val - 1) * m :=
            Nat.mul_le_mul_right m (by omega)
          have := (e i₁).isLt
          nlinarith
        · have : (t₂.val - 1 + 1) * m ≤ (t₁.val - 1) * m :=
            Nat.mul_le_mul_right m (by omega)
          have := (e i₂).isLt
          nlinarith
      have ht : t₁ = t₂ := Fin.ext ht_val
      have hi : i₁ = i₂ := e.injective (Fin.ext (by rw [ht_val] at h1; omega))
      exact hne (by subst ht hi; rfl)

/-! ### Stage 2: Single-cell indicators `ϕ_c` and averaging functionals `ψ_c` -/

section SingleCell

variable (p q : ℝ) [hp : Fact (1 < p)]

private theorem hp_one_le : (1 : ENNReal) ≤ ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hp.out.le

private theorem hp_ne_zero : ENNReal.ofReal p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (by linarith [hp.out])).ne'

private theorem hp_ne_top : ENNReal.ofReal p ≠ ⊤ :=
  ENNReal.ofReal_ne_top

private theorem hp_toReal : (ENNReal.ofReal p).toReal = p :=
  ENNReal.toReal_ofReal (by linarith [hp.out])

/-- Normalized indicator `ϕ_c = len(c)^(-1/p) · 1_{c.set}` in `L^p(Ω)`. -/
def cellInd (c : Cell) : LpSpace p :=
  indicatorConstLp (ENNReal.ofReal p) c.measurableSet c.measure_ne_top
    (((c.len ^ (-1 / p) : ℝ) : ℂ))

theorem norm_cellInd (c : Cell) : ‖cellInd p c‖ = 1 := by
  rw [cellInd, norm_indicatorConstLp (hp_ne_zero p) (hp_ne_top p),
    Measure.real_def, c.measure_eq, ENNReal.toReal_ofReal c.len_nonneg, hp_toReal p,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg c.len_nonneg _),
    ← Real.rpow_add c.len_pos]
  convert Real.rpow_zero c.len
  ring

private theorem smul_indicatorConstLp' {s : Set Ω} (hs : MeasurableSet s) (hμs : μΩ s ≠ ⊤)
    (a c : ℂ) :
    a • indicatorConstLp (ENNReal.ofReal p) hs hμs c =
      indicatorConstLp (ENNReal.ofReal p) hs hμs (a * c) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul a (indicatorConstLp (ENNReal.ofReal p) hs hμs c),
    indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hs) (hμs := hμs) (c := c),
    indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hs) (hμs := hμs) (c := a * c)]
    with ω h1 h2 h3
  rw [h1, Pi.smul_apply, h2, h3, smul_eq_mul]
  by_cases hω : ω ∈ s <;> simp [hω]
/-- Bisection identity: `2^(-1/p) · (ϕ_{c.left} + ϕ_{c.right}) = ϕ_c`. -/
theorem cellInd_bisect (c : Cell) :
    ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : ℂ) • (cellInd p c.left + cellInd p c.right) = cellInd p c := by
  have hscale : (((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) * (c.len / 2) ^ (-1 / p) = c.len ^ (-1 / p) := by
    have h2 : (2 : ℝ) ^ (-1 / p) = ((2 : ℝ) ^ (1 / p))⁻¹ := by
      rw [show (-1 / p : ℝ) = -(1 / p) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.div_rpow c.len_nonneg (by norm_num : (0 : ℝ) ≤ 2), h2, div_inv_eq_mul]
    have hpos : (2 : ℝ) ^ (1 / p) ≠ 0 := by positivity
    field_simp
  have h1 : ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : ℂ) • cellInd p c.left =
      indicatorConstLp (ENNReal.ofReal p) c.left.measurableSet c.left.measure_ne_top
        (((c.len ^ (-1 / p) : ℝ) : ℂ)) := by
    rw [cellInd, smul_indicatorConstLp', ← Complex.ofReal_mul, c.left_len, hscale]
  have h2 : ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : ℂ) • cellInd p c.right =
      indicatorConstLp (ENNReal.ofReal p) c.right.measurableSet c.right.measure_ne_top
        (((c.len ^ (-1 / p) : ℝ) : ℂ)) := by
    rw [cellInd, smul_indicatorConstLp', ← Complex.ofReal_mul, c.right_len, hscale]
  rw [smul_add, h1, h2, ← indicatorConstLp_disjoint_union c.left.measurableSet
    c.right.measurableSet c.left.measure_ne_top c.right.measure_ne_top c.disjoint_left_right]
  simp only [c.left_union_right, cellInd]

/-- Every `f ∈ L^p(Ω)` is integrable on any cell `c` (since `μΩ c.set < ∞` and `1 ≤ p`). -/
theorem integrableOn_cell (c : Cell) (f : LpSpace p) :
    IntegrableOn f c.set μΩ := by
  have : IsFiniteMeasure (μΩ.restrict c.set) := isFiniteMeasure_restrict.mpr c.measure_ne_top
  exact ((Lp.memLp f).restrict c.set).integrable (hp_one_le p)

/-- Hölder bound on a single cell: `‖∫_{c} f‖ ≤ len(c)^(1/q) · (∫_{c} ‖f‖^p)^(1/p)`. -/
theorem norm_setIntegral_cell_le (hpq : p.HolderConjugate q) (c : Cell) (f : LpSpace p) :
    ‖∫ ω in c.set, f ω ∂μΩ‖ ≤
      c.len ^ (1 / q) * (∫ ω in c.set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) := by
  have hμ : Fact (μΩ c.set < ⊤) := ⟨c.measure_ne_top.lt_top⟩
  have hfin : IsFiniteMeasure (μΩ.restrict c.set) :=
    isFiniteMeasure_restrict.mpr c.measure_ne_top
  have h1 : ‖∫ ω in c.set, f ω ∂μΩ‖ ≤ ∫ ω in c.set, ‖f ω‖ ∂μΩ :=
    norm_integral_le_integral_norm _
  have hf_lp : MemLp (fun ω => ‖f ω‖) (ENNReal.ofReal p) (μΩ.restrict c.set) :=
    (Lp.memLp f).norm.restrict c.set
  have h1_lq : MemLp (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal q) (μΩ.restrict c.set) :=
    memLp_const 1
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun ω => norm_nonneg (f ω))
    (ae_of_all _ fun _ => zero_le_one) hf_lp h1_lq
  simp only [mul_one, Real.one_rpow, integral_const, Measure.real_def,
    Measure.restrict_apply_univ, smul_eq_mul, c.measure_eq,
    ENNReal.toReal_ofReal c.len_nonneg] at hholder
  rw [mul_comm] at hholder
  exact h1.trans hholder


/-- `∫ ‖f‖^p dμΩ = ‖f‖^p` for `f ∈ L^p(Ω)`. -/
theorem integral_norm_rpow_eq (f : LpSpace p) :
    ∫ ω, ‖f ω‖ ^ p ∂μΩ = ‖f‖ ^ p := by
  have hp0 : 0 < p := by linarith [hp.out]
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (hp_ne_zero p) (hp_ne_top p), hp_toReal p,
    ENNReal.toReal_rpow, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  have hm := ((Lp.memLp f).integrable_norm_rpow (hp_ne_zero p) (hp_ne_top p)).aestronglyMeasurable
  rw [hp_toReal p] at hm
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg _) _) hm]
  · congr 1
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm_eq_enorm]
  · exact Lp.aestronglyMeasurable f

/-- Cell averaging functional `ψ_c(f) = len(c)^(-1/q) · ∫_{c.set} f dμΩ`. -/
def cellAvg (hpq : p.HolderConjugate q) (c : Cell) : LpSpace p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => (((c.len ^ (-1 / q) : ℝ) : ℂ)) * ∫ ω in c.set, f ω ∂μΩ
      map_add' := fun f g => by
        have hfg : (fun ω => (f + g : LpSpace p) ω) =ᵐ[μΩ.restrict c.set]
            (fun ω => f ω + g ω) :=
          (Lp.coeFn_add f g).filter_mono ae_restrict_le
        rw [integral_congr_ae hfg,
          integral_add (integrableOn_cell p c f) (integrableOn_cell p c g), mul_add]
      map_smul' := fun a f => by
        have haf : (fun ω => (a • f : LpSpace p) ω) =ᵐ[μΩ.restrict c.set]
            (fun ω => a • f ω) :=
          (Lp.coeFn_smul a f).filter_mono ae_restrict_le
        rw [integral_congr_ae haf, integral_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul]
        ring }
    1
    (fun f => by
      change ‖(((c.len ^ (-1 / q) : ℝ) : ℂ)) * ∫ ω in c.set, f ω ∂μΩ‖ ≤ 1 * ‖f‖
      rw [one_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg c.len_nonneg _)]
      have h1 := norm_setIntegral_cell_le p q hpq c f
      have h2 : (∫ ω in c.set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) ≤ ‖f‖ := by
        have hle : ∫ ω in c.set, ‖f ω‖ ^ p ∂μΩ ≤ ∫ ω, ‖f ω‖ ^ p ∂μΩ := by
          have hint := (Lp.memLp f).integrable_norm_rpow (hp_ne_zero p) (hp_ne_top p)
          rw [hp_toReal p] at hint
          exact setIntegral_le_integral hint
            (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg _) _)
        have hrpow := Real.rpow_le_rpow
          (setIntegral_nonneg c.measurableSet fun ω _ => Real.rpow_nonneg (norm_nonneg _) _)
          hle (one_div_nonneg.mpr hpq.pos.le)
        have hnorm : (∫ ω, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) = ‖f‖ := by
          rw [integral_norm_rpow_eq p f, ← Real.rpow_mul (norm_nonneg _),
            mul_one_div_cancel hpq.pos.ne', Real.rpow_one]
        exact hrpow.trans_eq hnorm
      calc c.len ^ (-1 / q) * ‖∫ ω in c.set, f ω ∂μΩ‖
          ≤ c.len ^ (-1 / q) * (c.len ^ (1 / q) * (∫ ω in c.set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg c.len_nonneg _)
        _ = (c.len ^ (-1 / q) * c.len ^ (1 / q)) * (∫ ω in c.set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) := by ring
        _ = (∫ ω in c.set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) := by
            rw [← Real.rpow_add c.len_pos, show (-1 / q + 1 / q : ℝ) = 0 by ring,
              Real.rpow_zero, one_mul]
        _ ≤ ‖f‖ := h2)

/-- `ψ_c(ϕ_c) = 1`. -/
theorem cellAvg_cellInd_self (hpq : p.HolderConjugate q) (c : Cell) :
    cellAvg p q hpq c (cellInd p c) = 1 := by
  have hcoe : (fun ω => (cellInd p c) ω) =ᵐ[μΩ.restrict c.set]
      fun _ => (((c.len ^ (-1 / p) : ℝ) : ℂ)) := by
    filter_upwards [ae_restrict_of_ae
        (indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := c.measurableSet)
          (hμs := c.measure_ne_top) (c := (((c.len ^ (-1 / p) : ℝ) : ℂ)))),
      ae_restrict_mem c.measurableSet] with ω hω hmem
    change (indicatorConstLp (ENNReal.ofReal p) c.measurableSet c.measure_ne_top
      (((c.len ^ (-1 / p) : ℝ) : ℂ))) ω = _
    rw [hω, Set.indicator_of_mem hmem]
  change (((c.len ^ (-1 / q) : ℝ) : ℂ)) * ∫ ω in c.set, (cellInd p c) ω ∂μΩ = 1
  rw [integral_congr_ae hcoe, integral_const, Measure.real_def, Measure.restrict_apply_univ,
    c.measure_eq, ENNReal.toReal_ofReal c.len_nonneg, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  rw [← Complex.ofReal_one]
  congr 1
  have hexp : -1 / q + 1 + -1 / p = 0 := by
    have := hpq.inv_add_inv_eq_one
    simp only [neg_div, one_div]
    linarith
  calc c.len ^ (-1 / q) * c.len * c.len ^ (-1 / p)
      = c.len ^ (-1 / q + 1 + -1 / p) := by
        rw [Real.rpow_add c.len_pos, Real.rpow_add c.len_pos, Real.rpow_one]
    _ = 1 := by rw [hexp, Real.rpow_zero]

/-- `ψ_{c₁}(ϕ_{c₂}) = 0` when `c₁` and `c₂` are disjoint. -/
theorem cellAvg_cellInd_disjoint (hpq : p.HolderConjugate q) {c₁ c₂ : Cell}
    (hd : Disjoint c₁.set c₂.set) :
    cellAvg p q hpq c₁ (cellInd p c₂) = 0 := by
  have hcoe : (fun ω => (cellInd p c₂) ω) =ᵐ[μΩ.restrict c₁.set] fun _ => (0 : ℂ) := by
    filter_upwards [ae_restrict_of_ae
        (indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := c₂.measurableSet)
          (hμs := c₂.measure_ne_top) (c := (((c₂.len ^ (-1 / p) : ℝ) : ℂ)))),
      ae_restrict_mem c₁.measurableSet] with ω hω hmem
    change (indicatorConstLp (ENNReal.ofReal p) c₂.measurableSet c₂.measure_ne_top
      (((c₂.len ^ (-1 / p) : ℝ) : ℂ))) ω = 0
    rw [hω, Set.indicator_of_notMem (Set.disjoint_left.mp hd hmem)]
  change (((c₁.len ^ (-1 / q) : ℝ) : ℂ)) * ∫ ω in c₁.set, (cellInd p c₂) ω ∂μΩ = 0
  rw [integral_congr_ae hcoe, integral_zero, mul_zero]

/-- Dual bisection identity: `2^(-1/q) · (ψ_{c.left} + ψ_{c.right}) = ψ_c`. -/
theorem cellAvg_bisect (hpq : p.HolderConjugate q) (c : Cell) :
    ((((2 : ℝ) ^ (1 / q))⁻¹ : ℝ) : ℂ) • (cellAvg p q hpq c.left + cellAvg p q hpq c.right) =
      cellAvg p q hpq c := by
  ext f
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
  change ((((2 : ℝ) ^ (1 / q))⁻¹ : ℝ) : ℂ) *
      ((((c.left.len ^ (-1 / q) : ℝ) : ℂ)) * ∫ ω in c.left.set, f ω ∂μΩ +
       (((c.right.len ^ (-1 / q) : ℝ) : ℂ)) * ∫ ω in c.right.set, f ω ∂μΩ) =
    (((c.len ^ (-1 / q) : ℝ) : ℂ)) * ∫ ω in c.set, f ω ∂μΩ
  have hscale : (((2 : ℝ) ^ (1 / q))⁻¹ : ℝ) * (c.len / 2) ^ (-1 / q) = c.len ^ (-1 / q) := by
    have h2 : (2 : ℝ) ^ (-1 / q) = ((2 : ℝ) ^ (1 / q))⁻¹ := by
      rw [show (-1 / q : ℝ) = -(1 / q) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.div_rpow c.len_nonneg (by norm_num : (0 : ℝ) ≤ 2), h2, div_inv_eq_mul]
    have hpos : (2 : ℝ) ^ (1 / q) ≠ 0 := by positivity
    field_simp
  rw [c.left_len, c.right_len, ← mul_add, ← mul_assoc, ← Complex.ofReal_mul, hscale,
    ← setIntegral_union c.disjoint_left_right c.right.measurableSet
      (integrableOn_cell p c.left f) (integrableOn_cell p c.right f),
    c.left_union_right]

end SingleCell

/-! ### Stage 2b: Family-level isometry `J_cell` and norm-1 retraction `R_cell` -/

section FamilyMaps

variable (p q : ℝ) [hp : Fact (1 < p)]

/-- Norm of a disjoint sum of `cellInd`s equals the `ℓ^p` norm of the coefficients. -/
theorem norm_sum_cellInd {ι : Type} [Fintype ι] [DecidableEq ι] (F : CellFamily ι) (v : ι → ℂ) :
    ‖∑ i : ι, v i • cellInd p (F.cell i)‖ = (∑ i : ι, ‖v i‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith [hp.out]
  -- Prove `‖∑ v_i • ϕ_i‖^p = ∑ ‖v_i‖^p`, then take `1/p`-th power
  suffices h : ‖∑ i : ι, v i • cellInd p (F.cell i)‖ ^ p = ∑ i : ι, ‖v i‖ ^ p by
    rw [← h, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [← integral_norm_rpow_eq p]
  -- Pointwise a.e. equality: each `ω` lies in at most one `(F.cell i).set`
  have hsum_ae : (fun ω => (∑ i : ι, v i • cellInd p (F.cell i) : LpSpace p) ω) =ᵐ[μΩ]
      fun ω => ∑ i : ι, (F.cell i).set.indicator
        (fun _ => v i * (((F.cell i).len ^ (-1 / p) : ℝ) : ℂ)) ω := by
    have h1 : (fun ω => (∑ i : ι, v i • cellInd p (F.cell i) : LpSpace p) ω) =ᵐ[μΩ]
        fun ω => ∑ i : ι, (v i • cellInd p (F.cell i) : LpSpace p) ω := by
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal p) μΩ] with ω hω
        simpa using hω
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (v a • cellInd p (F.cell a))
          (∑ i ∈ s, v i • cellInd p (F.cell i)), ih] with ω hadd hih
        rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
    have h2 : ∀ i : ι, (fun ω => (v i • cellInd p (F.cell i) : LpSpace p) ω) =ᵐ[μΩ]
        fun ω => (F.cell i).set.indicator
          (fun _ => v i * (((F.cell i).len ^ (-1 / p) : ℝ) : ℂ)) ω := fun i => by
      filter_upwards [Lp.coeFn_smul (v i) (cellInd p (F.cell i)),
        indicatorConstLp_coeFn (p := ENNReal.ofReal p) (s := (F.cell i).set)
          (hs := (F.cell i).measurableSet) (hμs := (F.cell i).measure_ne_top)
          (c := (((F.cell i).len ^ (-1 / p) : ℝ) : ℂ))] with ω hsmul hind
      rw [hsmul, Pi.smul_apply, cellInd, hind, smul_eq_mul]
      by_cases hmem : ω ∈ (F.cell i).set
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem]
    filter_upwards [h1, ae_all_iff.mpr h2] with ω hω hall
    rw [hω]
    exact Finset.sum_congr rfl fun i _ => hall i
  have hpow_ae : (fun ω => ‖(∑ i : ι, v i • cellInd p (F.cell i) : LpSpace p) ω‖ ^ p) =ᵐ[μΩ]
      fun ω => ∑ i : ι, (F.cell i).set.indicator
        (fun _ => ‖v i‖ ^ p * (F.cell i).len⁻¹) ω := by
    filter_upwards [hsum_ae] with ω hω
    rw [hω]
    by_cases hex : ∃ i, ω ∈ (F.cell i).set
    · obtain ⟨i₀, hi₀⟩ := hex
      have hother : ∀ j ≠ i₀, ω ∉ (F.cell j).set := fun j hj =>
        Set.disjoint_left.mp (F.disjoint hj.symm) hi₀
      rw [Finset.sum_eq_single i₀ (fun j _ hj => Set.indicator_of_notMem (hother j hj) _)
            (fun h => (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single i₀ (fun j _ hj => Set.indicator_of_notMem (hother j hj) _)
            (fun h => (h (Finset.mem_univ _)).elim),
          Set.indicator_of_mem hi₀, Set.indicator_of_mem hi₀,
          norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (F.cell i₀).len_nonneg _),
          Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg (F.cell i₀).len_nonneg _),
          ← Real.rpow_mul (F.cell i₀).len_nonneg,
          show (-1 / p) * p = -1 by field_simp, Real.rpow_neg_one]
    · push Not at hex
      simp [Set.indicator_of_notMem (hex _), Real.zero_rpow hp0.ne']
  rw [integral_congr_ae hpow_ae, integral_finset_sum _ fun i _ =>
    (integrableOn_const (hs := (F.cell i).measure_ne_top)).integrable_indicator
      (F.cell i).measurableSet]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (F.cell i).measurableSet, integral_const,
    Measure.real_def, Measure.restrict_apply_univ, (F.cell i).measure_eq,
    ENNReal.toReal_ofReal (F.cell i).len_nonneg, smul_eq_mul,
    mul_comm ((F.cell i).len), mul_assoc, inv_mul_cancel₀ (F.cell i).len_pos.ne', mul_one]

/-- The isometric embedding `J_cell F : ℓ^p(ι) →ₗᵢ[ℂ] L^p(Ω)` sending `e_i ↦ ϕ_{F.cell i}`. -/
def J_cell {ι : Type} [Fintype ι] [DecidableEq ι] (F : CellFamily ι) :
    WithLp (ENNReal.ofReal p) (ι → ℂ) →ₗᵢ[ℂ] LpSpace p where
  toLinearMap :=
    { toFun := fun v => ∑ i : ι, v.ofLp i • cellInd p (F.cell i)
      map_add' := fun u v => by
        simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
          Finset.smul_sum, RingHom.id_apply] }
  norm_map' := fun v => by
    change ‖∑ i : ι, v.ofLp i • cellInd p (F.cell i)‖ = ‖v‖
    rw [norm_sum_cellInd p F v.ofLp,
      PiLp.norm_eq_sum (by rw [hp_toReal p]; linarith [hp.out]), hp_toReal p]

/-- The norm-1 retraction `R_cell F : L^p(Ω) →L[ℂ] ℓ^p(ι)` sending `f ↦ (ψ_{F.cell i}(f))_i`. -/
def R_cell (hpq : p.HolderConjugate q) {ι : Type} [Fintype ι] [DecidableEq ι] (F : CellFamily ι) :
    LpSpace p →L[ℂ] WithLp (ENNReal.ofReal p) (ι → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => WithLp.toLp (ENNReal.ofReal p) (fun i => cellAvg p q hpq (F.cell i) f)
      map_add' := fun f g => by ext i; simp [map_add]
      map_smul' := fun a f => by ext i; simp [map_smul] }
    1
    (fun f => by
      have hp0 : 0 < p := by linarith [hp.out]
      rw [one_mul, PiLp.norm_eq_sum (by rw [hp_toReal p]; exact hp0), hp_toReal p]
      have hterm : ∀ i : ι, ‖cellAvg p q hpq (F.cell i) f‖ ^ p ≤
          ∫ ω in (F.cell i).set, ‖f ω‖ ^ p ∂μΩ := fun i => by
        have h1 : ‖cellAvg p q hpq (F.cell i) f‖ ≤
            (∫ ω in (F.cell i).set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) := by
          change ‖(((F.cell i).len ^ (-1 / q) : ℝ) : ℂ) * ∫ ω in (F.cell i).set, f ω ∂μΩ‖ ≤ _
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (F.cell i).len_nonneg _)]
          calc (F.cell i).len ^ (-1 / q) * ‖∫ ω in (F.cell i).set, f ω ∂μΩ‖
              ≤ (F.cell i).len ^ (-1 / q) *
                  ((F.cell i).len ^ (1 / q) * (∫ ω in (F.cell i).set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p)) :=
                mul_le_mul_of_nonneg_left (norm_setIntegral_cell_le p q hpq (F.cell i) f)
                  (Real.rpow_nonneg (F.cell i).len_nonneg _)
            _ = ((F.cell i).len ^ (-1 / q) * (F.cell i).len ^ (1 / q)) *
                  (∫ ω in (F.cell i).set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) := by ring
            _ = (∫ ω in (F.cell i).set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) := by
                rw [← Real.rpow_add (F.cell i).len_pos, show (-1 / q + 1 / q : ℝ) = 0 by ring,
                  Real.rpow_zero, one_mul]
        have h2 := Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le
        rwa [← Real.rpow_mul (setIntegral_nonneg (F.cell i).measurableSet
            fun ω _ => Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_cancel hp0.ne', Real.rpow_one] at h2
      have hint : Integrable (fun ω => ‖f ω‖ ^ p) μΩ := by
        have h := (Lp.memLp f).integrable_norm_rpow (hp_ne_zero p) (hp_ne_top p)
        rwa [hp_toReal p] at h
      have hsum : ∑ i : ι, ‖cellAvg p q hpq (F.cell i) f‖ ^ p ≤ ‖f‖ ^ p := by
        calc ∑ i : ι, ‖cellAvg p q hpq (F.cell i) f‖ ^ p
            ≤ ∑ i : ι, ∫ ω in (F.cell i).set, ‖f ω‖ ^ p ∂μΩ :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = ∫ ω in ⋃ i : ι, (F.cell i).set, ‖f ω‖ ^ p ∂μΩ := by
              rw [← integral_biUnion_finset Finset.univ
                (fun i _ => (F.cell i).measurableSet)
                (fun i _ j _ hij => F.disjoint hij)
                (fun i _ => hint.integrableOn)]
              simp
          _ ≤ ∫ ω, ‖f ω‖ ^ p ∂μΩ :=
              setIntegral_le_integral hint
                (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg _) _)
          _ = ‖f‖ ^ p := integral_norm_rpow_eq p f
      have hr := Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
        hsum (one_div_nonneg.mpr hp0.le)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hr)

theorem R_cell_J_cell (hpq : p.HolderConjugate q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : CellFamily ι) (v : WithLp (ENNReal.ofReal p) (ι → ℂ)) :
    R_cell p q hpq F (J_cell p F v) = v := by
  ext i
  change cellAvg p q hpq (F.cell i) (∑ j : ι, v.ofLp j • cellInd p (F.cell j)) = v.ofLp i
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, cellAvg_cellInd_self, smul_eq_mul, mul_one]
  · intro j _ hji
    rw [map_smul, cellAvg_cellInd_disjoint p q hpq (F.disjoint hji.symm), smul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem norm_R_cell_le_one (hpq : p.HolderConjugate q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : CellFamily ι) : ‖R_cell p q hpq F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end FamilyMaps

/-! ### Stage 2c: One-step compatibility with `Pw`, `Vmap`, and `Wmap` -/

section StepCompat

variable (p q : ℝ) [hp : Fact (1 < p)]

/-- Canonical isometry `Pw p d (ℓ^p(ι)) ≃ₗᵢ ℓ^p(Fin (d + 1) × ι)`. -/
def pwEquiv (d : ℕ) {ι : Type} [Fintype ι] :
    Pw p d (WithLp (ENNReal.ofReal p) (ι → ℂ)) ≃ₗᵢ[ℂ]
      WithLp (ENNReal.ofReal p) (Fin (d + 1) × ι → ℂ) where
  toLinearEquiv :=
    { toFun := fun ξ => WithLp.toLp (ENNReal.ofReal p)
        fun (x : Fin (d + 1) × ι) => (ξ.ofLp x.1).ofLp x.2
      invFun := fun η => WithLp.toLp (ENNReal.ofReal p) fun t =>
        WithLp.toLp (ENNReal.ofReal p) fun i => η.ofLp (t, i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  norm_map' := fun ξ => by
    have hp0 : 0 < p := by linarith [hp.out]
    have hp0' : 0 < (ENNReal.ofReal p).toReal := by rw [hp_toReal p]; exact hp0
    change ‖WithLp.toLp (ENNReal.ofReal p)
        fun (x : Fin (d + 1) × ι) => (ξ.ofLp x.1).ofLp x.2‖ = ‖ξ‖
    rw [PiLp.norm_eq_sum hp0', PiLp.norm_eq_sum hp0', hp_toReal p]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [PiLp.norm_eq_sum hp0', hp_toReal p,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one]

/-- `J_cell (F.step d hd) (pwEquiv (Vmap v)) = J_cell F v`. -/
theorem J_cell_step_Vmap {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : CellFamily ι) (d : ℕ) (hd : 1 ≤ d)
    (v : WithLp (ENNReal.ofReal p) (ι → ℂ)) :
    J_cell p (F.step d hd) (pwEquiv p d (Vmap p d _ v)) = J_cell p F v := by
  have hzero_ne_last : (0 : Fin (d + 1)) ≠ Fin.last d := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  change ∑ x : Fin (d + 1) × ι,
      ((Vmap p d _ v).ofLp x.1).ofLp x.2 • cellInd p ((F.step d hd).cell x) =
    ∑ i : ι, v.ofLp i • cellInd p (F.cell i)
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum : ∑ t : Fin (d + 1),
      ((Vmap p d _ v).ofLp t).ofLp i • cellInd p ((F.step d hd).cell (t, i)) =
      ((Vmap p d _ v).ofLp 0).ofLp i • cellInd p (F.cell i).left +
      ((Vmap p d _ v).ofLp (Fin.last d)).ofLp i • cellInd p (F.cell i).right := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 1))),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨hzero_ne_last.symm, Finset.mem_univ (Fin.last d)⟩),
      ← add_assoc, Finset.sum_eq_zero, add_zero]
    · simp [CellFamily.step, hzero_ne_last.symm]
    · intro t ht
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
      simp [Vmap, sing, ht.1, ht.2, ht.1.symm, ht.2.symm]
  rw [hsum, Vmap_apply_zero, Vmap_apply_last]
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm _ (v.ofLp i), ← smul_smul, ← smul_smul, ← smul_add, ← smul_add]
    congr 1
    convert cellInd_bisect p (F.cell i) using 2
    simp [ipow2p, neg_div, Real.rpow_neg]
  all_goals exact hd

/-- `R_cell F (J_cell (F.step d hd) (pwEquiv u)) = 2^(-1/q) • (u 0 + u (Fin.last d))`. -/
theorem R_cell_J_cell_step (hpq : p.HolderConjugate q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : CellFamily ι) (d : ℕ) (hd : 1 ≤ d)
    (u : Pw p d (WithLp (ENNReal.ofReal p) (ι → ℂ))) :
    R_cell p q hpq F (J_cell p (F.step d hd) (pwEquiv p d u)) =
      ((((2 : ℝ) ^ (1 / q))⁻¹ : ℝ) : ℂ) • (u.ofLp 0 + u.ofLp (Fin.last d)) := by
  have hzero_ne_last : (0 : Fin (d + 1)) ≠ Fin.last d := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  ext i
  change cellAvg p q hpq (F.cell i) (J_cell p (F.step d hd) (pwEquiv p d u)) =
    ((((2 : ℝ) ^ (1 / q))⁻¹ : ℝ) : ℂ) * ((u.ofLp 0).ofLp i + (u.ofLp (Fin.last d)).ofLp i)
  rw [← cellAvg_bisect p q hpq (F.cell i)]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
  congr 1
  have hL : cellAvg p q hpq (F.cell i).left (J_cell p (F.step d hd) (pwEquiv p d u)) =
      (u.ofLp 0).ofLp i := by
    have hc : (F.step d hd).cell (0, i) = (F.cell i).left := by simp [CellFamily.step]
    rw [← hc]
    exact congrArg (fun v => v.ofLp (0, i))
      (R_cell_J_cell p q hpq (F.step d hd) (pwEquiv p d u))
  have hR : cellAvg p q hpq (F.cell i).right (J_cell p (F.step d hd) (pwEquiv p d u)) =
      (u.ofLp (Fin.last d)).ofLp i := by
    have hc : (F.step d hd).cell (Fin.last d, i) = (F.cell i).right := by
      simp [CellFamily.step, hzero_ne_last.symm]
    rw [← hc]
    exact congrArg (fun v => v.ofLp (Fin.last d, i))
      (R_cell_J_cell p q hpq (F.step d hd) (pwEquiv p d u))
  rw [hL, hR]

/-- `proj_comp` for one step: `R_cell F (J_cell (F.step d hd) (R_cell (F.step d hd) x)) = R_cell F x`. -/
theorem R_cell_J_cell_R_cell_step (hpq : p.HolderConjugate q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : CellFamily ι) (d : ℕ) (hd : 1 ≤ d) (x : LpSpace p) :
    R_cell p q hpq F (J_cell p (F.step d hd) (R_cell p q hpq (F.step d hd) x)) =
      R_cell p q hpq F x := by
  have hzero_ne_last : (0 : Fin (d + 1)) ≠ Fin.last d := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have h1 := R_cell_J_cell_step p q hpq F d hd
    ((pwEquiv p d).symm (R_cell p q hpq (F.step d hd) x))
  rw [LinearIsometryEquiv.apply_symm_apply] at h1
  rw [h1]
  ext i
  change ((((2 : ℝ) ^ (1 / q))⁻¹ : ℝ) : ℂ) *
      (cellAvg p q hpq ((F.step d hd).cell (0, i)) x +
       cellAvg p q hpq ((F.step d hd).cell (Fin.last d, i)) x) =
    cellAvg p q hpq (F.cell i) x
  have hc0 : (F.step d hd).cell (0, i) = (F.cell i).left := by simp [CellFamily.step]
  have hcl : (F.step d hd).cell (Fin.last d, i) = (F.cell i).right := by
    simp [CellFamily.step, hzero_ne_last.symm]
  rw [hc0, hcl, ← cellAvg_bisect p q hpq (F.cell i)]
  simp [smul_eq_mul, mul_add]

/-- `comp_dual` for one step: `β (R_cell F (J_cell (F.step d hd) (pwEquiv u))) = Wmap β u`. -/
theorem comp_dual_step (hpq : p.HolderConjugate q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : CellFamily ι) (d : ℕ) (hd : 1 ≤ d)
    (β : StrongDual ℂ (WithLp (ENNReal.ofReal p) (ι → ℂ)))
    (u : Pw p d (WithLp (ENNReal.ofReal p) (ι → ℂ))) :
    β (R_cell p q hpq F (J_cell p (F.step d hd) (pwEquiv p d u))) = Wmap p q d _ β u := by
  rw [R_cell_J_cell_step p q hpq F d hd u, map_smul, map_add, Wmap_apply]
  rfl

/-! ### Stage 3: Tower embeddings `J_n`, retractions `R_n`, and `exists_embed` -/
end StepCompat

section Stage3

variable (p q : ℝ) [hp : Fact (1 < p)]

/-- Lift a linear isometry equivalence `e : E ≃ₗᵢ F` to `Pw p d E ≃ₗᵢ Pw p d F`. -/
def pwMapEquiv (d : ℕ) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) :
    Pw p d E ≃ₗᵢ[ℂ] Pw p d F where
  toLinearEquiv :=
    { toFun := fun ξ => WithLp.toLp (ENNReal.ofReal p) fun t => e (ξ.ofLp t)
      invFun := fun η => WithLp.toLp (ENNReal.ofReal p) fun t => e.symm (η.ofLp t)
      map_add' := fun _ _ => by ext t; simp [map_add]
      map_smul' := fun _ _ => by ext t; simp [map_smul]
      left_inv := fun _ => by ext t; simp
      right_inv := fun _ => by ext t; simp }
  norm_map' := fun ξ => by
    have hp0 : 0 < (ENNReal.ofReal p).toReal := by rw [hp_toReal p]; linarith [hp.out]
    change ‖WithLp.toLp (ENNReal.ofReal p) fun t => e (ξ.ofLp t)‖ = ‖ξ‖
    rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [e.norm_map]

/-- Base equivalence `ℂ ≃ₗᵢ ℓ^p(Unit)`. -/
def baseEquiv : ℂ ≃ₗᵢ[ℂ] WithLp (ENNReal.ofReal p) (Unit → ℂ) where
  toLinearEquiv :=
    { toFun := fun z => WithLp.toLp (ENNReal.ofReal p) fun _ => z
      invFun := fun v => v.ofLp ()
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => by ext ⟨⟩; rfl }
  norm_map' := fun z => by
    have hp0 : 0 < p := by linarith [hp.out]
    have hp0' : 0 < (ENNReal.ofReal p).toReal := by rw [hp_toReal p]; exact hp0
    change ‖WithLp.toLp (ENNReal.ofReal p) fun (_ : Unit) => z‖ = ‖z‖
    rw [PiLp.norm_eq_sum hp0', hp_toReal p, Fintype.sum_unique,
      ← Real.rpow_mul (norm_nonneg z), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Packaged cell family and coordinate isometry for level `n`. -/
structure EmbedData (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K] where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  F : CellFamily ι
  e : K ≃ₗᵢ[ℂ] WithLp (ENNReal.ofReal p) (ι → ℂ)

attribute [instance] EmbedData.fin EmbedData.dec

/-- Recursive cell family and coordinate isometry for `(tower p q hpq).K n`. -/
def towerEmbedData (hpq : p.HolderConjugate q) :
    ∀ n : ℕ, EmbedData p ((tower p q hpq).K n)
  | 0 =>
    { ι := Unit
      F := baseCellFamily
      e := baseEquiv p }
  | n + 1 =>
    let prev := towerEmbedData hpq n
    let L := linkSeq p q hpq n
    { ι := Fin (L.d + 1) × prev.ι
      F := prev.F.step L.d (by linarith [L.two_le_d])
      e := L.equiv.trans ((pwMapEquiv p L.d prev.e).trans (pwEquiv p L.d)) }

/-- Isometric embedding `J_n : K_n →ₗᵢ L^p(Ω)`. -/
def J_tower (hpq : p.HolderConjugate q) (n : ℕ) :
    (tower p q hpq).K n →ₗᵢ[ℂ] LpSpace p :=
  (J_cell p (towerEmbedData p q hpq n).F).comp (towerEmbedData p q hpq n).e.toLinearIsometry

/-- Norm-1 retraction `R_n : L^p(Ω) →L K_n`. -/
def R_tower (hpq : p.HolderConjugate q) (n : ℕ) :
    LpSpace p →L[ℂ] (tower p q hpq).K n :=
  (towerEmbedData p q hpq n).e.symm.toContinuousLinearMap.comp
    (R_cell p q hpq (towerEmbedData p q hpq n).F)

theorem J_tower_comp (hpq : p.HolderConjugate q) (n : ℕ) (v : (tower p q hpq).K n) :
    J_tower p q hpq (n + 1) ((tower p q hpq).V n v) = J_tower p q hpq n v := by
  set D := towerEmbedData p q hpq n
  set L := linkSeq p q hpq n
  have hd : 1 ≤ L.d := by linarith [L.two_le_d]
  have hV : pwMapEquiv p L.d D.e (L.equiv (L.V v)) = Vmap p L.d _ (D.e v) := by
    let v' : (levelSeq p q hpq n).K := v
    change pwMapEquiv p L.d D.e (L.equiv (L.V v')) = Vmap p L.d _ (D.e v')
    rw [L.V_eq v']
    ext t i
    simp [pwMapEquiv, Vmap, sing, mkPi]
    split_ifs <;> simp
    · erw [map_add, map_smul]; simp
    · erw [map_smul]; simp
    · erw [map_smul]; simp
    · erw [map_zero]; simp
  change J_cell p (D.F.step L.d hd) (pwEquiv p L.d (pwMapEquiv p L.d D.e (L.equiv (L.V v)))) =
    J_cell p D.F (D.e v)
  rw [hV, J_cell_step_Vmap]


theorem R_tower_J_tower (hpq : p.HolderConjugate q) (n : ℕ) (v : (tower p q hpq).K n) :
    R_tower p q hpq n (J_tower p q hpq n v) = v := by
  simp [R_tower, J_tower, R_cell_J_cell]

theorem norm_R_tower_le_one (hpq : p.HolderConjugate q) (n : ℕ) :
    ‖R_tower p q hpq n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  change ‖(towerEmbedData p q hpq n).e.symm
      (R_cell p q hpq (towerEmbedData p q hpq n).F x)‖ ≤ ‖x‖
  rw [LinearIsometryEquiv.norm_map]
  simpa using (R_cell p q hpq (towerEmbedData p q hpq n).F).le_of_opNorm_le
    (norm_R_cell_le_one p q hpq _) x

theorem R_tower_proj_comp (hpq : p.HolderConjugate q) (n : ℕ) (x : LpSpace p) :
    R_tower p q hpq n (J_tower p q hpq (n + 1) (R_tower p q hpq (n + 1) x)) =
      R_tower p q hpq n x := by
  set D := towerEmbedData p q hpq n
  set L := linkSeq p q hpq n
  have hd : 1 ≤ L.d := by linarith [L.two_le_d]
  change D.e.symm (R_cell p q hpq D.F
      (J_cell p (D.F.step L.d hd)
        ((towerEmbedData p q hpq (n + 1)).e
          ((towerEmbedData p q hpq (n + 1)).e.symm
            (R_cell p q hpq (D.F.step L.d hd) x))))) =
    D.e.symm (R_cell p q hpq D.F x)
  erw [LinearIsometryEquiv.apply_symm_apply]
  congr 1
  exact R_cell_J_cell_R_cell_step p q hpq D.F L.d hd x

theorem tower_comp_dual (hpq : p.HolderConjugate q) (n : ℕ)
    (β : StrongDual ℂ ((tower p q hpq).K n)) (u : (tower p q hpq).K (n + 1)) :
    β (R_tower p q hpq n (J_tower p q hpq (n + 1) u)) =
      (tower p q hpq).Vdual n β u := by
  set D := towerEmbedData p q hpq n
  set L := linkSeq p q hpq n
  have hd : 1 ≤ L.d := by linarith [L.two_le_d]
  let β' : StrongDual ℂ (WithLp (ENNReal.ofReal p) (D.ι → ℂ)) :=
    β.comp D.e.symm.toContinuousLinearMap
  have h1 := comp_dual_step p q hpq D.F L.d hd β'
    (pwMapEquiv p L.d D.e (L.equiv u))
  change β' (R_cell p q hpq D.F (J_cell p (D.F.step L.d hd)
    (pwEquiv p L.d (pwMapEquiv p L.d D.e (L.equiv u))))) = L.Vdual β u
  erw [h1, L.Vdual_eq β u, Wmap_apply, Wmap_apply]
  simp [β', pwMapEquiv]
  exact Or.inl rfl

/-- Ranges of `J_tower` are increasing along the tower. -/
private theorem J_tower_range_mono (hpq : p.HolderConjugate q) {N n : ℕ} (h : N ≤ n)
    (v : (tower p q hpq).K N) :
    ∃ w : (tower p q hpq).K n, J_tower p q hpq n w = J_tower p q hpq N v := by
  induction h with
  | refl => exact ⟨v, rfl⟩
  | @step m _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨(tower p q hpq).V m w, by rw [J_tower_comp, hw]⟩

private theorem towerEmbedData_card_pos (hpq : p.HolderConjugate q) (n : ℕ) :
    0 < Fintype.card (towerEmbedData p q hpq n).ι := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    change 0 < Fintype.card (Fin ((linkSeq p q hpq n).d + 1) × (towerEmbedData p q hpq n).ι)
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem towerEmbedData_nextRow_ge (hpq : p.HolderConjugate q) (n : ℕ) :
    n + 1 ≤ (towerEmbedData p q hpq n).F.nextRow := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change n + 2 ≤ (towerEmbedData p q hpq n).F.nextRow +
      ((linkSeq p q hpq n).d - 1) * Fintype.card (towerEmbedData p q hpq n).ι
    have hd : 1 ≤ (linkSeq p q hpq n).d - 1 := by
      have := (linkSeq p q hpq n).two_le_d; omega
    have hc : 1 ≤ Fintype.card (towerEmbedData p q hpq n).ι :=
      towerEmbedData_card_pos p q hpq n
    have hmul : 1 ≤ ((linkSeq p q hpq n).d - 1) * Fintype.card (towerEmbedData p q hpq n).ι :=
      Nat.mul_pos hd hc
    omega

/-- Every row `r` is born as a full cell `Cell.fresh r` at some level `b ≤ r`. -/
private theorem exists_fresh_cell (hpq : p.HolderConjugate q) (r : ℕ) :
    ∃ b ≤ r, ∃ i : (towerEmbedData p q hpq b).ι,
      (towerEmbedData p q hpq b).F.cell i = Cell.fresh r := by
  suffices h : ∀ n, r < (towerEmbedData p q hpq n).F.nextRow →
      ∃ b ≤ n, ∃ i : (towerEmbedData p q hpq b).ι,
        (towerEmbedData p q hpq b).F.cell i = Cell.fresh r from
    h r (by have := towerEmbedData_nextRow_ge p q hpq r; omega)
  intro n
  induction n with
  | zero =>
    intro hr
    have hr0 : r = 0 := by change r < 1 at hr; omega
    subst hr0
    exact ⟨0, le_rfl, (), rfl⟩
  | succ n ih =>
    intro hr
    set D := towerEmbedData p q hpq n
    set L := linkSeq p q hpq n
    by_cases hlt : r < D.F.nextRow
    · obtain ⟨b, hb, i, hi⟩ := ih hlt
      exact ⟨b, hb.trans (Nat.le_succ n), i, hi⟩
    · have hge : D.F.nextRow ≤ r := not_lt.mp hlt
      let m := Fintype.card D.ι
      have hm : 0 < m := towerEmbedData_card_pos p q hpq n
      have hr' : r - D.F.nextRow < (L.d - 1) * m := by
        change r < D.F.nextRow + (L.d - 1) * m at hr; omega
      let q' := (r - D.F.nextRow) / m
      let rem := (r - D.F.nextRow) % m
      have hq' : q' < L.d - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hrem : rem < m := Nat.mod_lt _ hm
      let t : Fin (L.d + 1) := ⟨q' + 1, by have := L.two_le_d; omega⟩
      have ht0 : t ≠ 0 := by intro h; have := congrArg Fin.val h; simp [t] at this
      have htl : t ≠ Fin.last L.d := by
        intro h; have := congrArg Fin.val h; simp [t] at this; omega
      let i : D.ι := (Fintype.equivFin D.ι).symm ⟨rem, hrem⟩
      refine ⟨n + 1, le_rfl, (t, i), ?_⟩
      change (D.F.step L.d (by linarith [L.two_le_d])).cell (t, i) = Cell.fresh r
      simp only [CellFamily.step, ht0, htl, ↓reduceIte, i, Equiv.apply_symm_apply]
      congr 1
      have hdiv : q' * m + rem = r - D.F.nextRow := by
        rw [mul_comm]; exact Nat.div_add_mod (r - D.F.nextRow) m
      simp only [t, Nat.add_sub_cancel, show Fintype.card D.ι = m from rfl]
      omega

/-- Every `cellInd` of a cell in `towerEmbedData n` lies in `range (J_tower n)`. -/
private theorem cellInd_mem_range_J_tower (hpq : p.HolderConjugate q) (n : ℕ)
    (i : (towerEmbedData p q hpq n).ι) :
    ∃ v : (tower p q hpq).K n,
      J_tower p q hpq n v = cellInd p ((towerEmbedData p q hpq n).F.cell i) := by
  let e_i : WithLp (ENNReal.ofReal p) ((towerEmbedData p q hpq n).ι → ℂ) :=
    WithLp.toLp (ENNReal.ofReal p) (fun j => if j = i then (1 : ℂ) else 0)
  refine ⟨(towerEmbedData p q hpq n).e.symm e_i, ?_⟩
  change J_cell p (towerEmbedData p q hpq n).F
      ((towerEmbedData p q hpq n).e ((towerEmbedData p q hpq n).e.symm e_i)) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change ∑ j : (towerEmbedData p q hpq n).ι,
      (if j = i then (1 : ℂ) else 0) • cellInd p ((towerEmbedData p q hpq n).F.cell j) =
    cellInd p ((towerEmbedData p q hpq n).F.cell i)
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem Cell.ext' {c₁ c₂ : Cell} (hr : c₁.row = c₂.row) (ha : c₁.a = c₂.a)
    (hb : c₁.b = c₂.b) : c₁ = c₂ := by
  cases c₁; cases c₂; simp_all

/-- The dyadic cell `{r} × [k / 2^m, (k + 1) / 2^m)`. -/
private def dyadicCell (r m k : ℕ) (hk : k < 2 ^ m) : Cell where
  row := r
  a := (k : ℝ) / (2 : ℝ) ^ m
  b := ((k : ℝ) + 1) / (2 : ℝ) ^ m
  ha := by positivity
  hab := by gcongr; linarith
  hb := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)

/-- Every dyadic cell `{r} × [k / 2^m, (k + 1) / 2^m)` appears in `towerEmbedData` at some level. -/
private theorem exists_dyadicCell (hpq : p.HolderConjugate q) (r m k : ℕ) (hk : k < 2 ^ m) :
    ∃ n, ∃ i : (towerEmbedData p q hpq n).ι,
      (towerEmbedData p q hpq n).F.cell i = dyadicCell r m k hk := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨b, _, i, hi⟩ := exists_fresh_cell p q hpq r
    refine ⟨b, i, hi.trans (Cell.ext' rfl ?_ ?_)⟩ <;> simp [Cell.fresh, dyadicCell]
  | succ m ih =>
    have hk' : k / 2 < 2 ^ m := by omega
    obtain ⟨n, i, hi⟩ := ih (k / 2) hk'
    set L := linkSeq p q hpq n
    have h0l : (0 : Fin (L.d + 1)) ≠ Fin.last L.d := by
      intro h; have := congrArg Fin.val h; simp at this; linarith [L.two_le_d]
    by_cases heven : k % 2 = 0
    · refine ⟨n + 1, (0, i), ?_⟩
      change ((towerEmbedData p q hpq n).F.step L.d (by linarith [L.two_le_d])).cell (0, i) = _
      simp only [CellFamily.step, ↓reduceIte, hi]
      have hk_eq : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k = 2 * (k / 2))
      refine Cell.ext' rfl ?_ ?_ <;>
        simp only [Cell.left, dyadicCell, pow_succ, hk_eq] <;> field_simp <;> ring
    · refine ⟨n + 1, (Fin.last L.d, i), ?_⟩
      change ((towerEmbedData p q hpq n).F.step L.d (by linarith [L.two_le_d])).cell
        (Fin.last L.d, i) = _
      simp only [CellFamily.step, h0l.symm, ↓reduceIte, hi]
      have hk_eq : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : k = 2 * (k / 2) + 1)
      refine Cell.ext' rfl ?_ ?_ <;>
        simp only [Cell.right, dyadicCell, pow_succ, hk_eq] <;> field_simp <;> ring

/-- The union of all tower ranges as a `ℂ`-submodule of `LpSpace p`. -/
private def towerSubmodule (hpq : p.HolderConjugate q) : Submodule ℂ (LpSpace p) :=
  ⨆ n, LinearMap.range (J_tower p q hpq n).toLinearMap

private theorem indicatorConstLp_dyadic_mem (hpq : p.HolderConjugate q)
    (r m k : ℕ) (hk : k < 2 ^ m) :
    indicatorConstLp (ENNReal.ofReal p) (dyadicCell r m k hk).measurableSet
      (dyadicCell r m k hk).measure_ne_top (1 : ℂ) ∈ towerSubmodule p q hpq := by
  obtain ⟨n, i, hi⟩ := exists_dyadicCell p q hpq r m k hk
  obtain ⟨v, hv⟩ := cellInd_mem_range_J_tower p q hpq n i
  rw [hi] at hv
  set c := dyadicCell r m k hk
  have h1 : indicatorConstLp (ENNReal.ofReal p) c.measurableSet c.measure_ne_top (1 : ℂ) =
      (((c.len ^ (1 / p) : ℝ) : ℂ)) • cellInd p c := by
    rw [cellInd, smul_indicatorConstLp', ← Complex.ofReal_mul, ← Real.rpow_add c.len_pos,
      show (1 / p + -1 / p : ℝ) = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  rw [h1, ← hv]
  exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem n ⟨v, rfl⟩)

/-- Norm of the difference of two nested `indicatorConstLp`s. -/
private theorem norm_indicatorConstLp_sub_of_subset {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hμt : μΩ t ≠ ⊤) (hst : s ⊆ t) :
    ‖indicatorConstLp (ENNReal.ofReal p) ht hμt (1 : ℂ) -
      indicatorConstLp (ENNReal.ofReal p) hs ((measure_mono hst).trans_lt hμt.lt_top).ne (1 : ℂ)‖ =
      (μΩ (t \ s)).toReal ^ (1 / p) := by
  have hμs : μΩ s ≠ ⊤ := ((measure_mono hst).trans_lt hμt.lt_top).ne
  have hμd : μΩ (t \ s) ≠ ⊤ := ((measure_mono diff_subset).trans_lt hμt.lt_top).ne
  have hdiff : indicatorConstLp (ENNReal.ofReal p) ht hμt (1 : ℂ) -
      indicatorConstLp (ENNReal.ofReal p) hs hμs (1 : ℂ) =
      indicatorConstLp (ENNReal.ofReal p) (ht.diff hs) hμd (1 : ℂ) := by
    rw [sub_eq_iff_eq_add, add_comm,
      ← indicatorConstLp_disjoint_union hs (ht.diff hs) hμs hμd disjoint_sdiff_self_right]
    simp only [union_diff_cancel hst]
  rw [hdiff, norm_indicatorConstLp (hp_ne_zero p) (hp_ne_top p),
    Measure.real_def, hp_toReal p, norm_one, one_mul]

/-- Every prefix `{r} ×ˢ Ico 0 b` (`0 ≤ b ≤ 1`) lies in the closure of `towerSubmodule`. -/
private theorem indicatorConstLp_Ico_zero_mem_closure (hpq : p.HolderConjugate q)
    (r : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    indicatorConstLp (ENNReal.ofReal p)
      ((MeasurableSet.singleton r).prod measurableSet_Ico)
      (by
        rw [μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
          Measure.restrict_apply measurableSet_Ico,
          inter_eq_left.mpr (Ico_subset_Ico le_rfl hb1), Real.volume_Ico]
        exact ENNReal.ofReal_ne_top)
      (1 : ℂ) ∈ (towerSubmodule p q hpq).topologicalClosure := by
  have hmeas_b : MeasurableSet ({r} ×ˢ Ico (0 : ℝ) b) :=
    (MeasurableSet.singleton r).prod measurableSet_Ico
  have hμ_b : μΩ ({r} ×ˢ Ico (0 : ℝ) b) ≠ ⊤ := by
    rw [μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
      Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Ico le_rfl hb1), Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  rw [show (_ ∈ (towerSubmodule p q hpq).topologicalClosure) ↔
      (_ ∈ closure (towerSubmodule p q hpq : Set (LpSpace p))) from Iff.rfl,
    Metric.mem_closure_iff]
  intro ε hε
  have hp0 : 0 < p := by linarith [hp.out]
  -- Pick `m` so `(1 / 2^m)^(1/p) < ε`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((1 : ℝ) / (2 : ℝ) ^ m) ^ (1 / p) < ε := by
    have htend : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) / (2 : ℝ) ^ m) ^ (1 / p))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
        simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
      simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hp0.ne')] using
        (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto.comp h0
    exact (htend.eventually (gt_mem_nhds hε)).exists
  let N : ℕ := ⌊b * (2 : ℝ) ^ m⌋₊
  have hNb : (N : ℝ) / (2 : ℝ) ^ m ≤ b := by
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have hN1 : N ≤ 2 ^ m := by
    have : (N : ℝ) ≤ (2 : ℝ) ^ m := (Nat.floor_le (by positivity)).trans
      (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m])
    exact_mod_cast this
  have hsub : {r} ×ˢ Ico (0 : ℝ) ((N : ℝ) / (2 : ℝ) ^ m) ⊆ {r} ×ˢ Ico (0 : ℝ) b :=
    prod_mono_right (Ico_subset_Ico_right hNb)
  have hmeas_N : MeasurableSet ({r} ×ˢ Ico (0 : ℝ) ((N : ℝ) / (2 : ℝ) ^ m)) :=
    (MeasurableSet.singleton r).prod measurableSet_Ico
  have hμ_N : μΩ ({r} ×ˢ Ico (0 : ℝ) ((N : ℝ) / (2 : ℝ) ^ m)) ≠ ⊤ :=
    ((measure_mono hsub).trans_lt hμ_b.lt_top).ne
  -- Show `1_{{r} × [0, N/2^m)} ∈ towerSubmodule` by induction on `N`
  have hmem_N : ∀ (n : ℕ) (hn : n ≤ 2 ^ m),
      indicatorConstLp (ENNReal.ofReal p)
        ((MeasurableSet.singleton r).prod measurableSet_Ico)
        (by
          rw [μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
            Measure.restrict_apply measurableSet_Ico,
            inter_eq_left.mpr (Ico_subset_Ico le_rfl
              ((div_le_one (by positivity)).mpr (by exact_mod_cast hn))),
            Real.volume_Ico]
          exact ENNReal.ofReal_ne_top :
          μΩ ({r} ×ˢ Ico (0 : ℝ) ((n : ℝ) / (2 : ℝ) ^ m)) ≠ ⊤)
        (1 : ℂ) ∈ towerSubmodule p q hpq := by
    intro n
    induction n with
    | zero =>
      intro _
      have hemp : ({r} ×ˢ Ico (0 : ℝ) (((0 : ℕ) : ℝ) / (2 : ℝ) ^ m) : Set Ω) = ∅ := by simp
      convert (towerSubmodule p q hpq).zero_mem
      apply Lp.ext
      refine (indicatorConstLp_coeFn.trans ?_).trans (Lp.coeFn_zero ℂ (ENNReal.ofReal p) μΩ).symm
      exact Filter.Eventually.of_forall fun ω => by simp [hemp]
    | succ n ih =>
      intro hn
      have hn' : n < 2 ^ m := Nat.lt_of_succ_le hn
      have hdisj : Disjoint ({r} ×ˢ Ico (0 : ℝ) ((n : ℝ) / (2 : ℝ) ^ m))
          (dyadicCell r m n hn').set := by
        rw [Set.disjoint_left]
        rintro ⟨r', x⟩ ⟨_, _, hx1⟩ ⟨_, hx2, _⟩
        dsimp [dyadicCell] at hx2
        linarith
      have hunion : ({r} ×ˢ Ico (0 : ℝ) ((n : ℝ) / (2 : ℝ) ^ m)) ∪ (dyadicCell r m n hn').set =
          {r} ×ˢ Ico (0 : ℝ) ((((n + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ m) := by
        ext ⟨r', x⟩
        simp only [Cell.set, dyadicCell, mem_union, mem_prod, mem_singleton_iff, mem_Ico,
          Nat.cast_add, Nat.cast_one]
        constructor
        · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
          · exact ⟨rfl, h1, h2.trans (by gcongr; linarith)⟩
          · exact ⟨rfl, (by positivity : (0 : ℝ) ≤ _).trans h1, h2⟩
        · rintro ⟨rfl, h1, h2⟩
          by_cases hx : x < (n : ℝ) / (2 : ℝ) ^ m
          · exact Or.inl ⟨rfl, h1, hx⟩
          · exact Or.inr ⟨rfl, not_lt.mp hx, h2⟩
      have hadd := indicatorConstLp_disjoint_union (p := ENNReal.ofReal p)
        ((MeasurableSet.singleton r).prod measurableSet_Ico)
        (dyadicCell r m n hn').measurableSet
        (by
          rw [μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
            Measure.restrict_apply measurableSet_Ico,
            inter_eq_left.mpr (Ico_subset_Ico le_rfl
              ((div_le_one (by positivity)).mpr (by exact_mod_cast hn'.le))),
            Real.volume_Ico]
          exact ENNReal.ofReal_ne_top)
        (dyadicCell r m n hn').measure_ne_top hdisj (c := (1 : ℂ))
      have hmem := (towerSubmodule p q hpq).add_mem (ih hn'.le)
        (indicatorConstLp_dyadic_mem p q hpq r m n hn')
      rw [← hadd] at hmem
      simpa only [hunion] using hmem
  refine ⟨_, hmem_N N hN1, ?_⟩
  rw [dist_eq_norm, norm_indicatorConstLp_sub_of_subset p hmeas_N hmeas_b hμ_b hsub]
  have hdiff_set : ({r} ×ˢ Ico (0 : ℝ) b) \ ({r} ×ˢ Ico (0 : ℝ) ((N : ℝ) / (2 : ℝ) ^ m)) =
      {r} ×ˢ Ico ((N : ℝ) / (2 : ℝ) ^ m) b := by
    ext ⟨r', x⟩
    simp only [mem_diff, mem_prod, mem_singleton_iff, mem_Ico, not_and, not_lt]
    constructor
    · rintro ⟨⟨rfl, h1, h2⟩, h3⟩
      exact ⟨rfl, h3 rfl h1, h2⟩
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨⟨rfl, (by positivity : (0 : ℝ) ≤ _).trans h1, h2⟩, fun _ _ => h1⟩
  have hmeas_diff : (μΩ (({r} ×ˢ Ico (0 : ℝ) b) \
      ({r} ×ˢ Ico (0 : ℝ) ((N : ℝ) / (2 : ℝ) ^ m)))).toReal ≤ 1 / (2 : ℝ) ^ m := by
    rw [hdiff_set, μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
      Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Ico (by positivity) hb1),
      Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hNb)]
    have hlt : b * (2 : ℝ) ^ m < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]
    linarith
  exact (Real.rpow_le_rpow ENNReal.toReal_nonneg hmeas_diff (one_div_nonneg.mpr hp0.le)).trans_lt hm

private theorem μΩ_row_inter_ne_top (r : ℕ) (E : Set ℝ) :
    μΩ ({r} ×ˢ (E ∩ Ico (0 : ℝ) 1)) ≠ ⊤ := by
  have hsub : ({r} ×ˢ (E ∩ Ico (0 : ℝ) 1) : Set Ω) ⊆ (Cell.fresh r).set :=
    prod_mono_right inter_subset_right
  exact ((measure_mono hsub).trans_lt (Cell.fresh r).measure_ne_top.lt_top).ne

/-- Every measurable subset of a single row `{r} × [0, 1)` lies in the closure of `towerSubmodule`. -/
private theorem indicatorConstLp_row_mem_closure (hpq : p.HolderConjugate q)
    (r : ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
    indicatorConstLp (ENNReal.ofReal p)
      ((MeasurableSet.singleton r).prod (hE.inter measurableSet_Ico))
      (μΩ_row_inter_ne_top r E) (1 : ℂ) ∈ (towerSubmodule p q hpq).topologicalClosure := by
  induction E, hE using MeasurableSpace.induction_on_inter
      (borel_eq_generateFrom_Iio ℝ) isPiSystem_Iio with
  | empty =>
    convert (towerSubmodule p q hpq).topologicalClosure.zero_mem
    apply Lp.ext
    refine (indicatorConstLp_coeFn.trans ?_).trans (Lp.coeFn_zero ℂ (ENNReal.ofReal p) μΩ).symm
    exact Filter.Eventually.of_forall fun ω => by simp
  | basic t ht =>
    rcases ht with ⟨b, rfl⟩
    let b' : ℝ := min (max b 0) 1
    have hb0 : 0 ≤ b' := le_min (le_max_right _ _) zero_le_one
    have hb1 : b' ≤ 1 := min_le_right _ _
    have hset : ({r} ×ˢ (Iio b ∩ Ico (0 : ℝ) 1) : Set Ω) = {r} ×ˢ Ico (0 : ℝ) b' := by
      ext ⟨r', x⟩
      simp only [mem_prod, mem_singleton_iff, mem_inter_iff, mem_Iio, mem_Ico, b',
        lt_min_iff, lt_max_iff]
      constructor
      · rintro ⟨rfl, hxb, hx0, hx1⟩; exact ⟨rfl, hx0, Or.inl hxb, hx1⟩
      · rintro ⟨rfl, hx0, hxb | hx0', hx1⟩
        · exact ⟨rfl, hxb, hx0, hx1⟩
        · linarith
    convert indicatorConstLp_Ico_zero_mem_closure p q hpq r hb0 hb1 using 1
    simp only [hset]
  | compl t ht ih =>
    have hfull := indicatorConstLp_Ico_zero_mem_closure p q hpq r zero_le_one le_rfl
    have hmem := (towerSubmodule p q hpq).topologicalClosure.sub_mem hfull ih
    have hdisj : Disjoint ({r} ×ˢ (t ∩ Ico (0 : ℝ) 1)) ({r} ×ˢ (tᶜ ∩ Ico (0 : ℝ) 1)) := by
      rw [Set.disjoint_left]
      rintro ⟨r', x⟩ ⟨_, h1, _⟩ ⟨_, h2, _⟩
      exact h2 h1
    have hunion : ({r} ×ˢ (t ∩ Ico (0 : ℝ) 1)) ∪ ({r} ×ˢ (tᶜ ∩ Ico (0 : ℝ) 1)) =
        {r} ×ˢ Ico (0 : ℝ) 1 := by
      ext ⟨r', x⟩
      simp only [mem_union, mem_prod, mem_singleton_iff, mem_inter_iff, mem_compl_iff]
      tauto
    have hadd := indicatorConstLp_disjoint_union (p := ENNReal.ofReal p)
      ((MeasurableSet.singleton r).prod (ht.inter measurableSet_Ico))
      ((MeasurableSet.singleton r).prod (ht.compl.inter measurableSet_Ico))
      (μΩ_row_inter_ne_top r t) (μΩ_row_inter_ne_top r tᶜ) hdisj (c := (1 : ℂ))
    have hsub_eq : indicatorConstLp (ENNReal.ofReal p)
        ((MeasurableSet.singleton r).prod (ht.compl.inter measurableSet_Ico))
        (μΩ_row_inter_ne_top r tᶜ) (1 : ℂ) =
        indicatorConstLp (ENNReal.ofReal p)
          ((MeasurableSet.singleton r).prod measurableSet_Ico)
          (by
            rw [μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
              Measure.restrict_apply measurableSet_Ico, inter_self, Real.volume_Ico]
            exact ENNReal.ofReal_ne_top) (1 : ℂ) -
        indicatorConstLp (ENNReal.ofReal p)
          ((MeasurableSet.singleton r).prod (ht.inter measurableSet_Ico))
          (μΩ_row_inter_ne_top r t) (1 : ℂ) := by
      rw [eq_sub_iff_add_eq, add_comm, ← hadd]
      simp only [hunion]
    rw [hsub_eq]
    exact hmem
  | iUnion f hdisj hf ih =>
    have hp0 : 0 < p := by linarith [hp.out]
    let S : ℕ → Set Ω := fun k => {r} ×ˢ ((⋃ i < k, f i) ∩ Ico (0 : ℝ) 1)
    let T : Set Ω := {r} ×ˢ ((⋃ i, f i) ∩ Ico (0 : ℝ) 1)
    have hSm : ∀ k, MeasurableSet (S k) := fun k =>
      (MeasurableSet.singleton r).prod
        ((MeasurableSet.biUnion (to_countable _) fun i _ => hf i).inter measurableSet_Ico)
    have hTm : MeasurableSet T :=
      (MeasurableSet.singleton r).prod ((MeasurableSet.iUnion hf).inter measurableSet_Ico)
    have hSsub : ∀ k, S k ⊆ T := fun k =>
      prod_mono_right (inter_subset_inter_left _ (iUnion₂_subset fun i _ => subset_iUnion f i))
    have hTμ : μΩ T ≠ ⊤ := μΩ_row_inter_ne_top r (⋃ i, f i)
    have hSmem : ∀ k, indicatorConstLp (ENNReal.ofReal p) (hSm k)
        (μΩ_row_inter_ne_top r (⋃ i < k, f i)) (1 : ℂ) ∈
        (towerSubmodule p q hpq).topologicalClosure := by
      intro k
      induction k with
      | zero =>
        convert (towerSubmodule p q hpq).topologicalClosure.zero_mem
        apply Lp.ext
        refine (indicatorConstLp_coeFn.trans ?_).trans (Lp.coeFn_zero ℂ (ENNReal.ofReal p) μΩ).symm
        exact Filter.Eventually.of_forall fun ω => by simp [S]
      | succ k ihk =>
        have hd : Disjoint (S k) ({r} ×ˢ (f k ∩ Ico (0 : ℝ) 1)) := by
          rw [Set.disjoint_left]
          rintro ⟨r', x⟩ ⟨_, hx1, _⟩ ⟨_, hx2, _⟩
          simp only [mem_iUnion] at hx1
          obtain ⟨i, hik, hxi⟩ := hx1
          exact Set.disjoint_left.mp (hdisj hik.ne) hxi hx2
        have hu : S k ∪ ({r} ×ˢ (f k ∩ Ico (0 : ℝ) 1)) = S (k + 1) := by
          ext ⟨r', x⟩
          simp only [S, mem_union, mem_prod, mem_singleton_iff, mem_inter_iff, mem_iUnion]
          constructor
          · rintro (⟨rfl, ⟨i, hik, hxi⟩, hx⟩ | ⟨rfl, hxk, hx⟩)
            · exact ⟨rfl, ⟨i, Nat.lt_succ_of_lt hik, hxi⟩, hx⟩
            · exact ⟨rfl, ⟨k, Nat.lt_succ_self k, hxk⟩, hx⟩
          · rintro ⟨rfl, ⟨i, hik, hxi⟩, hx⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
            · exact Or.inl ⟨rfl, ⟨i, hlt, hxi⟩, hx⟩
            · exact Or.inr ⟨rfl, hxi, hx⟩
        have hadd := indicatorConstLp_disjoint_union (p := ENNReal.ofReal p)
          (hSm k) ((MeasurableSet.singleton r).prod ((hf k).inter measurableSet_Ico))
          (μΩ_row_inter_ne_top r _) (μΩ_row_inter_ne_top r _) hd (c := (1 : ℂ))
        have hmem := (towerSubmodule p q hpq).topologicalClosure.add_mem ihk (ih k)
        rw [← hadd] at hmem
        convert hmem using 1
        simp only [hu]
    -- `1_{S k} → 1_T` in `L^p`
    have htend : Filter.Tendsto
        (fun k => indicatorConstLp (ENNReal.ofReal p) (hSm k)
          (μΩ_row_inter_ne_top r (⋃ i < k, f i)) (1 : ℂ))
        Filter.atTop (nhds (indicatorConstLp (ENNReal.ofReal p) hTm hTμ (1 : ℂ))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm : ∀ k, ‖indicatorConstLp (ENNReal.ofReal p) (hSm k)
            (μΩ_row_inter_ne_top r (⋃ i < k, f i)) (1 : ℂ) -
          indicatorConstLp (ENNReal.ofReal p) hTm hTμ (1 : ℂ)‖ =
          (μΩ (T \ S k)).toReal ^ (1 / p) := fun k => by
        rw [norm_sub_rev]
        exact norm_indicatorConstLp_sub_of_subset p (hSm k) hTm hTμ (hSsub k)
      simp_rw [hnorm]
      have hanti : Antitone (fun k => T \ S k) := fun a b hab =>
        diff_subset_diff_right (prod_mono_right (inter_subset_inter_left _
          (iUnion₂_mono' fun i hi => ⟨i, hi.trans_le hab, subset_rfl⟩)))
      have hinter : ⋂ k, (T \ S k) = ∅ := by
        ext ⟨r', x⟩
        simp only [mem_iInter, mem_diff, T, S, mem_prod, mem_singleton_iff, mem_inter_iff,
          mem_iUnion, mem_empty_iff_false, iff_false]
        intro h
        obtain ⟨rfl, ⟨i, hxi⟩, hx⟩ := (h 0).1
        exact (h (i + 1)).2 ⟨rfl, ⟨i, Nat.lt_succ_self i, hxi⟩, hx⟩
      have htend_μ : Filter.Tendsto (fun k => μΩ (T \ S k)) Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, hinter] using MeasureTheory.tendsto_measure_iInter_atTop
          (fun k => (hTm.diff (hSm k)).nullMeasurableSet) hanti
          ⟨0, ((measure_mono diff_subset).trans_lt hTμ.lt_top).ne⟩
      have htend_real : Filter.Tendsto (fun k => (μΩ (T \ S k)).toReal) Filter.atTop (nhds 0) := by
        simpa [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_μ
      simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hp0.ne')] using
        (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto.comp htend_real
    exact (towerSubmodule p q hpq).isClosed_topologicalClosure.mem_of_tendsto
      htend (Filter.Eventually.of_forall hSmem)

/-- Every finite-measure indicator lies in the closure of `towerSubmodule`. -/
private theorem indicatorConstLp_mem_closure (hpq : p.HolderConjugate q)
    {s : Set Ω} (hs : MeasurableSet s) (hμs : μΩ s ≠ ⊤) (c : ℂ) :
    indicatorConstLp (ENNReal.ofReal p) hs hμs c ∈ (towerSubmodule p q hpq).topologicalClosure := by
  have h1 : indicatorConstLp (ENNReal.ofReal p) hs hμs c =
      c • indicatorConstLp (ENNReal.ofReal p) hs hμs (1 : ℂ) := by
    rw [smul_indicatorConstLp', mul_one]
  rw [h1]
  refine (towerSubmodule p q hpq).topologicalClosure.smul_mem c ?_
  have hp0 : 0 < p := by linarith [hp.out]
  let E : ℕ → Set ℝ := fun r => {x : ℝ | (r, x) ∈ s}
  have hEm : ∀ r, MeasurableSet (E r) := fun r =>
    hs.preimage (measurable_const.prodMk measurable_id)
  let S : ℕ → Set Ω := fun k => ⋃ r < k, ({r} ×ˢ (E r ∩ Ico (0 : ℝ) 1))
  let T : Set Ω := s ∩ (univ ×ˢ Ico (0 : ℝ) 1)
  have hSm : ∀ k, MeasurableSet (S k) := fun k =>
    MeasurableSet.biUnion (to_countable _) fun r _ =>
      (MeasurableSet.singleton r).prod ((hEm r).inter measurableSet_Ico)
  have hTm : MeasurableSet T := hs.inter (MeasurableSet.univ.prod measurableSet_Ico)
  have hSsub : ∀ k, S k ⊆ T := by
    rintro k ⟨r, x⟩ h
    simp only [S, mem_iUnion, mem_prod, mem_singleton_iff, mem_inter_iff] at h
    obtain ⟨r', _, rfl, hxr, hx⟩ := h
    exact ⟨hxr, trivial, hx⟩
  have hTμ : μΩ T ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hμs.lt_top).ne
  have hSμ : ∀ k, μΩ (S k) ≠ ⊤ := fun k => ((measure_mono (hSsub k)).trans_lt hTμ.lt_top).ne
  -- `1_s = 1_T` in `L^p` since `μΩ (univ ×ˢ (Ico 0 1)ᶜ) = 0`
  have hsT : indicatorConstLp (ENNReal.ofReal p) hs hμs (1 : ℂ) =
      indicatorConstLp (ENNReal.ofReal p) hTm hTμ (1 : ℂ) := by
    apply Lp.ext
    have hcompl : μΩ (univ ×ˢ (Ico (0 : ℝ) 1)ᶜ) = 0 := by
      rw [μΩ, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico.compl,
        compl_inter_self, measure_empty, mul_zero]
    have hae : ∀ᵐ ω ∂μΩ, ω ∈ (univ ×ˢ Ico (0 : ℝ) 1 : Set Ω) := by
      rw [ae_iff]
      refine (congrArg μΩ ?_).trans hcompl
      ext ⟨r, x⟩; simp
    refine (indicatorConstLp_coeFn.trans ?_).trans indicatorConstLp_coeFn.symm
    filter_upwards [hae] with ω hω
    by_cases hmem : ω ∈ s
    · simp [T, hmem, hω]
    · simp [T, hmem]
  rw [hsT]
  have hSmem : ∀ k, indicatorConstLp (ENNReal.ofReal p) (hSm k) (hSμ k) (1 : ℂ) ∈
      (towerSubmodule p q hpq).topologicalClosure := by
    intro k
    induction k with
    | zero =>
      convert (towerSubmodule p q hpq).topologicalClosure.zero_mem
      apply Lp.ext
      refine (indicatorConstLp_coeFn.trans ?_).trans (Lp.coeFn_zero ℂ (ENNReal.ofReal p) μΩ).symm
      exact Filter.Eventually.of_forall fun ω => by simp [S]
    | succ k ihk =>
      have hd : Disjoint (S k) ({k} ×ˢ (E k ∩ Ico (0 : ℝ) 1)) := by
        rw [Set.disjoint_left]
        rintro ⟨r, x⟩ h1 ⟨h2, _⟩
        simp only [S, mem_iUnion, mem_prod, mem_singleton_iff] at h1 h2
        obtain ⟨r', hr', rfl, _⟩ := h1
        omega
      have hu : S k ∪ ({k} ×ˢ (E k ∩ Ico (0 : ℝ) 1)) = S (k + 1) := by
        ext ⟨r, x⟩
        simp only [S, mem_union, mem_iUnion, mem_prod, mem_singleton_iff, mem_inter_iff]
        constructor
        · rintro (⟨r', hr', rfl, h⟩ | ⟨rfl, h⟩)
          · exact ⟨r, Nat.lt_succ_of_lt hr', rfl, h⟩
          · exact ⟨r, Nat.lt_succ_self r, rfl, h⟩
        · rintro ⟨r', hr', rfl, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | rfl
          · exact Or.inl ⟨r, hlt, rfl, h⟩
          · exact Or.inr ⟨rfl, h⟩
      have hadd := indicatorConstLp_disjoint_union (p := ENNReal.ofReal p)
        (hSm k) ((MeasurableSet.singleton k).prod ((hEm k).inter measurableSet_Ico))
        (hSμ k) (μΩ_row_inter_ne_top k (E k)) hd (c := (1 : ℂ))
      have hmem := (towerSubmodule p q hpq).topologicalClosure.add_mem ihk
        (indicatorConstLp_row_mem_closure p q hpq k (hEm k))
      rw [← hadd] at hmem
      convert hmem using 1
      simp only [hu]
  have htend : Filter.Tendsto
      (fun k => indicatorConstLp (ENNReal.ofReal p) (hSm k) (hSμ k) (1 : ℂ))
      Filter.atTop (nhds (indicatorConstLp (ENNReal.ofReal p) hTm hTμ (1 : ℂ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ k, ‖indicatorConstLp (ENNReal.ofReal p) (hSm k) (hSμ k) (1 : ℂ) -
        indicatorConstLp (ENNReal.ofReal p) hTm hTμ (1 : ℂ)‖ =
        (μΩ (T \ S k)).toReal ^ (1 / p) := fun k => by
      rw [norm_sub_rev]
      exact norm_indicatorConstLp_sub_of_subset p (hSm k) hTm hTμ (hSsub k)
    simp_rw [hnorm]
    have hanti : Antitone (fun k => T \ S k) := fun a b hab =>
      diff_subset_diff_right (iUnion₂_mono' fun r hr => ⟨r, hr.trans_le hab, subset_rfl⟩)
    have hinter : ⋂ k, (T \ S k) = ∅ := by
      ext ⟨r, x⟩
      simp only [mem_iInter, mem_diff, T, S, mem_iUnion, mem_prod, mem_singleton_iff,
        mem_inter_iff, mem_univ, true_and, mem_empty_iff_false, iff_false]
      intro h
      obtain ⟨hxs, hx⟩ := (h 0).1
      exact (h (r + 1)).2 ⟨r, Nat.lt_succ_self r, rfl, hxs, hx⟩
    have htend_μ : Filter.Tendsto (fun k => μΩ (T \ S k)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, hinter] using MeasureTheory.tendsto_measure_iInter_atTop
        (fun k => (hTm.diff (hSm k)).nullMeasurableSet) hanti
        ⟨0, ((measure_mono diff_subset).trans_lt hTμ.lt_top).ne⟩
    have htend_real : Filter.Tendsto (fun k => (μΩ (T \ S k)).toReal) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_μ
    simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hp0.ne')] using
      (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto.comp htend_real
  exact (towerSubmodule p q hpq).isClosed_topologicalClosure.mem_of_tendsto
    htend (Filter.Eventually.of_forall hSmem)

theorem tower_dense (hpq : p.HolderConjugate q) :
    ∀ (x : LpSpace p) (δ : ℝ), 0 < δ →
      ∃ N, ∀ n, N ≤ n → ∃ v : (tower p q hpq).K n, ‖x - J_tower p q hpq n v‖ ≤ δ := by
  have htop : (towerSubmodule p q hpq).topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine Lp.induction (hp_ne_top p)
      (motive := fun f : LpSpace p => f ∈ (towerSubmodule p q hpq).topologicalClosure) ?_ ?_ ?_ x
    · intro c s hs hμs
      exact indicatorConstLp_mem_closure p q hpq hs hμs.ne c
    · intro f g _ _ _ hf hg
      exact (towerSubmodule p q hpq).topologicalClosure.add_mem hf hg
    · exact (towerSubmodule p q hpq).isClosed_topologicalClosure
  intro x δ hδ
  have hx : x ∈ closure (towerSubmodule p q hpq : Set (LpSpace p)) := by
    change x ∈ (towerSubmodule p q hpq).topologicalClosure
    rw [htop]; trivial
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx δ hδ
  have hdir : Directed (· ≤ ·) (fun n => LinearMap.range (J_tower p q hpq n).toLinearMap) := by
    intro n m
    refine ⟨max n m, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := J_tower_range_mono p q hpq (le_max_left n m) v
      exact ⟨w, hw⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := J_tower_range_mono p q hpq (le_max_right n m) v
      exact ⟨w, hw⟩
  obtain ⟨N, v, hv⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hy
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨w, hw⟩ := J_tower_range_mono p q hpq hn v
  refine ⟨w, ?_⟩
  change (J_tower p q hpq N) v = y at hv
  rw [hw, hv]
  exact (dist_eq_norm x y ▸ hxy).le

/-! ### Stage 4: Dual density via Riesz representation on `LpSpace p` -/

private theorem μΩ_inter_fresh_ne_top (r : ℕ) (s : Set Ω) :
    μΩ (s ∩ (Cell.fresh r).set) ≠ ⊤ :=
  ((measure_mono inter_subset_right).trans_lt (Cell.fresh r).measure_ne_top.lt_top).ne

/-- Real-valued signed measure on row `r` induced by a continuous real-linear functional on `LpSpace p`. -/
private def rowSignedMeasure (φ : LpSpace p →L[ℝ] ℝ) (r : ℕ) : SignedMeasure Ω := by
  classical
  refine
    { measureOf' := fun s =>
        if hs : MeasurableSet s then
          φ (indicatorConstLp (ENNReal.ofReal p) (hs.inter (Cell.fresh r).measurableSet)
            (μΩ_inter_fresh_ne_top r s) (1 : ℂ))
        else 0
      empty' := by
        simp only [MeasurableSet.empty, ↓reduceDIte, empty_inter]
        convert φ.map_zero
        apply Lp.ext
        refine (indicatorConstLp_coeFn.trans ?_).trans (Lp.coeFn_zero ℂ (ENNReal.ofReal p) μΩ).symm
        exact Filter.Eventually.of_forall fun ω => by simp
      not_measurable' := fun s hs => dif_neg hs
      m_iUnion' := fun f hf hdisj => ?_ }
  have hp0 : 0 < p := by linarith [hp.out]
  simp only [MeasurableSet.iUnion hf, ↓reduceDIte, hf]
  -- Show `HasSum (fun i => 1_{f i ∩ row_r}) 1_{(⋃ i, f i) ∩ row_r}` in `LpSpace p`
  have hsum_Lp : HasSum
      (fun i => indicatorConstLp (ENNReal.ofReal p) ((hf i).inter (Cell.fresh r).measurableSet)
        (μΩ_inter_fresh_ne_top r (f i)) (1 : ℂ))
      (indicatorConstLp (ENNReal.ofReal p)
        ((MeasurableSet.iUnion hf).inter (Cell.fresh r).measurableSet)
        (μΩ_inter_fresh_ne_top r (⋃ i, f i)) (1 : ℂ)) := by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atTop]
    let T : Set Ω := (⋃ i, f i) ∩ (Cell.fresh r).set
    let S : ℕ → Set Ω := fun k => (⋃ i < k, f i) ∩ (Cell.fresh r).set
    have hTm : MeasurableSet T := (MeasurableSet.iUnion hf).inter (Cell.fresh r).measurableSet
    have hSm : ∀ k, MeasurableSet (S k) := fun k =>
      (MeasurableSet.biUnion (to_countable _) fun i _ => hf i).inter (Cell.fresh r).measurableSet
    have hTμ : μΩ T ≠ ⊤ := μΩ_inter_fresh_ne_top r (⋃ i, f i)
    have hanti : Antitone (fun k => T \ S k) := fun a b hab =>
      diff_subset_diff_right (inter_subset_inter_left _
        (iUnion₂_mono' fun i hi => ⟨i, hi.trans_le hab, subset_rfl⟩))
    have hinter : ⋂ k, (T \ S k) = ∅ := by
      ext ω
      simp only [mem_iInter, mem_diff, T, S, mem_inter_iff, mem_iUnion,
        mem_empty_iff_false, iff_false]
      intro h
      obtain ⟨⟨i, hxi⟩, hrow⟩ := (h 0).1
      exact (h (i + 1)).2 ⟨⟨i, Nat.lt_succ_self i, hxi⟩, hrow⟩
    have htend_μ : Filter.Tendsto (fun k => μΩ (T \ S k)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, hinter] using MeasureTheory.tendsto_measure_iInter_atTop
        (fun k => (hTm.diff (hSm k)).nullMeasurableSet) hanti
        ⟨0, ((measure_mono diff_subset).trans_lt hTμ.lt_top).ne⟩
    have htend_real : Filter.Tendsto (fun k => (μΩ (T \ S k)).toReal ^ (1 / p))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k => (μΩ (T \ S k)).toReal) Filter.atTop (nhds 0) := by
        simpa [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_μ
      simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hp0.ne')] using
        (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto.comp h1
    obtain ⟨N, hN⟩ := (htend_real.eventually (gt_mem_nhds hε)).exists
    refine ⟨Finset.range N, fun F hF => ?_⟩
    have hsum_eq : ∑ i ∈ F, indicatorConstLp (ENNReal.ofReal p)
        ((hf i).inter (Cell.fresh r).measurableSet) (μΩ_inter_fresh_ne_top r (f i)) (1 : ℂ) =
        indicatorConstLp (ENNReal.ofReal p)
          ((Finset.measurableSet_biUnion F fun i _ => hf i).inter (Cell.fresh r).measurableSet)
          (μΩ_inter_fresh_ne_top r (⋃ i ∈ F, f i)) (1 : ℂ) := by
      clear hF
      induction F using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        apply Lp.ext
        filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal p) μΩ,
          indicatorConstLp_coeFn (p := ENNReal.ofReal p) (μ := μΩ)
            (hs := (Finset.measurableSet_biUnion (∅ : Finset ℕ) fun i _ => hf i).inter
              (Cell.fresh r).measurableSet)
            (hμs := μΩ_inter_fresh_ne_top r (⋃ i ∈ (∅ : Finset ℕ), f i)) (c := (1 : ℂ))]
          with ω h1 h2
        rw [h1, h2]
        simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        have hd : Disjoint (f a ∩ (Cell.fresh r).set) ((⋃ i ∈ s, f i) ∩ (Cell.fresh r).set) := by
          rw [Set.disjoint_left]
          rintro ω ⟨h1, _⟩ ⟨h2, _⟩
          simp only [mem_iUnion] at h2
          obtain ⟨i, his, hi⟩ := h2
          exact Set.disjoint_left.mp (hdisj (fun (heq : a = i) => ha (heq ▸ his))) h1 hi
        have hu : (f a ∩ (Cell.fresh r).set) ∪ ((⋃ i ∈ s, f i) ∩ (Cell.fresh r).set) =
            (⋃ i ∈ insert a s, f i) ∩ (Cell.fresh r).set := by
          ext ω; simp [mem_union, mem_inter_iff, mem_iUnion]; tauto
        rw [← indicatorConstLp_disjoint_union ((hf a).inter (Cell.fresh r).measurableSet)
          ((Finset.measurableSet_biUnion s fun i _ => hf i).inter (Cell.fresh r).measurableSet)
          (μΩ_inter_fresh_ne_top r (f a)) (μΩ_inter_fresh_ne_top r _) hd]
        simp only [hu]
    let SF : Set Ω := (⋃ i ∈ F, f i) ∩ (Cell.fresh r).set
    have hSFm : MeasurableSet SF :=
      (Finset.measurableSet_biUnion F fun i _ => hf i).inter (Cell.fresh r).measurableSet
    have hSFsub : SF ⊆ T := inter_subset_inter_left _ (iUnion₂_subset fun i _ => subset_iUnion f i)
    have hSFμ : μΩ SF ≠ ⊤ := ((measure_mono hSFsub).trans_lt hTμ.lt_top).ne
    rw [hsum_eq, dist_eq_norm, norm_sub_rev,
      norm_indicatorConstLp_sub_of_subset p hSFm hTm hTμ hSFsub]
    have hsub_diff : T \ SF ⊆ T \ S N := by
      refine diff_subset_diff_right (inter_subset_inter_left _ ?_)
      rintro ω hω
      simp only [mem_iUnion] at hω ⊢
      obtain ⟨i, hiN, hxi⟩ := hω
      exact ⟨i, hF (Finset.mem_range.mpr hiN), hxi⟩
    have hle : (μΩ (T \ SF)).toReal ≤ (μΩ (T \ S N)).toReal :=
      ENNReal.toReal_mono ((measure_mono diff_subset).trans_lt hTμ.lt_top).ne (measure_mono hsub_diff)
    exact (Real.rpow_le_rpow ENNReal.toReal_nonneg hle (one_div_nonneg.mpr hp0.le)).trans_lt hN
  exact hsum_Lp.map φ.toAddMonoidHom φ.continuous

private theorem rowSignedMeasure_ac (φ : LpSpace p →L[ℝ] ℝ) (r : ℕ) :
    (rowSignedMeasure p φ r) ≪ᵥ (μΩ.restrict (Cell.fresh r).set).toENNRealVectorMeasure := by
  classical
  intro s hμ
  change (if hs' : MeasurableSet s then _ else 0) = 0
  by_cases hs : MeasurableSet s
  · rw [dif_pos hs]
    rw [Measure.toENNRealVectorMeasure_apply_measurable hs,
      Measure.restrict_apply hs] at hμ
    have hzero : indicatorConstLp (ENNReal.ofReal p) (hs.inter (Cell.fresh r).measurableSet)
        (μΩ_inter_fresh_ne_top r s) (1 : ℂ) = 0 := by
      apply Lp.ext
      have hae : ∀ᵐ ω ∂μΩ, ω ∉ s ∩ (Cell.fresh r).set := by
        simpa [ae_iff] using hμ
      filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal p) (μ := μΩ)
          (hs := hs.inter (Cell.fresh r).measurableSet) (hμs := μΩ_inter_fresh_ne_top r s)
          (c := (1 : ℂ)),
        Lp.coeFn_zero ℂ (ENNReal.ofReal p) μΩ, hae] with ω h1 h2 hω
      rw [h1, h2]
      simp [hω]
    rw [hzero, map_zero]
  · rw [dif_neg hs]

/-- Multiplication by `1_s` as a norm-1 continuous linear operator on `LpSpace p`. -/
private noncomputable def restrictLpFun {s : Set Ω} (hs : MeasurableSet s) (f : LpSpace p) :
    LpSpace p :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)

private theorem coeFn_restrictLpFun {s : Set Ω} (hs : MeasurableSet s) (f : LpSpace p) :
    (restrictLpFun p hs f : Ω → ℂ) =ᵐ[μΩ] s.indicator f :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp

private noncomputable def restrictLp {s : Set Ω} (hs : MeasurableSet s) : LpSpace p →L[ℂ] LpSpace p :=
  LinearMap.mkContinuous
    { toFun := restrictLpFun p hs
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [coeFn_restrictLpFun p hs (f + g),
          Lp.coeFn_add (restrictLpFun p hs f) (restrictLpFun p hs g),
          coeFn_restrictLpFun p hs f, coeFn_restrictLpFun p hs g,
          Lp.coeFn_add f g] with ω h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hω : ω ∈ s
        · simp only [Set.indicator_of_mem hω, h5, Pi.add_apply]
        · simp only [Set.indicator_of_notMem hω, add_zero]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [coeFn_restrictLpFun p hs (c • f),
          Lp.coeFn_smul c (restrictLpFun p hs f),
          coeFn_restrictLpFun p hs f,
          Lp.coeFn_smul c f] with ω h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
        by_cases hω : ω ∈ s
        · simp only [Set.indicator_of_mem hω, h4, Pi.smul_apply]
        · simp only [Set.indicator_of_notMem hω, smul_zero] }
    1
    (fun f => by
      change ‖restrictLpFun p hs f‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne ?_
      rw [eLpNorm_congr_ae (coeFn_restrictLpFun p hs f)]
      exact eLpNorm_indicator_le (f : Ω → ℂ) hs.nullMeasurableSet)

private theorem coeFn_restrictLp {s : Set Ω} (hs : MeasurableSet s) (f : LpSpace p) :
    (restrictLp p hs f : Ω → ℂ) =ᵐ[μΩ] s.indicator f := by
  change (restrictLpFun p hs f : Ω → ℂ) =ᵐ[μΩ] s.indicator f
  exact coeFn_restrictLpFun p hs f

/-- Pairing `f ↦ ∫ ω, g ω * f ω ∂μΩ` as a continuous linear functional on `LpSpace p`. -/
private def lpPairing (hpq : p.HolderConjugate q) {g : Ω → ℂ}
    (hg : MemLp g (ENNReal.ofReal q) μΩ) : StrongDual ℂ (LpSpace p) :=
  have hq : Fact (1 < q) := ⟨hpq.symm.lt⟩
  have hint : ∀ f : LpSpace p, Integrable (fun ω => g ω * f ω) μΩ := fun f => by
    have h1 : (ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal p)⁻¹ = 1 := by
      rw [← ENNReal.ofReal_inv_of_pos hpq.symm.pos, ← ENNReal.ofReal_inv_of_pos hpq.pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.symm.pos.le) (inv_nonneg.mpr hpq.pos.le),
        hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one]
    haveI : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
      ⟨by rw [h1, inv_one]⟩
    exact memLp_one_iff_integrable.mp (hg.mul' (r := 1) (Lp.memLp f))
  LinearMap.mkContinuous
    { toFun := fun f => ∫ ω, g ω * f ω ∂μΩ
      map_add' := fun f₁ f₂ => by
        have hae : (fun ω => g ω * (f₁ + f₂ : LpSpace p) ω) =ᵐ[μΩ]
            fun ω => g ω * f₁ ω + g ω * f₂ ω := by
          filter_upwards [Lp.coeFn_add f₁ f₂] with ω hω
          rw [hω, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add (hint f₁) (hint f₂)]
      map_smul' := fun c f => by
        have hae : (fun ω => g ω * (c • f : LpSpace p) ω) =ᵐ[μΩ]
            fun ω => c • (g ω * f ω) := by
          filter_upwards [Lp.coeFn_smul c f] with ω hω
          rw [hω, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_smul, RingHom.id_apply] }
    (eLpNorm g (ENNReal.ofReal q) μΩ).toReal
    (fun f => by
      have h1 : ‖∫ ω, g ω * f ω ∂μΩ‖ ≤ ∫ ω, ‖g ω‖ * ‖f ω‖ ∂μΩ := by
        simpa [norm_mul] using norm_integral_le_integral_norm (fun ω => g ω * f ω)
      have h2 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
        (ae_of_all _ fun ω => norm_nonneg (g ω))
        (ae_of_all _ fun ω => norm_nonneg (f ω)) hg.norm (Lp.memLp f).norm
      have hg_norm : (∫ ω, ‖g ω‖ ^ q ∂μΩ) ^ (1 / q) = (eLpNorm g (ENNReal.ofReal q) μΩ).toReal := by
        have hq0 : 0 < q := hpq.symm.pos
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (hp_ne_zero q) (hp_ne_top q), hp_toReal q,
          ← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg _) _)
            (by simpa [hp_toReal q] using (hg.integrable_norm_rpow (hp_ne_zero q) (hp_ne_top q)).aestronglyMeasurable)]
        · congr 2
          refine lintegral_congr fun ω => ?_
          rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm_eq_enorm]
        · exact hg.aestronglyMeasurable
      have hf_norm : (∫ ω, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) = ‖f‖ := by
        rw [integral_norm_rpow_eq p f, ← Real.rpow_mul (norm_nonneg _),
          mul_one_div_cancel hpq.pos.ne', Real.rpow_one]
      rw [hg_norm, hf_norm] at h2
      exact h1.trans h2)

set_option maxHeartbeats 800000 in
private theorem exists_lp_dual_rep (hpq : p.HolderConjugate q) (ζ : StrongDual ℂ (LpSpace p)) :
    ∃ g : LpSpace q, ∀ f : LpSpace p, ζ f = ∫ ω, g ω * f ω ∂μΩ := by
  have hq : Fact (1 < q) := ⟨hpq.symm.lt⟩
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  let φ_re : LpSpace p →L[ℝ] ℝ := Complex.reCLM.comp (ζ.restrictScalars ℝ)
  let φ_im : LpSpace p →L[ℝ] ℝ := Complex.imCLM.comp (ζ.restrictScalars ℝ)
  let μr : ℕ → Measure Ω := fun r => μΩ.restrict (Cell.fresh r).set
  haveI : ∀ r, IsFiniteMeasure (μr r) := fun r =>
    isFiniteMeasure_restrict.mpr (Cell.fresh r).measure_ne_top
  let g_re : Ω → ℝ := fun ω => (rowSignedMeasure p φ_re ω.1).rnDeriv (μr ω.1) ω
  let g_im : Ω → ℝ := fun ω => (rowSignedMeasure p φ_im ω.1).rnDeriv (μr ω.1) ω
  let g_raw : Ω → ℂ := fun ω => (g_re ω : ℂ) + Complex.I * (g_im ω : ℂ)
  have hg_re_meas : Measurable g_re :=
    measurable_from_prod_countable_right fun r =>
      ((rowSignedMeasure p φ_re r).measurable_rnDeriv (μr r)).comp
        (measurable_const.prodMk measurable_id)
  have hg_im_meas : Measurable g_im :=
    measurable_from_prod_countable_right fun r =>
      ((rowSignedMeasure p φ_im r).measurable_rnDeriv (μr r)).comp
        (measurable_const.prodMk measurable_id)
  have hg_meas : Measurable g_raw :=
    (Complex.continuous_ofReal.measurable.comp hg_re_meas).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hg_im_meas))
  -- On each row `r`, `g_raw` is integrable and `∫_{E ∩ fresh r} g_raw = ζ (1_{E ∩ fresh r})`
  have hg_int_row : ∀ r, IntegrableOn g_raw (Cell.fresh r).set μΩ := fun r => by
    have hre : IntegrableOn g_re (Cell.fresh r).set μΩ := by
      have h0 := (rowSignedMeasure p φ_re r).integrable_rnDeriv (μr r)
      refine h0.congr ?_
      filter_upwards [ae_restrict_mem (Cell.fresh r).measurableSet] with ω hω
      have hr : ω.1 = r := hω.1
      simp [g_re, hr]
    have him : IntegrableOn g_im (Cell.fresh r).set μΩ := by
      have h0 := (rowSignedMeasure p φ_im r).integrable_rnDeriv (μr r)
      refine h0.congr ?_
      filter_upwards [ae_restrict_mem (Cell.fresh r).measurableSet] with ω hω
      have hr : ω.1 = r := hω.1
      simp [g_im, hr]
    exact (Complex.ofRealCLM.integrable_comp hre).add
      ((Complex.ofRealCLM.integrable_comp him).const_mul Complex.I)
  have hg_row_eq : ∀ r {E : Set Ω} (hE : MeasurableSet E),
      ζ (indicatorConstLp (ENNReal.ofReal p) (hE.inter (Cell.fresh r).measurableSet)
        (μΩ_inter_fresh_ne_top r E) (1 : ℂ)) =
        ∫ ω in E ∩ (Cell.fresh r).set, g_raw ω ∂μΩ := fun r E hE => by
    have hre_eq : (ζ (indicatorConstLp (ENNReal.ofReal p) (hE.inter (Cell.fresh r).measurableSet)
        (μΩ_inter_fresh_ne_top r E) (1 : ℂ))).re =
        ∫ ω in E ∩ (Cell.fresh r).set, g_re ω ∂μΩ := by
      have hwd := congrArg (fun ν : SignedMeasure Ω => ν E)
        ((rowSignedMeasure p φ_re r).withDensityᵥ_rnDeriv_eq (μr r) (rowSignedMeasure_ac p φ_re r))
      rw [withDensityᵥ_apply ((rowSignedMeasure p φ_re r).integrable_rnDeriv (μr r)) hE] at hwd
      have hrow : (rowSignedMeasure p φ_re r) E =
          (ζ (indicatorConstLp (ENNReal.ofReal p) (hE.inter (Cell.fresh r).measurableSet)
            (μΩ_inter_fresh_ne_top r E) (1 : ℂ))).re := by
        classical
        change (if hs : MeasurableSet E then _ else 0) = _
        rw [dif_pos hE]; rfl
      rw [← hrow, ← hwd, Measure.restrict_restrict hE]
      refine setIntegral_congr_ae (hE.inter (Cell.fresh r).measurableSet)
        (Filter.Eventually.of_forall fun ω hω => ?_)
      have hr : ω.1 = r := hω.2.1
      simp [g_re, hr]
    have him_eq : (ζ (indicatorConstLp (ENNReal.ofReal p) (hE.inter (Cell.fresh r).measurableSet)
        (μΩ_inter_fresh_ne_top r E) (1 : ℂ))).im =
        ∫ ω in E ∩ (Cell.fresh r).set, g_im ω ∂μΩ := by
      have hwd := congrArg (fun ν : SignedMeasure Ω => ν E)
        ((rowSignedMeasure p φ_im r).withDensityᵥ_rnDeriv_eq (μr r) (rowSignedMeasure_ac p φ_im r))
      rw [withDensityᵥ_apply ((rowSignedMeasure p φ_im r).integrable_rnDeriv (μr r)) hE] at hwd
      have hrow : (rowSignedMeasure p φ_im r) E =
          (ζ (indicatorConstLp (ENNReal.ofReal p) (hE.inter (Cell.fresh r).measurableSet)
            (μΩ_inter_fresh_ne_top r E) (1 : ℂ))).im := by
        classical
        change (if hs : MeasurableSet E then _ else 0) = _
        rw [dif_pos hE]; rfl
      rw [← hrow, ← hwd, Measure.restrict_restrict hE]
      refine setIntegral_congr_ae (hE.inter (Cell.fresh r).measurableSet)
        (Filter.Eventually.of_forall fun ω hω => ?_)
      have hr : ω.1 = r := hω.2.1
      simp [g_im, hr]
    apply Complex.ext
    · rw [hre_eq, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
        ((hg_int_row r).mono_set inter_subset_right)]
      simp [g_raw]
    · rw [him_eq, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
        ((hg_int_row r).mono_set inter_subset_right)]
      simp [g_raw]
  -- Truncation sets `A N = (⋃ r < N, fresh r) ∩ {‖g_raw‖ ≤ N}`
  let A : ℕ → Set Ω := fun N => (⋃ r < N, (Cell.fresh r).set) ∩ {ω | ‖g_raw ω‖ ≤ (N : ℝ)}
  have hAm : ∀ N, MeasurableSet (A N) := fun N =>
    (MeasurableSet.biUnion (to_countable _) fun r _ => (Cell.fresh r).measurableSet).inter
      (measurableSet_le hg_meas.norm measurable_const)
  have hAμ : ∀ N, μΩ (A N) ≠ ⊤ := fun N => by
    have hsub : A N ⊆ ⋃ r ∈ Finset.range N, (Cell.fresh r).set := by
      rintro ω ⟨h1, _⟩
      simp only [mem_iUnion, Finset.mem_range] at h1 ⊢
      exact h1
    refine ((measure_mono hsub).trans_lt ?_).ne
    exact (measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun r _ => (Cell.fresh r).measure_ne_top.lt_top)
  -- For each `N`, `ζ (restrictLp (hAm N) f) = ∫ ω in A N, g_raw ω * f ω ∂μΩ`
  have hg_N_eq : ∀ N (f : LpSpace p),
      ζ (restrictLp p (hAm N) f) = ∫ ω in A N, g_raw ω * f ω ∂μΩ := fun N => by
    let gN : Ω → ℂ := (A N).indicator g_raw
    have hgN_lp : MemLp gN (ENNReal.ofReal q) μΩ := by
      haveI : IsFiniteMeasure (μΩ.restrict (A N)) := isFiniteMeasure_restrict.mpr (hAμ N)
      refine (memLp_indicator_iff_restrict (hAm N).nullMeasurableSet).mpr
        (MemLp.of_bound hg_meas.aestronglyMeasurable (N : ℝ)
          (ae_restrict_of_forall_mem (hAm N) fun ω hω => hω.2))
    let lhs : StrongDual ℂ (LpSpace p) := ζ.comp (restrictLp p (hAm N))
    let rhs : StrongDual ℂ (LpSpace p) := lpPairing p q hpq hgN_lp
    suffices h : ∀ f : LpSpace p, lhs f = rhs f by
      intro f
      have hf := h f
      change ζ (restrictLp p (hAm N) f) = ∫ ω, gN ω * f ω ∂μΩ at hf
      rw [hf, ← integral_indicator (hAm N)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      by_cases hω : ω ∈ A N <;> simp [gN, hω]
    intro f
    refine Lp.induction (hp_ne_top p) (motive := fun f : LpSpace p => lhs f = rhs f) ?_ ?_ ?_ f
    · intro c s hs hμs
      rw [Lp.simpleFunc.coe_indicatorConst]
      have h1 : indicatorConstLp (ENNReal.ofReal p) hs hμs.ne c =
          c • indicatorConstLp (ENNReal.ofReal p) hs hμs.ne (1 : ℂ) := by
        rw [smul_indicatorConstLp', mul_one]
      rw [h1, map_smul, map_smul]
      congr 1
      -- `restrictLp (hAm N) (1_s) = 1_{s ∩ A N} = ∑_{r < N} 1_{(s ∩ A N) ∩ fresh r}`
      have hres : restrictLp p (hAm N) (indicatorConstLp (ENNReal.ofReal p) hs hμs.ne (1 : ℂ)) =
          ∑ r ∈ Finset.range N,
            indicatorConstLp (ENNReal.ofReal p)
              ((hs.inter (hAm N)).inter (Cell.fresh r).measurableSet)
              (μΩ_inter_fresh_ne_top r (s ∩ A N)) (1 : ℂ) := by
        apply Lp.ext
        let term : ℕ → LpSpace p := fun r =>
          indicatorConstLp (ENNReal.ofReal p)
            ((hs.inter (hAm N)).inter (Cell.fresh r).measurableSet)
            (μΩ_inter_fresh_ne_top r (s ∩ A N)) (1 : ℂ)
        have hsum_ae : (fun ω => (∑ r ∈ Finset.range N, term r : LpSpace p) ω) =ᵐ[μΩ]
            fun ω => ∑ r ∈ Finset.range N,
              ((s ∩ A N) ∩ (Cell.fresh r).set).indicator (fun _ => (1 : ℂ)) ω := by
          induction (Finset.range N) using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal p) μΩ] with ω hω; simpa using hω
          | @insert a t ha ih =>
            rw [Finset.sum_insert ha]
            filter_upwards [Lp.coeFn_add (term a) (∑ r ∈ t, term r),
              indicatorConstLp_coeFn (p := ENNReal.ofReal p) (μ := μΩ)
                (hs := (hs.inter (hAm N)).inter (Cell.fresh a).measurableSet)
                (hμs := μΩ_inter_fresh_ne_top a (s ∩ A N)) (c := (1 : ℂ)),
              ih] with ω hadd hind hih
            rw [hadd, Pi.add_apply, hind, hih, Finset.sum_insert ha]
        filter_upwards [coeFn_restrictLpFun p (hAm N)
            (indicatorConstLp (ENNReal.ofReal p) hs hμs.ne (1 : ℂ)),
          indicatorConstLp_coeFn (p := ENNReal.ofReal p) (μ := μΩ)
            (hs := hs) (hμs := hμs.ne) (c := (1 : ℂ)),
          hsum_ae] with ω h1 h2 h3
        change (restrictLpFun p (hAm N) (indicatorConstLp (ENNReal.ofReal p) hs hμs.ne (1 : ℂ)) : Ω → ℂ) ω =
          (∑ r ∈ Finset.range N, term r : LpSpace p) ω
        rw [h1, h3]
        by_cases hωA : ω ∈ A N
        · rw [Set.indicator_of_mem hωA, h2]
          have hrow := hωA.1
          simp only [mem_iUnion] at hrow
          obtain ⟨r₀, hr₀N, hωr₀⟩ := hrow
          rw [Finset.sum_eq_single r₀]
          · by_cases hωs : ω ∈ s <;> simp [hωs, hωA, hωr₀]
          · intro r _ hrr₀
            have hnot : ω ∉ (Cell.fresh r).set :=
              Set.disjoint_left.mp (Cell.disjoint_of_ne_row (by simpa [Cell.fresh] using hrr₀.symm)) hωr₀
            simp [hnot]
          · intro h; exact (h (Finset.mem_range.mpr hr₀N)).elim
        · rw [Set.indicator_of_notMem hωA]
          symm
          exact Finset.sum_eq_zero fun r _ => by simp [hωA]
      change ζ (restrictLp p (hAm N) _) = ∫ ω, gN ω * (indicatorConstLp _ hs hμs.ne (1 : ℂ)) ω ∂μΩ
      rw [hres, map_sum]
      have hlhs : ∑ r ∈ Finset.range N,
          ζ (indicatorConstLp (ENNReal.ofReal p)
            ((hs.inter (hAm N)).inter (Cell.fresh r).measurableSet)
            (μΩ_inter_fresh_ne_top r (s ∩ A N)) (1 : ℂ)) =
          ∑ r ∈ Finset.range N, ∫ ω in (s ∩ A N) ∩ (Cell.fresh r).set, g_raw ω ∂μΩ :=
        Finset.sum_congr rfl fun r _ => hg_row_eq r (hs.inter (hAm N))
      rw [hlhs, ← integral_biUnion_finset (Finset.range N)
        (fun r _ => (hs.inter (hAm N)).inter (Cell.fresh r).measurableSet)
        (fun r₁ _ r₂ _ hne => (Cell.disjoint_of_ne_row (by simpa [Cell.fresh] using hne)).mono
          inter_subset_right inter_subset_right)
        (fun r _ => (hg_int_row r).mono_set inter_subset_right)]
      have hunion : (⋃ r ∈ Finset.range N, (s ∩ A N) ∩ (Cell.fresh r).set) = s ∩ A N := by
        ext ω
        simp only [mem_iUnion, Finset.mem_range, mem_inter_iff]
        constructor
        · rintro ⟨r, _, h1, _⟩; exact h1
        · rintro ⟨hωs, hωA⟩
          have hrow := hωA.1
          simp only [mem_iUnion] at hrow
          obtain ⟨r, hrN, hωr⟩ := hrow
          exact ⟨r, hrN, ⟨hωs, hωA⟩, hωr⟩
      rw [hunion, ← integral_indicator (hs.inter (hAm N))]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal p) (μ := μΩ)
          (hs := hs) (hμs := hμs.ne) (c := (1 : ℂ))] with ω hω
      rw [hω]
      by_cases h1 : ω ∈ s <;> by_cases h2 : ω ∈ A N <;> simp [gN, h1, h2]
    · intro f₁ f₂ _ _ _ h1 h2; rw [map_add, map_add, h1, h2]
    · exact isClosed_eq lhs.continuous rhs.continuous
  -- Bound `∫_{A N} ‖g_raw‖^q ≤ ‖ζ‖^q` for all `N`
  have hbound : ∀ N, ∫ ω in A N, ‖g_raw ω‖ ^ q ∂μΩ ≤ ‖ζ‖ ^ q := fun N => by
    let hN : Ω → ℂ := (A N).indicator fun ω =>
      (((‖g_raw ω‖ ^ (q - 2) : ℝ) : ℂ)) * starRingEnd ℂ (g_raw ω)
    have hhN_meas : Measurable hN :=
      (((Complex.continuous_ofReal.measurable.comp (hg_meas.norm.pow_const _)).mul
        (Complex.continuous_conj.measurable.comp hg_meas)).indicator (hAm N))
    have hhN_norm : ∀ ω, ‖hN ω‖ = (A N).indicator (fun ω => ‖g_raw ω‖ ^ (q - 1)) ω := fun ω => by
      by_cases hω : ω ∈ A N
      · simp only [hN, Set.indicator_of_mem hω, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), RCLike.norm_conj]
        by_cases h0 : g_raw ω = 0
        · simp [h0, Real.zero_rpow (by linarith [hq.out] : q - 1 ≠ 0)]
        · have hpos : 0 < ‖g_raw ω‖ := norm_pos_iff.mpr h0
          rw [← Real.rpow_add_one hpos.ne']
          congr 1
          ring
      · simp [hN, hω]
    have hhN_lp : MemLp hN (ENNReal.ofReal p) μΩ := by
      haveI : IsFiniteMeasure (μΩ.restrict (A N)) := isFiniteMeasure_restrict.mpr (hAμ N)
      have hbdd : ∀ᵐ ω ∂μΩ.restrict (A N), ‖hN ω‖ ≤ (N : ℝ) ^ (q - 1) := by
        filter_upwards [ae_restrict_mem (hAm N)] with ω hω
        rw [hhN_norm, Set.indicator_of_mem hω]
        exact Real.rpow_le_rpow (norm_nonneg _) hω.2 (by linarith [hq.out])
      have h1 : MemLp ((A N).indicator hN) (ENNReal.ofReal p) μΩ :=
        (memLp_indicator_iff_restrict (hAm N).nullMeasurableSet).mpr
          (MemLp.of_bound hhN_meas.aestronglyMeasurable ((N : ℝ) ^ (q - 1)) hbdd)
      have hind : (A N).indicator hN = hN := by
        ext ω; by_cases hω : ω ∈ A N <;> simp [hN, hω]
      rwa [hind] at h1
    let fN : LpSpace p := hhN_lp.toLp hN
    have hfN_res : restrictLp p (hAm N) fN = fN := by
      apply Lp.ext
      filter_upwards [coeFn_restrictLpFun p (hAm N) fN,
        MemLp.coeFn_toLp hhN_lp] with ω h1 h2
      change (restrictLpFun p (hAm N) fN : Ω → ℂ) ω = (MemLp.toLp hN hhN_lp : Ω → ℂ) ω
      rw [h1, h2]
      by_cases hω : ω ∈ A N
      · simp only [Set.indicator_of_mem hω]
        change (MemLp.toLp hN hhN_lp : Ω → ℂ) ω = hN ω
        rw [h2]
      · simp [Set.indicator_of_notMem hω, hN, hω]
    have hmul_eq : ∀ᵐ ω ∂μΩ.restrict (A N), g_raw ω * fN ω = ((‖g_raw ω‖ ^ q : ℝ) : ℂ) := by
      filter_upwards [ae_restrict_of_ae (MemLp.coeFn_toLp hhN_lp),
        ae_restrict_mem (hAm N)] with ω h1 hω
      rw [h1]
      simp only [hN, Set.indicator_of_mem hω]
      by_cases h0 : g_raw ω = 0
      · simp [h0, Real.zero_rpow hq0.ne']
      · have hpos : 0 < ‖g_raw ω‖ := norm_pos_iff.mpr h0
        rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          ← Complex.ofReal_mul, ← Real.rpow_natCast, Nat.cast_ofNat,
          ← Real.rpow_add hpos, sub_add_cancel]
    have hI_eq : ζ fN = (((∫ ω in A N, ‖g_raw ω‖ ^ q ∂μΩ : ℝ) : ℂ)) := by
      rw [← hfN_res, hg_N_eq N fN, integral_congr_ae hmul_eq]
      exact integral_complex_ofReal
    set I : ℝ := ∫ ω in A N, ‖g_raw ω‖ ^ q ∂μΩ
    have hI_nonneg : 0 ≤ I :=
      setIntegral_nonneg (hAm N) fun ω _ => Real.rpow_nonneg (norm_nonneg _) _
    have hfN_norm : ‖fN‖ = I ^ (1 / p) := by
      have hqp : (q - 1) * p = q := by
        have hinv := hpq.inv_add_inv_eq_one
        have hq0' : q ≠ 0 := hpq.symm.pos.ne'
        have hp0' : p ≠ 0 := hp0.ne'
        field_simp at hinv ⊢
        linarith
      have hpow : ‖fN‖ ^ p = I := by
        rw [← integral_norm_rpow_eq p fN]
        have hae : (fun ω => ‖fN ω‖ ^ p) =ᵐ[μΩ] (A N).indicator (fun ω => ‖g_raw ω‖ ^ q) := by
          filter_upwards [MemLp.coeFn_toLp hhN_lp] with ω hω
          rw [hω, hhN_norm]
          by_cases hmem : ω ∈ A N
          · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
              ← Real.rpow_mul (norm_nonneg _), hqp]
          · simp [hmem, Real.zero_rpow hp0.ne']
        rw [integral_congr_ae hae, integral_indicator (hAm N)]
      rw [← hpow, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hle : I ≤ ‖ζ‖ * I ^ (1 / p) := by
      have h1 : ‖ζ fN‖ ≤ ‖ζ‖ * ‖fN‖ := ζ.le_opNorm fN
      rw [hI_eq, Complex.norm_real, Real.norm_of_nonneg hI_nonneg, hfN_norm] at h1
      exact h1
    by_cases hI0 : I = 0
    · rw [hI0]; exact Real.rpow_nonneg (norm_nonneg _) _
    · have hIpos : 0 < I := lt_of_le_of_ne hI_nonneg (Ne.symm hI0)
      have h1 : I ^ (1 / q) ≤ ‖ζ‖ := by
        have hmul : I ^ (1 / q) * I ^ (1 / p) = I := by
          rw [← Real.rpow_add hIpos, one_div, one_div, hpq.symm.inv_add_inv_eq_one, Real.rpow_one]
        nlinarith [Real.rpow_pos_of_pos hIpos (1 / p)]
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hI_nonneg _) h1 hq0.le
      rwa [← Real.rpow_mul hI_nonneg, one_div_mul_cancel hq0.ne', Real.rpow_one] at h2
  -- Monotone convergence: `g_raw ∈ L^q(μΩ)`
  have hg_lp : MemLp g_raw (ENNReal.ofReal q) μΩ := by
    change eLpNorm g_raw (ENNReal.ofReal q) μΩ < ⊤
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (hp_ne_zero q) (hp_ne_top q), hp_toReal q]
    · refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) (ne_of_lt ?_)
      have hcompl : μΩ (univ ×ˢ (Ico (0 : ℝ) 1)ᶜ) = 0 := by
        rw [μΩ, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico.compl,
          compl_inter_self, measure_empty, mul_zero]
      have hae_union : ∀ᵐ ω ∂μΩ, ω ∈ ⋃ N, A N := by
        rw [ae_iff]
        refine measure_mono_null ?_ hcompl
        rintro ⟨r, x⟩ hnot
        simp only [mem_compl_iff, mem_iUnion, A, mem_inter_iff, mem_setOf_eq] at hnot
        by_contra hnot'
        simp only [mem_prod, mem_univ, true_and, mem_compl_iff, not_not] at hnot'
        let N := max (r + 1) (⌈‖g_raw (r, x)‖⌉₊ + 1)
        apply hnot
        refine ⟨N, ?_, ?_⟩
        · exact ⟨r, by omega, rfl, hnot'⟩
        · exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈‖g_raw (r, x)‖⌉₊ ≤ N))
      have hmono : Monotone (fun N ω => (A N).indicator (fun ω => ‖g_raw ω‖ₑ ^ q) ω) := by
        intro M N hMN ω
        by_cases hω : ω ∈ A M
        · have hωN : ω ∈ A N := by
            refine ⟨?_, mem_setOf_eq.mpr ((mem_setOf_eq.mp hω.2).trans (by exact_mod_cast hMN))⟩
            obtain ⟨r, hr, hωr⟩ := mem_iUnion₂.mp hω.1
            exact mem_iUnion₂.mpr ⟨r, hr.trans_le hMN, hωr⟩
          simp [hω, hωN]
        · simp [hω]
      have hsup : (fun ω => ‖g_raw ω‖ₑ ^ q) =ᵐ[μΩ]
          fun ω => ⨆ N, (A N).indicator (fun ω => ‖g_raw ω‖ₑ ^ q) ω := by
        filter_upwards [hae_union] with ω hω
        obtain ⟨N, hωN⟩ := mem_iUnion.mp hω
        apply le_antisymm
        · exact le_iSup_of_le N (by simp [hωN])
        · exact iSup_le fun k => by by_cases hk : ω ∈ A k <;> simp [hk]
      rw [lintegral_congr_ae hsup,
        lintegral_iSup (fun N => (hg_meas.enorm.pow_const q).indicator (hAm N)) hmono]
      refine lt_of_le_of_lt (iSup_le fun N => ?_) (ENNReal.ofReal_lt_top (r := ‖ζ‖ ^ q))
      rw [lintegral_indicator (hAm N)]
      have hfin : ∫⁻ ω in A N, ‖g_raw ω‖ₑ ^ q ∂μΩ = ENNReal.ofReal (∫ ω in A N, ‖g_raw ω‖ ^ q ∂μΩ) := by
        haveI : IsFiniteMeasure (μΩ.restrict (A N)) := isFiniteMeasure_restrict.mpr (hAμ N)
        have hint : IntegrableOn (fun ω => ‖g_raw ω‖ ^ q) (A N) μΩ := by
          refine (MemLp.of_bound (hg_meas.norm.pow_const q).aestronglyMeasurable ((N : ℝ) ^ q)
            (ae_restrict_of_forall_mem (hAm N) fun ω hω => ?_)).integrable le_rfl
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) hω.2 hq0.le
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg _) _)]
        refine lintegral_congr fun ω => ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm_eq_enorm]
      rw [hfin]
      exact ENNReal.ofReal_le_ofReal (hbound N)
    · exact hg_meas.aestronglyMeasurable
  -- Package `g := hg_lp.toLp g_raw` and conclude `ζ = lpPairing g` by `Lp.induction`
  refine ⟨hg_lp.toLp g_raw, fun f => ?_⟩
  have hcongr : ∫ ω, (hg_lp.toLp g_raw) ω * f ω ∂μΩ = ∫ ω, g_raw ω * f ω ∂μΩ := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hg_lp] with ω hω
    rw [hω]
  rw [hcongr]
  let rhs : StrongDual ℂ (LpSpace p) := lpPairing p q hpq hg_lp
  change ζ f = rhs f
  -- Show `ζ f = rhs f` by passing `N → ∞` in `ζ (restrictLp (hAm N) f) = ∫_{A N} g_raw * f`
  have htend_res : Filter.Tendsto (fun N => restrictLp p (hAm N) f) Filter.atTop (nhds f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hcompl : μΩ (univ ×ˢ (Ico (0 : ℝ) 1)ᶜ) = 0 := by
      rw [μΩ, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico.compl,
        compl_inter_self, measure_empty, mul_zero]
    have hae_union : ∀ᵐ ω ∂μΩ, ω ∈ ⋃ N, A N := by
      rw [ae_iff]
      refine measure_mono_null ?_ hcompl
      rintro ⟨r, x⟩ hnot
      simp only [mem_compl_iff, mem_iUnion, A, mem_inter_iff, mem_setOf_eq] at hnot
      by_contra hnot'
      simp only [mem_prod, mem_univ, true_and, mem_compl_iff, not_not] at hnot'
      let N := max (r + 1) (⌈‖g_raw (r, x)‖⌉₊ + 1)
      apply hnot
      refine ⟨N, ⟨r, by omega, rfl, hnot'⟩,
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈‖g_raw (r, x)‖⌉₊ ≤ N))⟩
    have hnorm_eq : ∀ N, ‖restrictLp p (hAm N) f - f‖ =
        (∫ ω, (A N)ᶜ.indicator (fun ω => ‖f ω‖ ^ p) ω ∂μΩ) ^ (1 / p) := fun N => by
      have hpow : ‖restrictLp p (hAm N) f - f‖ ^ p =
          ∫ ω, (A N)ᶜ.indicator (fun ω => ‖f ω‖ ^ p) ω ∂μΩ := by
        rw [← integral_norm_rpow_eq p]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (restrictLp p (hAm N) f) f,
          coeFn_restrictLp p (hAm N) f] with ω h1 h2
        rw [h1, Pi.sub_apply, h2]
        by_cases hω : ω ∈ A N
        · simp [hω, Real.zero_rpow hp0.ne']
        · simp [hω]
      rw [← hpow, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    simp_rw [hnorm_eq]
    have hint_f : Integrable (fun ω => ‖f ω‖ ^ p) μΩ := by
      simpa [hp_toReal p] using (Lp.memLp f).integrable_norm_rpow (hp_ne_zero p) (hp_ne_top p)
    have htend_int : Filter.Tendsto
        (fun N => ∫ ω, (A N)ᶜ.indicator (fun ω => ‖f ω‖ ^ p) ω ∂μΩ) Filter.atTop (nhds 0) := by
      simpa using tendsto_integral_of_dominated_convergence (fun ω => ‖f ω‖ ^ p)
        (f := fun _ => (0 : ℝ))
        (fun N => (hint_f.aestronglyMeasurable).indicator (hAm N).compl) hint_f
        (fun N => Filter.Eventually.of_forall fun ω => by
          by_cases hω : ω ∈ A N
          · simp [hω, Real.rpow_nonneg (norm_nonneg _) _]
          · simp [hω, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
        (by
          filter_upwards [hae_union] with ω hω
          obtain ⟨N₀, hωN₀⟩ := mem_iUnion.mp hω
          refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
          have hωN : ω ∈ A N := by
            refine ⟨?_, mem_setOf_eq.mpr ((mem_setOf_eq.mp hωN₀.2).trans (by exact_mod_cast hN))⟩
            obtain ⟨r, hr, hωr⟩ := mem_iUnion₂.mp hωN₀.1
            exact mem_iUnion₂.mpr ⟨r, hr.trans_le hN, hωr⟩
          simp [hωN])
    simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hp0.ne')] using
      (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto.comp htend_int
  have htend_lhs : Filter.Tendsto (fun N => ζ (restrictLp p (hAm N) f)) Filter.atTop (nhds (ζ f)) :=
    ζ.continuous.continuousAt.tendsto.comp htend_res
  have htend_rhs : Filter.Tendsto (fun N => ∫ ω in A N, g_raw ω * f ω ∂μΩ)
      Filter.atTop (nhds (rhs f)) := by
    have hmul_int : Integrable (fun ω => g_raw ω * f ω) μΩ := by
      have h1 : (ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal p)⁻¹ = 1 := by
        rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hp0,
          ← ENNReal.ofReal_add (inv_nonneg.mpr hq0.le) (inv_nonneg.mpr hp0.le),
          hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one]
      have hholder : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
        ⟨by rw [h1, inv_one]⟩
      exact memLp_one_iff_integrable.mp (hg_lp.mul' (Lp.memLp f))
    have hcompl : μΩ (univ ×ˢ (Ico (0 : ℝ) 1)ᶜ) = 0 := by
      rw [μΩ, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico.compl,
        compl_inter_self, measure_empty, mul_zero]
    have hae_union : ∀ᵐ ω ∂μΩ, ω ∈ ⋃ N, A N := by
      rw [ae_iff]
      refine measure_mono_null ?_ hcompl
      rintro ⟨r, x⟩ hnot
      simp only [mem_compl_iff, mem_iUnion, A, mem_inter_iff, mem_setOf_eq] at hnot
      by_contra hnot'
      simp only [mem_prod, mem_univ, true_and, mem_compl_iff, not_not] at hnot'
      let N := max (r + 1) (⌈‖g_raw (r, x)‖⌉₊ + 1)
      apply hnot
      refine ⟨N, ⟨r, by omega, rfl, hnot'⟩,
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈‖g_raw (r, x)‖⌉₊ ≤ N))⟩
    simp_rw [← integral_indicator (hAm _)]
    exact tendsto_integral_of_dominated_convergence (fun ω => ‖g_raw ω * f ω‖)
      (fun N => hmul_int.aestronglyMeasurable.indicator (hAm N)) hmul_int.norm
      (fun N => Filter.Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ A N
        · simp [hω, abs_of_nonneg (norm_nonneg _)]
        · simp [hω]; positivity)
      (by
        filter_upwards [hae_union] with ω hω
        obtain ⟨N₀, hωN₀⟩ := mem_iUnion.mp hω
        refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
        have hωN : ω ∈ A N := by
          refine ⟨?_, mem_setOf_eq.mpr ((mem_setOf_eq.mp hωN₀.2).trans (by exact_mod_cast hN))⟩
          obtain ⟨r, hr, hωr⟩ := mem_iUnion₂.mp hωN₀.1
          exact mem_iUnion₂.mpr ⟨r, hr.trans_le hN, hωr⟩
        simp [hωN])
  simp_rw [hg_N_eq] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Symmetry of the cell-averaging projection between `L^p` and `L^q`:
`∫ g · (J_tower n (R_tower n f)) = ∫ (J_cell q F_n (R_cell q p F_n g)) · f`. -/
private theorem integral_mul_tower_proj (hpq : p.HolderConjugate q) (n : ℕ)
    (g : LpSpace q) (f : LpSpace p) :
    haveI : Fact (1 < q) := ⟨hpq.symm.lt⟩
    ∫ ω, g ω * (J_tower p q hpq n (R_tower p q hpq n f)) ω ∂μΩ =
      ∫ ω, (J_cell q (towerEmbedData p q hpq n).F
        (R_cell q p hpq.symm (towerEmbedData p q hpq n).F g)) ω * f ω ∂μΩ := by
  haveI : Fact (1 < q) := ⟨hpq.symm.lt⟩
  set F := (towerEmbedData p q hpq n).F
  have hP : J_tower p q hpq n (R_tower p q hpq n f) =
      ∑ i : (towerEmbedData p q hpq n).ι,
        cellAvg p q hpq (F.cell i) f • cellInd p (F.cell i) := by
    change J_cell p F ((towerEmbedData p q hpq n).e
      ((towerEmbedData p q hpq n).e.symm (R_cell p q hpq F f))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hQ : J_cell q F (R_cell q p hpq.symm F g) =
      ∑ i : (towerEmbedData p q hpq n).ι,
        cellAvg q p hpq.symm (F.cell i) g • cellInd q (F.cell i) := rfl
  rw [hP, hQ]
  -- Expand both finite sums a.e.
  have hsum_p : (fun ω => (∑ i : (towerEmbedData p q hpq n).ι,
      cellAvg p q hpq (F.cell i) f • cellInd p (F.cell i) : LpSpace p) ω) =ᵐ[μΩ]
      fun ω => ∑ i : (towerEmbedData p q hpq n).ι,
        (cellAvg p q hpq (F.cell i) f • cellInd p (F.cell i) : LpSpace p) ω := by
    induction (Finset.univ : Finset (towerEmbedData p q hpq n).ι) using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal p) μΩ] with ω hω; simpa using hω
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add
          (cellAvg p q hpq (F.cell a) f • cellInd p (F.cell a))
          (∑ i ∈ s, cellAvg p q hpq (F.cell i) f • cellInd p (F.cell i)), ih] with ω hadd hih
      rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
  have hsum_q : (fun ω => (∑ i : (towerEmbedData p q hpq n).ι,
      cellAvg q p hpq.symm (F.cell i) g • cellInd q (F.cell i) : LpSpace q) ω) =ᵐ[μΩ]
      fun ω => ∑ i : (towerEmbedData p q hpq n).ι,
        (cellAvg q p hpq.symm (F.cell i) g • cellInd q (F.cell i) : LpSpace q) ω := by
    induction (Finset.univ : Finset (towerEmbedData p q hpq n).ι) using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal q) μΩ] with ω hω; simpa using hω
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add
          (cellAvg q p hpq.symm (F.cell a) g • cellInd q (F.cell a))
          (∑ i ∈ s, cellAvg q p hpq.symm (F.cell i) g • cellInd q (F.cell i)), ih] with ω hadd hih
      rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
  have hlhs_ae : (fun ω => g ω * (∑ i : (towerEmbedData p q hpq n).ι,
      cellAvg p q hpq (F.cell i) f • cellInd p (F.cell i) : LpSpace p) ω) =ᵐ[μΩ]
      fun ω => ∑ i : (towerEmbedData p q hpq n).ι,
        g ω * (cellAvg p q hpq (F.cell i) f • cellInd p (F.cell i) : LpSpace p) ω := by
    filter_upwards [hsum_p] with ω hω; rw [hω, Finset.mul_sum]
  have hrhs_ae : (fun ω => (∑ i : (towerEmbedData p q hpq n).ι,
      cellAvg q p hpq.symm (F.cell i) g • cellInd q (F.cell i) : LpSpace q) ω * f ω) =ᵐ[μΩ]
      fun ω => ∑ i : (towerEmbedData p q hpq n).ι,
        (cellAvg q p hpq.symm (F.cell i) g • cellInd q (F.cell i) : LpSpace q) ω * f ω := by
    filter_upwards [hsum_q] with ω hω; rw [hω, Finset.sum_mul]
  have hint_mul : ∀ (u : LpSpace q) (v : LpSpace p), Integrable (fun ω => u ω * v ω) μΩ :=
    fun u v => by
      have h1 : (ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal p)⁻¹ = 1 := by
        rw [← ENNReal.ofReal_inv_of_pos hpq.symm.pos, ← ENNReal.ofReal_inv_of_pos hpq.pos,
          ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.symm.pos.le) (inv_nonneg.mpr hpq.pos.le),
          hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one]
      haveI : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
        ⟨by rw [h1, inv_one]⟩
      exact memLp_one_iff_integrable.mp ((Lp.memLp u).mul' (Lp.memLp v))
  rw [integral_congr_ae hlhs_ae, integral_congr_ae hrhs_ae,
    integral_finset_sum _ fun i _ => hint_mul g _,
    integral_finset_sum _ fun i _ => hint_mul _ f]
  refine Finset.sum_congr rfl fun i _ => ?_
  set c := F.cell i
  have hexp : c.len ^ (-1 / q) * c.len ^ (-1 / p) = c.len⁻¹ := by
    rw [← Real.rpow_add c.len_pos, ← Real.rpow_neg_one]
    congr 1
    have := hpq.inv_add_inv_eq_one
    simp only [neg_div, one_div] at this ⊢
    linarith
  have hL : ∫ ω, g ω * (cellAvg p q hpq c f • cellInd p c : LpSpace p) ω ∂μΩ =
      (((c.len⁻¹ : ℝ) : ℂ)) * (∫ ω in c.set, g ω ∂μΩ) * (∫ ω in c.set, f ω ∂μΩ) := by
    have hae : (fun ω => g ω * (cellAvg p q hpq c f • cellInd p c : LpSpace p) ω) =ᵐ[μΩ]
        c.set.indicator (fun ω => g ω * ((((c.len⁻¹ : ℝ) : ℂ)) * ∫ ω' in c.set, f ω' ∂μΩ)) := by
      filter_upwards [Lp.coeFn_smul (cellAvg p q hpq c f) (cellInd p c),
        indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := c.measurableSet)
          (hμs := c.measure_ne_top) (c := (((c.len ^ (-1 / p) : ℝ) : ℂ)))] with ω h1 h2
      rw [h1, Pi.smul_apply, cellInd, h2, smul_eq_mul]
      by_cases hω : ω ∈ c.set
      · simp only [Set.indicator_of_mem hω]
        change g ω * ((((c.len ^ (-1 / q) : ℝ) : ℂ)) * (∫ ω' in c.set, f ω' ∂μΩ) *
          (((c.len ^ (-1 / p) : ℝ) : ℂ))) = _
        rw [mul_right_comm _ (∫ ω' in c.set, f ω' ∂μΩ), ← Complex.ofReal_mul, hexp]
      · simp [hω]
    rw [integral_congr_ae hae, integral_indicator c.measurableSet, integral_mul_const]
    ring
  have hR : ∫ ω, (cellAvg q p hpq.symm c g • cellInd q c : LpSpace q) ω * f ω ∂μΩ =
      (((c.len⁻¹ : ℝ) : ℂ)) * (∫ ω in c.set, g ω ∂μΩ) * (∫ ω in c.set, f ω ∂μΩ) := by
    have hae : (fun ω => (cellAvg q p hpq.symm c g • cellInd q c : LpSpace q) ω * f ω) =ᵐ[μΩ]
        c.set.indicator (fun ω => ((((c.len⁻¹ : ℝ) : ℂ)) * ∫ ω' in c.set, g ω' ∂μΩ) * f ω) := by
      filter_upwards [Lp.coeFn_smul (cellAvg q p hpq.symm c g) (cellInd q c),
        indicatorConstLp_coeFn (p := ENNReal.ofReal q) (hs := c.measurableSet)
          (hμs := c.measure_ne_top) (c := (((c.len ^ (-1 / q) : ℝ) : ℂ)))] with ω h1 h2
      rw [h1, Pi.smul_apply, cellInd, h2, smul_eq_mul]
      by_cases hω : ω ∈ c.set
      · simp only [Set.indicator_of_mem hω]
        change ((((c.len ^ (-1 / p) : ℝ) : ℂ)) * (∫ ω' in c.set, g ω' ∂μΩ) *
          (((c.len ^ (-1 / q) : ℝ) : ℂ))) * f ω = _
        rw [mul_right_comm _ (∫ ω' in c.set, g ω' ∂μΩ), ← Complex.ofReal_mul,
          mul_comm (c.len ^ (-1 / p)), hexp]
      · simp [hω]
    rw [integral_congr_ae hae, integral_indicator c.measurableSet, integral_const_mul]
  rw [hL, hR]

/-- Any submodule of `LpSpace r` containing all dyadic cell indicators is dense. -/
private theorem topologicalClosure_eq_top_of_dyadic (r : ℝ) [hr : Fact (1 < r)]
    (M : Submodule ℂ (LpSpace r))
    (hdyad : ∀ row m k (hk : k < 2 ^ m),
      indicatorConstLp (ENNReal.ofReal r) (dyadicCell row m k hk).measurableSet
        (dyadicCell row m k hk).measure_ne_top (1 : ℂ) ∈ M) :
    M.topologicalClosure = ⊤ := by
  have hr0 : 0 < r := by linarith [hr.out]
  have hIco : ∀ (row : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1),
      indicatorConstLp (ENNReal.ofReal r)
        ((MeasurableSet.singleton row).prod measurableSet_Ico)
        (by
          rw [μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
            Measure.restrict_apply measurableSet_Ico,
            inter_eq_left.mpr (Ico_subset_Ico le_rfl hb1), Real.volume_Ico]
          exact ENNReal.ofReal_ne_top)
        (1 : ℂ) ∈ M.topologicalClosure := by
    intro row b hb0 hb1
    have hmeas_b : MeasurableSet ({row} ×ˢ Ico (0 : ℝ) b) :=
      (MeasurableSet.singleton row).prod measurableSet_Ico
    have hμ_b : μΩ ({row} ×ˢ Ico (0 : ℝ) b) ≠ ⊤ := by
      rw [μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
        Measure.restrict_apply measurableSet_Ico,
        inter_eq_left.mpr (Ico_subset_Ico le_rfl hb1), Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
    rw [show (_ ∈ M.topologicalClosure) ↔ (_ ∈ closure (M : Set (LpSpace r))) from Iff.rfl,
      Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ((1 : ℝ) / (2 : ℝ) ^ m) ^ (1 / r) < ε := by
      have htend : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) / (2 : ℝ) ^ m) ^ (1 / r))
          Filter.atTop (nhds 0) := by
        have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
          simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
        simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hr0.ne')] using
          (Real.continuous_rpow_const (one_div_nonneg.mpr hr0.le)).continuousAt.tendsto.comp h0
      exact (htend.eventually (gt_mem_nhds hε)).exists
    let N : ℕ := ⌊b * (2 : ℝ) ^ m⌋₊
    have hNb : (N : ℝ) / (2 : ℝ) ^ m ≤ b := by
      rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
    have hN1 : N ≤ 2 ^ m := by
      have : (N : ℝ) ≤ (2 : ℝ) ^ m := (Nat.floor_le (by positivity)).trans
        (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m])
      exact_mod_cast this
    have hsub : {row} ×ˢ Ico (0 : ℝ) ((N : ℝ) / (2 : ℝ) ^ m) ⊆ {row} ×ˢ Ico (0 : ℝ) b :=
      prod_mono_right (Ico_subset_Ico_right hNb)
    have hmeas_N : MeasurableSet ({row} ×ˢ Ico (0 : ℝ) ((N : ℝ) / (2 : ℝ) ^ m)) :=
      (MeasurableSet.singleton row).prod measurableSet_Ico
    have hmem_N : ∀ (n : ℕ) (hn : n ≤ 2 ^ m),
        indicatorConstLp (ENNReal.ofReal r)
          ((MeasurableSet.singleton row).prod measurableSet_Ico)
          (by
            rw [μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
              Measure.restrict_apply measurableSet_Ico,
              inter_eq_left.mpr (Ico_subset_Ico le_rfl
                ((div_le_one (by positivity)).mpr (by exact_mod_cast hn))),
              Real.volume_Ico]
            exact ENNReal.ofReal_ne_top :
            μΩ ({row} ×ˢ Ico (0 : ℝ) ((n : ℝ) / (2 : ℝ) ^ m)) ≠ ⊤)
          (1 : ℂ) ∈ M := by
      intro n
      induction n with
      | zero =>
        intro _
        have hemp : ({row} ×ˢ Ico (0 : ℝ) (((0 : ℕ) : ℝ) / (2 : ℝ) ^ m) : Set Ω) = ∅ := by simp
        convert M.zero_mem
        apply Lp.ext
        refine (indicatorConstLp_coeFn.trans ?_).trans (Lp.coeFn_zero ℂ (ENNReal.ofReal r) μΩ).symm
        exact Filter.Eventually.of_forall fun ω => by simp [hemp]
      | succ n ih =>
        intro hn
        have hn' : n < 2 ^ m := Nat.lt_of_succ_le hn
        have hdisj : Disjoint ({row} ×ˢ Ico (0 : ℝ) ((n : ℝ) / (2 : ℝ) ^ m))
            (dyadicCell row m n hn').set := by
          rw [Set.disjoint_left]
          rintro ⟨r', x⟩ ⟨_, _, hx1⟩ ⟨_, hx2, _⟩
          dsimp [dyadicCell] at hx2; linarith
        have hunion : ({row} ×ˢ Ico (0 : ℝ) ((n : ℝ) / (2 : ℝ) ^ m)) ∪ (dyadicCell row m n hn').set =
            {row} ×ˢ Ico (0 : ℝ) ((((n + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ m) := by
          ext ⟨r', x⟩
          simp only [Cell.set, dyadicCell, mem_union, mem_prod, mem_singleton_iff, mem_Ico,
            Nat.cast_add, Nat.cast_one]
          constructor
          · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
            · exact ⟨rfl, h1, h2.trans (by gcongr; linarith)⟩
            · exact ⟨rfl, (by positivity : (0 : ℝ) ≤ _).trans h1, h2⟩
          · rintro ⟨rfl, h1, h2⟩
            by_cases hx : x < (n : ℝ) / (2 : ℝ) ^ m
            · exact Or.inl ⟨rfl, h1, hx⟩
            · exact Or.inr ⟨rfl, not_lt.mp hx, h2⟩
        have hadd := indicatorConstLp_disjoint_union (p := ENNReal.ofReal r)
          ((MeasurableSet.singleton row).prod measurableSet_Ico)
          (dyadicCell row m n hn').measurableSet
          (by
            rw [μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
              Measure.restrict_apply measurableSet_Ico,
              inter_eq_left.mpr (Ico_subset_Ico le_rfl
                ((div_le_one (by positivity)).mpr (by exact_mod_cast hn'.le))),
              Real.volume_Ico]
            exact ENNReal.ofReal_ne_top)
          (dyadicCell row m n hn').measure_ne_top hdisj (c := (1 : ℂ))
        have hmem := M.add_mem (ih hn'.le) (hdyad row m n hn')
        rw [← hadd] at hmem
        simpa only [hunion] using hmem
    refine ⟨_, hmem_N N hN1, ?_⟩
    rw [dist_eq_norm, norm_indicatorConstLp_sub_of_subset r hmeas_N hmeas_b hμ_b hsub]
    have hdiff_set : ({row} ×ˢ Ico (0 : ℝ) b) \ ({row} ×ˢ Ico (0 : ℝ) ((N : ℝ) / (2 : ℝ) ^ m)) =
        {row} ×ˢ Ico ((N : ℝ) / (2 : ℝ) ^ m) b := by
      ext ⟨r', x⟩
      simp only [mem_diff, mem_prod, mem_singleton_iff, mem_Ico, not_and, not_lt]
      constructor
      · rintro ⟨⟨rfl, h1, h2⟩, h3⟩; exact ⟨rfl, h3 rfl h1, h2⟩
      · rintro ⟨rfl, h1, h2⟩; exact ⟨⟨rfl, (by positivity : (0 : ℝ) ≤ _).trans h1, h2⟩, fun _ _ => h1⟩
    have hmeas_diff : (μΩ (({row} ×ˢ Ico (0 : ℝ) b) \
        ({row} ×ˢ Ico (0 : ℝ) ((N : ℝ) / (2 : ℝ) ^ m)))).toReal ≤ 1 / (2 : ℝ) ^ m := by
      rw [hdiff_set, μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
        Measure.restrict_apply measurableSet_Ico,
        inter_eq_left.mpr (Ico_subset_Ico (by positivity) hb1),
        Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hNb)]
      have hlt : b * (2 : ℝ) ^ m < (N : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]; linarith
    exact (Real.rpow_le_rpow ENNReal.toReal_nonneg hmeas_diff (one_div_nonneg.mpr hr0.le)).trans_lt hm
  have hrow : ∀ (row : ℕ) {E : Set ℝ} (hE : MeasurableSet E),
      indicatorConstLp (ENNReal.ofReal r)
        ((MeasurableSet.singleton row).prod (hE.inter measurableSet_Ico))
        (μΩ_row_inter_ne_top row E) (1 : ℂ) ∈ M.topologicalClosure := by
    intro row E hE
    induction E, hE using MeasurableSpace.induction_on_inter
        (borel_eq_generateFrom_Iio ℝ) isPiSystem_Iio with
    | empty =>
      convert M.topologicalClosure.zero_mem
      apply Lp.ext
      refine (indicatorConstLp_coeFn.trans ?_).trans (Lp.coeFn_zero ℂ (ENNReal.ofReal r) μΩ).symm
      exact Filter.Eventually.of_forall fun ω => by simp
    | basic t ht =>
      rcases ht with ⟨b, rfl⟩
      let b' : ℝ := min (max b 0) 1
      have hset : ({row} ×ˢ (Iio b ∩ Ico (0 : ℝ) 1) : Set Ω) = {row} ×ˢ Ico (0 : ℝ) b' := by
        ext ⟨r', x⟩
        simp only [mem_prod, mem_singleton_iff, mem_inter_iff, mem_Iio, mem_Ico, b',
          lt_min_iff, lt_max_iff]
        constructor
        · rintro ⟨rfl, hxb, hx0, hx1⟩; exact ⟨rfl, hx0, Or.inl hxb, hx1⟩
        · rintro ⟨rfl, hx0, hxb | hx0', hx1⟩
          · exact ⟨rfl, hxb, hx0, hx1⟩
          · linarith
      have hres := hIco row (b := b') (le_min (le_max_right _ _) zero_le_one) (min_le_right _ _)
      convert hres using 2
    | compl t ht ih =>
      have hfull := hIco row zero_le_one le_rfl
      have hmem := M.topologicalClosure.sub_mem hfull ih
      have hdisj : Disjoint ({row} ×ˢ (t ∩ Ico (0 : ℝ) 1)) ({row} ×ˢ (tᶜ ∩ Ico (0 : ℝ) 1)) := by
        rw [Set.disjoint_left]; rintro ⟨r', x⟩ ⟨_, h1, _⟩ ⟨_, h2, _⟩; exact h2 h1
      have hunion : ({row} ×ˢ (t ∩ Ico (0 : ℝ) 1)) ∪ ({row} ×ˢ (tᶜ ∩ Ico (0 : ℝ) 1)) =
          {row} ×ˢ Ico (0 : ℝ) 1 := by
        ext ⟨r', x⟩; simp only [mem_union, mem_prod, mem_singleton_iff, mem_inter_iff, mem_compl_iff]; tauto
      have hadd := indicatorConstLp_disjoint_union (p := ENNReal.ofReal r)
        ((MeasurableSet.singleton row).prod (ht.inter measurableSet_Ico))
        ((MeasurableSet.singleton row).prod (ht.compl.inter measurableSet_Ico))
        (μΩ_row_inter_ne_top row t) (μΩ_row_inter_ne_top row tᶜ) hdisj (c := (1 : ℂ))
      have hsub_eq : indicatorConstLp (ENNReal.ofReal r)
          ((MeasurableSet.singleton row).prod (ht.compl.inter measurableSet_Ico))
          (μΩ_row_inter_ne_top row tᶜ) (1 : ℂ) =
          indicatorConstLp (ENNReal.ofReal r)
            ((MeasurableSet.singleton row).prod measurableSet_Ico)
            (by
              rw [μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
                Measure.restrict_apply measurableSet_Ico, inter_self, Real.volume_Ico]
              exact ENNReal.ofReal_ne_top) (1 : ℂ) -
          indicatorConstLp (ENNReal.ofReal r)
            ((MeasurableSet.singleton row).prod (ht.inter measurableSet_Ico))
            (μΩ_row_inter_ne_top row t) (1 : ℂ) := by
        rw [eq_sub_iff_add_eq, add_comm, ← hadd]; simp only [hunion]
      rw [hsub_eq]; exact hmem
    | iUnion f hdisj hf ih =>
      let S : ℕ → Set Ω := fun k => {row} ×ˢ ((⋃ i < k, f i) ∩ Ico (0 : ℝ) 1)
      let T : Set Ω := {row} ×ˢ ((⋃ i, f i) ∩ Ico (0 : ℝ) 1)
      have hSm : ∀ k, MeasurableSet (S k) := fun k =>
        (MeasurableSet.singleton row).prod
          ((MeasurableSet.biUnion (to_countable _) fun i _ => hf i).inter measurableSet_Ico)
      have hTm : MeasurableSet T :=
        (MeasurableSet.singleton row).prod ((MeasurableSet.iUnion hf).inter measurableSet_Ico)
      have hSsub : ∀ k, S k ⊆ T := fun k =>
        prod_mono_right (inter_subset_inter_left _ (iUnion₂_subset fun i _ => subset_iUnion f i))
      have hTμ : μΩ T ≠ ⊤ := μΩ_row_inter_ne_top row (⋃ i, f i)
      have hSmem : ∀ k, indicatorConstLp (ENNReal.ofReal r) (hSm k)
          (μΩ_row_inter_ne_top row (⋃ i < k, f i)) (1 : ℂ) ∈ M.topologicalClosure := by
        intro k
        induction k with
        | zero =>
          convert M.topologicalClosure.zero_mem
          apply Lp.ext
          refine (indicatorConstLp_coeFn.trans ?_).trans (Lp.coeFn_zero ℂ (ENNReal.ofReal r) μΩ).symm
          exact Filter.Eventually.of_forall fun ω => by simp [S]
        | succ k ihk =>
          have hd : Disjoint (S k) ({row} ×ˢ (f k ∩ Ico (0 : ℝ) 1)) := by
            rw [Set.disjoint_left]
            rintro ⟨r', x⟩ ⟨_, hx1, _⟩ ⟨_, hx2, _⟩
            simp only [mem_iUnion] at hx1
            obtain ⟨i, hik, hxi⟩ := hx1
            exact Set.disjoint_left.mp (hdisj hik.ne) hxi hx2
          have hu : S k ∪ ({row} ×ˢ (f k ∩ Ico (0 : ℝ) 1)) = S (k + 1) := by
            ext ⟨r', x⟩
            simp only [S, mem_union, mem_prod, mem_singleton_iff, mem_inter_iff, mem_iUnion]
            constructor
            · rintro (⟨rfl, ⟨i, hik, hxi⟩, hx⟩ | ⟨rfl, hxk, hx⟩)
              · exact ⟨rfl, ⟨i, Nat.lt_succ_of_lt hik, hxi⟩, hx⟩
              · exact ⟨rfl, ⟨k, Nat.lt_succ_self k, hxk⟩, hx⟩
            · rintro ⟨rfl, ⟨i, hik, hxi⟩, hx⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
              · exact Or.inl ⟨rfl, ⟨i, hlt, hxi⟩, hx⟩
              · exact Or.inr ⟨rfl, hxi, hx⟩
          have hadd := indicatorConstLp_disjoint_union (p := ENNReal.ofReal r)
            (hSm k) ((MeasurableSet.singleton row).prod ((hf k).inter measurableSet_Ico))
            (μΩ_row_inter_ne_top row _) (μΩ_row_inter_ne_top row _) hd (c := (1 : ℂ))
          have hmem := M.topologicalClosure.add_mem ihk (ih k)
          rw [← hadd] at hmem; convert hmem using 1; simp only [hu]
      have htend : Filter.Tendsto
          (fun k => indicatorConstLp (ENNReal.ofReal r) (hSm k)
            (μΩ_row_inter_ne_top row (⋃ i < k, f i)) (1 : ℂ))
          Filter.atTop (nhds (indicatorConstLp (ENNReal.ofReal r) hTm hTμ (1 : ℂ))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hnorm : ∀ k, ‖indicatorConstLp (ENNReal.ofReal r) (hSm k)
              (μΩ_row_inter_ne_top row (⋃ i < k, f i)) (1 : ℂ) -
            indicatorConstLp (ENNReal.ofReal r) hTm hTμ (1 : ℂ)‖ =
            (μΩ (T \ S k)).toReal ^ (1 / r) := fun k => by
          rw [norm_sub_rev]; exact norm_indicatorConstLp_sub_of_subset r (hSm k) hTm hTμ (hSsub k)
        simp_rw [hnorm]
        have hanti : Antitone (fun k => T \ S k) := fun a b hab =>
          diff_subset_diff_right (prod_mono_right (inter_subset_inter_left _
            (iUnion₂_mono' fun i hi => ⟨i, hi.trans_le hab, subset_rfl⟩)))
        have hinter : ⋂ k, (T \ S k) = ∅ := by
          ext ⟨r', x⟩
          simp only [mem_iInter, mem_diff, T, S, mem_prod, mem_singleton_iff, mem_inter_iff,
            mem_iUnion, mem_empty_iff_false, iff_false]
          intro h; obtain ⟨rfl, ⟨i, hxi⟩, hx⟩ := (h 0).1
          exact (h (i + 1)).2 ⟨rfl, ⟨i, Nat.lt_succ_self i, hxi⟩, hx⟩
        have htend_μ : Filter.Tendsto (fun k => μΩ (T \ S k)) Filter.atTop (nhds 0) := by
          simpa [Function.comp_def, hinter] using MeasureTheory.tendsto_measure_iInter_atTop
            (fun k => (hTm.diff (hSm k)).nullMeasurableSet) hanti
            ⟨0, ((measure_mono diff_subset).trans_lt hTμ.lt_top).ne⟩
        have htend_real : Filter.Tendsto (fun k => (μΩ (T \ S k)).toReal) Filter.atTop (nhds 0) := by
          simpa [Function.comp_def] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_μ
        simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hr0.ne')] using
          (Real.continuous_rpow_const (one_div_nonneg.mpr hr0.le)).continuousAt.tendsto.comp htend_real
      exact M.isClosed_topologicalClosure.mem_of_tendsto htend (Filter.Eventually.of_forall hSmem)
  rw [eq_top_iff]
  intro x _
  refine Lp.induction (hp_ne_top r) (motive := fun f : LpSpace r => f ∈ M.topologicalClosure) ?_ ?_ ?_ x
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    have h1 : indicatorConstLp (ENNReal.ofReal r) hs hμs.ne c =
        c • indicatorConstLp (ENNReal.ofReal r) hs hμs.ne (1 : ℂ) := by
      rw [smul_indicatorConstLp', mul_one]
    rw [h1]
    refine M.topologicalClosure.smul_mem c ?_
    let E : ℕ → Set ℝ := fun row => {x : ℝ | (row, x) ∈ s}
    have hEm : ∀ row, MeasurableSet (E row) := fun row =>
      hs.preimage (measurable_const.prodMk measurable_id)
    let S : ℕ → Set Ω := fun k => ⋃ row < k, ({row} ×ˢ (E row ∩ Ico (0 : ℝ) 1))
    let T : Set Ω := s ∩ (univ ×ˢ Ico (0 : ℝ) 1)
    have hSm : ∀ k, MeasurableSet (S k) := fun k =>
      MeasurableSet.biUnion (to_countable _) fun row _ =>
        (MeasurableSet.singleton row).prod ((hEm row).inter measurableSet_Ico)
    have hTm : MeasurableSet T := hs.inter (MeasurableSet.univ.prod measurableSet_Ico)
    have hSsub : ∀ k, S k ⊆ T := by
      rintro k ⟨row, x⟩ h
      simp only [S, mem_iUnion, mem_prod, mem_singleton_iff, mem_inter_iff] at h
      obtain ⟨r', _, rfl, hxr, hx⟩ := h; exact ⟨hxr, trivial, hx⟩
    have hTμ : μΩ T ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hμs).ne
    have hSμ : ∀ k, μΩ (S k) ≠ ⊤ := fun k => ((measure_mono (hSsub k)).trans_lt hTμ.lt_top).ne
    have hsT : indicatorConstLp (ENNReal.ofReal r) hs hμs.ne (1 : ℂ) =
        indicatorConstLp (ENNReal.ofReal r) hTm hTμ (1 : ℂ) := by
      apply Lp.ext
      have hcompl : μΩ (univ ×ˢ (Ico (0 : ℝ) 1)ᶜ) = 0 := by
        rw [μΩ, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico.compl,
          compl_inter_self, measure_empty, mul_zero]
      have hae : ∀ᵐ ω ∂μΩ, ω ∈ (univ ×ˢ Ico (0 : ℝ) 1 : Set Ω) := by
        rw [ae_iff]; refine (congrArg μΩ ?_).trans hcompl; ext ⟨row, x⟩; simp
      refine (indicatorConstLp_coeFn.trans ?_).trans indicatorConstLp_coeFn.symm
      filter_upwards [hae] with ω hω
      by_cases hmem : ω ∈ s <;> simp [T, hmem, hω]
    rw [hsT]
    have hSmem : ∀ k, indicatorConstLp (ENNReal.ofReal r) (hSm k) (hSμ k) (1 : ℂ) ∈
        M.topologicalClosure := by
      intro k
      induction k with
      | zero =>
        convert M.topologicalClosure.zero_mem
        apply Lp.ext
        refine (indicatorConstLp_coeFn.trans ?_).trans (Lp.coeFn_zero ℂ (ENNReal.ofReal r) μΩ).symm
        exact Filter.Eventually.of_forall fun ω => by simp [S]
      | succ k ihk =>
        have hd : Disjoint (S k) ({k} ×ˢ (E k ∩ Ico (0 : ℝ) 1)) := by
          rw [Set.disjoint_left]
          rintro ⟨row, x⟩ h1 ⟨h2, _⟩
          simp only [S, mem_iUnion, mem_prod, mem_singleton_iff] at h1 h2
          obtain ⟨r', hr', rfl, _⟩ := h1; omega
        have hu : S k ∪ ({k} ×ˢ (E k ∩ Ico (0 : ℝ) 1)) = S (k + 1) := by
          ext ⟨row, x⟩
          simp only [S, mem_union, mem_iUnion, mem_prod, mem_singleton_iff, mem_inter_iff]
          constructor
          · rintro (⟨r', hr', rfl, h⟩ | ⟨rfl, h⟩)
            · exact ⟨row, Nat.lt_succ_of_lt hr', rfl, h⟩
            · exact ⟨row, Nat.lt_succ_self row, rfl, h⟩
          · rintro ⟨r', hr', rfl, h⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | rfl
            · exact Or.inl ⟨row, hlt, rfl, h⟩
            · exact Or.inr ⟨rfl, h⟩
        have hadd := indicatorConstLp_disjoint_union (p := ENNReal.ofReal r)
          (hSm k) ((MeasurableSet.singleton k).prod ((hEm k).inter measurableSet_Ico))
          (hSμ k) (μΩ_row_inter_ne_top k (E k)) hd (c := (1 : ℂ))
        have hmem := M.topologicalClosure.add_mem ihk (hrow k (hEm k))
        rw [← hadd] at hmem; convert hmem using 1; simp only [hu]
    have htend : Filter.Tendsto
        (fun k => indicatorConstLp (ENNReal.ofReal r) (hSm k) (hSμ k) (1 : ℂ))
        Filter.atTop (nhds (indicatorConstLp (ENNReal.ofReal r) hTm hTμ (1 : ℂ))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm : ∀ k, ‖indicatorConstLp (ENNReal.ofReal r) (hSm k) (hSμ k) (1 : ℂ) -
          indicatorConstLp (ENNReal.ofReal r) hTm hTμ (1 : ℂ)‖ =
          (μΩ (T \ S k)).toReal ^ (1 / r) := fun k => by
        rw [norm_sub_rev]; exact norm_indicatorConstLp_sub_of_subset r (hSm k) hTm hTμ (hSsub k)
      simp_rw [hnorm]
      have hanti : Antitone (fun k => T \ S k) := fun a b hab =>
        diff_subset_diff_right (iUnion₂_mono' fun row hr => ⟨row, hr.trans_le hab, subset_rfl⟩)
      have hinter : ⋂ k, (T \ S k) = ∅ := by
        ext ⟨row, x⟩
        simp only [mem_iInter, mem_diff, T, S, mem_iUnion, mem_prod, mem_singleton_iff,
          mem_inter_iff, mem_univ, true_and, mem_empty_iff_false, iff_false]
        intro h; obtain ⟨hxs, hx⟩ := (h 0).1
        exact (h (row + 1)).2 ⟨row, Nat.lt_succ_self row, rfl, hxs, hx⟩
      have htend_μ : Filter.Tendsto (fun k => μΩ (T \ S k)) Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, hinter] using MeasureTheory.tendsto_measure_iInter_atTop
          (fun k => (hTm.diff (hSm k)).nullMeasurableSet) hanti
          ⟨0, ((measure_mono diff_subset).trans_lt hTμ.lt_top).ne⟩
      have htend_real : Filter.Tendsto (fun k => (μΩ (T \ S k)).toReal) Filter.atTop (nhds 0) := by
        simpa [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_μ
      simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hr0.ne')] using
        (Real.continuous_rpow_const (one_div_nonneg.mpr hr0.le)).continuousAt.tendsto.comp htend_real
    exact M.isClosed_topologicalClosure.mem_of_tendsto htend (Filter.Eventually.of_forall hSmem)
  · intro f g _ _ _ hf hg; exact M.topologicalClosure.add_mem hf hg
  · exact M.isClosed_topologicalClosure

theorem tower_dense_dual (hpq : p.HolderConjugate q) :
    ∀ ζ : StrongDual ℂ (LpSpace p),
      Filter.Tendsto
        (fun n => ‖ζ - ζ.comp ((J_tower p q hpq n).toContinuousLinearMap ∘L R_tower p q hpq n)‖)
        Filter.atTop (nhds 0) := by
  haveI hq : Fact (1 < q) := ⟨hpq.symm.lt⟩
  intro ζ
  obtain ⟨g, hg⟩ := exists_lp_dual_rep p q hpq ζ
  let Q : ∀ n, LpSpace q →L[ℂ] LpSpace q := fun n =>
    (J_cell q (towerEmbedData p q hpq n).F).toContinuousLinearMap.comp
      (R_cell q p hpq.symm (towerEmbedData p q hpq n).F)
  -- Step 1: `‖ζ - ζ.comp P_n‖ ≤ ‖g - Q n g‖`
  have hnorm_le : ∀ n,
      ‖ζ - ζ.comp ((J_tower p q hpq n).toContinuousLinearMap ∘L R_tower p q hpq n)‖ ≤
        ‖g - Q n g‖ := fun n => by
    have heq : ζ - ζ.comp ((J_tower p q hpq n).toContinuousLinearMap ∘L R_tower p q hpq n) =
        lpPairing p q hpq (Lp.memLp (g - Q n g)) := by
      ext f
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap]
      rw [hg f, hg (J_tower p q hpq n (R_tower p q hpq n f)),
        integral_mul_tower_proj p q hpq n g f]
      have hint : ∀ u : LpSpace q, Integrable (fun ω => u ω * f ω) μΩ := fun u => by
        have h1 : (ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal p)⁻¹ = 1 := by
          rw [← ENNReal.ofReal_inv_of_pos hpq.symm.pos, ← ENNReal.ofReal_inv_of_pos hpq.pos,
            ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.symm.pos.le) (inv_nonneg.mpr hpq.pos.le),
            hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one]
        haveI : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
          ⟨by rw [h1, inv_one]⟩
        exact memLp_one_iff_integrable.mp ((Lp.memLp u).mul' (Lp.memLp f))
      change ∫ ω, g ω * f ω ∂μΩ - ∫ ω, (Q n g) ω * f ω ∂μΩ = _
      rw [← integral_sub (hint g) (hint (Q n g))]
      change ∫ ω, (g ω * f ω - (Q n g) ω * f ω) ∂μΩ = ∫ ω, (g - Q n g : LpSpace q) ω * f ω ∂μΩ
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g (Q n g)] with ω hω
      rw [hω, Pi.sub_apply, sub_mul]
    rw [heq, Lp.norm_def]
    dsimp only [lpPairing]
    exact LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _
  -- Step 2: `Q n g → g` in `LpSpace q`
  let Mq : Submodule ℂ (LpSpace q) :=
    ⨆ n, LinearMap.range (J_cell q (towerEmbedData p q hpq n).F).toLinearMap
  have hMq_mono : ∀ {N n : ℕ}, N ≤ n →
      ∀ v : WithLp (ENNReal.ofReal q) ((towerEmbedData p q hpq N).ι → ℂ),
        ∃ w : WithLp (ENNReal.ofReal q) ((towerEmbedData p q hpq n).ι → ℂ),
          J_cell q (towerEmbedData p q hpq n).F w = J_cell q (towerEmbedData p q hpq N).F v := by
    intro N n h v
    induction h with
    | refl => exact ⟨v, rfl⟩
    | @step m _ ih =>
      obtain ⟨w, hw⟩ := ih
      set L := linkSeq p q hpq m
      refine ⟨pwEquiv q L.d (Vmap q L.d _ w), ?_⟩
      rw [← hw]
      exact J_cell_step_Vmap q (towerEmbedData p q hpq m).F L.d (by linarith [L.two_le_d]) w
  have hMq_top : Mq.topologicalClosure = ⊤ := by
    refine topologicalClosure_eq_top_of_dyadic q Mq fun row m k hk => ?_
    obtain ⟨n, i, hi⟩ := exists_dyadicCell p q hpq row m k hk
    let e_i : WithLp (ENNReal.ofReal q) ((towerEmbedData p q hpq n).ι → ℂ) :=
      WithLp.toLp (ENNReal.ofReal q) (fun j => if j = i then (1 : ℂ) else 0)
    have hv : J_cell q (towerEmbedData p q hpq n).F e_i = cellInd q (dyadicCell row m k hk) := by
      change ∑ j : (towerEmbedData p q hpq n).ι,
          (if j = i then (1 : ℂ) else 0) • cellInd q ((towerEmbedData p q hpq n).F.cell j) = _
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji; simp [hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    set c := dyadicCell row m k hk
    have h1 : indicatorConstLp (ENNReal.ofReal q) c.measurableSet c.measure_ne_top (1 : ℂ) =
        (((c.len ^ (1 / q) : ℝ) : ℂ)) • cellInd q c := by
      rw [cellInd, smul_indicatorConstLp', ← Complex.ofReal_mul, ← Real.rpow_add c.len_pos,
        show (1 / q + -1 / q : ℝ) = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
    rw [h1, ← hv]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem n ⟨e_i, rfl⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hg_mem : g ∈ closure (Mq : Set (LpSpace q)) := by
    change g ∈ Mq.topologicalClosure; rw [hMq_top]; trivial
  obtain ⟨y, hy, hgy⟩ := Metric.mem_closure_iff.mp hg_mem (ε / 2) (half_pos hε)
  have hdir : Directed (· ≤ ·)
      (fun n => LinearMap.range (J_cell q (towerEmbedData p q hpq n).F).toLinearMap) := by
    intro n m
    refine ⟨max n m, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hMq_mono (le_max_left n m) v
      exact ⟨w, hw⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hMq_mono (le_max_right n m) v
      exact ⟨w, hw⟩
  obtain ⟨N, v, hv⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hy
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  obtain ⟨w, hw⟩ := hMq_mono hn v
  have hQw : Q n (J_cell q (towerEmbedData p q hpq n).F w) =
      J_cell q (towerEmbedData p q hpq n).F w := by
    change J_cell q (towerEmbedData p q hpq n).F
      (R_cell q p hpq.symm (towerEmbedData p q hpq n).F
        (J_cell q (towerEmbedData p q hpq n).F w)) = _
    rw [R_cell_J_cell]
  have hQ_norm : ∀ u : LpSpace q, ‖Q n u‖ ≤ ‖u‖ := fun u => by
    change ‖J_cell q (towerEmbedData p q hpq n).F
      (R_cell q p hpq.symm (towerEmbedData p q hpq n).F u)‖ ≤ ‖u‖
    rw [LinearIsometry.norm_map]
    simpa using (R_cell q p hpq.symm (towerEmbedData p q hpq n).F).le_of_opNorm_le
      (norm_R_cell_le_one q p hpq.symm _) u
  have hsub : g - Q n g =
      (g - J_cell q (towerEmbedData p q hpq n).F w) -
      Q n (g - J_cell q (towerEmbedData p q hpq n).F w) := by
    rw [map_sub, hQw]; abel
  have hQg : ‖g - Q n g‖ ≤ 2 * ‖g - y‖ := by
    change J_cell q (towerEmbedData p q hpq N).F v = y at hv
    calc ‖g - Q n g‖
        = ‖(g - J_cell q (towerEmbedData p q hpq n).F w) -
            Q n (g - J_cell q (towerEmbedData p q hpq n).F w)‖ := by rw [hsub]
      _ ≤ ‖g - J_cell q (towerEmbedData p q hpq n).F w‖ +
            ‖Q n (g - J_cell q (towerEmbedData p q hpq n).F w)‖ := norm_sub_le _ _
      _ ≤ ‖g - J_cell q (towerEmbedData p q hpq n).F w‖ +
            ‖g - J_cell q (towerEmbedData p q hpq n).F w‖ := by
          gcongr; exact hQ_norm _
      _ = 2 * ‖g - y‖ := by rw [hw, hv, two_mul]
  calc ‖ζ - ζ.comp ((J_tower p q hpq n).toContinuousLinearMap ∘L R_tower p q hpq n)‖
      ≤ ‖g - Q n g‖ := hnorm_le n
    _ ≤ 2 * ‖g - y‖ := hQg
    _ < ε := by rw [dist_eq_norm] at hgy; linarith

theorem exists_embed (hpq : p.HolderConjugate q) :
    ∃ (J : ∀ n, (tower p q hpq).K n →ₗᵢ[ℂ] LpSpace p)
      (R : ∀ n, LpSpace p →L[ℂ] (tower p q hpq).K n),
      IsEmbed (tower p q hpq).V (tower p q hpq).Vdual J R :=
  ⟨J_tower p q hpq, R_tower p q hpq,
    { comp := J_tower_comp p q hpq
      retract := R_tower_J_tower p q hpq
      norm_R := norm_R_tower_le_one p q hpq
      proj_comp := R_tower_proj_comp p q hpq
      comp_dual := tower_comp_dual p q hpq
      dense := tower_dense p q hpq
      dense_dual := tower_dense_dual p q hpq }⟩

end Stage3

end IspMinimal
