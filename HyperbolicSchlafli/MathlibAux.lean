/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# MathlibAux

Geometry-independent helper lemmas extending Mathlib:
- extensionality on `Fin 3` / `Fin 4` and explicit `4 × 4` determinant expansion;
- inverse hyperbolic cosine `arcosh` and identities `cosh_arcosh`, `arcosh_cosh`;
- scalar / Fréchet derivative utilities (`hasFDerivAt_div_real`, `hasDerivAt_comp_real`,
  `hasDerivAt_sqrt_pos`);
- Lebesgue nullity of affine hyperplanes (`volume_linear_level_eq_zero`).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Topology

namespace HyperbolicSchlafli

/-! ### Векторы `Fin 3`, `Fin 4` и определитель `4 × 4` -/

lemma fin3_ext {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  funext i; fin_cases i <;> assumption

lemma fin4_ext {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  funext i; fin_cases i <;> assumption

lemma det_fin4_expand (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
               M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
               M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
               M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
               M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
               M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
               M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  have h0 : M.submatrix Fin.succ (Fin.succAbove 0) =
      Matrix.of ![![M 1 1, M 1 2, M 1 3], ![M 2 1, M 2 2, M 2 3], ![M 3 1, M 3 2, M 3 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h1 : M.submatrix Fin.succ (Fin.succAbove 1) =
      Matrix.of ![![M 1 0, M 1 2, M 1 3], ![M 2 0, M 2 2, M 2 3], ![M 3 0, M 3 2, M 3 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : M.submatrix Fin.succ (Fin.succAbove 2) =
      Matrix.of ![![M 1 0, M 1 1, M 1 3], ![M 2 0, M 2 1, M 2 3], ![M 3 0, M 3 1, M 3 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h3 : M.submatrix Fin.succ (Fin.succAbove 3) =
      Matrix.of ![![M 1 0, M 1 1, M 1 2], ![M 2 0, M 2 1, M 2 2], ![M 3 0, M 3 1, M 3 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [h0, h1, h2, h3]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num
  ring

/-! ### Ареакосинус `arcosh` -/

/-- Ареакосинус `arch(x) = ln(x + √(x² - 1))` для `x ≥ 1`. -/
def arcosh (x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (x ^ 2 - 1))

/-- Тождество `ch(arch(x)) = x` при `x ≥ 1`. -/
theorem cosh_arcosh {x : ℝ} (hx : 1 ≤ x) : Real.cosh (arcosh x) = x := by
  unfold arcosh
  set s := Real.sqrt (x ^ 2 - 1)
  have hnonneg : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hs2 : s ^ 2 = x ^ 2 - 1 := Real.sq_sqrt hnonneg
  have hpos : 0 < x + s := by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  have hmul : (x + s) * (x - s) = 1 := by linear_combination -hs2
  have hinv : (x + s)⁻¹ = x - s := by
    calc (x + s)⁻¹ = (x + s)⁻¹ * ((x + s) * (x - s)) := by rw [hmul, mul_one]
      _ = ((x + s)⁻¹ * (x + s)) * (x - s) := by rw [mul_assoc]
      _ = x - s := by rw [inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hpos, hinv]
  ring

/-- Тождество `arch(ch(t)) = t` при `t ≥ 0`. -/
theorem arcosh_cosh {t : ℝ} (ht : 0 ≤ t) : arcosh (Real.cosh t) = t := by
  unfold arcosh
  have hsq : Real.cosh t ^ 2 - 1 = Real.sinh t ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq t]
  have hsinh : 0 ≤ Real.sinh t := by
    rw [Real.sinh_eq]
    have hle : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [hsq, Real.sqrt_sq hsinh, Real.cosh_add_sinh, Real.log_exp]

/-! ### Дифференцирование скалярных и векторных функций -/

lemma hasFDerivAt_eq_of {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {f' g' : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f f' x) (hfun : f = g) (hder : f' = g') : HasFDerivAt g g' x := by
  subst hfun; subst hder; exact h

lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y)
      ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    (hasDerivAt_inv hx).comp_hasFDerivAt x hg
  refine hasFDerivAt_eq_of (HasFDerivAt.mul hf hinv) ?_ ?_
  · funext y; simp [div_eq_mul_inv]
  · ext v; simp; field_simp [hx]; ring

lemma hasDerivAt_congr_deriv {f : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hd : f' = g') : HasDerivAt f g' x :=
  hd ▸ h

lemma hasDerivAt_pi_real {ι : Type*} [Finite ι] {f : ℝ → ι → ℝ} {f' : ι → ℝ} {x : ℝ}
    (h : ∀ i, HasDerivAt (fun t => f t i) (f' i) x) :
    HasDerivAt f f' x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt f
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' i)) x :=
    hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt
  have heq : (ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' i)) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f' := by
    apply ContinuousLinearMap.ext
    intro t
    funext i
    simp
  rwa [heq] at hpi

/-- Цепное правило для скалярных функций `ℝ → ℝ` напрямую через `slope` (без `NormedAlgebra`). -/
theorem hasDerivAt_comp_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun y => f (g y)) (f' * g') x := by
  let q : ℝ → ℝ := fun z => if z = g x then f' else slope f (g x) z
  have hq_within : Filter.Tendsto q (𝓝[≠] (g x)) (𝓝 f') := by
    refine (hasDerivAt_iff_tendsto_slope.mp hf).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [q, show z ≠ g x from hz]
  have hq_nhds : Filter.Tendsto q (𝓝 (g x)) (𝓝 f') := by
    rw [Metric.tendsto_nhds] at hq_within ⊢
    intro ε hε
    have h1 := hq_within ε hε
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with z hz
    by_cases hza : z = g x
    · subst hza; simp [q, hε]
    · exact hz hza
  have hqg : Filter.Tendsto (fun y => q (g y)) (𝓝[≠] x) (𝓝 f') :=
    (hq_nhds.comp hg.continuousAt).mono_left nhdsWithin_le_nhds
  have hsg : Filter.Tendsto (slope g x) (𝓝[≠] x) (𝓝 g') :=
    hasDerivAt_iff_tendsto_slope.mp hg
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hqg.mul hsg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hy
  by_cases hgy : g y = g x
  · simp [q, slope_def_field, hgy]
  · have hgy' : g y - g x ≠ 0 := sub_ne_zero.mpr hgy
    simp only [q, hgy, ↓reduceIte, slope_def_field]
    field_simp [hyx, hgy']

/-- Производная квадратного корня при `x > 0`, доказанная напрямую через `slope`. -/
theorem hasDerivAt_sqrt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (2 * Real.sqrt x)⁻¹ x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : Filter.Tendsto (fun y : ℝ => (Real.sqrt y + Real.sqrt x)⁻¹)
      (𝓝[≠] x) (𝓝 (2 * Real.sqrt x)⁻¹) := by
    have h1 : Filter.Tendsto (fun y : ℝ => Real.sqrt y + Real.sqrt x)
        (𝓝 x) (𝓝 (2 * Real.sqrt x)) := by
      have hc : Continuous (fun y : ℝ => Real.sqrt y + Real.sqrt x) :=
        Real.continuous_sqrt.add continuous_const
      simpa [two_mul] using hc.continuousAt.tendsto
    have hne : 2 * Real.sqrt x ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hx))
    exact (h1.inv₀ hne).mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  have hnbhd : Ioi (0 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx
  filter_upwards [nhdsWithin_le_nhds hnbhd, self_mem_nhdsWithin] with y hy hyx
  have hy_pos : 0 < y := hy
  have hsum_pos : 0 < Real.sqrt y + Real.sqrt x :=
    add_pos (Real.sqrt_pos.mpr hy_pos) (Real.sqrt_pos.mpr hx)
  have hsq1 : Real.sqrt y ^ 2 = y := Real.sq_sqrt (le_of_lt hy_pos)
  have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  rw [slope_def_field]
  field_simp [sub_ne_zero.mpr hyx, ne_of_gt hsum_pos]
  nlinarith [hsq1, hsq2]

/-! ### Нулевая мера Лебега аффинных гиперплоскостей в `ℝⁿ` -/

lemma volume_linear_level_eq_zero {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hL : L ≠ 0) (c : ℝ) :
    volume {x : Fin n → ℝ | L x = c} = 0 := by
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro htop
    apply hL
    apply LinearMap.ext
    intro x
    have hx : x ∈ LinearMap.ker L := by rw [htop]; trivial
    exact hx
  by_cases hne : ∃ x₀ : Fin n → ℝ, L x₀ = c
  · rcases hne with ⟨x₀, hx₀⟩
    have heq : {x : Fin n → ℝ | L x = c} =
        (fun x => x + (-x₀)) ⁻¹' (LinearMap.ker L : Set (Fin n → ℝ)) := by
      ext x
      change L x = c ↔ L (x + -x₀) = 0
      rw [map_add, map_neg, hx₀]
      constructor <;> intro h <;> linarith
    rw [heq, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume (LinearMap.ker L) hker
  · have hempty : {x : Fin n → ℝ | L x = c} = ∅ := by
      ext x
      change L x = c ↔ False
      exact ⟨fun hx => hne ⟨x, hx⟩, False.elim⟩
    rw [hempty, measure_empty]

end HyperbolicSchlafli

end
