/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
import HyperbolicSchlafli.Tetrahedron.VolumeDerivSplit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# EdgeVertical

Exact computation of edge lengths, dihedral angles, their derivatives with respect to `q`,
and contour integral contributions for the two edges `A₁A₂` and `A₁A₃` lying on the vertical
faces `F₂` and `F₃` (Lemmas 2.3.2 and 2.3.3).
-/

noncomputable section

open Set MeasureTheory intervalIntegral
open scoped Topology

namespace HyperbolicSchlafli

private lemma hasDerivAt_congr_deriv {f : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hd : f' = g') : HasDerivAt f g' x :=
  hd ▸ h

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

/-- Универсальное тождество для гиперболической длины дуги полуокружности
`z(x) = √(ρ² - (x - a)²)` на отрезке `[c, d]`:
`arcosh (1 + ((d - c)² + (z(d) - z(c))²) / (2 z(d) z(c))) = ρ · ∫_c^d dx / (ρ² - (x - a)²)`. -/
theorem arcosh_eq_rho_mul_integral {ρ a c d : ℝ} (hρ : 0 < ρ) (hcd : c ≤ d)
    (hlo : a - ρ < c) (hhi : d < a + ρ) :
    let zc := Real.sqrt (ρ ^ 2 - (c - a) ^ 2)
    let zd := Real.sqrt (ρ ^ 2 - (d - a) ^ 2)
    arcosh (1 + ((d - c) ^ 2 + (zd - zc) ^ 2) / (2 * zd * zc)) =
      ρ * ∫ x in c..d, (ρ ^ 2 - (x - a) ^ 2)⁻¹ := by
  intro zc zd
  have hpos : ∀ x ∈ Icc c d, 0 < ρ + (x - a) ∧ 0 < ρ - (x - a) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hden_pos : ∀ x ∈ Icc c d, 0 < ρ ^ 2 - (x - a) ^ 2 := fun x hx => by
    have h1 := (hpos x hx).1
    have h2 := (hpos x hx).2
    have heq : ρ ^ 2 - (x - a) ^ 2 = (ρ + (x - a)) * (ρ - (x - a)) := by ring
    rw [heq]
    exact mul_pos h1 h2
  let F : ℝ → ℝ := fun x =>
    (2 * ρ)⁻¹ * (Real.log (ρ + (x - a)) - Real.log (ρ - (x - a)))
  have hderiv : ∀ x ∈ uIcc c d, HasDerivAt F ((ρ ^ 2 - (x - a) ^ 2)⁻¹) x := by
    intro x hx
    rw [uIcc_of_le hcd] at hx
    have hp1 : ρ + (x - a) ≠ 0 := ne_of_gt (hpos x hx).1
    have hp2 : ρ - (x - a) ≠ 0 := ne_of_gt (hpos x hx).2
    have h1 : HasDerivAt (fun y : ℝ => ρ + (y - a)) 1 x :=
      hasDerivAt_congr_deriv
        ((hasDerivAt_const x ρ).add ((hasDerivAt_id x).sub (hasDerivAt_const x a)))
        (by ring)
    have h2 : HasDerivAt (fun y : ℝ => ρ - (y - a)) (-1) x :=
      hasDerivAt_congr_deriv
        ((hasDerivAt_const x ρ).sub ((hasDerivAt_id x).sub (hasDerivAt_const x a)))
        (by ring)
    have hlog1 := hasDerivAt_comp_real h1 (Real.hasDerivAt_log hp1)
    have hlog2 := hasDerivAt_comp_real h2 (Real.hasDerivAt_log hp2)
    refine hasDerivAt_congr_deriv ((hlog1.sub hlog2).const_mul (2 * ρ)⁻¹) ?_
    have hρ0 : ρ ≠ 0 := ne_of_gt hρ
    have hden0 : ρ ^ 2 - (x - a) ^ 2 ≠ 0 := ne_of_gt (hden_pos x hx)
    field_simp [hρ0, hp1, hp2, hden0]
    ring
  have hint : IntervalIntegrable (fun x => (ρ ^ 2 - (x - a) ^ 2)⁻¹) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuous_const.sub ((continuous_id.sub continuous_const).pow 2)).continuousOn.inv₀
      fun x hx => ?_
    rw [uIcc_of_le hcd] at hx
    exact ne_of_gt (hden_pos x hx)
  have hI : ∫ x in c..d, (ρ ^ 2 - (x - a) ^ 2)⁻¹ = F d - F c :=
    integral_eq_sub_of_hasDerivAt hderiv hint
  have hI_nonneg : 0 ≤ ∫ x in c..d, (ρ ^ 2 - (x - a) ^ 2)⁻¹ :=
    integral_nonneg hcd fun x hx => le_of_lt (inv_pos.mpr (hden_pos x hx))
  set u := ρ * ∫ x in c..d, (ρ ^ 2 - (x - a) ^ 2)⁻¹
  have hu_nonneg : 0 ≤ u := mul_nonneg (le_of_lt hρ) hI_nonneg
  have hc_mem : c ∈ Icc c d := ⟨le_rfl, hcd⟩
  have hd_mem : d ∈ Icc c d := ⟨hcd, le_rfl⟩
  have hzc_pos : 0 < zc := Real.sqrt_pos.mpr (hden_pos c hc_mem)
  have hzd_pos : 0 < zd := Real.sqrt_pos.mpr (hden_pos d hd_mem)
  have hzc2 : zc ^ 2 = ρ ^ 2 - (c - a) ^ 2 := Real.sq_sqrt (le_of_lt (hden_pos c hc_mem))
  have hzd2 : zd ^ 2 = ρ ^ 2 - (d - a) ^ 2 := Real.sq_sqrt (le_of_lt (hden_pos d hd_mem))
  set A := (ρ + (d - a)) * (ρ - (c - a))
  set B := (ρ - (d - a)) * (ρ + (c - a))
  have hA_pos : 0 < A := mul_pos (hpos d hd_mem).1 (hpos c hc_mem).2
  have hB_pos : 0 < B := mul_pos (hpos d hd_mem).2 (hpos c hc_mem).1
  have hAB : A * B = (zd * zc) ^ 2 := by
    calc A * B = (ρ ^ 2 - (d - a) ^ 2) * (ρ ^ 2 - (c - a) ^ 2) := by simp only [A, B]; ring
      _ = zd ^ 2 * zc ^ 2 := by rw [hzd2, hzc2]
      _ = (zd * zc) ^ 2 := by ring
  have h2u : 2 * u =
      (Real.log (ρ + (d - a)) - Real.log (ρ - (d - a))) -
        (Real.log (ρ + (c - a)) - Real.log (ρ - (c - a))) := by
    simp only [u, hI, F]
    rw [← mul_sub, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero (ne_of_gt hρ)), one_mul]
  have hexp2 : Real.exp (2 * u) = A / B := by
    rw [h2u, Real.exp_sub, Real.exp_sub, Real.exp_sub,
      Real.exp_log (hpos d hd_mem).1, Real.exp_log (hpos d hd_mem).2,
      Real.exp_log (hpos c hc_mem).1, Real.exp_log (hpos c hc_mem).2]
    simp only [A, B]
    field_simp [ne_of_gt (hpos d hd_mem).2, ne_of_gt (hpos c hc_mem).1, ne_of_gt (hpos c hc_mem).2]
  have hexp_sq : Real.exp u ^ 2 = (A / (zd * zc)) ^ 2 := by
    have h1 : Real.exp u ^ 2 = Real.exp (2 * u) := by
      rw [sq, ← Real.exp_add, two_mul]
    rw [h1, hexp2, div_pow, ← hAB]
    field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]
  have hexp_u : Real.exp u = A / (zd * zc) := by
    have hpos1 : 0 < Real.exp u := Real.exp_pos u
    have hpos2 : 0 < A / (zd * zc) := div_pos hA_pos (mul_pos hzd_pos hzc_pos)
    have hdiff : (Real.exp u - A / (zd * zc)) * (Real.exp u + A / (zd * zc)) = 0 := by
      calc (Real.exp u - A / (zd * zc)) * (Real.exp u + A / (zd * zc))
        _ = Real.exp u ^ 2 - (A / (zd * zc)) ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hexp_sq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (ne_of_gt (add_pos hpos1 hpos2)))
  have hexp_negu : Real.exp (-u) = B / (zd * zc) := by
    rw [Real.exp_neg, hexp_u, inv_div]
    have hneA : A ≠ 0 := ne_of_gt hA_pos
    have hneZ : zd * zc ≠ 0 := ne_of_gt (mul_pos hzd_pos hzc_pos)
    calc zd * zc / A = (zd * zc) ^ 2 / (A * (zd * zc)) := by field_simp [hneA, hneZ]
      _ = (A * B) / (A * (zd * zc)) := by rw [hAB]
      _ = B / (zd * zc) := by field_simp [hneA, hneZ]
  have hcosh : Real.cosh u = 1 + ((d - c) ^ 2 + (zd - zc) ^ 2) / (2 * zd * zc) := by
    rw [Real.cosh_eq, hexp_u, hexp_negu]
    have hsumAB : A + B = (d - c) ^ 2 + zd ^ 2 + zc ^ 2 := by
      rw [hzd2, hzc2]; simp only [A, B]; ring
    have hzd0 : zd ≠ 0 := ne_of_gt hzd_pos
    have hzc0 : zc ≠ 0 := ne_of_gt hzc_pos
    calc (A / (zd * zc) + B / (zd * zc)) / 2
      _ = (A + B) / (2 * zd * zc) := by field_simp [hzd0, hzc0]
      _ = ((d - c) ^ 2 + zd ^ 2 + zc ^ 2) / (2 * zd * zc) := by rw [hsumAB]
      _ = 1 + ((d - c) ^ 2 + (zd - zc) ^ 2) / (2 * zd * zc) := by
          field_simp [hzd0, hzc0]; ring
  rw [← hcosh, arcosh_cosh hu_nonneg]

namespace StdParams

/-- Радиус ρ₁ = √(R₁² - b₁²) = √(a₁² + q²) полуокружности ребра A₁A₂ в плоскости y = 0. -/
def rho1 (P : StdParams) : ℝ :=
  Real.sqrt (P.R1Sq - P.b1 ^ 2)

/-- Радиус ρ̃₁ = √(R₁² - b̃₁²) полуокружности ребра A₁A₃ в плоскости ỹ = 0. -/
def rho1Tilde (P : StdParams) : ℝ :=
  Real.sqrt (P.R1Sq - P.b1Tilde ^ 2)

theorem rho1_pos (P : StdParams) : 0 < P.rho1 := by
  apply Real.sqrt_pos.mpr
  unfold R1Sq
  have hq : 0 < P.q := P.hq0
  nlinarith [sq_nonneg P.a1]

theorem rho1_sq (P : StdParams) : P.rho1 ^ 2 = P.R1Sq - P.b1 ^ 2 := by
  apply Real.sq_sqrt
  unfold R1Sq
  have hq : 0 < P.q := P.hq0
  nlinarith [sq_nonneg P.a1]

theorem a1Tilde_sq_add_b1Tilde_sq (P : StdParams) :
    P.a1Tilde ^ 2 + P.b1Tilde ^ 2 = P.a1 ^ 2 + P.b1 ^ 2 := by
  unfold a1Tilde b1Tilde
  have hd : P.d3 ≠ 0 := ne_of_gt P.d3_pos
  have hd2 : P.d3 ^ 2 = P.x₃ ^ 2 + P.y₃ ^ 2 := Real.sq_sqrt (by have hy := P.hy₃; positivity)
  field_simp [hd]
  rw [hd2]
  ring

theorem rho1Tilde_pos (P : StdParams) : 0 < P.rho1Tilde := by
  apply Real.sqrt_pos.mpr
  have hsq := P.a1Tilde_sq_add_b1Tilde_sq
  unfold R1Sq
  have hq : 0 < P.q := P.hq0
  nlinarith [sq_nonneg P.a1Tilde]

theorem rho1Tilde_sq (P : StdParams) : P.rho1Tilde ^ 2 = P.R1Sq - P.b1Tilde ^ 2 := by
  apply Real.sq_sqrt
  have hsq := P.a1Tilde_sq_add_b1Tilde_sq
  unfold R1Sq
  have hq : 0 < P.q := P.hq0
  nlinarith [sq_nonneg P.a1Tilde]

/-- Гиперболическая длина ребра A₁A₂ через одномерный интеграл L₁. -/
theorem edgeLength_12_eq (P : StdParams) {K : ℝ} (_hK : K < 0) :
    edgeLength K 1 2 P.toTetra = P.rho1 / Real.sqrt (-K) * P.L1Integral := by
  have hlo : P.a1 - P.rho1 < 0 := by
    have hlt : P.a1 ^ 2 < P.rho1 ^ 2 := by
      rw [P.rho1_sq]; unfold R1Sq; nlinarith [sq_pos_of_pos P.hq0]
    nlinarith [P.rho1_pos]
  have hhi : P.x₂ < P.a1 + P.rho1 := by
    have hD : P.rho1 ^ 2 - (P.x₂ - P.a1) ^ 2 = P.z₂ ^ 2 := by
      rw [P.rho1_sq]; unfold R1Sq a1; field_simp [ne_of_gt P.hx₂]; ring
    have hlt : (P.x₂ - P.a1) ^ 2 < P.rho1 ^ 2 := by nlinarith [sq_pos_of_pos P.hz₂]
    nlinarith [P.rho1_pos]
  have hmain := arcosh_eq_rho_mul_integral P.rho1_pos (le_of_lt P.hx₂) hlo hhi
  have hzc : Real.sqrt (P.rho1 ^ 2 - (0 - P.a1) ^ 2) = P.q := by
    have h1 : P.rho1 ^ 2 - (0 - P.a1) ^ 2 = P.q ^ 2 := by rw [P.rho1_sq]; unfold R1Sq; ring
    rw [h1, Real.sqrt_sq (le_of_lt P.hq0)]
  have hzd : Real.sqrt (P.rho1 ^ 2 - (P.x₂ - P.a1) ^ 2) = P.z₂ := by
    have h1 : P.rho1 ^ 2 - (P.x₂ - P.a1) ^ 2 = P.z₂ ^ 2 := by
      rw [P.rho1_sq]; unfold R1Sq a1; field_simp [ne_of_gt P.hx₂]; ring
    rw [h1, Real.sqrt_sq (le_of_lt P.hz₂)]
  have hinner :
      -minkowskiInner (toHyperboloidFun (P.toTetra 1)) (toHyperboloidFun (P.toTetra 2)) =
        1 + ((P.x₂ - 0) ^ 2 + (P.z₂ - P.q) ^ 2) / (2 * P.z₂ * P.q) := by
    have h := neg_minkowskiInner_toHyperboloid
      (p := ⟨P.toTetra 1, P.hq0⟩) (q := ⟨P.toTetra 2, P.hz₂⟩)
    simp only [toHyperboloid, toTetra, H3.x, H3.y, H3.z,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    change -minkowskiInner (toHyperboloidFun ![0, 0, P.q]) (toHyperboloidFun ![P.x₂, 0, P.z₂]) = _
    rw [h]
    field_simp [ne_of_gt P.hq0, ne_of_gt P.hz₂]
    ring
  have hint_eq : (∫ x in (0 : ℝ)..P.x₂, (P.rho1 ^ 2 - (x - P.a1) ^ 2)⁻¹) = P.L1Integral := by
    unfold L1Integral
    refine intervalIntegral.integral_congr fun x _ => ?_
    unfold D1
    rw [P.rho1_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    ring
  unfold edgeLength
  rw [hinner, ← hzc, ← hzd, hmain, hint_eq]
  ring

/-- Гиперболическая длина ребра A₁A₃ через одномерный интеграл L̃₃. -/
theorem edgeLength_13_eq (P : StdParams) {K : ℝ} (_hK : K < 0) :
    edgeLength K 1 3 P.toTetra = P.rho1Tilde / Real.sqrt (-K) * P.L3Integral := by
  have hd2 : P.d3 ^ 2 = P.x₃ ^ 2 + P.y₃ ^ 2 := Real.sq_sqrt (by have hy := P.hy₃; positivity)
  have hD_end : P.rho1Tilde ^ 2 - (P.d3 - P.a1Tilde) ^ 2 = P.z₃ ^ 2 := by
    have hsq := P.a1Tilde_sq_add_b1Tilde_sq
    have hda : P.d3 * P.a1Tilde = P.a1 * P.x₃ + P.b1 * P.y₃ := by
      unfold a1Tilde; field_simp [ne_of_gt P.d3_pos]
    have h1 : P.rho1Tilde ^ 2 - (P.d3 - P.a1Tilde) ^ 2 =
        P.R1Sq - ((P.x₃ - P.a1) ^ 2 + (P.y₃ - P.b1) ^ 2) := by
      rw [P.rho1Tilde_sq]
      nlinarith [hsq, hd2, hda]
    rw [h1]
    unfold R1Sq a1 b1
    field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃]
    ring
  have hlo : P.a1Tilde - P.rho1Tilde < 0 := by
    have hlt : P.a1Tilde ^ 2 < P.rho1Tilde ^ 2 := by
      rw [P.rho1Tilde_sq]; have hsq := P.a1Tilde_sq_add_b1Tilde_sq; unfold R1Sq
      nlinarith [sq_pos_of_pos P.hq0]
    nlinarith [P.rho1Tilde_pos]
  have hhi : P.d3 < P.a1Tilde + P.rho1Tilde := by
    have hlt : (P.d3 - P.a1Tilde) ^ 2 < P.rho1Tilde ^ 2 := by nlinarith [sq_pos_of_pos P.hz₃]
    nlinarith [P.rho1Tilde_pos]
  have hmain := arcosh_eq_rho_mul_integral P.rho1Tilde_pos (le_of_lt P.d3_pos) hlo hhi
  have hzc : Real.sqrt (P.rho1Tilde ^ 2 - (0 - P.a1Tilde) ^ 2) = P.q := by
    have h1 : P.rho1Tilde ^ 2 - (0 - P.a1Tilde) ^ 2 = P.q ^ 2 := by
      rw [P.rho1Tilde_sq]; have hsq := P.a1Tilde_sq_add_b1Tilde_sq; unfold R1Sq; linarith
    rw [h1, Real.sqrt_sq (le_of_lt P.hq0)]
  have hzd : Real.sqrt (P.rho1Tilde ^ 2 - (P.d3 - P.a1Tilde) ^ 2) = P.z₃ := by
    rw [hD_end, Real.sqrt_sq (le_of_lt P.hz₃)]
  have hinner :
      -minkowskiInner (toHyperboloidFun (P.toTetra 1)) (toHyperboloidFun (P.toTetra 3)) =
        1 + ((P.d3 - 0) ^ 2 + (P.z₃ - P.q) ^ 2) / (2 * P.z₃ * P.q) := by
    have h := neg_minkowskiInner_toHyperboloid
      (p := ⟨P.toTetra 1, P.hq0⟩) (q := ⟨P.toTetra 3, P.hz₃⟩)
    simp only [toHyperboloid, toTetra, H3.x, H3.y, H3.z,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    change -minkowskiInner (toHyperboloidFun ![0, 0, P.q])
      (toHyperboloidFun ![P.x₃, P.y₃, P.z₃]) = _
    rw [h]
    field_simp [ne_of_gt P.hq0, ne_of_gt P.hz₃]
    nlinarith [hd2]
  have hint_eq :
      (∫ s in (0 : ℝ)..P.d3, (P.rho1Tilde ^ 2 - (s - P.a1Tilde) ^ 2)⁻¹) = P.L3Integral := by
    unfold L3Integral
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [P.rho1Tilde_sq]
  unfold edgeLength
  rw [hinner, ← hzc, ← hzd, hmain, hint_eq]
  ring

/-- Внутренний двугранный угол при ребре A₁A₂ равен arccos(b₁ / R₁). -/
theorem edgeDihedralAngle_12_eq (P : StdParams) :
    edgeDihedralAngle 1 2 P.toTetra = Real.arccos (P.b1 / P.R1) := by
  unfold edgeDihedralAngle
  change Real.arccos (-minkowskiInner (oppFaceNormal P.toTetra 0) (oppFaceNormal P.toTetra 3)) = _
  rw [P.oppFaceNormal_std_0, P.oppFaceNormal_std_3]
  have hcos := cos_dihedralAngle_hemisphere_vertical P.a1 P.b1 P.R1 P.R1_pos
    0 (-1) 0 (by norm_num)
  have hneg :
      -minkowskiInner (HyperbolicPlane.hemisphere P.a1 P.b1 P.R1 P.R1_pos).neg.normal
        (HyperbolicPlane.vertical 0 (-1) 0 (by norm_num)).normal =
      -(-minkowskiInner (HyperbolicPlane.hemisphere P.a1 P.b1 P.R1 P.R1_pos).normal
        (HyperbolicPlane.vertical 0 (-1) 0 (by norm_num)).normal) := by
    simp only [minkowskiInner, HyperbolicPlane.neg, Pi.neg_apply]; ring
  rw [hneg, hcos]
  congr 1
  ring

/-- Внутренний двугранный угол при ребре A₁A₃ равен arccos(-b̃₁ / R₁). -/
theorem edgeDihedralAngle_13_eq (P : StdParams) :
    edgeDihedralAngle 1 3 P.toTetra = Real.arccos (-P.b1Tilde / P.R1) := by
  unfold edgeDihedralAngle
  change Real.arccos (-minkowskiInner (oppFaceNormal P.toTetra 0) (oppFaceNormal P.toTetra 2)) = _
  rw [P.oppFaceNormal_std_0, P.oppFaceNormal_std_2]
  have hcos := cos_dihedralAngle_hemisphere_vertical P.a1 P.b1 P.R1 P.R1_pos
    (-P.y₃ / P.d3) (P.x₃ / P.d3) 0 P.d3_unit_sq
  have hneg :
      -minkowskiInner (HyperbolicPlane.hemisphere P.a1 P.b1 P.R1 P.R1_pos).neg.normal
        (HyperbolicPlane.vertical (-P.y₃ / P.d3) (P.x₃ / P.d3) 0 P.d3_unit_sq).normal =
      -(-minkowskiInner (HyperbolicPlane.hemisphere P.a1 P.b1 P.R1 P.R1_pos).normal
        (HyperbolicPlane.vertical (-P.y₃ / P.d3) (P.x₃ / P.d3) 0 P.d3_unit_sq).normal) := by
    simp only [minkowskiInner, HyperbolicPlane.neg, Pi.neg_apply]; ring
  rw [hneg, hcos]
  congr 1
  unfold b1Tilde
  field_simp [ne_of_gt P.d3_pos, ne_of_gt P.R1_pos]
  ring

theorem a1_eq_poly (P : StdParams) : P.a1 = P.aConst + P.alphaConst * P.q ^ 2 := by
  unfold a1 aConst alphaConst
  field_simp [ne_of_gt P.hx₂]
  ring

theorem b1_eq_poly (P : StdParams) : P.b1 = P.bConst + P.betaConst * P.q ^ 2 := by
  unfold b1 bConst betaConst
  field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃]
  ring

theorem hasDerivAt_a1_poly (P : StdParams) :
    HasDerivAt (fun q' : ℝ => P.aConst + P.alphaConst * q' ^ 2) (2 * P.alphaConst * P.q) P.q := by
  have hsq : HasDerivAt (fun q' : ℝ => q' ^ 2) (2 * P.q) P.q := by
    simpa using hasDerivAt_pow 2 P.q
  exact hasDerivAt_congr_deriv
    ((hasDerivAt_const P.q P.aConst).add (hsq.const_mul P.alphaConst)) (by ring)

theorem hasDerivAt_b1_poly (P : StdParams) :
    HasDerivAt (fun q' : ℝ => P.bConst + P.betaConst * q' ^ 2) (2 * P.betaConst * P.q) P.q := by
  have hsq : HasDerivAt (fun q' : ℝ => q' ^ 2) (2 * P.q) P.q := by
    simpa using hasDerivAt_pow 2 P.q
  exact hasDerivAt_congr_deriv
    ((hasDerivAt_const P.q P.bConst).add (hsq.const_mul P.betaConst)) (by ring)

theorem hasDerivAt_R1Sq_poly (P : StdParams) :
    HasDerivAt
      (fun q' : ℝ =>
        (P.aConst + P.alphaConst * q' ^ 2) ^ 2 + (P.bConst + P.betaConst * q' ^ 2) ^ 2 + q' ^ 2)
      P.R1SqDeriv P.q := by
  have ha := P.hasDerivAt_a1_poly
  have hb := P.hasDerivAt_b1_poly
  have hsq : HasDerivAt (fun q' : ℝ => q' ^ 2) (2 * P.q) P.q := by
    simpa using hasDerivAt_pow 2 P.q
  refine hasDerivAt_congr_deriv (((ha.pow 2).add (hb.pow 2)).add hsq) ?_
  unfold R1SqDeriv
  ring

theorem hasDerivAt_R1_poly (P : StdParams) :
    HasDerivAt
      (fun q' : ℝ =>
        Real.sqrt ((P.aConst + P.alphaConst * q' ^ 2) ^ 2 +
          (P.bConst + P.betaConst * q' ^ 2) ^ 2 + q' ^ 2))
      (P.R1SqDeriv / (2 * P.R1)) P.q := by
  have hval : (P.aConst + P.alphaConst * P.q ^ 2) ^ 2 +
      (P.bConst + P.betaConst * P.q ^ 2) ^ 2 + P.q ^ 2 = P.R1Sq := by
    rw [← P.a1_eq_poly, ← P.b1_eq_poly]; rfl
  have hR1Sq_pos : 0 < P.R1Sq := by unfold R1Sq; have hq := P.hq0; positivity
  have hpos : 0 < (P.aConst + P.alphaConst * P.q ^ 2) ^ 2 +
      (P.bConst + P.betaConst * P.q ^ 2) ^ 2 + P.q ^ 2 := by
    rw [hval]; exact hR1Sq_pos
  have h := hasDerivAt_comp_real P.hasDerivAt_R1Sq_poly (hasDerivAt_sqrt_pos hpos)
  refine hasDerivAt_congr_deriv h ?_
  rw [hval]
  unfold R1
  ring

/-- Производная двугранного угла θ₁₂ по параметру q. -/
theorem hasDerivAt_theta12_q (P : StdParams) :
    HasDerivAt (fun q' => edgeDihedralAngle 1 2 (P.toTetraAtQ q'))
      (-(4 * P.betaConst * P.q * P.R1Sq - P.b1 * P.R1SqDeriv) / (2 * P.R1Sq * P.rho1)) P.q := by
  let R1f : ℝ → ℝ := fun q' =>
    Real.sqrt ((P.aConst + P.alphaConst * q' ^ 2) ^ 2 +
      (P.bConst + P.betaConst * q' ^ 2) ^ 2 + q' ^ 2)
  let cf : ℝ → ℝ := fun q' => (P.bConst + P.betaConst * q' ^ 2) / R1f q'
  have hR1q : R1f P.q = P.R1 := by
    simp only [R1f, ← P.a1_eq_poly, ← P.b1_eq_poly]; rfl
  have hcfq : cf P.q = P.b1 / P.R1 := by
    simp only [cf, ← P.b1_eq_poly, hR1q]
  have hR1_deriv : HasDerivAt R1f (P.R1SqDeriv / (2 * P.R1)) P.q := P.hasDerivAt_R1_poly
  have hdiv : HasDerivAt cf
      ((2 * P.betaConst * P.q * P.R1 - P.b1 * (P.R1SqDeriv / (2 * P.R1))) / P.R1 ^ 2) P.q := by
    have h := P.hasDerivAt_b1_poly.div hR1_deriv (by rw [hR1q]; exact ne_of_gt P.R1_pos)
    refine hasDerivAt_congr_deriv h ?_
    rw [← P.b1_eq_poly, hR1q]
  have hsq_lt : (P.b1 / P.R1) ^ 2 < 1 := by
    rw [div_pow, P.R1_sq, div_lt_one (by unfold R1Sq; have hq := P.hq0; positivity)]
    have hpos := sq_pos_of_pos P.rho1_pos
    rw [P.rho1_sq] at hpos
    linarith
  have hne1 : cf P.q ≠ 1 := by rw [hcfq]; intro h; rw [h] at hsq_lt; norm_num at hsq_lt
  have hnem1 : cf P.q ≠ -1 := by rw [hcfq]; intro h; rw [h] at hsq_lt; norm_num at hsq_lt
  have harc := hasDerivAt_comp_real hdiv (Real.hasDerivAt_arccos hnem1 hne1)
  have hsqrt : Real.sqrt (1 - (cf P.q) ^ 2) = P.rho1 / P.R1 := by
    rw [hcfq]
    have h1 : 1 - (P.b1 / P.R1) ^ 2 = (P.rho1 / P.R1) ^ 2 := by
      rw [div_pow, div_pow, P.R1_sq, P.rho1_sq]
      field_simp [ne_of_gt (by unfold R1Sq; have hq := P.hq0; positivity : 0 < P.R1Sq)]
    rw [h1, Real.sqrt_sq (le_of_lt (div_pos P.rho1_pos P.R1_pos))]
  have hformula : HasDerivAt (fun q' => Real.arccos (cf q'))
      (-(4 * P.betaConst * P.q * P.R1Sq - P.b1 * P.R1SqDeriv) / (2 * P.R1Sq * P.rho1)) P.q := by
    refine hasDerivAt_congr_deriv harc ?_
    rw [hsqrt]
    have hR1 : P.R1 ≠ 0 := ne_of_gt P.R1_pos
    have hrho : P.rho1 ≠ 0 := ne_of_gt P.rho1_pos
    have hR1sq : P.R1Sq ≠ 0 := ne_of_gt (by unfold R1Sq; have hq := P.hq0; positivity)
    field_simp [hR1, hrho, hR1sq]
    rw [P.R1_sq]
    ring
  refine hformula.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨P.hq0, P.hq1⟩] with q' hq'
  let P' := P.withQ q' hq'.1 hq'.2
  have hT : P.toTetraAtQ q' = P'.toTetra := rfl
  rw [hT, P'.edgeDihedralAngle_12_eq]
  congr 1
  have hb' : P'.b1 = P.bConst + P.betaConst * q' ^ 2 := P'.b1_eq_poly
  have ha' : P'.a1 = P.aConst + P.alphaConst * q' ^ 2 := P'.a1_eq_poly
  have hR' : P'.R1 = R1f q' := by
    simp only [R1, R1Sq, R1f, ha', hb']; rfl
  rw [hb', hR']

/-- Производная двугранного угла θ₁₃ по параметру q. -/
theorem hasDerivAt_theta13_q (P : StdParams) :
    HasDerivAt (fun q' => edgeDihedralAngle 1 3 (P.toTetraAtQ q'))
      ((2 * P.b1TildeDeriv * P.R1Sq - P.b1Tilde * P.R1SqDeriv) /
        (2 * P.R1Sq * P.rho1Tilde)) P.q := by
  let R1f : ℝ → ℝ := fun q' =>
    Real.sqrt ((P.aConst + P.alphaConst * q' ^ 2) ^ 2 +
      (P.bConst + P.betaConst * q' ^ 2) ^ 2 + q' ^ 2)
  let bt : ℝ → ℝ := fun q' =>
    (-(P.aConst + P.alphaConst * q' ^ 2) * P.y₃ +
      (P.bConst + P.betaConst * q' ^ 2) * P.x₃) / P.d3
  let cf : ℝ → ℝ := fun q' => -bt q' / R1f q'
  have hR1q : R1f P.q = P.R1 := by
    simp only [R1f, ← P.a1_eq_poly, ← P.b1_eq_poly]; rfl
  have hbtq : bt P.q = P.b1Tilde := by
    simp only [bt, ← P.a1_eq_poly, ← P.b1_eq_poly, b1Tilde]
  have hcfq : cf P.q = -P.b1Tilde / P.R1 := by simp only [cf, hbtq, hR1q]
  have hR1_deriv : HasDerivAt R1f (P.R1SqDeriv / (2 * P.R1)) P.q := P.hasDerivAt_R1_poly
  have hbt_deriv : HasDerivAt bt P.b1TildeDeriv P.q := by
    have h1 := ((P.hasDerivAt_a1_poly.neg.mul_const P.y₃).add
      (P.hasDerivAt_b1_poly.mul_const P.x₃)).div_const P.d3
    refine hasDerivAt_congr_deriv h1 ?_
    unfold b1TildeDeriv
    ring
  have hdiv : HasDerivAt cf
      ((-P.b1TildeDeriv * P.R1 - (-P.b1Tilde) * (P.R1SqDeriv / (2 * P.R1))) / P.R1 ^ 2) P.q := by
    have h := hbt_deriv.neg.div hR1_deriv (by rw [hR1q]; exact ne_of_gt P.R1_pos)
    refine hasDerivAt_congr_deriv h ?_
    simp only [Pi.neg_apply, hbtq, hR1q]
  have hsq_lt : (-P.b1Tilde / P.R1) ^ 2 < 1 := by
    rw [div_pow, neg_sq, P.R1_sq, div_lt_one (by unfold R1Sq; have hq := P.hq0; positivity)]
    have hpos := sq_pos_of_pos P.rho1Tilde_pos
    rw [P.rho1Tilde_sq] at hpos
    linarith
  have hne1 : cf P.q ≠ 1 := by rw [hcfq]; intro h; rw [h] at hsq_lt; norm_num at hsq_lt
  have hnem1 : cf P.q ≠ -1 := by rw [hcfq]; intro h; rw [h] at hsq_lt; norm_num at hsq_lt
  have harc := hasDerivAt_comp_real hdiv (Real.hasDerivAt_arccos hnem1 hne1)
  have hsqrt : Real.sqrt (1 - (cf P.q) ^ 2) = P.rho1Tilde / P.R1 := by
    rw [hcfq]
    have h1 : 1 - (-P.b1Tilde / P.R1) ^ 2 = (P.rho1Tilde / P.R1) ^ 2 := by
      rw [div_pow, neg_sq, div_pow, P.R1_sq, P.rho1Tilde_sq]
      field_simp [ne_of_gt (by unfold R1Sq; have hq := P.hq0; positivity : 0 < P.R1Sq)]
    rw [h1, Real.sqrt_sq (le_of_lt (div_pos P.rho1Tilde_pos P.R1_pos))]
  have hformula : HasDerivAt (fun q' => Real.arccos (cf q'))
      ((2 * P.b1TildeDeriv * P.R1Sq - P.b1Tilde * P.R1SqDeriv) /
        (2 * P.R1Sq * P.rho1Tilde)) P.q := by
    refine hasDerivAt_congr_deriv harc ?_
    rw [hsqrt]
    have hR1 : P.R1 ≠ 0 := ne_of_gt P.R1_pos
    have hrho : P.rho1Tilde ≠ 0 := ne_of_gt P.rho1Tilde_pos
    have hR1sq : P.R1Sq ≠ 0 := ne_of_gt (by unfold R1Sq; have hq := P.hq0; positivity)
    field_simp [hR1, hrho, hR1sq]
    rw [P.R1_sq]
    ring
  refine hformula.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨P.hq0, P.hq1⟩] with q' hq'
  let P' := P.withQ q' hq'.1 hq'.2
  have hT : P.toTetraAtQ q' = P'.toTetra := rfl
  rw [hT, P'.edgeDihedralAngle_13_eq]
  congr 1
  have ha' : P'.a1 = P.aConst + P.alphaConst * q' ^ 2 := P'.a1_eq_poly
  have hb' : P'.b1 = P.bConst + P.betaConst * q' ^ 2 := P'.b1_eq_poly
  have hR' : P'.R1 = R1f q' := by
    simp only [R1, R1Sq, R1f, ha', hb']; rfl
  have hbt' : P'.b1Tilde = bt q' := by
    simp only [b1Tilde, bt, ha', hb']; rfl
  rw [hbt', hR']

/-- Лемма 2.3.2: вклад отрезка O A'₂ (ребра A₁A₂) в K · ∂V/∂q. -/
theorem edge_A1A2_contrib (P : StdParams) {K : ℝ} (hK : K < 0) :
    K * (P.I1Edge1 K + P.I2Edge1 K) =
      (1 / 2) * edgeLength K 1 2 P.toTetra *
        deriv (fun q' => edgeDihedralAngle 1 2 (P.toTetraAtQ q')) P.q := by
  rw [P.edgeLength_12_eq hK, P.hasDerivAt_theta12_q.deriv]
  unfold I1Edge1 I2Edge1
  set s := Real.sqrt (-K)
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hK))
  have hKeq : K = -(s ^ 2) := by
    have hsq : s ^ 2 = -K := Real.sq_sqrt (le_of_lt (neg_pos.mpr hK))
    linarith
  have hR1sq : P.R1Sq ≠ 0 := ne_of_gt (by unfold R1Sq; have hq := P.hq0; positivity)
  have hrho : P.rho1 ≠ 0 := ne_of_gt P.rho1_pos
  rw [hKeq]
  field_simp [hs, hR1sq, hrho]
  ring

/-- Лемма 2.3.3: вклад отрезка A'₃ O (ребра A₁A₃) в K · ∂V/∂q. -/
theorem edge_A1A3_contrib (P : StdParams) {K : ℝ} (hK : K < 0) :
    K * (P.I1Edge3 K + P.I2Edge3 K) =
      (1 / 2) * edgeLength K 1 3 P.toTetra *
        deriv (fun q' => edgeDihedralAngle 1 3 (P.toTetraAtQ q')) P.q := by
  rw [P.edgeLength_13_eq hK, P.hasDerivAt_theta13_q.deriv]
  unfold I1Edge3 I2Edge3
  set s := Real.sqrt (-K)
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hK))
  have hKeq : K = -(s ^ 2) := by
    have hsq : s ^ 2 = -K := Real.sq_sqrt (le_of_lt (neg_pos.mpr hK))
    linarith
  have hR1sq : P.R1Sq ≠ 0 := ne_of_gt (by unfold R1Sq; have hq := P.hq0; positivity)
  have hrho : P.rho1Tilde ≠ 0 := ne_of_gt P.rho1Tilde_pos
  rw [hKeq]
  field_simp [hs, hR1sq, hrho]
  ring

end StdParams

end HyperbolicSchlafli

end
