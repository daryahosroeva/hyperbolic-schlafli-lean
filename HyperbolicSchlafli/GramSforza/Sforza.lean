/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.MathlibAux
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.Tetrahedron.Schlafli
public import HyperbolicSchlafli.GramSforza.GramMatrix
public import HyperbolicSchlafli.GramSforza.JacobiIdentity
public import HyperbolicSchlafli.GramSforza.GramHyperboloid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Topology.Defs.Filter

import HyperbolicSchlafli.Tetrahedron.VolumeDiff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sforza

Angular determinant form of Schläfli's formula (Eq. (4.2.4)), logarithmic edge-length
formula via cofactors and `det G` (Eq. (4.3.2)), and Sforza's integral volume formula
(Theorem 4.3.1, Eq. (4.3.4)) for arbitrary curvature `K < 0`.
-/

@[expose] public section

noncomputable section

open Finset Set MeasureTheory
open scoped Topology

namespace HyperbolicSchlafli

/-! ### Детерминантная (чисто угловая) запись формулы Шлефли (формула (4.2.4)) -/

/-- Eq. (4.8): purely angular determinant form of Schläfli's formula for curvature `K < 0`.

Формула (4.8): чисто угловая детерминантная запись формулы Шлефли при кривизне `K < 0`. -/
theorem schlafli_gram_form {K : ℝ} (hK : K < 0)
    {T : ℝ → Fin 4 → Fin 3 → ℝ} {t : ℝ}
    (hT : T t ∈ tetraSpace) (hdiff : DifferentiableAt ℝ T t) :
    deriv (fun s => tetraVolume K (T s)) t =
      -(2 * Real.sqrt (-K) ^ 3)⁻¹ *
        ∑ e ∈ tetraEdges,
          arcosh (cofactorMat (tetraGramMatrix (T t)) e.1 e.2 /
            Real.sqrt (cofactorMat (tetraGramMatrix (T t)) e.1 e.1 *
              cofactorMat (tetraGramMatrix (T t)) e.2 e.2)) *
          deriv (fun s => edgeDihedralAngle e.1 e.2 (T s)) t := by
  set s := Real.sqrt (-K)
  have hsq_pos : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hK)
  have hsq_ne : s ≠ 0 := ne_of_gt hsq_pos
  have hK_eq : K = -(s ^ 2) := by
    dsimp only [s]; rw [Real.sq_sqrt (le_of_lt (neg_pos.mpr hK))]; ring
  have hK_ne : K ≠ 0 := ne_of_lt hK
  have hsch := schlafli_tetrahedron_family hK hT hdiff
  have hsum_eq :
      ∑ e ∈ tetraEdges,
        edgeLength K e.1 e.2 (T t) * deriv (fun s' => edgeDihedralAngle e.1 e.2 (T s')) t =
      s⁻¹ *
        ∑ e ∈ tetraEdges,
          arcosh (cofactorMat (tetraGramMatrix (T t)) e.1 e.2 /
            Real.sqrt (cofactorMat (tetraGramMatrix (T t)) e.1 e.1 *
              cofactorMat (tetraGramMatrix (T t)) e.2 e.2)) *
          deriv (fun s' => edgeDihedralAngle e.1 e.2 (T s')) t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [tetraGramMatrix_edgeLength_eq_arcosh hT hK e.1 e.2]
    ring
  rw [hsum_eq] at hsch
  apply mul_left_cancel₀ hK_ne
  rw [hsch, hK_eq]
  field_simp [hsq_ne]

/-! ### Логарифмическое представление длины ребра `l_A` (формула (4.3.2)) -/

/-- Section 4.3: strict positivity of numerator and denominator inside Sforza's logarithm on `𝒰`.

Раздел 4.3: строгая положительность числителя и знаменателя под логарифмом Сфорца на `𝒰`. -/
lemma sforza_log_args_pos {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    let G := tetraGramMatrix T
    let A := edgeDihedralAngle 2 3 T
    0 < cofactorMat G 2 3 - Real.sqrt (-G.det) * Real.sin A ∧
    0 < cofactorMat G 2 3 + Real.sqrt (-G.det) * Real.sin A := by
  intro G A
  have hdet_neg : G.det < 0 := tetraGramMatrix_det_neg hT
  have hc22 : 0 < cofactorMat G 2 2 := tetraGramMatrix_cofactor_pos hT 2 2
  have hc33 : 0 < cofactorMat G 3 3 := tetraGramMatrix_cofactor_pos hT 3 3
  have hc23 : 0 < cofactorMat G 2 3 := tetraGramMatrix_cofactor_pos hT 2 3
  have hsin_nn : 0 ≤ Real.sin A := by
    unfold A edgeDihedralAngle; rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
  have hpos_plus : 0 < cofactorMat G 2 3 + Real.sqrt (-G.det) * Real.sin A := by
    have hnn : 0 ≤ Real.sqrt (-G.det) * Real.sin A := mul_nonneg (Real.sqrt_nonneg _) hsin_nn
    linarith
  have hjac : cofactorMat G 2 2 * cofactorMat G 3 3 - cofactorMat G 2 3 ^ 2 =
      G.det * Real.sin A ^ 2 := by
    have hG := tetraGramMatrix_eq_angleGramMatrix hT
    have hj := jacobi_gram_34
      (edgeDihedralAngle 2 3 T) (edgeDihedralAngle 1 3 T)
      (edgeDihedralAngle 0 3 T) (edgeDihedralAngle 0 1 T)
      (edgeDihedralAngle 0 2 T) (edgeDihedralAngle 1 2 T)
    simpa only [G, A, hG] using hj
  have hprod :
      (cofactorMat G 2 3 - Real.sqrt (-G.det) * Real.sin A) *
        (cofactorMat G 2 3 + Real.sqrt (-G.det) * Real.sin A) =
      cofactorMat G 2 2 * cofactorMat G 3 3 := by
    have hsq : (Real.sqrt (-G.det) * Real.sin A) ^ 2 = -G.det * Real.sin A ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt (neg_pos.mpr hdet_neg))]
    nlinarith [hjac, hsq]
  have hpos_minus : 0 < cofactorMat G 2 3 - Real.sqrt (-G.det) * Real.sin A :=
    pos_of_mul_pos_left (hprod.symm ▸ mul_pos hc22 hc33) (le_of_lt hpos_plus)
  exact ⟨hpos_minus, hpos_plus⟩

/-- Eq. (4.13): logarithmic formula for edge length `l_A` via cofactor `c₃₄` and `Δ = det G`.

Формула (4.13): логарифмическое выражение длины ребра `V₃V₄` через `c₃₄` и `Δ = det G`. -/
theorem edgeLength_eq_log_gram {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {K : ℝ} (hK : K < 0) :
    let G := tetraGramMatrix T
    let A := edgeDihedralAngle 2 3 T
    edgeLength K 2 3 T =
      (2 * Real.sqrt (-K))⁻¹ *
        Real.log ((cofactorMat G 2 3 + Real.sqrt (-G.det) * Real.sin A) /
          (cofactorMat G 2 3 - Real.sqrt (-G.det) * Real.sin A)) := by
  intro G A
  have hsqK_pos : 0 < Real.sqrt (-K) := Real.sqrt_pos.mpr (neg_pos.mpr hK)
  have hdet_neg : G.det < 0 := tetraGramMatrix_det_neg hT
  have hc22 : 0 < cofactorMat G 2 2 := tetraGramMatrix_cofactor_pos hT 2 2
  have hc33 : 0 < cofactorMat G 3 3 := tetraGramMatrix_cofactor_pos hT 3 3
  have hprod_pos : 0 < cofactorMat G 2 2 * cofactorMat G 3 3 := mul_pos hc22 hc33
  have hden_pos : 0 < Real.sqrt (cofactorMat G 2 2 * cofactorMat G 3 3) :=
    Real.sqrt_pos.mpr hprod_pos
  have hsin_nn : 0 ≤ Real.sin A := by
    unfold A edgeDihedralAngle; rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
  set u := edgeLength K 2 3 T * Real.sqrt (-K)
  have hu_nn : 0 ≤ u := by
    unfold u edgeLength
    rw [div_mul_cancel₀ _ (ne_of_gt hsqK_pos)]
    unfold arcosh
    have hge1 := neg_minkowskiInner_toHyperboloid_ge_one (hT.1 2) (hT.1 3)
    have hsqrt_nn :
        0 ≤ Real.sqrt ((-minkowskiInner (toHyperboloidFun (T 2)) (toHyperboloidFun (T 3))) ^ 2 - 1)
        := Real.sqrt_nonneg _
    exact Real.log_nonneg (by linarith)
  have hcosh : Real.cosh u =
      cofactorMat G 2 3 / Real.sqrt (cofactorMat G 2 2 * cofactorMat G 3 3) :=
    tetraGramMatrix_cosh_edgeLength hT hK 2 3
  have hjac : cofactorMat G 2 2 * cofactorMat G 3 3 - cofactorMat G 2 3 ^ 2 =
      G.det * Real.sin A ^ 2 := by
    have hG := tetraGramMatrix_eq_angleGramMatrix hT
    have hj := jacobi_gram_34
      (edgeDihedralAngle 2 3 T) (edgeDihedralAngle 1 3 T)
      (edgeDihedralAngle 0 3 T) (edgeDihedralAngle 0 1 T)
      (edgeDihedralAngle 0 2 T) (edgeDihedralAngle 1 2 T)
    simpa only [G, A, hG] using hj
  have hsinh_sq : Real.sinh u ^ 2 =
      (Real.sqrt (-G.det) * Real.sin A /
         Real.sqrt (cofactorMat G 2 2 * cofactorMat G 3 3)) ^ 2 := by
    have h1 : Real.sinh u ^ 2 = Real.cosh u ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq u]
    rw [h1, hcosh, div_pow, div_pow, mul_pow,
      Real.sq_sqrt (le_of_lt (neg_pos.mpr hdet_neg)),
      Real.sq_sqrt (le_of_lt hprod_pos)]
    field_simp [ne_of_gt hprod_pos]
    linarith [hjac]
  have hsinh_nn : 0 ≤ Real.sinh u := by
    rw [Real.sinh_eq]
    have hle : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt (-G.det) * Real.sin A /
      Real.sqrt (cofactorMat G 2 2 * cofactorMat G 3 3) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hsin_nn) (le_of_lt hden_pos)
  have hsinh : Real.sinh u =
      Real.sqrt (-G.det) * Real.sin A / Real.sqrt (cofactorMat G 2 2 * cofactorMat G 3 3) := by
    nlinarith [hsinh_sq]
  have hexp_pos : Real.exp u =
      (cofactorMat G 2 3 + Real.sqrt (-G.det) * Real.sin A) /
        Real.sqrt (cofactorMat G 2 2 * cofactorMat G 3 3) := by
    rw [← Real.cosh_add_sinh, hcosh, hsinh, add_div]
  have hexp_neg : Real.exp (-u) =
      (cofactorMat G 2 3 - Real.sqrt (-G.det) * Real.sin A) /
        Real.sqrt (cofactorMat G 2 2 * cofactorMat G 3 3) := by
    have hcs : Real.cosh u - Real.sinh u = Real.exp (-u) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [← hcs, hcosh, hsinh, sub_div]
  have hargs := sforza_log_args_pos hT
  have hexp2 : Real.exp (2 * u) =
      (cofactorMat G 2 3 + Real.sqrt (-G.det) * Real.sin A) /
        (cofactorMat G 2 3 - Real.sqrt (-G.det) * Real.sin A) := by
    have h2u : Real.exp (2 * u) = Real.exp u / Real.exp (-u) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [h2u, hexp_pos, hexp_neg]
    field_simp [ne_of_gt hden_pos, ne_of_gt hargs.1]
  have hlog : 2 * u =
      Real.log ((cofactorMat G 2 3 + Real.sqrt (-G.det) * Real.sin A) /
        (cofactorMat G 2 3 - Real.sqrt (-G.det) * Real.sin A)) := by
    rw [← hexp2, Real.log_exp]
  have hu_def : u = edgeLength K 2 3 T * Real.sqrt (-K) := rfl
  rw [← hlog, hu_def]
  field_simp [ne_of_gt hsqK_pos]

/-! ### Подынтегральная функция Сфорца и Теорема 4.3.1 -/

/-- Eq. (4.11): integrand of Sforza's volume formula for fixed angles `B, C, D, E, F`.

Формула (4.11): подынтегральная функция формулы Сфорца при фиксированных `B, C, D, E, F`. -/
def sforzaIntegrand (B C D E F α : ℝ) : ℝ :=
  let G := angleGramMatrix α B C D E F
  Real.log ((cofactorMat G 2 3 - Real.sqrt (-G.det) * Real.sin α) /
    (cofactorMat G 2 3 + Real.sqrt (-G.det) * Real.sin α))

private lemma continuous_angleGramMatrix_entry (B C D E F : ℝ) (i j : Fin 4) :
    Continuous (fun α => angleGramMatrix α B C D E F i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [angleGramMatrix, Matrix.of_apply]
  all_goals first | exact continuous_const | exact Real.continuous_cos.neg

private lemma continuous_det_angleGramMatrix (B C D E F : ℝ) :
    Continuous (fun α => (angleGramMatrix α B C D E F).det) := by
  simp_rw [det_fin4_expand]
  have hc := continuous_angleGramMatrix_entry B C D E F
  fun_prop

private lemma continuous_cofactor23_angleGramMatrix (B C D E F : ℝ) :
    Continuous (fun α => cofactorMat (angleGramMatrix α B C D E F) 2 3) := by
  have heq : (fun α => cofactorMat (angleGramMatrix α B C D E F) 2 3) =
      fun α =>
        let M := angleGramMatrix α B C D E F;
        -(M 0 0 * M 1 1 * M 2 3 - M 0 0 * M 1 3 * M 2 1 -
          M 0 1 * M 1 0 * M 2 3 + M 0 1 * M 1 3 * M 2 0 +
          M 0 3 * M 1 0 * M 2 1 - M 0 3 * M 1 1 * M 2 0) := by
    funext α
    rw [cofactorMat, Matrix.adjugate_apply, det_fin4_expand]
    simp [Matrix.updateRow_apply]
    ring
  rw [heq]
  have hc := continuous_angleGramMatrix_entry B C D E F
  fun_prop

private lemma continuousOn_of_hasDerivAt_of_tendsto_ends {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (ha : Filter.Tendsto f (𝓝[Ioo a b] a) (𝓝 (f a)))
    (hb : Filter.Tendsto f (𝓝[Ioo a b] b) (𝓝 (f b))) :
    ContinuousOn f (Icc a b) := by
  intro x hx
  by_cases hxa : x = a
  · subst hxa
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have h1 := Metric.tendsto_nhds.mp ha ε hε
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    filter_upwards [h1, isOpen_Iio.mem_nhds hab] with y hy hyb hyIcc
    by_cases hya : y = x
    · subst hya; simpa using hε
    · exact hy ⟨lt_of_le_of_ne hyIcc.1 (Ne.symm hya), hyb⟩
  · by_cases hxb : x = b
    · subst hxb
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      have h1 := Metric.tendsto_nhds.mp hb ε hε
      rw [eventually_nhdsWithin_iff] at h1 ⊢
      filter_upwards [h1, isOpen_Ioi.mem_nhds hab] with y hy hya hyIcc
      by_cases hyb : y = x
      · subst hyb; simpa using hε
      · exact hy ⟨hya, lt_of_le_of_ne hyIcc.2 hyb⟩
    · have hx_ioo : x ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
      exact (hderiv x hx_ioo).continuousAt.continuousWithinAt


private lemma ne_left_of_mem_uIoo {a b x : ℝ} (hx : x ∈ uIoo a b) : x ≠ a := by
  intro h; subst h
  simp only [uIoo, Set.mem_Ioo] at hx
  rcases le_total x b with hle | hle
  · rw [min_eq_left hle] at hx; exact lt_irrefl _ hx.1
  · rw [max_eq_left hle] at hx; exact lt_irrefl _ hx.2

/-- Theorem 4.3.1, Eq. (4.11): Sforza's integral volume formula for arbitrary curvature `K < 0`.

Теорема 4.3.1, формула (4.11): интегральная формула объема Сфорца при кривизне `K < 0`. -/
theorem sforza_formula {K : ℝ} (hK : K < 0)
    {A A₀ B C D E F : ℝ} {T : ℝ → Fin 4 → Fin 3 → ℝ}
    (hTA : T A ∈ tetraSpace)
    (hT_contA : ContinuousWithinAt T (uIcc A₀ A) A)
    (hT_open : ∀ α ∈ uIoo A₀ A, T α ∈ tetraSpace ∧ DifferentiableAt ℝ T α)
    (hT_angles : ∀ α ∈ uIoo A₀ A ∪ {A},
      edgeDihedralAngle 2 3 (T α) = α ∧
      edgeDihedralAngle 1 3 (T α) = B ∧
      edgeDihedralAngle 0 3 (T α) = C ∧
      edgeDihedralAngle 0 1 (T α) = D ∧
      edgeDihedralAngle 0 2 (T α) = E ∧
      edgeDihedralAngle 1 2 (T α) = F)
    (hA0_det : (angleGramMatrix A₀ B C D E F).det = 0)
    (hA0_c23 : 0 < cofactorMat (angleGramMatrix A₀ B C D E F) 2 3)
    (hlim0 : Filter.Tendsto (fun α => tetraVolume K (T α)) (𝓝[uIoo A₀ A] A₀) (𝓝 0)) :
    tetraVolume K (T A) =
      (4 * Real.sqrt (-K) ^ 3)⁻¹ *
        ∫ α in A₀..A, sforzaIntegrand B C D E F α := by
  have hsqK_pos : 0 < Real.sqrt (-K) := Real.sqrt_pos.mpr (neg_pos.mpr hK)
  have hG_eq (α : ℝ) (hα : α ∈ uIoo A₀ A ∪ {A}) (hTα : T α ∈ tetraSpace) :
      tetraGramMatrix (T α) = angleGramMatrix α B C D E F := by
    rcases hT_angles α hα with ⟨hA', hB', hC', hD', hE', hF'⟩
    rw [tetraGramMatrix_eq_angleGramMatrix hTα, hA', hB', hC', hD', hE', hF']
  have hA_ne : A ≠ A₀ := by
    intro hEq
    have hGA := hG_eq A (Or.inr rfl) hTA
    have hneg := tetraGramMatrix_det_neg hTA
    rw [hGA, hEq, hA0_det] at hneg
    exact lt_irrefl 0 hneg
  let vExt : ℝ → ℝ := fun α => if α = A₀ then 0 else tetraVolume K (T α)
  let f' : ℝ → ℝ := fun α => (4 * Real.sqrt (-K) ^ 3)⁻¹ * sforzaIntegrand B C D E F α
  have hderiv_open : ∀ α ∈ uIoo A₀ A, HasDerivAt vExt (f' α) α := by
    intro α hα
    have hTα := (hT_open α hα).1
    have hdiffα := (hT_open α hα).2
    have hnbhd : uIoo A₀ A ∈ 𝓝 α := isOpen_Ioo.mem_nhds hα
    have hev_v : vExt =ᶠ[𝓝 α] fun s => tetraVolume K (T s) := by
      filter_upwards [hnbhd] with s hs
      have hs_ne : s ≠ A₀ := ne_left_of_mem_uIoo hs
      simp [vExt, hs_ne]
    have hV_diff : DifferentiableAt ℝ (fun s => tetraVolume K (T s)) α :=
      (differentiableAt_tetraVolume hK hTα).comp α hdiffα
    have hsch := schlafli_tetrahedron_family hK hTα hdiffα
    have hderiv_edge (e : Fin 4 × Fin 4) (he : e ∈ tetraEdges) :
        deriv (fun s => edgeDihedralAngle e.1 e.2 (T s)) α = if e = (2, 3) then 1 else 0 := by
      have hcases : e = (0, 1) ∨ e = (0, 2) ∨ e = (0, 3)
           ∨ e = (1, 2) ∨ e = (1, 3) ∨ e = (2, 3) := by
        rcases e with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp_all [tetraEdges]
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · have hev : (fun s => edgeDihedralAngle 0 1 (T s)) =ᶠ[𝓝 α] fun _ => D := by
          filter_upwards [hnbhd] with s hs; exact (hT_angles s (Or.inl hs)).2.2.2.1
        rw [hev.deriv_eq, deriv_const]; simp
      · have hev : (fun s => edgeDihedralAngle 0 2 (T s)) =ᶠ[𝓝 α] fun _ => E := by
          filter_upwards [hnbhd] with s hs; exact (hT_angles s (Or.inl hs)).2.2.2.2.1
        rw [hev.deriv_eq, deriv_const]; simp
      · have hev : (fun s => edgeDihedralAngle 0 3 (T s)) =ᶠ[𝓝 α] fun _ => C := by
          filter_upwards [hnbhd] with s hs; exact (hT_angles s (Or.inl hs)).2.2.1
        rw [hev.deriv_eq, deriv_const]; simp
      · have hev : (fun s => edgeDihedralAngle 1 2 (T s)) =ᶠ[𝓝 α] fun _ => F := by
          filter_upwards [hnbhd] with s hs; exact (hT_angles s (Or.inl hs)).2.2.2.2.2
        rw [hev.deriv_eq, deriv_const]; simp
      · have hev : (fun s => edgeDihedralAngle 1 3 (T s)) =ᶠ[𝓝 α] fun _ => B := by
          filter_upwards [hnbhd] with s hs; exact (hT_angles s (Or.inl hs)).2.1
        rw [hev.deriv_eq, deriv_const]; simp
      · have hev : (fun s => edgeDihedralAngle 2 3 (T s)) =ᶠ[𝓝 α] id := by
          filter_upwards [hnbhd] with s hs; exact (hT_angles s (Or.inl hs)).1
        rw [hev.deriv_eq, deriv_id]; simp
    have hsum_single :
        ∑ e ∈ tetraEdges, edgeLength K e.1 e.2 (T α) *
            deriv (fun s => edgeDihedralAngle e.1 e.2 (T s)) α =
          edgeLength K 2 3 (T α) := by
      have hterm : ∀ e ∈ tetraEdges,
          edgeLength K e.1 e.2 (T α) * deriv (fun s => edgeDihedralAngle e.1 e.2 (T s)) α =
            if e = (2, 3) then edgeLength K 2 3 (T α) else 0 := by
        intro e he
        rw [hderiv_edge e he]
        split_ifs with h
        · subst h; rw [mul_one]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have h23 : ((2, 3) : Fin 4 × Fin 4) ∈ tetraEdges := by decide
      simp [h23]
    rw [hsum_single] at hsch
    have hlog_len := edgeLength_eq_log_gram hTα hK
    have hGα := hG_eq α (Or.inl hα) hTα
    have hAα : edgeDihedralAngle 2 3 (T α) = α := (hT_angles α (Or.inl hα)).1
    have hargs := sforza_log_args_pos hTα
    rw [hGα, hAα] at hlog_len hargs
    have hlog_flip :
        Real.log ((cofactorMat (angleGramMatrix α B C D E F) 2 3 +
            Real.sqrt (-(angleGramMatrix α B C D E F).det) * Real.sin α) /
          (cofactorMat (angleGramMatrix α B C D E F) 2 3 -
            Real.sqrt (-(angleGramMatrix α B C D E F).det) * Real.sin α)) =
        -sforzaIntegrand B C D E F α := by
      unfold sforzaIntegrand
      rw [Real.log_div (ne_of_gt hargs.2) (ne_of_gt hargs.1),
        Real.log_div (ne_of_gt hargs.1) (ne_of_gt hargs.2)]
      ring
    have hderiv_val : deriv (fun s => tetraVolume K (T s)) α = f' α := by
      set sK := Real.sqrt (-K)
      have hK_eq : K = -(sK ^ 2) := by
        dsimp only [sK]; rw [Real.sq_sqrt (le_of_lt (neg_pos.mpr hK))]; ring
      apply mul_left_cancel₀ (ne_of_lt hK)
      rw [hsch, hlog_len, hlog_flip]
      dsimp only [f']
      change 1 / 2 * ((2 * sK)⁻¹ * -sforzaIntegrand B C D E F α) =
        K * ((4 * sK ^ 3)⁻¹ * sforzaIntegrand B C D E F α)
      rw [hK_eq]
      field_simp [ne_of_gt hsqK_pos]
      ring
    exact (hV_diff.hasDerivAt.congr_deriv hderiv_val).congr_of_eventuallyEq hev_v
  have hf'_cont : ContinuousOn f' (uIcc A₀ A) := by
    have hc_det := continuous_det_angleGramMatrix B C D E F
    have hc_c23 := continuous_cofactor23_angleGramMatrix B C D E F
    have hnum_cont : Continuous (fun α =>
        cofactorMat (angleGramMatrix α B C D E F) 2 3 -
          Real.sqrt (-(angleGramMatrix α B C D E F).det) * Real.sin α) :=
      hc_c23.sub ((Real.continuous_sqrt.comp hc_det.neg).mul Real.continuous_sin)
    have hden_cont : Continuous (fun α =>
        cofactorMat (angleGramMatrix α B C D E F) 2 3 +
          Real.sqrt (-(angleGramMatrix α B C D E F).det) * Real.sin α) :=
      hc_c23.add ((Real.continuous_sqrt.comp hc_det.neg).mul Real.continuous_sin)
    have hpos_on (α : ℝ) (hα : α ∈ uIcc A₀ A) :
        0 < cofactorMat (angleGramMatrix α B C D E F) 2 3 -
          Real.sqrt (-(angleGramMatrix α B C D E F).det) * Real.sin α ∧
        0 < cofactorMat (angleGramMatrix α B C D E F) 2 3 +
          Real.sqrt (-(angleGramMatrix α B C D E F).det) * Real.sin α := by
      by_cases h0 : α = A₀
      · rw [h0, hA0_det]; simp [hA0_c23]
      · by_cases hA : α = A
        · rw [hA]
          have hargs := sforza_log_args_pos hTA
          rwa [hG_eq A (Or.inr rfl) hTA, (hT_angles A (Or.inr rfl)).1] at hargs
        · have hioo : α ∈ uIoo A₀ A := by
            simp only [Set.uIcc, Set.mem_Icc, uIoo, Set.mem_Ioo] at hα ⊢
            rcases le_total A₀ A with hle | hle
            · rw [min_eq_left hle, max_eq_right hle] at hα ⊢
              exact ⟨lt_of_le_of_ne hα.1 (Ne.symm h0), lt_of_le_of_ne hα.2 hA⟩
            · rw [min_eq_right hle, max_eq_left hle] at hα ⊢
              exact ⟨lt_of_le_of_ne hα.1 (Ne.symm hA), lt_of_le_of_ne hα.2 h0⟩
          have hTα := (hT_open α hioo).1
          have hargs := sforza_log_args_pos hTα
          rwa [hG_eq α (Or.inl hioo) hTα, (hT_angles α (Or.inl hioo)).1] at hargs
    have hratio_cont : ContinuousOn (fun α =>
        (cofactorMat (angleGramMatrix α B C D E F) 2 3 -
          Real.sqrt (-(angleGramMatrix α B C D E F).det) * Real.sin α) /
        (cofactorMat (angleGramMatrix α B C D E F) 2 3 +
          Real.sqrt (-(angleGramMatrix α B C D E F).det) * Real.sin α)) (uIcc A₀ A) :=
      hnum_cont.continuousOn.div hden_cont.continuousOn fun α hα => ne_of_gt (hpos_on α hα).2
    have hlog_cont : ContinuousOn (sforzaIntegrand B C D E F) (uIcc A₀ A) :=
      hratio_cont.log fun α hα =>
        div_ne_zero (ne_of_gt (hpos_on α hα).1) (ne_of_gt (hpos_on α hα).2)
    exact continuousOn_const.mul hlog_cont
  have hf'_int : IntervalIntegrable f' volume A₀ A := hf'_cont.intervalIntegrable
  have hlim_v0 : Filter.Tendsto vExt (𝓝[uIoo A₀ A] A₀) (𝓝 (vExt A₀)) := by
    have hv0 : vExt A₀ = 0 := by simp [vExt]
    rw [hv0]
    refine hlim0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_ne : s ≠ A₀ := ne_left_of_mem_uIoo hs
    simp [vExt, hs_ne]
  have hlim_vA : Filter.Tendsto vExt (𝓝[uIoo A₀ A] A) (𝓝 (vExt A)) := by
    have hV_cont : ContinuousWithinAt (fun α => tetraVolume K (T α)) (uIcc A₀ A) A :=
      (differentiableAt_tetraVolume hK hTA).continuousAt.comp_continuousWithinAt hT_contA
    have hsub : uIoo A₀ A ⊆ uIcc A₀ A := Ioo_subset_Icc_self
    have hten : Filter.Tendsto (fun α => tetraVolume K (T α)) (𝓝[uIoo A₀ A] A)
        (𝓝 (tetraVolume K (T A))) :=
      hV_cont.tendsto.mono_left (nhdsWithin_mono A hsub)
    have hvA : vExt A = tetraVolume K (T A) := by simp [vExt, hA_ne]
    rw [hvA]
    refine hten.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_ne : s ≠ A₀ := ne_left_of_mem_uIoo hs
    simp [vExt, hs_ne]
  have hftc : ∫ α in A₀..A, f' α = vExt A - vExt A₀ := by
    rcases lt_or_gt_of_ne hA_ne with hlt | hgt
    · have hle : A ≤ A₀ := le_of_lt hlt
      have huIoo : uIoo A₀ A = Ioo A A₀ := by simp [uIoo, min_eq_right hle, max_eq_left hle]
      have hcont : ContinuousOn vExt (Icc A A₀) :=
        continuousOn_of_hasDerivAt_of_tendsto_ends hlt
          (fun x hx => hderiv_open x (huIoo ▸ hx))
          (huIoo ▸ hlim_vA) (huIoo ▸ hlim_v0)
      have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont
        (fun x hx => hderiv_open x (huIoo ▸ hx)) hf'_int.symm
      rw [intervalIntegral.integral_symm, hI]; ring
    · have hle : A₀ ≤ A := le_of_lt hgt
      have huIoo : uIoo A₀ A = Ioo A₀ A := by simp [uIoo, min_eq_left hle, max_eq_right hle]
      have hcont : ContinuousOn vExt (Icc A₀ A) :=
        continuousOn_of_hasDerivAt_of_tendsto_ends hgt
          (fun x hx => hderiv_open x (huIoo ▸ hx))
          (huIoo ▸ hlim_v0) (huIoo ▸ hlim_vA)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont
        (fun x hx => hderiv_open x (huIoo ▸ hx)) hf'_int
  have hvA : vExt A = tetraVolume K (T A) := by simp [vExt, hA_ne]
  have hv0 : vExt A₀ = 0 := by simp [vExt]
  rw [hvA, hv0, sub_zero] at hftc
  rw [← hftc]
  dsimp only [f']
  rw [intervalIntegral.integral_const_mul]

end HyperbolicSchlafli

end
