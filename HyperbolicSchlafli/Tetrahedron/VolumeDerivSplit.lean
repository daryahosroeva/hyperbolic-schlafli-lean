/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
import HyperbolicSchlafli.Tetrahedron.CubeParam
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# VolumeDerivSplit

Differentiation of hyperbolic tetrahedron volume with respect to the vertical parameter `q`
via the Leibniz rule (using a uniform positive lower bound on `D₁`), splitting `∂V/∂q = I₁ + I₂`,
and reduction of `I₁`, `I₂` to contour integrals over the three edges of `∂Ω⁺` (Lemma 2.3.1).
-/

noncomputable section

open Set MeasureTheory SingularStokes intervalIntegral
open scoped Topology

namespace HyperbolicSchlafli

private lemma hasFDerivAt_eq_of'' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {f' g' : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f f' x) (hfun : f = g) (hder : f' = g') : HasFDerivAt g g' x := by
  subst hfun; subst hder; exact h

private lemma setIntegral_unitCube_one (f : ℝ → ℝ) :
    (∫ t in unitCube 1, f (t 0)) = ∫ s in (0 : ℝ)..1, f s := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hpre : unitCube 1 = e ⁻¹' Icc (0 : ℝ) 1 := by
    ext t
    constructor
    · intro ht; exact ⟨ht.1 0, ht.2 0⟩
    · intro ht
      exact ⟨fun i => by fin_cases i; exact ht.1, fun i => by fin_cases i; exact ht.2⟩
  rw [hpre]
  have hchange := hmp.setIntegral_preimage_emb e.measurableEmbedding f (Icc (0 : ℝ) 1)
  have hfun : (fun t : Fin 1 → ℝ => f (e t)) = fun t => f (t 0) := rfl
  rw [hfun] at hchange
  rw [hchange, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

private lemma intervalIntegral_scale_unit {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    (∫ s in (0 : ℝ)..1, g (c * s) * c) = ∫ x in (0 : ℝ)..c, g x := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_left (f := g) (c := c) (a := 0) (b := 1)]
  · simp only [mul_zero, mul_one, smul_eq_mul]
    rw [mul_comm _ c, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  · exact hc0

private lemma hasFDerivAt_div_real2 {f g : (Fin 2 → ℝ) → ℝ} {f' g' : (Fin 2 → ℝ) →L[ℝ] ℝ}
    {x : Fin 2 → ℝ} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y)
      ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    (hasDerivAt_inv hx).comp_hasFDerivAt x hg
  refine hasFDerivAt_eq_of'' (hf.mul hinv) ?_ ?_
  · funext y; simp [div_eq_mul_inv]
  · ext v; simp; field_simp [hx]; ring

private lemma faceInclusion_fin2_0 (b : Bool) (r : Fin 1 → ℝ) :
    faceInclusion (0 : Fin 2) b r = ![faceVal b, r 0] := by
  ext i
  fin_cases i
  · exact Fin.insertNth_apply_same (α := fun _ => ℝ) (0 : Fin 2) (faceVal b) r
  · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin 2) (faceVal b) r 0

private lemma faceInclusion_fin2_1 (b : Bool) (r : Fin 1 → ℝ) :
    faceInclusion (1 : Fin 2) b r = ![r 0, faceVal b] := by
  ext i
  fin_cases i
  · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (1 : Fin 2) (faceVal b) r 0
  · exact Fin.insertNth_apply_same (α := fun _ => ℝ) (1 : Fin 2) (faceVal b) r

namespace StdParams

/-- Семейство вершин тетраэдра как функция свободного вещественного параметра q'. -/
def toTetraAtQ (P : StdParams) (q' : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![0, 0, 1], ![0, 0, q'], ![P.x₂, 0, P.z₂], ![P.x₃, P.y₃, P.z₃]]

/-- Константа a = (x₂² + z₂²) / (2 x₂), не зависящая от q. -/
def aConst (P : StdParams) : ℝ :=
  (P.x₂ ^ 2 + P.z₂ ^ 2) / (2 * P.x₂)

/-- Константа b = (x₃² + y₃² + z₃²) / (2 y₃) - x₃(x₂² + z₂²) / (2 x₂ y₃), не зависящая от q. -/
def bConst (P : StdParams) : ℝ :=
  (P.x₃ ^ 2 + P.y₃ ^ 2 + P.z₃ ^ 2) / (2 * P.y₃) -
    P.x₃ * (P.x₂ ^ 2 + P.z₂ ^ 2) / (2 * P.x₂ * P.y₃)

/-- Константа α = -1 / (2 x₂), не зависящая от q. -/
def alphaConst (P : StdParams) : ℝ :=
  -(2 * P.x₂)⁻¹

/-- Константа β = (x₃ - x₂) / (2 x₂ y₃), не зависящая от q. -/
def betaConst (P : StdParams) : ℝ :=
  (P.x₃ - P.x₂) / (2 * P.x₂ * P.y₃)

/-- Производная (R₁²)'_q = 2q(1 + 2aα + 2bβ) + 4(α² + β²)q³. -/
def R1SqDeriv (P : StdParams) : ℝ :=
  2 * P.q * (1 + 2 * P.aConst * P.alphaConst + 2 * P.bConst * P.betaConst) +
    4 * (P.alphaConst ^ 2 + P.betaConst ^ 2) * P.q ^ 3

/-- Значение D₁(x, y, q') при произвольном параметре q' ∈ ℝ. -/
def D1AtQ (P : StdParams) (q' : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  let a1q := P.aConst + P.alphaConst * q' ^ 2
  let b1q := P.bConst + P.betaConst * q' ^ 2
  let r1sq := a1q ^ 2 + b1q ^ 2 + q' ^ 2
  r1sq - ((u 0 - a1q) ^ 2 + (u 1 - b1q) ^ 2)

private lemma D1AtQ_eq_withQ (P : StdParams) {q' : ℝ} (h0 : 0 < q') (h1 : q' < 1)
    (u : Fin 2 → ℝ) :
    P.D1AtQ q' u = (P.withQ q' h0 h1).D1 u := by
  have ha : (P.withQ q' h0 h1).a1 = P.aConst + P.alphaConst * q' ^ 2 := by
    unfold withQ a1 aConst alphaConst; field_simp [ne_of_gt P.hx₂]; ring
  have hb : (P.withQ q' h0 h1).b1 = P.bConst + P.betaConst * q' ^ 2 := by
    unfold withQ b1 bConst betaConst; field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃]; ring
  unfold D1AtQ D1 R1Sq
  rw [ha, hb]
  rfl

private lemma D1AtQ_linear_in_qsq (P : StdParams) (q' : ℝ) (u : Fin 2 → ℝ) :
    P.D1AtQ q' u =
      (1 + 2 * P.alphaConst * u 0 + 2 * P.betaConst * u 1) * q' ^ 2 +
        (2 * P.aConst * u 0 + 2 * P.bConst * u 1 - u 0 ^ 2 - u 1 ^ 2) := by
  unfold D1AtQ
  ring

/-- Равномерная нижняя оценка D₁(u, q') ≥ ε > 0 на Ω × [q - δ, q + δ] для правила Лейбница. -/
theorem exists_uniform_D1_pos (P : StdParams) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ P.q - δ > 0 ∧ P.q + δ < 1 ∧
      ∀ q' ∈ Icc (P.q - δ) (P.q + δ), ∀ u ∈ P.omegaTriangle, ε ≤ P.D1AtQ q' u := by
  let δ := min (P.q / 2) ((1 - P.q) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos P.hq0) (half_pos (sub_pos.mpr P.hq1))
  have hlo : 0 < P.q - δ := by
    have h1 : δ ≤ P.q / 2 := min_le_left _ _
    linarith [P.hq0]
  have hhi : P.q + δ < 1 := by
    have h2 : δ ≤ (1 - P.q) / 2 := min_le_right _ _
    linarith [P.hq1]
  let ε := min ((P.q - δ) ^ 2) (min (P.z₂ ^ 2) (P.z₃ ^ 2))
  have hε_pos : 0 < ε :=
    lt_min (sq_pos_of_pos hlo) (lt_min (sq_pos_of_pos P.hz₂) (sq_pos_of_pos P.hz₃))
  refine ⟨δ, ε, hδ_pos, hε_pos, hlo, hhi, ?_⟩
  intro q' hq' u hu
  have hq'0 : 0 < q' := lt_of_lt_of_le hlo hq'.1
  have hq'1 : q' < 1 := lt_of_le_of_lt hq'.2 hhi
  rw [P.D1AtQ_eq_withQ hq'0 hq'1 u]
  have hge := (P.withQ q' hq'0 hq'1).D1_ge_min hu
  have hsq_le : (P.q - δ) ^ 2 ≤ q' ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hlo) hq'.1 2
  have hmin_le : ε ≤ min (q' ^ 2) (min (P.z₂ ^ 2) (P.z₃ ^ 2)) :=
    min_le_min hsq_le le_rfl
  exact le_trans hmin_le hge

/-- Первый двойной интеграл I₁ в разложении ∂V/∂q = I₁ + I₂. -/
def I1Double (P : StdParams) (K : ℝ) : ℝ :=
  -(P.R1SqDeriv / (2 * Real.sqrt (-K) ^ 3)) * ∫ u in P.omegaTriangle, (P.D1 u ^ 2)⁻¹

/-- Второй двойной интеграл I₂ в разложении ∂V/∂q = I₁ + I₂. -/
def I2Double (P : StdParams) (K : ℝ) : ℝ :=
  -(2 * Real.sqrt (-K) ^ 3)⁻¹ *
    ∫ u in P.omegaTriangle,
      (4 * P.alphaConst * P.q * (u 0 - P.a1) + 4 * P.betaConst * P.q * (u 1 - P.b1)) /
        P.D1 u ^ 2

/-- Дифференцирование объема по параметру q под знаком интеграла: ∂V/∂q = I₁ + I₂. -/
theorem hasDerivAt_tetraVolume_q (P : StdParams) {K : ℝ} (hK : K < 0) :
    HasDerivAt (fun q' => tetraVolume K (P.toTetraAtQ q')) (P.I1Double K + P.I2Double K) P.q := by
  rcases P.exists_uniform_D1_pos with ⟨δ, ε, hδ, hε, hlo, hhi, hbound_D1⟩
  let s : Set ℝ := Ioo (P.q - δ) (P.q + δ)
  have hs : s ∈ 𝓝 P.q := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  let F : ℝ → (Fin 2 → ℝ) → ℝ := fun q' u => (P.D1AtQ q' u)⁻¹
  let F' : ℝ → (Fin 2 → ℝ) → ℝ := fun q' u =>
    -(2 * q' * (1 + 2 * P.alphaConst * u 0 + 2 * P.betaConst * u 1)) / (P.D1AtQ q' u) ^ 2
  have hcont_D1AtQ (q' : ℝ) : Continuous (P.D1AtQ q') := by
    have heq : P.D1AtQ q' = fun u =>
        (1 + 2 * P.alphaConst * u 0 + 2 * P.betaConst * u 1) * q' ^ 2 +
          (2 * P.aConst * u 0 + 2 * P.bConst * u 1 - u 0 ^ 2 - u 1 ^ 2) :=
      funext (P.D1AtQ_linear_in_qsq q')
    rw [heq]
    exact ((continuous_const.add (continuous_const.mul (continuous_apply 0))).add
      (continuous_const.mul (continuous_apply 1))).mul continuous_const |>.add
      ((((continuous_const.mul (continuous_apply 0)).add
        (continuous_const.mul (continuous_apply 1))).sub ((continuous_apply 0).pow 2)).sub
        ((continuous_apply 1).pow 2))
  have hF_contOn (q' : ℝ) (hq' : q' ∈ Icc (P.q - δ) (P.q + δ)) :
      ContinuousOn (F q') P.omegaTriangle :=
    (hcont_D1AtQ q').continuousOn.inv₀ fun u hu =>
      ne_of_gt (lt_of_lt_of_le hε (hbound_D1 q' hq' u hu))
  have hF_meas : ∀ᶠ q' in 𝓝 P.q,
      AEStronglyMeasurable (F q') (volume.restrict P.omegaTriangle) := by
    filter_upwards [hs] with q' hq'
    exact (hF_contOn q' (Ioo_subset_Icc_self hq')).aestronglyMeasurable
      P.isCompact_omegaTriangle.measurableSet
  have hF_int : Integrable (F P.q) (volume.restrict P.omegaTriangle) :=
    (hF_contOn P.q ⟨by linarith, by linarith⟩).integrableOn_compact P.isCompact_omegaTriangle
  have hF'_meas : AEStronglyMeasurable (F' P.q) (volume.restrict P.omegaTriangle) := by
    have hcont : ContinuousOn (F' P.q) P.omegaTriangle := by
      refine ContinuousOn.div ?_ ((hcont_D1AtQ P.q).continuousOn.pow 2) ?_
      · exact (continuous_const.mul ((continuous_const.add
          (continuous_const.mul (continuous_apply 0))).add
          (continuous_const.mul (continuous_apply 1)))).neg.continuousOn
      · intro u hu
        exact pow_ne_zero 2
          (ne_of_gt (lt_of_lt_of_le hε (hbound_D1 P.q ⟨by linarith, by linarith⟩ u hu)))
    exact hcont.aestronglyMeasurable P.isCompact_omegaTriangle.measurableSet
  let C : ℝ := |P.x₂| + |P.x₃| + |P.y₃|
  have hC_nn : 0 ≤ C := by positivity
  let M : ℝ := 2 * (1 + 2 * |P.alphaConst| * C + 2 * |P.betaConst| * C) / ε ^ 2
  have h_bound : ∀ᵐ u ∂(volume.restrict P.omegaTriangle), ∀ q' ∈ s, ‖F' q' u‖ ≤ M := by
    refine ae_restrict_of_forall_mem P.isCompact_omegaTriangle.measurableSet fun u hu q' hq' => ?_
    have hq'_icc : q' ∈ Icc (P.q - δ) (P.q + δ) := Ioo_subset_Icc_self hq'
    have hD_ge : ε ≤ P.D1AtQ q' u := hbound_D1 q' hq'_icc u hu
    have hq'_pos : 0 < q' := lt_of_lt_of_le hlo hq'_icc.1
    have hq'_lt1 : q' < 1 := lt_of_le_of_lt hq'_icc.2 hhi
    rcases hu with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
    have ht₁_le : t₁ ≤ 1 := by linarith
    have ht₂_le : t₂ ≤ 1 := by linarith
    have hu0 : |t₁ * P.x₂ + t₂ * P.x₃| ≤ C := by
      calc |t₁ * P.x₂ + t₂ * P.x₃|
        _ ≤ |t₁ * P.x₂| + |t₂ * P.x₃| := abs_add_le _ _
        _ = t₁ * |P.x₂| + t₂ * |P.x₃| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂]
        _ ≤ 1 * |P.x₂| + 1 * |P.x₃| := by
            nlinarith [abs_nonneg P.x₂, abs_nonneg P.x₃]
        _ ≤ C := by simp only [C]; linarith [abs_nonneg P.y₃]
    have hu1 : |t₂ * P.y₃| ≤ C := by
      calc |t₂ * P.y₃| = t₂ * |P.y₃| := by rw [abs_mul, abs_of_nonneg ht₂]
        _ ≤ 1 * |P.y₃| := by nlinarith [abs_nonneg P.y₃]
        _ ≤ C := by simp only [C]; linarith [abs_nonneg P.x₂, abs_nonneg P.x₃]
    have hnum_le :
        |-(2 * q' * (1 + 2 * P.alphaConst * (t₁ * P.x₂ + t₂ * P.x₃) +
          2 * P.betaConst * (t₂ * P.y₃)))| ≤
          2 * (1 + 2 * |P.alphaConst| * C + 2 * |P.betaConst| * C) := by
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hq'_pos]
      have hfac : |1 + 2 * P.alphaConst * (t₁ * P.x₂ + t₂ * P.x₃) +
          2 * P.betaConst * (t₂ * P.y₃)| ≤
          1 + 2 * |P.alphaConst| * C + 2 * |P.betaConst| * C := by
        calc |1 + 2 * P.alphaConst * (t₁ * P.x₂ + t₂ * P.x₃) + 2 * P.betaConst * (t₂ * P.y₃)|
          _ ≤ |1 + 2 * P.alphaConst * (t₁ * P.x₂ + t₂ * P.x₃)| +
              |2 * P.betaConst * (t₂ * P.y₃)| := abs_add_le _ _
          _ ≤ (|1| + |2 * P.alphaConst * (t₁ * P.x₂ + t₂ * P.x₃)|) +
              |2 * P.betaConst * (t₂ * P.y₃)| := by
              linarith [abs_add_le (1 : ℝ) (2 * P.alphaConst * (t₁ * P.x₂ + t₂ * P.x₃))]
          _ = 1 + 2 * |P.alphaConst| * |t₁ * P.x₂ + t₂ * P.x₃| +
              2 * |P.betaConst| * |t₂ * P.y₃| := by
              simp only [abs_one, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          _ ≤ 1 + 2 * |P.alphaConst| * C + 2 * |P.betaConst| * C := by
              nlinarith [abs_nonneg P.alphaConst, abs_nonneg P.betaConst]
      have hnn : 0 ≤ 1 + 2 * |P.alphaConst| * C + 2 * |P.betaConst| * C := by positivity
      nlinarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (lt_of_lt_of_le hε hD_ge))]
    have hden_le : ε ^ 2 ≤ (P.D1AtQ q' ![t₁ * P.x₂ + t₂ * P.x₃, t₂ * P.y₃]) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hε) hD_ge 2
    exact div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hε) hden_le
  have hbound_int : Integrable (fun _ : Fin 2 → ℝ => M) (volume.restrict P.omegaTriangle) :=
    integrableOn_const P.isCompact_omegaTriangle.measure_lt_top.ne
  have h_diff : ∀ᵐ u ∂(volume.restrict P.omegaTriangle),
      ∀ q' ∈ s, HasDerivAt (fun x => F x u) (F' q' u) q' := by
    refine ae_restrict_of_forall_mem P.isCompact_omegaTriangle.measurableSet fun u hu q' hq' => ?_
    have hD_pos : 0 < P.D1AtQ q' u :=
      lt_of_lt_of_le hε (hbound_D1 q' (Ioo_subset_Icc_self hq') u hu)
    have hD_deriv : HasDerivAt (fun x => P.D1AtQ x u)
        (2 * q' * (1 + 2 * P.alphaConst * u 0 + 2 * P.betaConst * u 1)) q' := by
      have hfun : (fun x => P.D1AtQ x u) = fun x =>
          (1 + 2 * P.alphaConst * u 0 + 2 * P.betaConst * u 1) * x ^ 2 +
            (2 * P.aConst * u 0 + 2 * P.bConst * u 1 - u 0 ^ 2 - u 1 ^ 2) :=
        funext fun x => P.D1AtQ_linear_in_qsq x u
      rw [hfun]
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * q') q' := by
        simpa using hasDerivAt_pow 2 q'
      convert (hsq.const_mul _).add (hasDerivAt_const q' _) using 1
      ring
    have hinv := hD_deriv.inv (ne_of_gt hD_pos)
    convert hinv using 1
  have hleib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  have hscaled : HasDerivAt
      (fun q' => -(2 * Real.sqrt (-K) ^ 3)⁻¹ *
        ((∫ u in P.omegaTriangle, (P.D0 u)⁻¹) - (∫ u in P.omegaTriangle, F q' u)))
      (-(2 * Real.sqrt (-K) ^ 3)⁻¹ * (0 - ∫ u in P.omegaTriangle, F' P.q u)) P.q :=
    ((hasDerivAt_const P.q (∫ u in P.omegaTriangle, (P.D0 u)⁻¹)).sub hleib).const_mul _
  have hderiv_eq :
      -(2 * Real.sqrt (-K) ^ 3)⁻¹ * (0 - ∫ u in P.omegaTriangle, F' P.q u) =
        P.I1Double K + P.I2Double K := by
    have hD1_eq (u : Fin 2 → ℝ) : P.D1AtQ P.q u = P.D1 u := P.D1AtQ_eq_withQ P.hq0 P.hq1 u
    have hnum_eq (u : Fin 2 → ℝ) :
        2 * P.q * (1 + 2 * P.alphaConst * u 0 + 2 * P.betaConst * u 1) =
          P.R1SqDeriv + (4 * P.alphaConst * P.q * (u 0 - P.a1) +
            4 * P.betaConst * P.q * (u 1 - P.b1)) := by
      have ha : P.a1 = P.aConst + P.alphaConst * P.q ^ 2 := by
        unfold a1 aConst alphaConst; field_simp [ne_of_gt P.hx₂]; ring
      have hb : P.b1 = P.bConst + P.betaConst * P.q ^ 2 := by
        unfold b1 bConst betaConst; field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃]; ring
      rw [ha, hb]
      unfold R1SqDeriv
      ring
    have hint1 : IntegrableOn (fun u => P.R1SqDeriv * (P.D1 u ^ 2)⁻¹) P.omegaTriangle volume := by
      refine ContinuousOn.integrableOn_compact P.isCompact_omegaTriangle ?_
      exact continuousOn_const.mul ((P.continuous_D1.continuousOn.pow 2).inv₀ fun u hu =>
        pow_ne_zero 2 (ne_of_gt (P.D1_pos_on_omega hu)))
    have hint2 : IntegrableOn
        (fun u => (4 * P.alphaConst * P.q * (u 0 - P.a1) +
          4 * P.betaConst * P.q * (u 1 - P.b1)) / P.D1 u ^ 2) P.omegaTriangle volume := by
      refine ContinuousOn.integrableOn_compact P.isCompact_omegaTriangle ?_
      refine ContinuousOn.div ?_ (P.continuous_D1.continuousOn.pow 2) fun u hu =>
        pow_ne_zero 2 (ne_of_gt (P.D1_pos_on_omega hu))
      exact ((continuous_const.mul ((continuous_apply 0).sub continuous_const)).add
        (continuous_const.mul ((continuous_apply 1).sub continuous_const))).continuousOn
    have hF'_split : (∫ u in P.omegaTriangle, F' P.q u) =
        -(P.R1SqDeriv * ∫ u in P.omegaTriangle, (P.D1 u ^ 2)⁻¹) -
        ∫ u in P.omegaTriangle,
          (4 * P.alphaConst * P.q * (u 0 - P.a1) + 4 * P.betaConst * P.q * (u 1 - P.b1)) /
            P.D1 u ^ 2 := by
      have hcongr : (∫ u in P.omegaTriangle, F' P.q u) =
          ∫ u in P.omegaTriangle,
            -(P.R1SqDeriv * (P.D1 u ^ 2)⁻¹ +
              (4 * P.alphaConst * P.q * (u 0 - P.a1) + 4 * P.betaConst * P.q * (u 1 - P.b1)) /
                P.D1 u ^ 2) := by
        refine setIntegral_congr_fun P.isCompact_omegaTriangle.measurableSet fun u _ => ?_
        simp only [F', hD1_eq, hnum_eq]
        ring
      rw [hcongr, MeasureTheory.integral_neg, integral_add hint1 hint2,
        MeasureTheory.integral_const_mul]
      ring
    rw [hF'_split]
    unfold I1Double I2Double
    ring
  rw [hderiv_eq] at hscaled
  refine hscaled.congr_of_eventuallyEq ?_
  filter_upwards [hs] with q' hq'
  have hq'0 : 0 < q' := lt_of_lt_of_le hlo (le_of_lt hq'.1)
  have hq'1 : q' < 1 := lt_of_le_of_lt (le_of_lt hq'.2) hhi
  let P' := P.withQ q' hq'0 hq'1
  change tetraVolume K P'.toTetra = _
  rw [P'.tetraVolume_std_eq hK]
  congr 1
  congr 1
  refine setIntegral_congr_fun P.isCompact_omegaTriangle.measurableSet fun u _ => ?_
  simp only [F, P.D1AtQ_eq_withQ hq'0 hq'1 u]
  rfl

/-- Вспомогательный одномерный интеграл L₁ вдоль отрезка O A'₂ (y = 0, x ∈ [0, x₂]). -/
def L1Integral (P : StdParams) : ℝ :=
  ∫ x in (0 : ℝ)..P.x₂, (P.D1 ![x, 0])⁻¹

/-- Параметризация x(y) вдоль отрезка A'₂ A'₃ при y ∈ [0, y₃]. -/
def seg2X (P : StdParams) (y : ℝ) : ℝ :=
  P.x₂ + (P.x₃ - P.x₂) / P.y₃ * y

/-- Вспомогательный одномерный интеграл J вдоль отрезка A'₂ A'₃ (y ∈ [0, y₃]). -/
def JIntegral (P : StdParams) : ℝ :=
  ∫ y in (0 : ℝ)..P.y₃, (P.D1 ![P.seg2X y, y])⁻¹

/-- Квадрат расстояния между центрами полусфер: d² = Δa² + Δb². -/
def dSq (P : StdParams) : ℝ :=
  P.deltaA ^ 2 + P.deltaB ^ 2

/-- Координата ã₁ центра S₁ после поворота луча O A'₃ на ось O x̃. -/
def a1Tilde (P : StdParams) : ℝ :=
  (P.a1 * P.x₃ + P.b1 * P.y₃) / P.d3

/-- Координата b̃₁ центра S₁ после поворота луча O A'₃ на ось O x̃. -/
def b1Tilde (P : StdParams) : ℝ :=
  (-P.a1 * P.y₃ + P.b1 * P.x₃) / P.d3

/-- Производная (b̃₁)'_q = 2q(-α y₃ + β x₃) / d₃. -/
def b1TildeDeriv (P : StdParams) : ℝ :=
  2 * P.q * (-P.alphaConst * P.y₃ + P.betaConst * P.x₃) / P.d3

/-- Вспомогательный одномерный интеграл L̃₃ вдоль отрезка A'₃ O в повернутых координатах. -/
def L3Integral (P : StdParams) : ℝ :=
  ∫ s in (0 : ℝ)..P.d3, (P.R1Sq - P.b1Tilde ^ 2 - (s - P.a1Tilde) ^ 2)⁻¹

/-- Контурный вклад отрезка O A'₂ в интеграл I₁. -/
def I1Edge1 (P : StdParams) (K : ℝ) : ℝ :=
  -(P.b1 * P.R1SqDeriv) / (4 * P.R1Sq * Real.sqrt (-K) ^ 3) * P.L1Integral

/-- Контурный вклад отрезка O A'₂ в интеграл I₂. -/
def I2Edge1 (P : StdParams) (K : ℝ) : ℝ :=
  (P.betaConst * P.q) / (Real.sqrt (-K) ^ 3) * P.L1Integral

/-- Контурный вклад отрезка A'₂ A'₃ в интеграл I₁. -/
def I1Edge2 (P : StdParams) (K : ℝ) : ℝ :=
  -(P.R1SqDeriv * (P.R0Sq - P.R1Sq - P.dSq)) /
    (8 * P.R1Sq * P.deltaA * Real.sqrt (-K) ^ 3) * P.JIntegral

/-- Контурный вклад отрезка A'₂ A'₃ в интеграл I₂. -/
def I2Edge2 (P : StdParams) (K : ℝ) : ℝ :=
  -(P.q * (P.alphaConst * P.deltaA + P.betaConst * P.deltaB)) /
    (P.deltaA * Real.sqrt (-K) ^ 3) * P.JIntegral

/-- Контурный вклад отрезка A'₃ O в интеграл I₁. -/
def I1Edge3 (P : StdParams) (K : ℝ) : ℝ :=
  (P.b1Tilde * P.R1SqDeriv) / (4 * P.R1Sq * Real.sqrt (-K) ^ 3) * P.L3Integral

/-- Контурный вклад отрезка A'₃ O в интеграл I₂. -/
def I2Edge3 (P : StdParams) (K : ℝ) : ℝ :=
  -P.b1TildeDeriv / (2 * Real.sqrt (-K) ^ 3) * P.L3Integral

/-- Общая формула Грина на треугольнике Ω через `SingularStokes.stokes_cube_sum` для `tauCube`. -/
private lemma green_omegaTriangle (P : StdParams) {Pf Qf : (Fin 2 → ℝ) → ℝ}
    (hP : ContDiffOn ℝ ⊤ Pf P.posHeightDomain) (hQ : ContDiffOn ℝ ⊤ Qf P.posHeightDomain) :
    (∫ u in P.omegaTriangle,
        (fderiv ℝ Qf u (Pi.single 0 1) - fderiv ℝ Pf u (Pi.single 1 1))) =
      (∫ x in (0 : ℝ)..P.x₂, Pf ![x, 0]) +
      (∫ y in (0 : ℝ)..P.y₃,
        Pf ![P.seg2X y, y] * ((P.x₃ - P.x₂) / P.y₃) + Qf ![P.seg2X y, y]) -
      (∫ r in (0 : ℝ)..P.d3,
        (Pf ![r * P.x₃ / P.d3, r * P.y₃ / P.d3] * P.x₃ +
          Qf ![r * P.x₃ / P.d3, r * P.y₃ / P.d3] * P.y₃) / P.d3) := by
  let η : DiffForm 1 2 := mkForm1_dim2 Pf Qf
  have hη : ContDiffOn ℝ ⊤ η P.posHeightDomain := mkForm1_dim2_contDiffOn hP hQ
  have hcongr :
      (∫ u in P.omegaTriangle,
          (fderiv ℝ Qf u (Pi.single 0 1) - fderiv ℝ Pf u (Pi.single 1 1))) =
      ∫ u in P.omegaTriangle, extDeriv η u (fun j => Pi.single j 1) := by
    refine setIntegral_congr_fun P.isCompact_omegaTriangle.measurableSet fun u hu => ?_
    exact (extDeriv_mkForm1_dim2 P.isOpen_posHeightDomain hP hQ
      (P.omegaTriangle_subset_posHeightDomain hu)).symm
  have hdet : ∀ t ∈ openUnitCube 2,
      0 ≤ (1 : ℝ) *
        LinearMap.det (fderiv ℝ P.tauCube.toFun t : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) := by
    intro t ht
    change 0 ≤ 1 * LinearMap.det (fderiv ℝ P.tauFun t : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    rw [one_mul, P.det_fderiv_tauFun]
    exact le_of_lt (mul_pos (mul_pos (ht 0 trivial).1 P.hx₂) P.hy₃)
  have hdom := SingularStokes.integral_domain_eq_integrateCube 1 (Or.inl rfl)
    P.volume_omegaTriangle_diff_interior P.tauCube P.tauFun_bijOn hdet (extDeriv η)
  rw [hcongr, hdom, one_mul,
    SingularStokes.stokes_cube_sum P.isOpen_posHeightDomain P.tauCube hη, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_mul]
  -- Вычисляем каждый из 4 интегралов по 1-мерным граням `tauCube`
  have hf_0f : integrateCube (singularFace P.tauCube 0 false) η = 0 := by
    unfold integrateCube
    refine setIntegral_eq_zero_of_forall_eq_zero fun s _ => ?_
    have hconst : (singularFace P.tauCube 0 false).toFun = fun _ => ![0, 0] := by
      funext r
      change P.tauFun (faceInclusion (0 : Fin 2) false r) = ![0, 0]
      rw [faceInclusion_fin2_0]
      ext i; fin_cases i <;> simp [tauFun, faceVal]
    simp only [pullbackForm, hconst, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_apply, η, mkForm1_dim2_apply]
    have hzd : fderiv ℝ (fun _ : Fin 1 → ℝ => (![0, 0] : Fin 2 → ℝ)) s = 0 :=
      (hasFDerivAt_const (![0, 0] : Fin 2 → ℝ) s).fderiv
    rw [hzd]; simp
  have hf_1f : integrateCube (singularFace P.tauCube 1 false) η =
      ∫ x in (0 : ℝ)..P.x₂, Pf ![x, 0] := by
    have hfun : (singularFace P.tauCube 1 false).toFun = fun r : Fin 1 → ℝ => ![r 0 * P.x₂, 0] := by
      funext r
      change P.tauFun (faceInclusion (1 : Fin 2) false r) = ![r 0 * P.x₂, 0]
      rw [faceInclusion_fin2_1]
      ext i; fin_cases i <;> simp [tauFun, faceVal]
    have hder (r : Fin 1 → ℝ) : fderiv ℝ (singularFace P.tauCube 1 false).toFun r (Pi.single 0 1) =
        ![P.x₂, 0] := by
      let L : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
        ContinuousLinearMap.pi
          ![P.x₂ • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ), 0]
      have hL : HasFDerivAt (singularFace P.tauCube 1 false).toFun L r := by
        have hEq : (singularFace P.tauCube 1 false).toFun = L := by
          funext s; rw [hfun]; ext i; fin_cases i <;> simp [L, mul_comm]
        rw [hEq]; exact L.hasFDerivAt
      rw [hL.fderiv]; ext i; fin_cases i <;> simp [L]
    unfold integrateCube
    have hcongr1 :
        (∫ r in unitCube 1,
          pullbackForm (singularFace P.tauCube 1 false).toFun η r (fun j => Pi.single j 1)) =
        ∫ r in unitCube 1, Pf ![P.x₂ * r 0, 0] * P.x₂ := by
      refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
      simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        Function.comp_apply, η, mkForm1_dim2_apply]
      rw [hder r, hfun]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_comm (r 0) P.x₂]
    rw [hcongr1, setIntegral_unitCube_one (fun s => Pf ![P.x₂ * s, 0] * P.x₂),
      intervalIntegral_scale_unit P.hx₂ (fun x => Pf ![x, 0])]
  have hf_0t : integrateCube (singularFace P.tauCube 0 true) η =
      ∫ y in (0 : ℝ)..P.y₃,
        Pf ![P.seg2X y, y] * ((P.x₃ - P.x₂) / P.y₃) + Qf ![P.seg2X y, y] := by
    have hfun : (singularFace P.tauCube 0 true).toFun =
        fun r : Fin 1 → ℝ => ![(1 - r 0) * P.x₂ + r 0 * P.x₃, r 0 * P.y₃] := by
      funext r
      change P.tauFun (faceInclusion (0 : Fin 2) true r) = _
      rw [faceInclusion_fin2_0]
      ext i; fin_cases i <;> simp [tauFun, faceVal]
    have hder (r : Fin 1 → ℝ) : fderiv ℝ (singularFace P.tauCube 0 true).toFun r (Pi.single 0 1) =
        ![P.x₃ - P.x₂, P.y₃] := by
      let L : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
        ContinuousLinearMap.pi
          ![(P.x₃ - P.x₂) • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ),
            P.y₃ • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)]
      have hL : HasFDerivAt (singularFace P.tauCube 0 true).toFun L r := by
        have hEq : (singularFace P.tauCube 0 true).toFun = fun s => L s + ![P.x₂, 0] := by
          funext s; rw [hfun]; ext i; fin_cases i <;> simp [L] <;> ring
        rw [hEq]
        have h := L.hasFDerivAt.add (hasFDerivAt_const (![P.x₂, 0] : Fin 2 → ℝ) r)
        rw [add_zero] at h
        exact h
      rw [hL.fderiv]; ext i; fin_cases i <;> simp [L]
    unfold integrateCube
    have hcongr1 :
        (∫ r in unitCube 1,
          pullbackForm (singularFace P.tauCube 0 true).toFun η r (fun j => Pi.single j 1)) =
        ∫ r in unitCube 1,
          (Pf ![P.seg2X (P.y₃ * r 0), P.y₃ * r 0] * ((P.x₃ - P.x₂) / P.y₃) +
            Qf ![P.seg2X (P.y₃ * r 0), P.y₃ * r 0]) * P.y₃ := by
      refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
      have hseg : P.seg2X (P.y₃ * r 0) = (1 - r 0) * P.x₂ + r 0 * P.x₃ := by
        unfold seg2X; field_simp [ne_of_gt P.hy₃]; ring
      simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        Function.comp_apply, η, mkForm1_dim2_apply]
      rw [hder r, hfun, hseg]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm P.y₃ (r 0)]
      field_simp [ne_of_gt P.hy₃]
    rw [hcongr1, setIntegral_unitCube_one (fun s =>
      (Pf ![P.seg2X (P.y₃ * s), P.y₃ * s] * ((P.x₃ - P.x₂) / P.y₃) +
        Qf ![P.seg2X (P.y₃ * s), P.y₃ * s]) * P.y₃),
      intervalIntegral_scale_unit P.hy₃ (fun y =>
        Pf ![P.seg2X y, y] * ((P.x₃ - P.x₂) / P.y₃) + Qf ![P.seg2X y, y])]
  have hf_1t : integrateCube (singularFace P.tauCube 1 true) η =
      ∫ r in (0 : ℝ)..P.d3,
        (Pf ![r * P.x₃ / P.d3, r * P.y₃ / P.d3] * P.x₃ +
          Qf ![r * P.x₃ / P.d3, r * P.y₃ / P.d3] * P.y₃) / P.d3 := by
    have hfun : (singularFace P.tauCube 1 true).toFun =
        fun r : Fin 1 → ℝ => ![r 0 * P.x₃, r 0 * P.y₃] := by
      funext r
      change P.tauFun (faceInclusion (1 : Fin 2) true r) = _
      rw [faceInclusion_fin2_1]
      ext i; fin_cases i <;> simp [tauFun, faceVal]
    have hder (r : Fin 1 → ℝ) : fderiv ℝ (singularFace P.tauCube 1 true).toFun r (Pi.single 0 1) =
        ![P.x₃, P.y₃] := by
      let L : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
        ContinuousLinearMap.pi
          ![P.x₃ • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ),
            P.y₃ • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)]
      have hL : HasFDerivAt (singularFace P.tauCube 1 true).toFun L r := by
        have hEq : (singularFace P.tauCube 1 true).toFun = L := by
          funext s; rw [hfun]; ext i; fin_cases i <;> simp [L, mul_comm]
        rw [hEq]; exact L.hasFDerivAt
      rw [hL.fderiv]; ext i; fin_cases i <;> simp [L]
    unfold integrateCube
    have hcongr1 :
        (∫ r in unitCube 1,
          pullbackForm (singularFace P.tauCube 1 true).toFun η r (fun j => Pi.single j 1)) =
        ∫ r in unitCube 1,
          ((Pf ![P.d3 * r 0 * P.x₃ / P.d3, P.d3 * r 0 * P.y₃ / P.d3] * P.x₃ +
            Qf ![P.d3 * r 0 * P.x₃ / P.d3, P.d3 * r 0 * P.y₃ / P.d3] * P.y₃) / P.d3) * P.d3 := by
      refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
      have hd : P.d3 ≠ 0 := ne_of_gt P.d3_pos
      have hx : P.d3 * r 0 * P.x₃ / P.d3 = r 0 * P.x₃ := by field_simp [hd]
      have hy : P.d3 * r 0 * P.y₃ / P.d3 = r 0 * P.y₃ := by field_simp [hd]
      simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        Function.comp_apply, η, mkForm1_dim2_apply]
      rw [hder r, hfun, hx, hy]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [div_mul_cancel₀ _ hd]
    rw [hcongr1, setIntegral_unitCube_one (fun s =>
      ((Pf ![P.d3 * s * P.x₃ / P.d3, P.d3 * s * P.y₃ / P.d3] * P.x₃ +
        Qf ![P.d3 * s * P.x₃ / P.d3, P.d3 * s * P.y₃ / P.d3] * P.y₃) / P.d3) * P.d3),
      intervalIntegral_scale_unit P.d3_pos (fun r =>
        (Pf ![r * P.x₃ / P.d3, r * P.y₃ / P.d3] * P.x₃ +
          Qf ![r * P.x₃ / P.d3, r * P.y₃ / P.d3] * P.y₃) / P.d3)]
  rw [hf_0f, hf_1f, hf_0t, hf_1t]
  ring

private lemma hasFDerivAt_D1 (P : StdParams) (u : Fin 2 → ℝ) :
    HasFDerivAt P.D1
      ((-2 * (u 0 - P.a1)) • (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) +
        (-2 * (u 1 - P.b1)) • (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)) u := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have h0 := ((p0.hasFDerivAt (x := u)).sub (hasFDerivAt_const P.a1 u)).pow 2
  have h1 := ((p1.hasFDerivAt (x := u)).sub (hasFDerivAt_const P.b1 u)).pow 2
  have h := (hasFDerivAt_const P.R1Sq u).sub (h0.add h1)
  refine hasFDerivAt_eq_of'' h ?_ ?_
  · funext v; simp [D1, p0, p1]
  · ext v; simp [p0, p1]; ring

private lemma D1_rot_edge3 (P : StdParams) (r : ℝ) :
    P.D1 ![r * P.x₃ / P.d3, r * P.y₃ / P.d3] =
      P.R1Sq - P.b1Tilde ^ 2 - (r - P.a1Tilde) ^ 2 := by
  have hd : P.d3 ≠ 0 := ne_of_gt P.d3_pos
  have hd2 : P.d3 ^ 2 = P.x₃ ^ 2 + P.y₃ ^ 2 := Real.sq_sqrt (by have hy := P.hy₃; positivity)
  unfold D1 a1Tilde b1Tilde
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hd]
  linear_combination (r ^ 2 - P.a1 ^ 2 - P.b1 ^ 2) * hd2

private lemma ratio_seg2 (P : StdParams) :
    (P.x₃ - P.x₂) / P.y₃ = -P.deltaB / P.deltaA := by
  rw [P.deltaA_eq, P.deltaB_eq]
  have hq : 1 - P.q ^ 2 ≠ 0 := ne_of_gt (by nlinarith [P.hq0, P.hq1])
  field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃, hq]
  ring

private lemma seg2_line_eq' (P : StdParams) (y : ℝ) :
    2 * P.deltaA * (P.seg2X y - P.a1) + 2 * P.deltaB * (y - P.b1) =
      P.R0Sq - P.R1Sq - P.dSq := by
  unfold seg2X R0Sq R1Sq dSq deltaA deltaB a0 b0 a1 b1
  field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃]
  ring

/-- Лемма 2.3.1 (часть 1): сведение I₁ к сумме трех контурных интегралов по ∂Ω⁺. -/
theorem I1Double_eq_edges (P : StdParams) {K : ℝ} (_hK : K < 0) :
    P.I1Double K = P.I1Edge1 K + P.I1Edge2 K + P.I1Edge3 K := by
  have hR1sq_pos : 0 < P.R1Sq := by unfold R1Sq; have hq := P.hq0; positivity
  have hR1sq : P.R1Sq ≠ 0 := ne_of_gt hR1sq_pos
  have ha : P.deltaA ≠ 0 := ne_of_gt P.deltaA_pos
  have hd : P.d3 ≠ 0 := ne_of_gt P.d3_pos
  let Pf : (Fin 2 → ℝ) → ℝ := fun u => -(u 1 - P.b1) / (2 * P.R1Sq * P.D1 u)
  let Qf : (Fin 2 → ℝ) → ℝ := fun u => (u 0 - P.a1) / (2 * P.R1Sq * P.D1 u)
  have hden_cd : ContDiffOn ℝ ⊤ (fun u => 2 * P.R1Sq * P.D1 u) P.posHeightDomain :=
    contDiffOn_const.mul P.D1_contDiff.contDiffOn
  have hden_ne : ∀ u ∈ P.posHeightDomain, 2 * P.R1Sq * P.D1 u ≠ 0 := fun u hu =>
    mul_ne_zero (mul_ne_zero two_ne_zero hR1sq) (ne_of_gt hu.2)
  have hP_cd : ContDiffOn ℝ ⊤ Pf P.posHeightDomain :=
    (((contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (i := 1)).sub
      contDiff_const).neg.contDiffOn).div hden_cd hden_ne
  have hQ_cd : ContDiffOn ℝ ⊤ Qf P.posHeightDomain :=
    (((contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (i := 0)).sub
      contDiff_const).contDiffOn).div hden_cd hden_ne
  have hgreen := P.green_omegaTriangle hP_cd hQ_cd
  have hintegrand :
      (∫ u in P.omegaTriangle,
          (fderiv ℝ Qf u (Pi.single 0 1) - fderiv ℝ Pf u (Pi.single 1 1))) =
      ∫ u in P.omegaTriangle, (P.D1 u ^ 2)⁻¹ := by
    refine setIntegral_congr_fun P.isCompact_omegaTriangle.measurableSet fun u hu => ?_
    have hDu : P.D1 u ≠ 0 := ne_of_gt (P.D1_pos_on_omega hu)
    have hden_u : 2 * P.R1Sq * P.D1 u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hR1sq) hDu
    have hdQ : HasFDerivAt Qf _ u :=
      hasFDerivAt_eq_of''
        (hasFDerivAt_div_real2
          (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := u)).sub
            (hasFDerivAt_const P.a1 u))
          ((P.hasFDerivAt_D1 u).const_mul (2 * P.R1Sq)) hden_u)
        rfl rfl
    have hdP : HasFDerivAt Pf _ u :=
      hasFDerivAt_eq_of''
        (hasFDerivAt_div_real2
          ((((ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := u)).sub
            (hasFDerivAt_const P.b1 u)).neg)
          ((P.hasFDerivAt_D1 u).const_mul (2 * P.R1Sq)) hden_u)
        rfl rfl
    rw [hdQ.fderiv, hdP.fderiv]
    simp only [sub_apply, smul_apply, neg_apply, add_apply, zero_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, Pi.sub_apply, Pi.neg_apply]
    norm_num
    field_simp [hR1sq, hDu]
    unfold D1
    ring
  have he1 : (∫ x in (0 : ℝ)..P.x₂, Pf ![x, 0]) = P.b1 / (2 * P.R1Sq) * P.L1Integral := by
    unfold L1Integral
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Pf, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  have he2 :
      (∫ y in (0 : ℝ)..P.y₃,
        Pf ![P.seg2X y, y] * ((P.x₃ - P.x₂) / P.y₃) + Qf ![P.seg2X y, y]) =
      (P.R0Sq - P.R1Sq - P.dSq) / (4 * P.R1Sq * P.deltaA) * P.JIntegral := by
    unfold JIntegral
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [Pf, Qf, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [P.ratio_seg2]
    have hline := P.seg2_line_eq' y
    calc -(y - P.b1) / (2 * P.R1Sq * P.D1 ![P.seg2X y, y]) * (-P.deltaB / P.deltaA) +
          (P.seg2X y - P.a1) / (2 * P.R1Sq * P.D1 ![P.seg2X y, y])
      _ = (2 * P.deltaA * (P.seg2X y - P.a1) + 2 * P.deltaB * (y - P.b1)) /
            (4 * P.R1Sq * P.deltaA) * (P.D1 ![P.seg2X y, y])⁻¹ := by
          field_simp [hR1sq, ha]; ring
      _ = (P.R0Sq - P.R1Sq - P.dSq) / (4 * P.R1Sq * P.deltaA) * (P.D1 ![P.seg2X y, y])⁻¹ := by
          rw [hline]
  have he3 :
      (∫ r in (0 : ℝ)..P.d3,
        (Pf ![r * P.x₃ / P.d3, r * P.y₃ / P.d3] * P.x₃ +
          Qf ![r * P.x₃ / P.d3, r * P.y₃ / P.d3] * P.y₃) / P.d3) =
      P.b1Tilde / (2 * P.R1Sq) * P.L3Integral := by
    unfold L3Integral
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [Pf, Qf, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [P.D1_rot_edge3 r]
    unfold b1Tilde
    field_simp [hR1sq, hd]
    ring
  rw [hintegrand, he1, he2, he3] at hgreen
  unfold I1Double I1Edge1 I1Edge2 I1Edge3
  rw [hgreen]
  ring

/-- Лемма 2.3.1 (часть 2): сведение I₂ к сумме трех контурных интегралов по ∂Ω⁺. -/
theorem I2Double_eq_edges (P : StdParams) {K : ℝ} (_hK : K < 0) :
    P.I2Double K = P.I2Edge1 K + P.I2Edge2 K + P.I2Edge3 K := by
  have ha : P.deltaA ≠ 0 := ne_of_gt P.deltaA_pos
  have hd : P.d3 ≠ 0 := ne_of_gt P.d3_pos
  let Pf : (Fin 2 → ℝ) → ℝ := fun u => -(2 * P.betaConst * P.q) / P.D1 u
  let Qf : (Fin 2 → ℝ) → ℝ := fun u => (2 * P.alphaConst * P.q) / P.D1 u
  have hden_ne : ∀ u ∈ P.posHeightDomain, P.D1 u ≠ 0 := fun _ hu => ne_of_gt hu.2
  have hP_cd : ContDiffOn ℝ ⊤ Pf P.posHeightDomain :=
    contDiffOn_const.div P.D1_contDiff.contDiffOn hden_ne
  have hQ_cd : ContDiffOn ℝ ⊤ Qf P.posHeightDomain :=
    contDiffOn_const.div P.D1_contDiff.contDiffOn hden_ne
  have hgreen := P.green_omegaTriangle hP_cd hQ_cd
  have hintegrand :
      (∫ u in P.omegaTriangle,
          (fderiv ℝ Qf u (Pi.single 0 1) - fderiv ℝ Pf u (Pi.single 1 1))) =
      ∫ u in P.omegaTriangle,
        (4 * P.alphaConst * P.q * (u 0 - P.a1) + 4 * P.betaConst * P.q * (u 1 - P.b1)) /
          P.D1 u ^ 2 := by
    refine setIntegral_congr_fun P.isCompact_omegaTriangle.measurableSet fun u hu => ?_
    have hDu : P.D1 u ≠ 0 := ne_of_gt (P.D1_pos_on_omega hu)
    have hdQ := hasFDerivAt_div_real2 (hasFDerivAt_const (2 * P.alphaConst * P.q) u)
      (P.hasFDerivAt_D1 u) hDu
    have hdP := hasFDerivAt_div_real2 (hasFDerivAt_const (-(2 * P.betaConst * P.q)) u)
      (P.hasFDerivAt_D1 u) hDu
    rw [hdQ.fderiv, hdP.fderiv]
    simp only [sub_apply, smul_apply, zero_apply, add_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
    norm_num
    field_simp [hDu]
    ring
  have he1 : (∫ x in (0 : ℝ)..P.x₂, Pf ![x, 0]) = -(2 * P.betaConst * P.q) * P.L1Integral := by
    unfold L1Integral
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Pf]
    ring
  have he2 :
      (∫ y in (0 : ℝ)..P.y₃,
        Pf ![P.seg2X y, y] * ((P.x₃ - P.x₂) / P.y₃) + Qf ![P.seg2X y, y]) =
      (2 * P.q * (P.alphaConst * P.deltaA + P.betaConst * P.deltaB) / P.deltaA) * P.JIntegral := by
    unfold JIntegral
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [Pf, Qf]
    rw [P.ratio_seg2]
    field_simp [ha]
    ring
  have he3 :
      (∫ r in (0 : ℝ)..P.d3,
        (Pf ![r * P.x₃ / P.d3, r * P.y₃ / P.d3] * P.x₃ +
          Qf ![r * P.x₃ / P.d3, r * P.y₃ / P.d3] * P.y₃) / P.d3) =
      -P.b1TildeDeriv * P.L3Integral := by
    unfold L3Integral
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [Pf, Qf]
    rw [P.D1_rot_edge3 r]
    unfold b1TildeDeriv
    field_simp [hd]
    ring
  rw [hintegrand, he1, he2, he3] at hgreen
  unfold I2Double I2Edge1 I2Edge2 I2Edge3
  rw [hgreen]
  ring

end StdParams

end HyperbolicSchlafli

end
