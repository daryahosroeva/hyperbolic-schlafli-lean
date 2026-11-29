/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Tetrahedron.EdgeVertical
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.Tetrahedron.VolumeDerivSplit
public import HyperbolicSchlafli.Tetrahedron.HemisphereParams
public import HyperbolicSchlafli.Tetrahedron.StandardPosition
public import HyperbolicSchlafli.Model.HyperboloidModel
public import HyperbolicSchlafli.MathlibAux
public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.Model.Hyperplanes
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# EdgeIntersection

Computation of the dihedral angle `θ₂₃`, its derivative `∂θ₂₃/∂q`, the hyperbolic edge length
`l₂₃`, and the contour integral contribution of the edge `A₂A₃ = S₀ ∩ S₁` (Lemma 2.4.1).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory intervalIntegral
open scoped Topology

namespace HyperbolicSchlafli

namespace StdParams

/-- Eq. (2.30): positive discriminant `W = 4 R₀² R₁² - (R₀² + R₁² - d²)²` for edge
`A₂A₃ = S₀ ∩ S₁`.

Формула (2.30): положительная величина `W = 4 R₀² R₁² - (R₀² + R₁² - d²)²` для
`A₂A₃ = S₀ ∩ S₁`. -/
def WParam (P : StdParams) : ℝ :=
  4 * P.R0Sq * P.R1Sq - (P.R0Sq + P.R1Sq - P.dSq) ^ 2

private lemma dSq_pos (P : StdParams) : 0 < P.dSq := by
  unfold dSq
  have ha := P.deltaA_pos
  positivity

private lemma D1_seg2_quad (P : StdParams) (y : ℝ) :
    let yc := P.b1 + P.deltaB * (P.R0Sq - P.R1Sq - P.dSq) / (2 * P.dSq)
    P.D1 ![P.seg2X y, y] =
      P.WParam / (4 * P.dSq) - (P.dSq / P.deltaA ^ 2) * (y - yc) ^ 2 := by
  intro yc
  have hd : P.dSq ≠ 0 := ne_of_gt P.dSq_pos
  have ha : P.deltaA ≠ 0 := ne_of_gt P.deltaA_pos
  have hline : P.seg2X y - P.a1 =
      (P.R0Sq - P.R1Sq - P.dSq - 2 * P.deltaB * (y - P.b1)) / (2 * P.deltaA) := by
    have h := P.seg2_line_eq y
    field_simp [ha]
    linarith
  have hW_alt : P.WParam = 4 * P.dSq * P.R1Sq - (P.R0Sq - P.R1Sq - P.dSq) ^ 2 := by
    unfold WParam; ring
  have hd_def : P.dSq = P.deltaA ^ 2 + P.deltaB ^ 2 := rfl
  unfold D1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hline, hW_alt]
  simp only [yc]
  field_simp [hd, ha]
  rw [hd_def]
  ring

/-- Строгая положительность W > 0 (полусферы S₀ и S₁ пересекаются трансверсально). -/
theorem WParam_pos (P : StdParams) : 0 < P.WParam := by
  have h0 := P.D1_seg2_quad 0
  have hseg0 : P.seg2X 0 = P.x₂ := by unfold seg2X; ring
  have hD0 : P.D1 ![P.seg2X 0, 0] = P.z₂ ^ 2 := by rw [hseg0]; exact P.D1_v2
  have hd : 0 < P.dSq := P.dSq_pos
  have ha : 0 < P.deltaA ^ 2 := sq_pos_of_pos P.deltaA_pos
  have hnn : 0 ≤ P.dSq / P.deltaA ^ 2 *
      (0 - (P.b1 + P.deltaB * (P.R0Sq - P.R1Sq - P.dSq) / (2 * P.dSq))) ^ 2 := by positivity
  have hW_div : 0 < P.WParam / (4 * P.dSq) := by nlinarith [sq_pos_of_pos P.hz₂]
  have h4d : 0 < 4 * P.dSq := by positivity
  nlinarith [div_mul_cancel₀ P.WParam (ne_of_gt h4d)]

/-- Eq. (2.29): dihedral angle along edge `A₂A₃`, `cos θ₂₃ = (R₀² + R₁² - d²) / (2 R₀ R₁)`.

Формула (2.29): двугранный угол при ребре `A₂A₃`: `cos θ₂₃ = (R₀² + R₁² - d²) / (2 R₀ R₁)`. -/
theorem edgeDihedralAngle_23_eq (P : StdParams) :
    edgeDihedralAngle 2 3 P.toTetra =
      Real.arccos ((P.R0Sq + P.R1Sq - P.dSq) / (2 * P.R0 * P.R1)) := by
  unfold edgeDihedralAngle
  change Real.arccos (-minkowskiInner (oppFaceNormal P.toTetra 0) (oppFaceNormal P.toTetra 1)) = _
  rw [P.oppFaceNormal_std_0, P.oppFaceNormal_std_1, minkowskiInner_comm,
    cos_dihedralAngle_hemispheres P.a0 P.b0 P.R0 P.a1 P.b1 P.R1 P.R0_pos P.R1_pos,
    P.R0_sq, P.R1_sq]
  rfl

/-- Eq. (2.31): derivative `∂θ₂₃/∂q` of the dihedral angle along edge `A₂A₃`.

Формула (2.31): производная двугранного угла `θ₂₃` по параметру `q`. -/
theorem hasDerivAt_theta23_q (P : StdParams) :
    HasDerivAt (fun q' => edgeDihedralAngle 2 3 (P.toTetraAtQ q'))
      ((8 * P.R1Sq * P.q * (P.alphaConst * P.deltaA + P.betaConst * P.deltaB) +
        P.R1SqDeriv * (P.R0Sq - P.R1Sq - P.dSq)) /
        (2 * P.R1Sq * Real.sqrt P.WParam)) P.q := by
  let a1f : ℝ → ℝ := fun q' => P.aConst + P.alphaConst * q' ^ 2
  let b1f : ℝ → ℝ := fun q' => P.bConst + P.betaConst * q' ^ 2
  let R1sqf : ℝ → ℝ := fun q' => a1f q' ^ 2 + b1f q' ^ 2 + q' ^ 2
  let R1f : ℝ → ℝ := fun q' => Real.sqrt (R1sqf q')
  let dsqf : ℝ → ℝ := fun q' => (a1f q' - P.a0) ^ 2 + (b1f q' - P.b0) ^ 2
  let numf : ℝ → ℝ := fun q' => P.R0Sq + R1sqf q' - dsqf q'
  let denf : ℝ → ℝ := fun q' => 2 * P.R0 * R1f q'
  let cf : ℝ → ℝ := fun q' => numf q' / denf q'
  have ha1q : a1f P.q = P.a1 := P.a1_eq_poly.symm
  have hb1q : b1f P.q = P.b1 := P.b1_eq_poly.symm
  have hR1sqq : R1sqf P.q = P.R1Sq := by simp only [R1sqf, ha1q, hb1q]; rfl
  have hR1q : R1f P.q = P.R1 := by simp only [R1f, hR1sqq]; rfl
  have hdsqq : dsqf P.q = P.dSq := by simp only [dsqf, ha1q, hb1q]; rfl
  have hnumq : numf P.q = P.R0Sq + P.R1Sq - P.dSq := by simp only [numf, hR1sqq, hdsqq]
  have hdenq : denf P.q = 2 * P.R0 * P.R1 := by simp only [denf, hR1q]
  have hcfq : cf P.q = (P.R0Sq + P.R1Sq - P.dSq) / (2 * P.R0 * P.R1) := by
    simp only [cf, hnumq, hdenq]
  have ha_sub : HasDerivAt (fun q' => a1f q' - P.a0) (2 * P.alphaConst * P.q) P.q :=
    hasDerivAt_congr_deriv (P.hasDerivAt_a1_poly.sub (hasDerivAt_const P.q P.a0)) (by ring)
  have hb_sub : HasDerivAt (fun q' => b1f q' - P.b0) (2 * P.betaConst * P.q) P.q :=
    hasDerivAt_congr_deriv (P.hasDerivAt_b1_poly.sub (hasDerivAt_const P.q P.b0)) (by ring)
  have hdsq_deriv : HasDerivAt dsqf
      (4 * P.q * (P.alphaConst * P.deltaA + P.betaConst * P.deltaB)) P.q := by
    refine hasDerivAt_congr_deriv ((ha_sub.pow 2).add (hb_sub.pow 2)) ?_
    change ↑2 * (a1f P.q - P.a0) ^ (2 - 1) * (2 * P.alphaConst * P.q) +
        ↑2 * (b1f P.q - P.b0) ^ (2 - 1) * (2 * P.betaConst * P.q) = _
    rw [ha1q, hb1q]
    unfold deltaA deltaB
    norm_num
    ring
  have hR1sq_deriv : HasDerivAt R1sqf P.R1SqDeriv P.q := P.hasDerivAt_R1Sq_poly
  have hR1_deriv : HasDerivAt R1f (P.R1SqDeriv / (2 * P.R1)) P.q := P.hasDerivAt_R1_poly
  have hnum_deriv : HasDerivAt numf
      (P.R1SqDeriv - 4 * P.q * (P.alphaConst * P.deltaA + P.betaConst * P.deltaB)) P.q :=
    hasDerivAt_congr_deriv (((hasDerivAt_const P.q P.R0Sq).add hR1sq_deriv).sub hdsq_deriv)
      (by ring)
  have hden_deriv : HasDerivAt denf (P.R0 * P.R1SqDeriv / P.R1) P.q := by
    refine hasDerivAt_congr_deriv (hR1_deriv.const_mul (2 * P.R0)) ?_
    field_simp [ne_of_gt P.R1_pos]
  have hden_ne : denf P.q ≠ 0 := by
    rw [hdenq]; exact ne_of_gt (mul_pos (mul_pos two_pos P.R0_pos) P.R1_pos)
  have hcf_deriv : HasDerivAt cf
      (((P.R1SqDeriv - 4 * P.q * (P.alphaConst * P.deltaA + P.betaConst * P.deltaB)) *
        (2 * P.R0 * P.R1) -
        (P.R0Sq + P.R1Sq - P.dSq) * (P.R0 * P.R1SqDeriv / P.R1)) /
        (2 * P.R0 * P.R1) ^ 2) P.q := by
    refine hasDerivAt_congr_deriv (hnum_deriv.div hden_deriv hden_ne) ?_
    rw [hnumq, hdenq]
  have hW_pos : 0 < P.WParam := P.WParam_pos
  have hR0sq_pos : 0 < P.R0Sq := by unfold R0Sq; positivity
  have hR1sq_pos : 0 < P.R1Sq := by unfold R1Sq; have hq := P.hq0; positivity
  have hsq_lt : (cf P.q) ^ 2 < 1 := by
    rw [hcfq, div_pow]
    have hden2 : (2 * P.R0 * P.R1) ^ 2 = 4 * P.R0Sq * P.R1Sq := by
      calc (2 * P.R0 * P.R1) ^ 2 = 4 * P.R0 ^ 2 * P.R1 ^ 2 := by ring
        _ = 4 * P.R0Sq * P.R1Sq := by rw [P.R0_sq, P.R1_sq]
    rw [hden2, div_lt_one (by positivity)]
    unfold WParam at hW_pos
    linarith
  have hne1 : cf P.q ≠ 1 := by intro h; rw [h] at hsq_lt; norm_num at hsq_lt
  have hnem1 : cf P.q ≠ -1 := by intro h; rw [h] at hsq_lt; norm_num at hsq_lt
  have harc := hasDerivAt_comp_real hcf_deriv (Real.hasDerivAt_arccos hnem1 hne1)
  have hsqrt : Real.sqrt (1 - (cf P.q) ^ 2) = Real.sqrt P.WParam / (2 * P.R0 * P.R1) := by
    rw [hcfq]
    have h1 : 1 - ((P.R0Sq + P.R1Sq - P.dSq) / (2 * P.R0 * P.R1)) ^ 2 =
        (Real.sqrt P.WParam / (2 * P.R0 * P.R1)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hW_pos)]
      have hden2 : (2 * P.R0 * P.R1) ^ 2 = 4 * P.R0Sq * P.R1Sq := by
        calc (2 * P.R0 * P.R1) ^ 2 = 4 * P.R0 ^ 2 * P.R1 ^ 2 := by ring
          _ = 4 * P.R0Sq * P.R1Sq := by rw [P.R0_sq, P.R1_sq]
      rw [hden2]
      field_simp [ne_of_gt hR0sq_pos, ne_of_gt hR1sq_pos]
      unfold WParam
      ring
    rw [h1, Real.sqrt_sq (le_of_lt (div_pos (Real.sqrt_pos.mpr hW_pos)
      (mul_pos (mul_pos two_pos P.R0_pos) P.R1_pos)))]
  have hformula : HasDerivAt (fun q' => Real.arccos (cf q'))
      ((8 * P.R1Sq * P.q * (P.alphaConst * P.deltaA + P.betaConst * P.deltaB) +
        P.R1SqDeriv * (P.R0Sq - P.R1Sq - P.dSq)) /
        (2 * P.R1Sq * Real.sqrt P.WParam)) P.q := by
    refine hasDerivAt_congr_deriv harc ?_
    rw [hsqrt]
    have hR0 : P.R0 ≠ 0 := ne_of_gt P.R0_pos
    have hR1 : P.R1 ≠ 0 := ne_of_gt P.R1_pos
    have hR1sq : P.R1Sq ≠ 0 := ne_of_gt hR1sq_pos
    have hW : Real.sqrt P.WParam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hW_pos)
    field_simp [hR0, hR1, hR1sq, hW]
    rw [P.R1_sq]
    ring
  refine hformula.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨P.hq0, P.hq1⟩] with q' hq'
  let P' := P.withQ q' hq'.1 hq'.2
  have hT : P.toTetraAtQ q' = P'.toTetra := rfl
  rw [hT, P'.edgeDihedralAngle_23_eq]
  congr 1
  have ha' : P'.a1 = a1f q' := P'.a1_eq_poly
  have hb' : P'.b1 = b1f q' := P'.b1_eq_poly
  have hR1sq' : P'.R1Sq = R1sqf q' := by simp only [R1Sq, R1sqf, ha', hb']; rfl
  have hR1' : P'.R1 = R1f q' := by simp only [R1, R1f, hR1sq']
  have hdsq' : P'.dSq = dsqf q' := by simp only [dSq, deltaA, deltaB, dsqf, ha', hb']; rfl
  simp only [cf, numf, denf, hR1sq', hR1', hdsq']; rfl

/-- Eq. (2.32): hyperbolic length `l₂₃` of edge `A₂A₃` via the 1D integral `J`.

Формула (2.32): гиперболическая длина ребра `A₂A₃` через одномерный интеграл `J`. -/
theorem edgeLength_23_eq (P : StdParams) {K : ℝ} (hK : K < 0) :
    edgeLength K 2 3 P.toTetra =
      Real.sqrt P.WParam / (2 * P.deltaA * Real.sqrt (-K)) * P.JIntegral := by
  have hd_pos : 0 < P.dSq := P.dSq_pos
  have ha_pos : 0 < P.deltaA := P.deltaA_pos
  have hW_pos : 0 < P.WParam := P.WParam_pos
  set d := Real.sqrt P.dSq
  have hd : 0 < d := Real.sqrt_pos.mpr hd_pos
  have hd2 : d ^ 2 = P.dSq := Real.sq_sqrt (le_of_lt hd_pos)
  set yc := P.b1 + P.deltaB * (P.R0Sq - P.R1Sq - P.dSq) / (2 * P.dSq)
  set ρ₂ := P.deltaA * Real.sqrt P.WParam / (2 * P.dSq)
  have hρ₂ : 0 < ρ₂ := by
    have hW := Real.sqrt_pos.mpr hW_pos
    positivity
  have hρ₂_sq : ρ₂ ^ 2 = P.deltaA ^ 2 * P.WParam / (4 * P.dSq ^ 2) := by
    simp only [ρ₂, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hW_pos)]
    ring
  have hD_factor (y : ℝ) :
      P.D1 ![P.seg2X y, y] = (P.dSq / P.deltaA ^ 2) * (ρ₂ ^ 2 - (y - yc) ^ 2) := by
    rw [P.D1_seg2_quad y, hρ₂_sq]
    dsimp only [yc]
    field_simp [ne_of_gt hd_pos, ne_of_gt ha_pos]
  have hD_0 : P.D1 ![P.seg2X 0, 0] = P.z₂ ^ 2 := by
    have hseg0 : P.seg2X 0 = P.x₂ := by unfold seg2X; ring
    rw [hseg0]; exact P.D1_v2
  have hD_y3 : P.D1 ![P.seg2X P.y₃, P.y₃] = P.z₃ ^ 2 := by
    have hseg3 : P.seg2X P.y₃ = P.x₃ := by
      unfold seg2X; field_simp [ne_of_gt P.hy₃]; ring
    rw [hseg3]; exact P.D1_v3
  have hlo : yc - ρ₂ < 0 := by
    have h0 := hD_factor 0
    rw [hD_0] at h0
    have hpos_rhs : 0 < ρ₂ ^ 2 - (0 - yc) ^ 2 := by
      have hfac : 0 < P.dSq / P.deltaA ^ 2 := div_pos hd_pos (sq_pos_of_pos ha_pos)
      have hz2 : 0 < P.z₂ ^ 2 := sq_pos_of_pos P.hz₂
      nlinarith
    nlinarith [hρ₂]
  have hhi : P.y₃ < yc + ρ₂ := by
    have h3 := hD_factor P.y₃
    rw [hD_y3] at h3
    have hpos_rhs : 0 < ρ₂ ^ 2 - (P.y₃ - yc) ^ 2 := by
      have hfac : 0 < P.dSq / P.deltaA ^ 2 := div_pos hd_pos (sq_pos_of_pos ha_pos)
      have hz3 : 0 < P.z₃ ^ 2 := sq_pos_of_pos P.hz₃
      nlinarith
    nlinarith [hρ₂]
  have hmain := arcosh_eq_rho_mul_integral hρ₂ (le_of_lt P.hy₃) hlo hhi
  have hzc : Real.sqrt (ρ₂ ^ 2 - (0 - yc) ^ 2) = P.deltaA / d * P.z₂ := by
    have h1 : ρ₂ ^ 2 - (0 - yc) ^ 2 = (P.deltaA / d * P.z₂) ^ 2 := by
      have h0 := hD_factor 0; rw [hD_0] at h0
      have hrhs : (P.deltaA / d * P.z₂) ^ 2 = P.deltaA ^ 2 / P.dSq * P.z₂ ^ 2 := by
        rw [mul_pow, div_pow, hd2]
      rw [hrhs]
      field_simp [ne_of_gt hd_pos, ne_of_gt ha_pos] at h0 ⊢
      linarith
    rw [h1, Real.sqrt_sq (le_of_lt (mul_pos (div_pos ha_pos hd) P.hz₂))]
  have hzd : Real.sqrt (ρ₂ ^ 2 - (P.y₃ - yc) ^ 2) = P.deltaA / d * P.z₃ := by
    have h1 : ρ₂ ^ 2 - (P.y₃ - yc) ^ 2 = (P.deltaA / d * P.z₃) ^ 2 := by
      have h3 := hD_factor P.y₃; rw [hD_y3] at h3
      have hrhs : (P.deltaA / d * P.z₃) ^ 2 = P.deltaA ^ 2 / P.dSq * P.z₃ ^ 2 := by
        rw [mul_pow, div_pow, hd2]
      rw [hrhs]
      field_simp [ne_of_gt hd_pos, ne_of_gt ha_pos] at h3 ⊢
      linarith
    rw [h1, Real.sqrt_sq (le_of_lt (mul_pos (div_pos ha_pos hd) P.hz₃))]
  have hratio : P.dSq / P.deltaA ^ 2 * P.y₃ ^ 2 = (P.x₃ - P.x₂) ^ 2 + P.y₃ ^ 2 := by
    have hba : P.deltaB / P.deltaA = (P.x₂ - P.x₃) / P.y₃ := by
      rw [P.deltaA_eq, P.deltaB_eq]
      have hq : 1 - P.q ^ 2 ≠ 0 := ne_of_gt (by nlinarith [P.hq0, P.hq1])
      field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃, hq]
    have h1 : P.dSq / P.deltaA ^ 2 = 1 + (P.deltaB / P.deltaA) ^ 2 := by
      unfold dSq; field_simp [ne_of_gt ha_pos]
    rw [h1, hba]
    field_simp [ne_of_gt P.hy₃]
    ring
  have hinner :
      -minkowskiInner (toHyperboloidFun (P.toTetra 2)) (toHyperboloidFun (P.toTetra 3)) =
        1 + ((P.y₃ - 0) ^ 2 + (P.deltaA / d * P.z₃ - P.deltaA / d * P.z₂) ^ 2) /
          (2 * (P.deltaA / d * P.z₃) * (P.deltaA / d * P.z₂)) := by
    have h := neg_minkowskiInner_toHyperboloid
      (p := ⟨P.toTetra 2, P.hz₂⟩) (q := ⟨P.toTetra 3, P.hz₃⟩)
    simp only [toHyperboloid, toTetra, H3.x, H3.y, H3.z,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    change -minkowskiInner (toHyperboloidFun ![P.x₂, 0, P.z₂])
      (toHyperboloidFun ![P.x₃, P.y₃, P.z₃]) = _
    rw [h]
    have hne : P.deltaA ≠ 0 := ne_of_gt ha_pos
    have hdn : d ≠ 0 := ne_of_gt hd
    have hz2 : P.z₂ ≠ 0 := ne_of_gt P.hz₂
    have hz3 : P.z₃ ≠ 0 := ne_of_gt P.hz₃
    have hmul : d ^ 2 * P.y₃ ^ 2 = P.deltaA ^ 2 * ((P.x₃ - P.x₂) ^ 2 + P.y₃ ^ 2) := by
      rw [hd2, ← hratio, ← mul_assoc, mul_comm (P.deltaA ^ 2),
        div_mul_cancel₀ _ (pow_ne_zero 2 hne)]
    congr 1
    calc ((P.x₂ - P.x₃) ^ 2 + (0 - P.y₃) ^ 2 + (P.z₂ - P.z₃) ^ 2) / (2 * P.z₂ * P.z₃)
      _ = (P.deltaA ^ 2 * ((P.x₃ - P.x₂) ^ 2 + P.y₃ ^ 2) + P.deltaA ^ 2 * (P.z₃ - P.z₂) ^ 2) /
            (2 * P.deltaA ^ 2 * P.z₃ * P.z₂) := by
          field_simp [hne, hz2, hz3]; ring
      _ = (d ^ 2 * P.y₃ ^ 2 + P.deltaA ^ 2 * (P.z₃ - P.z₂) ^ 2) /
            (2 * P.deltaA ^ 2 * P.z₃ * P.z₂) := by
          rw [hmul]
      _ = ((P.y₃ - 0) ^ 2 + (P.deltaA / d * P.z₃ - P.deltaA / d * P.z₂) ^ 2) /
            (2 * (P.deltaA / d * P.z₃) * (P.deltaA / d * P.z₂)) := by
          field_simp [hne, hdn, hz2, hz3]; ring
  have hJ_eq :
      P.JIntegral = (P.deltaA ^ 2 / P.dSq) * ∫ y in (0 : ℝ)..P.y₃, (ρ₂ ^ 2 - (y - yc) ^ 2)⁻¹ := by
    unfold JIntegral
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [hD_factor y, mul_inv, inv_div]
  unfold edgeLength
  rw [hinner, ← hzc, ← hzd, hmain, hJ_eq]
  simp only [ρ₂]
  field_simp [ne_of_gt hd_pos, ne_of_gt ha_pos, ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hK))]

/-- Lemma 2.4.1, Eq. (2.25): contour contribution of segment `A'₂ A'₃` (edge `A₂A₃`) to
`K · ∂V/∂q`.

Лемма 2.4.1, формула (2.25): вклад отрезка `A'₂ A'₃` (ребра `A₂A₃`) в `K · ∂V/∂q`. -/
theorem edge_A2A3_contrib (P : StdParams) {K : ℝ} (hK : K < 0) :
    K * (P.I1Edge2 K + P.I2Edge2 K) =
      (1 / 2) * edgeLength K 2 3 P.toTetra *
        deriv (fun q' => edgeDihedralAngle 2 3 (P.toTetraAtQ q')) P.q := by
  rw [P.edgeLength_23_eq hK, P.hasDerivAt_theta23_q.deriv]
  unfold I1Edge2 I2Edge2
  set s := Real.sqrt (-K)
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hK))
  have hKeq : K = -(s ^ 2) := by
    have hsq : s ^ 2 = -K := Real.sq_sqrt (le_of_lt (neg_pos.mpr hK))
    linarith
  have hR1sq : P.R1Sq ≠ 0 := ne_of_gt (by unfold R1Sq; have hq := P.hq0; positivity)
  have ha : P.deltaA ≠ 0 := ne_of_gt P.deltaA_pos
  have hW : Real.sqrt P.WParam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr P.WParam_pos)
  rw [hKeq]
  field_simp [hs, hR1sq, ha, hW]
  ring

end StdParams

end HyperbolicSchlafli

end
