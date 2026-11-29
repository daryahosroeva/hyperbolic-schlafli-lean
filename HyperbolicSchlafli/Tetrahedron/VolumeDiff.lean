/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Tetrahedron.CubeParam
public import HyperbolicSchlafli.Tetrahedron.AngleDiff
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.Model.Isometries
public import HyperbolicSchlafli.Tetrahedron.StandardPosition
public import HyperbolicSchlafli.Tetrahedron.HemisphereParams
public import HyperbolicSchlafli.Model.HyperboloidModel
public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.MathlibAux
public import HyperbolicSchlafli.Model.Hyperplanes
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# VolumeDiff

Smooth local chart `stdParamMap` into standard position and
differentiability of hyperbolic tetrahedron volume on `𝒰`.
-/

@[expose] public section

noncomputable section

open Finset Set MeasureTheory SingularStokes
open scoped Topology

namespace HyperbolicSchlafli

/-- Рациональная матрица `R(u) ∈ SO(3)`, переводящая `-u` в `(0, 0, -1)` без сингулярностей
на области `1 + u₂ > 0`. -/
private def stereoRotMat (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1 - u 0 ^ 2 / (1 + u 2), -(u 0 * u 1) / (1 + u 2), -u 0],
      ![-(u 0 * u 1) / (1 + u 2), 1 - u 1 ^ 2 / (1 + u 2), -u 1],
      ![u 0, u 1, u 2]]

private lemma stereoRotMat_orth {u : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (hden : 1 + u 2 ≠ 0) :
    (stereoRotMat u).transpose * stereoRotMat u = 1 := by
  have h00 : (1 - u 0 ^ 2 / (1 + u 2)) ^ 2 + (-(u 0 * u 1) / (1 + u 2)) ^ 2 + u 0 ^ 2 = 1 := by
    have h : (1 - u 0 ^ 2 / (1 + u 2)) ^ 2 + (-(u 0 * u 1) / (1 + u 2)) ^ 2 + u 0 ^ 2 - 1 =
        u 0 ^ 2 / (1 + u 2) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) := by field_simp [hden]; ring
    rw [hu, sub_self, mul_zero] at h; linarith
  have h11 : (-(u 0 * u 1) / (1 + u 2)) ^ 2 + (1 - u 1 ^ 2 / (1 + u 2)) ^ 2 + u 1 ^ 2 = 1 := by
    have h : (-(u 0 * u 1) / (1 + u 2)) ^ 2 + (1 - u 1 ^ 2 / (1 + u 2)) ^ 2 + u 1 ^ 2 - 1 =
        u 1 ^ 2 / (1 + u 2) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) := by field_simp [hden]; ring
    rw [hu, sub_self, mul_zero] at h; linarith
  have h01 : (1 - u 0 ^ 2 / (1 + u 2)) * (-(u 0 * u 1) / (1 + u 2)) +
      (-(u 0 * u 1) / (1 + u 2)) * (1 - u 1 ^ 2 / (1 + u 2)) + u 0 * u 1 = 0 := by
    have h : (1 - u 0 ^ 2 / (1 + u 2)) * (-(u 0 * u 1) / (1 + u 2)) +
        (-(u 0 * u 1) / (1 + u 2)) * (1 - u 1 ^ 2 / (1 + u 2)) + u 0 * u 1 =
        u 0 * u 1 / (1 + u 2) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) := by field_simp [hden]; ring
    rw [hu, sub_self, mul_zero] at h; exact h
  have h02 : (1 - u 0 ^ 2 / (1 + u 2)) * (-u 0) + (-(u 0 * u 1) / (1 + u 2)) * (-u 1) +
      u 0 * u 2 = 0 := by
    have h : (1 - u 0 ^ 2 / (1 + u 2)) * (-u 0) + (-(u 0 * u 1) / (1 + u 2)) * (-u 1) +
        u 0 * u 2 =
        u 0 / (1 + u 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) := by field_simp [hden]; ring
    rw [hu, sub_self, mul_zero] at h; exact h
  have h12 : (-(u 0 * u 1) / (1 + u 2)) * (-u 0) + (1 - u 1 ^ 2 / (1 + u 2)) * (-u 1) +
      u 1 * u 2 = 0 := by
    have h : (-(u 0 * u 1) / (1 + u 2)) * (-u 0) + (1 - u 1 ^ 2 / (1 + u 2)) * (-u 1) +
        u 1 * u 2 =
        u 1 / (1 + u 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) := by field_simp [hden]; ring
    rw [hu, sub_self, mul_zero] at h; exact h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stereoRotMat, Matrix.mul_apply, Fin.sum_univ_three]
  · linarith [h00, show (1 - u 0 ^ 2 / (1 + u 2)) * (1 - u 0 ^ 2 / (1 + u 2)) =
      (1 - u 0 ^ 2 / (1 + u 2)) ^ 2 by ring,
      show (-(u 0 * u 1) / (1 + u 2)) * (-(u 0 * u 1) / (1 + u 2)) =
        (-(u 0 * u 1) / (1 + u 2)) ^ 2 by ring,
      show u 0 * u 0 = u 0 ^ 2 by ring]
  · linarith [h01]
  · linarith [h02]
  · linarith [h01, show (-(u 0 * u 1) / (1 + u 2)) * (1 - u 0 ^ 2 / (1 + u 2)) =
      (1 - u 0 ^ 2 / (1 + u 2)) * (-(u 0 * u 1) / (1 + u 2)) by ring,
      show (1 - u 1 ^ 2 / (1 + u 2)) * (-(u 0 * u 1) / (1 + u 2)) =
        (-(u 0 * u 1) / (1 + u 2)) * (1 - u 1 ^ 2 / (1 + u 2)) by ring,
      show u 1 * u 0 = u 0 * u 1 by ring]
  · linarith [h11, show (-(u 0 * u 1) / (1 + u 2)) * (-(u 0 * u 1) / (1 + u 2)) =
      (-(u 0 * u 1) / (1 + u 2)) ^ 2 by ring,
      show (1 - u 1 ^ 2 / (1 + u 2)) * (1 - u 1 ^ 2 / (1 + u 2)) =
        (1 - u 1 ^ 2 / (1 + u 2)) ^ 2 by ring,
      show u 1 * u 1 = u 1 ^ 2 by ring]
  · linarith [h12]
  · linarith [h02, show (-u 0) * (1 - u 0 ^ 2 / (1 + u 2)) =
      (1 - u 0 ^ 2 / (1 + u 2)) * (-u 0) by ring,
      show (-u 1) * (-(u 0 * u 1) / (1 + u 2)) = (-(u 0 * u 1) / (1 + u 2)) * (-u 1) by ring,
      show u 2 * u 0 = u 0 * u 2 by ring]
  · linarith [h12, show (-u 0) * (-(u 0 * u 1) / (1 + u 2)) =
      (-(u 0 * u 1) / (1 + u 2)) * (-u 0) by ring,
      show (-u 1) * (1 - u 1 ^ 2 / (1 + u 2)) = (1 - u 1 ^ 2 / (1 + u 2)) * (-u 1) by ring,
      show u 2 * u 1 = u 1 * u 2 by ring]
  · linarith [hu, show (-u 0) * (-u 0) = u 0 ^ 2 by ring,
      show (-u 1) * (-u 1) = u 1 ^ 2 by ring, show u 2 * u 2 = u 2 ^ 2 by ring]

private lemma stereoRotMat_det {u : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (hden : 1 + u 2 ≠ 0) :
    (stereoRotMat u).det = 1 := by
  simp only [stereoRotMat, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have h :
      (1 - u 0 ^ 2 / (1 + u 2)) * (1 - u 1 ^ 2 / (1 + u 2)) * u 2 -
        (1 - u 0 ^ 2 / (1 + u 2)) * (-u 1) * u 1 -
        (-(u 0 * u 1) / (1 + u 2)) * (-(u 0 * u 1) / (1 + u 2)) * u 2 +
        (-(u 0 * u 1) / (1 + u 2)) * (-u 1) * u 0 +
        (-u 0) * (-(u 0 * u 1) / (1 + u 2)) * u 1 -
        (-u 0) * (1 - u 1 ^ 2 / (1 + u 2)) * u 0 - 1 =
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) / (1 + u 2) := by
    field_simp [hden]; ring
  rw [hu, sub_self, zero_div] at h
  linarith

private lemma stereoRotMat_mulVec_neg {u : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (hden : 1 + u 2 ≠ 0) :
    (stereoRotMat u).mulVec (-u) = ![0, 0, -1] := by
  refine fin3_ext ?_ ?_ ?_
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change (1 - u 0 ^ 2 / (1 + u 2)) * (-u 0) + (-(u 0 * u 1) / (1 + u 2)) * (-u 1) +
      (-u 0) * (-u 2) = 0
    have h : (1 - u 0 ^ 2 / (1 + u 2)) * (-u 0) + (-(u 0 * u 1) / (1 + u 2)) * (-u 1) +
        (-u 0) * (-u 2) =
        u 0 / (1 + u 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) := by field_simp [hden]; ring
    rw [h, hu, sub_self, mul_zero]
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change (-(u 0 * u 1) / (1 + u 2)) * (-u 0) + (1 - u 1 ^ 2 / (1 + u 2)) * (-u 1) +
      (-u 1) * (-u 2) = 0
    have h : (-(u 0 * u 1) / (1 + u 2)) * (-u 0) + (1 - u 1 ^ 2 / (1 + u 2)) * (-u 1) +
        (-u 1) * (-u 2) =
        u 1 / (1 + u 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) := by field_simp [hden]; ring
    rw [h, hu, sub_self, mul_zero]
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change u 0 * (-u 0) + u 1 * (-u 1) + u 2 * (-u 2) = -1
    have h : u 0 * (-u 0) + u 1 * (-u 1) + u 2 * (-u 2) = -(u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by
      ring
    rw [h, hu]

private def vecOfStdParams (P : StdParams) : Fin 6 → ℝ :=
  ![P.q, P.x₂, P.z₂, P.x₃, P.y₃, P.z₃]

private def stdVolIntegrand (p : Fin 6 → ℝ) (s : Fin 2 → ℝ) : ℝ :=
  let q := p 0
  let x₂ := p 1
  let z₂ := p 2
  let x₃ := p 3
  let y₃ := p 4
  let z₃ := p 5
  let u0 := s 0 * ((1 - s 1) * x₂ + s 1 * x₃)
  let u1 := s 0 * s 1 * y₃
  let a0 := (x₂ ^ 2 + z₂ ^ 2 - 1) / (2 * x₂)
  let b0 := (x₃ ^ 2 + y₃ ^ 2 + z₃ ^ 2 - 1) / (2 * y₃) -
    x₃ * (x₂ ^ 2 + z₂ ^ 2 - 1) / (2 * x₂ * y₃)
  let D0 := (a0 ^ 2 + b0 ^ 2 + 1) - ((u0 - a0) ^ 2 + (u1 - b0) ^ 2)
  let a1 := (x₂ ^ 2 + z₂ ^ 2 - q ^ 2) / (2 * x₂)
  let b1 := (x₃ ^ 2 + y₃ ^ 2 + z₃ ^ 2 - q ^ 2) / (2 * y₃) -
    x₃ * (x₂ ^ 2 + z₂ ^ 2 - q ^ 2) / (2 * x₂ * y₃)
  let D1 := (a1 ^ 2 + b1 ^ 2 + q ^ 2) - ((u0 - a1) ^ 2 + (u1 - b1) ^ 2)
  (s 0 * x₂ * y₃) * (D0⁻¹ - D1⁻¹)

private def stdVolFun (K : ℝ) (p : Fin 6 → ℝ) : ℝ :=
  -(2 * Real.sqrt (-K) ^ 3)⁻¹ * ∫ s in unitCube 2, stdVolIntegrand p s

private lemma stdVolFun_eq_tetraVolume (P : StdParams) {K : ℝ} (hK : K < 0) :
    stdVolFun K (vecOfStdParams P) = tetraVolume K P.toTetra := by
  rw [P.tetraVolume_std_eq hK]
  unfold stdVolFun
  congr 1
  have hint0 : IntegrableOn (fun s : Fin 2 → ℝ => (s 0 * P.x₂ * P.y₃) * (P.D0 (P.tauFun s))⁻¹)
      (unitCube 2) volume := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    refine ((continuous_apply 0).mul continuous_const |>.mul continuous_const).continuousOn.mul ?_
    exact (P.continuous_D0.comp P.tauFun_contDiff.continuous).continuousOn.inv₀ fun s hs =>
      ne_of_gt (P.D0_pos_on_omega (P.tauFun_mapsTo_omegaTriangle hs))
  have hint1 : IntegrableOn (fun s : Fin 2 → ℝ => (s 0 * P.x₂ * P.y₃) * (P.D1 (P.tauFun s))⁻¹)
      (unitCube 2) volume := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    refine ((continuous_apply 0).mul continuous_const |>.mul continuous_const).continuousOn.mul ?_
    exact (P.continuous_D1.comp P.tauFun_contDiff.continuous).continuousOn.inv₀ fun s hs =>
      ne_of_gt (P.D1_pos_on_omega (P.tauFun_mapsTo_omegaTriangle hs))
  rw [P.setIntegral_omegaTriangle_eq_unitCube (fun u => (P.D0 u)⁻¹),
    P.setIntegral_omegaTriangle_eq_unitCube (fun u => (P.D1 u)⁻¹), ← integral_sub hint0 hint1]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  simp only [stdVolIntegrand, vecOfStdParams, StdParams.D0, StdParams.D1, StdParams.R0Sq,
    StdParams.R1Sq, StdParams.a0, StdParams.b0, StdParams.a1, StdParams.b1, StdParams.tauFun,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma differentiableAt_stdVolFun (P : StdParams) {K : ℝ} (_hK : K < 0) :
    DifferentiableAt ℝ (stdVolFun K) (vecOfStdParams P) := by
  let p₀ := vecOfStdParams P
  let D0p : (Fin 6 → ℝ) × (Fin 2 → ℝ) → ℝ := fun ps =>
    let p := ps.1; let s := ps.2
    let u0 := s 0 * ((1 - s 1) * p 1 + s 1 * p 3)
    let u1 := s 0 * s 1 * p 4
    let a0 := (p 1 ^ 2 + p 2 ^ 2 - 1) / (2 * p 1)
    let b0 := (p 3 ^ 2 + p 4 ^ 2 + p 5 ^ 2 - 1) / (2 * p 4) -
      p 3 * (p 1 ^ 2 + p 2 ^ 2 - 1) / (2 * p 1 * p 4)
    (a0 ^ 2 + b0 ^ 2 + 1) - ((u0 - a0) ^ 2 + (u1 - b0) ^ 2)
  let D1p : (Fin 6 → ℝ) × (Fin 2 → ℝ) → ℝ := fun ps =>
    let p := ps.1; let s := ps.2
    let u0 := s 0 * ((1 - s 1) * p 1 + s 1 * p 3)
    let u1 := s 0 * s 1 * p 4
    let a1 := (p 1 ^ 2 + p 2 ^ 2 - p 0 ^ 2) / (2 * p 1)
    let b1 := (p 3 ^ 2 + p 4 ^ 2 + p 5 ^ 2 - p 0 ^ 2) / (2 * p 4) -
      p 3 * (p 1 ^ 2 + p 2 ^ 2 - p 0 ^ 2) / (2 * p 1 * p 4)
    (a1 ^ 2 + b1 ^ 2 + p 0 ^ 2) - ((u0 - a1) ^ 2 + (u1 - b1) ^ 2)
  let W₀ : Set ((Fin 6 → ℝ) × (Fin 2 → ℝ)) := {ps | 0 < ps.1 1 ∧ 0 < ps.1 4}
  have hW₀ : IsOpen W₀ := by
    have heq : W₀ = {ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) | 0 < ps.1 1} ∩
        {ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) | 0 < ps.1 4} := rfl
    rw [heq]
    exact (isOpen_lt continuous_const ((continuous_apply 1).comp continuous_fst)).inter
      (isOpen_lt continuous_const ((continuous_apply 4).comp continuous_fst))
  have hp_cd (k : Fin 6) : ContDiffOn ℝ ⊤ (fun ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) => ps.1 k) W₀ :=
    ((contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 6 => ℝ) (i := k)).comp contDiff_fst).contDiffOn
  have hs_cd (k : Fin 2) : ContDiffOn ℝ ⊤ (fun ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) => ps.2 k) W₀ :=
    ((contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (i := k)).comp contDiff_snd).contDiffOn
  have h1_cd : ContDiffOn ℝ ⊤ (fun _ : (Fin 6 → ℝ) × (Fin 2 → ℝ) => (1 : ℝ)) W₀ := contDiffOn_const
  have h2_cd : ContDiffOn ℝ ⊤ (fun _ : (Fin 6 → ℝ) × (Fin 2 → ℝ) => (2 : ℝ)) W₀ := contDiffOn_const
  have h2x₂_ne : ∀ ps ∈ W₀, 2 * ps.1 1 ≠ 0 := fun _ h => mul_ne_zero two_ne_zero (ne_of_gt h.1)
  have h2y₃_ne : ∀ ps ∈ W₀, 2 * ps.1 4 ≠ 0 := fun _ h => mul_ne_zero two_ne_zero (ne_of_gt h.2)
  have h2xy_ne : ∀ ps ∈ W₀, 2 * ps.1 1 * ps.1 4 ≠ 0 := fun _ h =>
    mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt h.1)) (ne_of_gt h.2)
  have hu0_cd : ContDiffOn ℝ ⊤
      (fun ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        ps.2 0 * ((1 - ps.2 1) * ps.1 1 + ps.2 1 * ps.1 3)) W₀ :=
    (hs_cd 0).mul (((h1_cd.sub (hs_cd 1)).mul (hp_cd 1)).add ((hs_cd 1).mul (hp_cd 3)))
  have hu1_cd : ContDiffOn ℝ ⊤
      (fun ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) => ps.2 0 * ps.2 1 * ps.1 4) W₀ :=
    ((hs_cd 0).mul (hs_cd 1)).mul (hp_cd 4)
  have hD0_cd : ContDiffOn ℝ ⊤ D0p W₀ := by
    have ha0 := ((((hp_cd 1).pow 2).add ((hp_cd 2).pow 2)).sub h1_cd).div
      (h2_cd.mul (hp_cd 1)) h2x₂_ne
    have hb0 := (((((hp_cd 3).pow 2).add ((hp_cd 4).pow 2)).add ((hp_cd 5).pow 2)).sub
      h1_cd).div (h2_cd.mul (hp_cd 4)) h2y₃_ne |>.sub
      (((hp_cd 3).mul ((((hp_cd 1).pow 2).add ((hp_cd 2).pow 2)).sub h1_cd)).div
        ((h2_cd.mul (hp_cd 1)).mul (hp_cd 4)) h2xy_ne)
    exact (((ha0.pow 2).add (hb0.pow 2)).add h1_cd).sub
      (((hu0_cd.sub ha0).pow 2).add ((hu1_cd.sub hb0).pow 2))
  have hD1_cd : ContDiffOn ℝ ⊤ D1p W₀ := by
    have ha1 := ((((hp_cd 1).pow 2).add ((hp_cd 2).pow 2)).sub ((hp_cd 0).pow 2)).div
      (h2_cd.mul (hp_cd 1)) h2x₂_ne
    have hb1 := (((((hp_cd 3).pow 2).add ((hp_cd 4).pow 2)).add ((hp_cd 5).pow 2)).sub
      ((hp_cd 0).pow 2)).div (h2_cd.mul (hp_cd 4)) h2y₃_ne |>.sub
      (((hp_cd 3).mul ((((hp_cd 1).pow 2).add ((hp_cd 2).pow 2)).sub ((hp_cd 0).pow 2))).div
        ((h2_cd.mul (hp_cd 1)).mul (hp_cd 4)) h2xy_ne)
    exact (((ha1.pow 2).add (hb1.pow 2)).add ((hp_cd 0).pow 2)).sub
      (((hu0_cd.sub ha1).pow 2).add ((hu1_cd.sub hb1).pow 2))
  let W : Set ((Fin 6 → ℝ) × (Fin 2 → ℝ)) := W₀ ∩ {ps | 0 < D0p ps ∧ 0 < D1p ps}
  have hW : IsOpen W := by
    have h1 : IsOpen (W₀ ∩ D0p ⁻¹' Ioi 0) :=
      hD0_cd.continuousOn.isOpen_inter_preimage hW₀ isOpen_Ioi
    have h2 : IsOpen (W₀ ∩ D1p ⁻¹' Ioi 0) :=
      hD1_cd.continuousOn.isOpen_inter_preimage hW₀ isOpen_Ioi
    have heq : W = (W₀ ∩ D0p ⁻¹' Ioi 0) ∩ (W₀ ∩ D1p ⁻¹' Ioi 0) := by ext ps; simp [W]; tauto
    rw [heq]; exact h1.inter h2
  have hW_sub : W ⊆ W₀ := inter_subset_left
  have hp0_mem (s : Fin 2 → ℝ) (hs : s ∈ unitCube 2) : (p₀, s) ∈ W := by
    refine ⟨⟨P.hx₂, P.hy₃⟩, ?_, ?_⟩
    · change 0 < P.D0 (P.tauFun s)
      exact P.D0_pos_on_omega (P.tauFun_mapsTo_omegaTriangle hs)
    · change 0 < P.D1 (P.tauFun s)
      exact P.D1_pos_on_omega (P.tauFun_mapsTo_omegaTriangle hs)
  have htube : ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall p₀ δ ×ˢ unitCube 2 ⊆ W := by
    have hcover : ∀ s ∈ unitCube 2, ∃ U V, IsOpen U ∧ IsOpen V ∧ p₀ ∈ U ∧ s ∈ V ∧ U ×ˢ V ⊆ W :=
      fun s hs => isOpen_prod_iff.mp hW p₀ s (hp0_mem s hs)
    choose U V hUo hVo hpU hsV hUV using hcover
    let U' : {s // s ∈ unitCube 2} → Set (Fin 6 → ℝ) := fun s => U s.1 s.2
    let V' : {s // s ∈ unitCube 2} → Set (Fin 2 → ℝ) := fun s => V s.1 s.2
    rcases isCompact_Icc.elim_finite_subcover V' (fun s => hVo s.1 s.2)
      (fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, hsV s hs⟩) with ⟨t, ht⟩
    let Uall : Set (Fin 6 → ℝ) := ⋂ s ∈ t, U' s
    have hUall_open : IsOpen Uall := isOpen_biInter_finset fun s _ => hUo s.1 s.2
    have hp0_Uall : p₀ ∈ Uall := mem_iInter₂.mpr fun s _ => hpU s.1 s.2
    rcases Metric.isOpen_iff.mp hUall_open p₀ hp0_Uall with ⟨r, hr, hball⟩
    refine ⟨r / 2, half_pos hr, ?_⟩
    rintro ⟨p, s⟩ ⟨hp, hs⟩
    have hs_cov := ht hs
    simp only [mem_iUnion, exists_prop] at hs_cov
    rcases hs_cov with ⟨a, hat, hsa⟩
    have hp_ball : p ∈ Metric.ball p₀ r := by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hp; linarith
    have hp_Ua : p ∈ U' a := mem_iInter₂.mp (hball hp_ball) a hat
    exact hUV a.1 a.2 ⟨hp_Ua, hsa⟩
  rcases htube with ⟨δ, hδ, hbox⟩
  let H : (Fin 6 → ℝ) × (Fin 2 → ℝ) → ℝ := fun ps => stdVolIntegrand ps.1 ps.2
  have hH_cd : ContDiffOn ℝ ⊤ H W := by
    have hfac : ContDiffOn ℝ ⊤
        (fun ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) => ps.2 0 * ps.1 1 * ps.1 4) W :=
      (((hs_cd 0).mul (hp_cd 1)).mul (hp_cd 4)).mono hW_sub
    have h0inv : ContDiffOn ℝ ⊤ (fun ps => (D0p ps)⁻¹) W :=
      (hD0_cd.mono hW_sub).inv fun ps hps => ne_of_gt hps.2.1
    have h1inv : ContDiffOn ℝ ⊤ (fun ps => (D1p ps)⁻¹) W :=
      (hD1_cd.mono hW_sub).inv fun ps hps => ne_of_gt hps.2.2
    exact hfac.mul (h0inv.sub h1inv)
  let inl : (Fin 6 → ℝ) →L[ℝ] ((Fin 6 → ℝ) × (Fin 2 → ℝ)) :=
    ContinuousLinearMap.inl ℝ (Fin 6 → ℝ) (Fin 2 → ℝ)
  let F' : (Fin 6 → ℝ) → (Fin 2 → ℝ) → ((Fin 6 → ℝ) →L[ℝ] ℝ) :=
    fun p s => (fderiv ℝ H (p, s)).comp inl
  have hF'_cont : ContinuousOn (fun ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) => F' ps.1 ps.2) W := by
    have hfderiv_cont : ContinuousOn (fderiv ℝ H) W :=
      hH_cd.continuousOn_fderiv_of_isOpen hW (by simp)
    have hcomp_cont : Continuous (fun L : ((Fin 6 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ => L.comp inl) :=
      (ContinuousLinearMap.compL ℝ (Fin 6 → ℝ) ((Fin 6 → ℝ) × (Fin 2 → ℝ)) ℝ).flip inl |>.continuous
    exact hcomp_cont.comp_continuousOn hfderiv_cont
  have hcomp_box : IsCompact (Metric.closedBall p₀ δ ×ˢ unitCube 2) :=
    (isCompact_closedBall p₀ δ).prod isCompact_Icc
  rcases hcomp_box.exists_bound_of_continuousOn (hF'_cont.mono hbox) with ⟨M, hM⟩
  have hball_mem : Metric.ball p₀ δ ∈ 𝓝 p₀ := Metric.ball_mem_nhds p₀ hδ
  have hF_meas : ∀ᶠ p in 𝓝 p₀,
      AEStronglyMeasurable (fun s => stdVolIntegrand p s) (volume.restrict (unitCube 2)) := by
    filter_upwards [hball_mem] with p hp
    have hcont : ContinuousOn (fun s => H (p, s)) (unitCube 2) :=
      hH_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs => hbox ⟨Metric.ball_subset_closedBall hp, hs⟩
    exact hcont.aestronglyMeasurable measurableSet_Icc
  have hF_int : Integrable (fun s => stdVolIntegrand p₀ s) (volume.restrict (unitCube 2)) :=
    (hH_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs => hbox ⟨Metric.mem_closedBall_self (le_of_lt hδ), hs⟩).integrableOn_compact
      isCompact_Icc
  have hF'_meas : AEStronglyMeasurable (F' p₀) (volume.restrict (unitCube 2)) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs => hbox ⟨Metric.mem_closedBall_self (le_of_lt hδ), hs⟩).aestronglyMeasurable
      measurableSet_Icc
  have h_bound : ∀ᵐ s ∂(volume.restrict (unitCube 2)),
      ∀ p ∈ Metric.ball p₀ δ, ‖F' p s‖ ≤ M :=
    ae_restrict_of_forall_mem measurableSet_Icc fun s hs p hp =>
      hM (p, s) ⟨Metric.ball_subset_closedBall hp, hs⟩
  have hbound_int : Integrable (fun _ : Fin 2 → ℝ => M) (volume.restrict (unitCube 2)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have h_diff : ∀ᵐ s ∂(volume.restrict (unitCube 2)),
      ∀ p ∈ Metric.ball p₀ δ, HasFDerivAt (fun p' => stdVolIntegrand p' s) (F' p s) p := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs p hp => ?_
    have hmemW : (p, s) ∈ W := hbox ⟨Metric.ball_subset_closedBall hp, hs⟩
    have hHd : HasFDerivAt H (fderiv ℝ H (p, s)) (p, s) :=
      ((hH_cd.contDiffAt (hW.mem_nhds hmemW)).differentiableAt (by simp)).hasFDerivAt
    have hprod : HasFDerivAt (fun p' : Fin 6 → ℝ => (p', s)) inl p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const s p)
    exact hHd.comp p hprod
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le hball_mem hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff
  exact (hmain.const_mul (-(2 * Real.sqrt (-K) ^ 3)⁻¹)).differentiableAt

private def stdT1 (T : Fin 4 → Fin 3 → ℝ) (k : Fin 4) : Fin 3 → ℝ :=
  ![(T k 0 - T 0 0) / T 0 2, (T k 1 - T 0 1) / T 0 2, T k 2 / T 0 2]

private def stdV1 (T : Fin 4 → Fin 3 → ℝ) : Fin 4 → ℝ :=
  toHyperboloidFun (stdT1 T 1)

private def stdR1 (T : Fin 4 → Fin 3 → ℝ) : ℝ :=
  Real.sqrt (stdV1 T 1 ^ 2 + stdV1 T 2 ^ 2 + stdV1 T 3 ^ 2)

private def stdU1 (T : Fin 4 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-stdV1 T 1 / stdR1 T, -stdV1 T 2 / stdR1 T, -stdV1 T 3 / stdR1 T]

private def stdM2 (T : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := stereoRotMat (stdU1 T)
  Matrix.of
    ![![1, 0, 0, 0],
      ![0, R 0 0, R 0 1, R 0 2],
      ![0, R 1 0, R 1 1, R 1 2],
      ![0, R 2 0, R 2 1, R 2 2]]

private def stdT2 (T : Fin 4 → Fin 3 → ℝ) (k : Fin 4) : Fin 3 → ℝ :=
  ofHyperboloidFun ((stdM2 T).mulVec (toHyperboloidFun (stdT1 T k)))

private def stdR2 (T : Fin 4 → Fin 3 → ℝ) : ℝ :=
  Real.sqrt (stdT2 T 2 0 ^ 2 + stdT2 T 2 1 ^ 2)

private def stdParamMap (T : Fin 4 → Fin 3 → ℝ) : Fin 6 → ℝ :=
  let c := stdT2 T 2 0 / stdR2 T
  let s := -(stdT2 T 2 1 / stdR2 T)
  ![(stdV1 T 0 + stdR1 T)⁻¹, stdR2 T, stdT2 T 2 2,
    c * stdT2 T 3 0 - s * stdT2 T 3 1,
    s * stdT2 T 3 0 + c * stdT2 T 3 1,
    stdT2 T 3 2]

private lemma stdT1_at_std (P₀ : StdParams) : stdT1 P₀.toTetra = P₀.toTetra := by
  ext k i; fin_cases k <;> fin_cases i <;> simp [stdT1, StdParams.toTetra]

private lemma stdV1_at_std (P₀ : StdParams) :
    stdV1 P₀.toTetra = ![(P₀.q ^ 2 + 1) / (2 * P₀.q), 0, 0, (P₀.q ^ 2 - 1) / (2 * P₀.q)] := by
  unfold stdV1
  rw [stdT1_at_std]
  ext i; fin_cases i <;> simp [toHyperboloidFun, StdParams.toTetra]

private lemma stdR1_at_std (P₀ : StdParams) :
    stdR1 P₀.toTetra = (1 - P₀.q ^ 2) / (2 * P₀.q) := by
  unfold stdR1
  rw [stdV1_at_std]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : (0 : ℝ) ^ 2 + 0 ^ 2 + ((P₀.q ^ 2 - 1) / (2 * P₀.q)) ^ 2 =
      ((1 - P₀.q ^ 2) / (2 * P₀.q)) ^ 2 := by ring
  have hnn : 0 ≤ (1 - P₀.q ^ 2) / (2 * P₀.q) :=
    le_of_lt (div_pos (by nlinarith [P₀.hq0, P₀.hq1]) (mul_pos two_pos P₀.hq0))
  rw [h1, Real.sqrt_sq hnn]

private lemma stdU1_at_std (P₀ : StdParams) : stdU1 P₀.toTetra = ![0, 0, 1] := by
  have hv1 : stdV1 P₀.toTetra 1 = 0 := by rw [stdV1_at_std]; rfl
  have hv2 : stdV1 P₀.toTetra 2 = 0 := by rw [stdV1_at_std]; rfl
  have hv3 : stdV1 P₀.toTetra 3 = (P₀.q ^ 2 - 1) / (2 * P₀.q) := by rw [stdV1_at_std]; rfl
  ext i
  fin_cases i
  · change -stdV1 P₀.toTetra 1 / stdR1 P₀.toTetra = 0
    rw [hv1]; simp
  · change -stdV1 P₀.toTetra 2 / stdR1 P₀.toTetra = 0
    rw [hv2]; simp
  · change -stdV1 P₀.toTetra 3 / stdR1 P₀.toTetra = 1
    rw [hv3, stdR1_at_std]
    have hq : 1 - P₀.q ^ 2 ≠ 0 := ne_of_gt (by nlinarith [P₀.hq0, P₀.hq1])
    field_simp [ne_of_gt P₀.hq0, hq]; ring

private lemma stdM2_at_std (P₀ : StdParams) : stdM2 P₀.toTetra = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stdM2, stdU1_at_std, stereoRotMat]

private lemma stdT2_at_std (P₀ : StdParams) : stdT2 P₀.toTetra = P₀.toTetra := by
  ext k i
  change ofHyperboloidFun ((stdM2 P₀.toTetra).mulVec (toHyperboloidFun (stdT1 P₀.toTetra k))) i =
    P₀.toTetra k i
  rw [stdM2_at_std, Matrix.one_mulVec, stdT1_at_std]
  exact congrFun (congrArg Subtype.val
    (ofHyperboloid_toHyperboloid ⟨P₀.toTetra k, P₀.toTetra_mem_tetraSpace.1 k⟩)) i

private lemma stdR2_at_std (P₀ : StdParams) : stdR2 P₀.toTetra = P₀.x₂ := by
  unfold stdR2
  rw [stdT2_at_std]
  change Real.sqrt (P₀.x₂ ^ 2 + 0 ^ 2) = P₀.x₂
  rw [show P₀.x₂ ^ 2 + 0 ^ 2 = P₀.x₂ ^ 2 by ring, Real.sqrt_sq (le_of_lt P₀.hx₂)]

private lemma stdParamMap_at_std (P₀ : StdParams) :
    stdParamMap P₀.toTetra = vecOfStdParams P₀ := by
  unfold stdParamMap vecOfStdParams
  dsimp only
  rw [stdV1_at_std, stdR1_at_std, stdT2_at_std, stdR2_at_std]
  ext i
  fin_cases i
  · change ((P₀.q ^ 2 + 1) / (2 * P₀.q) + (1 - P₀.q ^ 2) / (2 * P₀.q))⁻¹ = P₀.q
    field_simp [ne_of_gt P₀.hq0]; ring
  · rfl
  · rfl
  · change P₀.x₂ / P₀.x₂ * P₀.x₃ - -(0 / P₀.x₂) * P₀.y₃ = P₀.x₃
    field_simp [ne_of_gt P₀.hx₂]; ring
  · change -(0 / P₀.x₂) * P₀.x₃ + P₀.x₂ / P₀.x₂ * P₀.y₃ = P₀.y₃
    field_simp [ne_of_gt P₀.hx₂]; ring
  · rfl

private lemma contDiffAt_stdT1 (P₀ : StdParams) (k : Fin 4) :
    ContDiffAt ℝ ⊤ (fun T => stdT1 T k) P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hc (a : Fin 4) (b : Fin 3) : ContDiffAt ℝ ⊤ (fun T : Fin 4 → Fin 3 → ℝ => T a b) T₀ :=
    ((contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (i := b)).comp
      (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => Fin 3 → ℝ) (i := a))).contDiffAt
  have hz0 : T₀ 0 2 ≠ 0 := by change (1 : ℝ) ≠ 0; norm_num
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact ((hc k 0).sub (hc 0 0)).div (hc 0 2) hz0
  · exact ((hc k 1).sub (hc 0 1)).div (hc 0 2) hz0
  · exact (hc k 2).div (hc 0 2) hz0

private lemma contDiffAt_stdV1 (P₀ : StdParams) :
    ContDiffAt ℝ ⊤ stdV1 P₀.toTetra := by
  have h1 : stdT1 P₀.toTetra 1 ∈ upperHalfSpace := by rw [stdT1_at_std]; exact P₀.hq0
  exact (contDiffAt_toHyperboloidFun h1).comp P₀.toTetra (contDiffAt_stdT1 P₀ 1)

private lemma contDiffAt_stdR1 (P₀ : StdParams) :
    ContDiffAt ℝ ⊤ stdR1 P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hv1_c (i : Fin 4) : ContDiffAt ℝ ⊤ (fun T => stdV1 T i) T₀ :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (i := i)).contDiffAt.comp T₀
      (contDiffAt_stdV1 P₀)
  have hrf_pos0 : 0 < stdR1 T₀ := by
    rw [stdR1_at_std]
    exact div_pos (by nlinarith [P₀.hq0, P₀.hq1]) (mul_pos two_pos P₀.hq0)
  have hsum := (((hv1_c 1).pow 2).add ((hv1_c 2).pow 2)).add ((hv1_c 3).pow 2)
  have hne : stdV1 T₀ 1 ^ 2 + stdV1 T₀ 2 ^ 2 + stdV1 T₀ 3 ^ 2 ≠ 0 := by
    have hpos : 0 < stdR1 T₀ ^ 2 := sq_pos_of_pos hrf_pos0
    unfold stdR1 at hpos
    rw [Real.sq_sqrt (by positivity)] at hpos
    exact ne_of_gt hpos
  exact hsum.sqrt hne

private lemma contDiffAt_stdU1_coord (P₀ : StdParams) (i : Fin 3) :
    ContDiffAt ℝ ⊤ (fun T => stdU1 T i) P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hv1_c (r : Fin 4) : ContDiffAt ℝ ⊤ (fun T => stdV1 T r) T₀ :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (i := r)).contDiffAt.comp T₀
      (contDiffAt_stdV1 P₀)
  have hrf_cd : ContDiffAt ℝ ⊤ stdR1 T₀ := contDiffAt_stdR1 P₀
  have hrf_ne : stdR1 T₀ ≠ 0 := by
    rw [stdR1_at_std]
    exact ne_of_gt (div_pos (by nlinarith [P₀.hq0, P₀.hq1]) (mul_pos two_pos P₀.hq0))
  fin_cases i
  · exact (hv1_c 1).neg.div hrf_cd hrf_ne
  · exact (hv1_c 2).neg.div hrf_cd hrf_ne
  · exact (hv1_c 3).neg.div hrf_cd hrf_ne

private lemma contDiffAt_stdM2_entry (P₀ : StdParams) (i j : Fin 4) :
    ContDiffAt ℝ ⊤ (fun T => stdM2 T i j) P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hu0 := contDiffAt_stdU1_coord P₀ 0
  have hu1 := contDiffAt_stdU1_coord P₀ 1
  have hu2 := contDiffAt_stdU1_coord P₀ 2
  have hden : ContDiffAt ℝ ⊤ (fun T => 1 + stdU1 T 2) T₀ := contDiffAt_const.add hu2
  have hden_ne : 1 + stdU1 T₀ 2 ≠ 0 := by rw [stdU1_at_std]; norm_num
  fin_cases i <;> fin_cases j
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const.sub ((hu0.pow 2).div hden hden_ne)
  · exact ((hu0.mul hu1).neg).div hden hden_ne
  · exact hu0.neg
  · exact contDiffAt_const
  · exact ((hu0.mul hu1).neg).div hden hden_ne
  · exact contDiffAt_const.sub ((hu1.pow 2).div hden hden_ne)
  · exact hu1.neg
  · exact contDiffAt_const
  · exact hu0
  · exact hu1
  · exact hu2

private lemma contDiffAt_stdT2 (P₀ : StdParams) (k : Fin 4) :
    ContDiffAt ℝ ⊤ (fun T => stdT2 T k) P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hvk_cd : ContDiffAt ℝ ⊤ (fun T => toHyperboloidFun (stdT1 T k)) T₀ := by
    have hk : stdT1 T₀ k ∈ upperHalfSpace := by
      rw [stdT1_at_std]; exact P₀.toTetra_mem_tetraSpace.1 k
    exact (contDiffAt_toHyperboloidFun hk).comp T₀ (contDiffAt_stdT1 P₀ k)
  have hvk_c (r : Fin 4) : ContDiffAt ℝ ⊤ (fun T => toHyperboloidFun (stdT1 T k) r) T₀ :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (i := r)).contDiffAt.comp T₀ hvk_cd
  have hmv_c (i : Fin 4) : ContDiffAt ℝ ⊤
      (fun T => (stdM2 T).mulVec (toHyperboloidFun (stdT1 T k)) i) T₀ := by
    have heq : (fun T => (stdM2 T).mulVec (toHyperboloidFun (stdT1 T k)) i) =
        fun T => ∑ r : Fin 4, stdM2 T i r * toHyperboloidFun (stdT1 T k) r := by
      funext T; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact ContDiffAt.sum fun r _ => (contDiffAt_stdM2_entry P₀ i r).mul (hvk_c r)
  have hden_cd := (hmv_c 0).sub (hmv_c 3)
  have hden_ne : (stdM2 T₀).mulVec (toHyperboloidFun (stdT1 T₀ k)) 0 -
      (stdM2 T₀).mulVec (toHyperboloidFun (stdT1 T₀ k)) 3 ≠ 0 := by
    rw [stdM2_at_std, Matrix.one_mulVec, stdT1_at_std]
    exact ne_of_gt (sub_pos_of_mem_hyperboloid
      (toHyperboloidFun_mem (P₀.toTetra_mem_tetraSpace.1 k)))
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (hmv_c 1).div hden_cd hden_ne
  · exact (hmv_c 2).div hden_cd hden_ne
  · exact contDiffAt_const.div hden_cd hden_ne

private lemma contDiffAt_stdR2 (P₀ : StdParams) :
    ContDiffAt ℝ ⊤ stdR2 P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hT2_c (i : Fin 3) : ContDiffAt ℝ ⊤ (fun T => stdT2 T 2 i) T₀ :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (i := i)).contDiffAt.comp T₀
      (contDiffAt_stdT2 P₀ 2)
  have hsum := ((hT2_c 0).pow 2).add ((hT2_c 1).pow 2)
  have hne : stdT2 T₀ 2 0 ^ 2 + stdT2 T₀ 2 1 ^ 2 ≠ 0 := by
    rw [stdT2_at_std]
    change P₀.x₂ ^ 2 + 0 ^ 2 ≠ 0
    exact ne_of_gt (by have hx := P₀.hx₂; positivity)
  exact hsum.sqrt hne

private lemma contDiffAt_stdParamMap (P₀ : StdParams) :
    ContDiffAt ℝ ⊤ stdParamMap P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hv1_0 : ContDiffAt ℝ ⊤ (fun T => stdV1 T 0) T₀ :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (i := 0)).contDiffAt.comp T₀
      (contDiffAt_stdV1 P₀)
  have hrf_cd := contDiffAt_stdR1 P₀
  have hr2_cd := contDiffAt_stdR2 P₀
  have hT2_c (k : Fin 4) (i : Fin 3) : ContDiffAt ℝ ⊤ (fun T => stdT2 T k i) T₀ :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (i := i)).contDiffAt.comp T₀
      (contDiffAt_stdT2 P₀ k)
  have hc_cd := (hT2_c 2 0).div hr2_cd (by rw [stdR2_at_std]; exact ne_of_gt P₀.hx₂)
  have hs_cd := ((hT2_c 2 1).div hr2_cd (by rw [stdR2_at_std]; exact ne_of_gt P₀.hx₂)).neg
  have hqden_ne : stdV1 T₀ 0 + stdR1 T₀ ≠ 0 := by
    rw [stdV1_at_std, stdR1_at_std]; simp only [Matrix.cons_val_zero]
    have hval : (P₀.q ^ 2 + 1) / (2 * P₀.q) + (1 - P₀.q ^ 2) / (2 * P₀.q) = 1 / P₀.q := by
      field_simp [ne_of_gt P₀.hq0]; ring
    rw [hval]
    exact one_div_ne_zero (ne_of_gt P₀.hq0)
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (hv1_0.add hrf_cd).inv hqden_ne
  · exact hr2_cd
  · exact hT2_c 2 2
  · exact (hc_cd.mul (hT2_c 3 0)).sub (hs_cd.mul (hT2_c 3 1))
  · exact (hs_cd.mul (hT2_c 3 0)).add (hc_cd.mul (hT2_c 3 1))
  · exact hT2_c 3 2

private lemma tetraVolume_eq_stdVolFun_of_stdParamMap {K : ℝ} (hK : K < 0)
    {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (hrf_pos : 0 < stdR1 T) (hu2_pos : 0 < 1 + stdU1 T 2) (hr2_pos : 0 < stdR2 T)
    (hq0 : 0 < stdParamMap T 0) (hq1 : stdParamMap T 0 < 1)
    (hx2 : 0 < stdParamMap T 1) (hz2 : 0 < stdParamMap T 2)
    (hy3 : 0 < stdParamMap T 4) (hz3 : 0 < stdParamMap T 5) :
    tetraVolume K T = stdVolFun K (stdParamMap T) := by
  let P : StdParams :=
    { q := stdParamMap T 0, x₂ := stdParamMap T 1, z₂ := stdParamMap T 2,
      x₃ := stdParamMap T 3, y₃ := stdParamMap T 4, z₃ := stdParamMap T 5,
      hq0 := hq0, hq1 := hq1, hx₂ := hx2, hz₂ := hz2, hy₃ := hy3, hz₃ := hz3 }
  have hPvec : vecOfStdParams P = stdParamMap T := by
    ext i; fin_cases i <;> rfl
  rw [← hPvec, stdVolFun_eq_tetraVolume P hK]
  have hz0 : 0 < T 0 2 := hT.1 0
  let g₁ : IsomPos :=
    (IsomPos.homothety (T 0 2)⁻¹ (inv_pos.mpr hz0)).comp (IsomPos.horizShift (-T 0 0) (-T 0 1))
  have hg₁_eq (k : Fin 4) : g₁.actFun (T k) = stdT1 T k := by
    have hk : 0 < T k 2 := hT.1 k
    rw [IsomPos.comp_actFun _ _ hk, IsomPos.horizShift_actFun _ _ hk,
      IsomPos.homothety_actFun (inv_pos.mpr hz0) (by change 0 < T k 2; exact hk)]
    ext i; fin_cases i <;> simp [stdT1, div_eq_inv_mul, sub_eq_add_neg]
  have hT1_uhs (k : Fin 4) : stdT1 T k ∈ upperHalfSpace := by
    rw [← hg₁_eq k]; exact g₁.actFun_mem (hT.1 k)
  have huf_unit : stdU1 T 0 ^ 2 + stdU1 T 1 ^ 2 + stdU1 T 2 ^ 2 = 1 := by
    have hr2_eq : stdR1 T ^ 2 = stdV1 T 1 ^ 2 + stdV1 T 2 ^ 2 + stdV1 T 3 ^ 2 :=
      Real.sq_sqrt (by positivity)
    change (-stdV1 T 1 / stdR1 T) ^ 2 + (-stdV1 T 2 / stdR1 T) ^ 2 +
      (-stdV1 T 3 / stdR1 T) ^ 2 = 1
    field_simp [ne_of_gt hrf_pos]
    linarith [hr2_eq]
  let g₂ : IsomPos :=
    IsomPos.rotOrigin (stereoRotMat (stdU1 T))
      (stereoRotMat_orth huf_unit (ne_of_gt hu2_pos))
      (stereoRotMat_det huf_unit (ne_of_gt hu2_pos))
  have hM2_eq : g₂.mat = stdM2 T := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₂, IsomPos.rotOrigin, stdM2]
  have hg₂_eq (k : Fin 4) : g₂.actFun (stdT1 T k) = stdT2 T k := by
    change ofHyperboloidFun (g₂.mat.mulVec (toHyperboloidFun (stdT1 T k))) = _
    rw [hM2_eq]; rfl
  have hT2_uhs (k : Fin 4) : stdT2 T k ∈ upperHalfSpace := by
    rw [← hg₂_eq k]; exact g₂.actFun_mem (hT1_uhs k)
  have hT2_0' : stdT2 T 0 = ![0, 0, 1] := by
    have h10 : stdT1 T 0 = ![0, 0, 1] := by
      ext i; fin_cases i <;> simp [stdT1, div_self (ne_of_gt hz0)]
    rw [← hg₂_eq 0, h10]
    exact IsomPos.rotOrigin_fix_base _ _ _
  have hT2_1' : stdT2 T 1 = ![0, 0, (stdV1 T 0 + stdR1 T)⁻¹] := by
    change ofHyperboloidFun ((stdM2 T).mulVec (stdV1 T)) = _
    have hmul : (stdM2 T).mulVec (stdV1 T) = ![stdV1 T 0, 0, 0, -stdR1 T] := by
      have hrot := stereoRotMat_mulVec_neg huf_unit (ne_of_gt hu2_pos)
      have hv1 : stdV1 T 1 = stdR1 T * (-(stdU1 T 0)) := by
        change stdV1 T 1 = stdR1 T * -(-stdV1 T 1 / stdR1 T); field_simp [ne_of_gt hrf_pos]
      have hv2 : stdV1 T 2 = stdR1 T * (-(stdU1 T 1)) := by
        change stdV1 T 2 = stdR1 T * -(-stdV1 T 2 / stdR1 T); field_simp [ne_of_gt hrf_pos]
      have hv3 : stdV1 T 3 = stdR1 T * (-(stdU1 T 2)) := by
        change stdV1 T 3 = stdR1 T * -(-stdV1 T 3 / stdR1 T); field_simp [ne_of_gt hrf_pos]
      have hr0 : stereoRotMat (stdU1 T) 0 0 * (-stdU1 T 0) +
          stereoRotMat (stdU1 T) 0 1 * (-stdU1 T 1) +
          stereoRotMat (stdU1 T) 0 2 * (-stdU1 T 2) = 0 := by
        have h := congrFun hrot 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.neg_apply,
          Matrix.cons_val_zero] at h
        linarith
      have hr1 : stereoRotMat (stdU1 T) 1 0 * (-stdU1 T 0) +
          stereoRotMat (stdU1 T) 1 1 * (-stdU1 T 1) +
          stereoRotMat (stdU1 T) 1 2 * (-stdU1 T 2) = 0 := by
        have h := congrFun hrot 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.neg_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero] at h
        linarith
      have hr2 : stereoRotMat (stdU1 T) 2 0 * (-stdU1 T 0) +
          stereoRotMat (stdU1 T) 2 1 * (-stdU1 T 1) +
          stereoRotMat (stdU1 T) 2 2 * (-stdU1 T 2) = -1 := by
        have h := congrFun hrot 2
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.neg_apply,
          Matrix.cons_val] at h
        linarith
      refine fin4_ext ?_ ?_ ?_ ?_
      · simp [stdM2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        have hrow :
            stdM2 T 1 0 * stdV1 T 0 + stdM2 T 1 1 * stdV1 T 1 +
              stdM2 T 1 2 * stdV1 T 2 + stdM2 T 1 3 * stdV1 T 3 =
            stereoRotMat (stdU1 T) 0 0 * stdV1 T 1 +
              stereoRotMat (stdU1 T) 0 1 * stdV1 T 2 +
              stereoRotMat (stdU1 T) 0 2 * stdV1 T 3 := by
          simp [stdM2]
        rw [hrow, hv1, hv2, hv3]
        change _ = 0
        calc stereoRotMat (stdU1 T) 0 0 * (stdR1 T * -stdU1 T 0) +
              stereoRotMat (stdU1 T) 0 1 * (stdR1 T * -stdU1 T 1) +
              stereoRotMat (stdU1 T) 0 2 * (stdR1 T * -stdU1 T 2)
          _ = stdR1 T * (stereoRotMat (stdU1 T) 0 0 * (-stdU1 T 0) +
                stereoRotMat (stdU1 T) 0 1 * (-stdU1 T 1) +
                stereoRotMat (stdU1 T) 0 2 * (-stdU1 T 2)) := by ring
          _ = 0 := by rw [hr0]; ring
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        have hrow :
            stdM2 T 2 0 * stdV1 T 0 + stdM2 T 2 1 * stdV1 T 1 +
              stdM2 T 2 2 * stdV1 T 2 + stdM2 T 2 3 * stdV1 T 3 =
            stereoRotMat (stdU1 T) 1 0 * stdV1 T 1 +
              stereoRotMat (stdU1 T) 1 1 * stdV1 T 2 +
              stereoRotMat (stdU1 T) 1 2 * stdV1 T 3 := by
          simp [stdM2]
        rw [hrow, hv1, hv2, hv3]
        change _ = 0
        calc stereoRotMat (stdU1 T) 1 0 * (stdR1 T * -stdU1 T 0) +
              stereoRotMat (stdU1 T) 1 1 * (stdR1 T * -stdU1 T 1) +
              stereoRotMat (stdU1 T) 1 2 * (stdR1 T * -stdU1 T 2)
          _ = stdR1 T * (stereoRotMat (stdU1 T) 1 0 * (-stdU1 T 0) +
                stereoRotMat (stdU1 T) 1 1 * (-stdU1 T 1) +
                stereoRotMat (stdU1 T) 1 2 * (-stdU1 T 2)) := by ring
          _ = 0 := by rw [hr1]; ring
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        have hrow :
            stdM2 T 3 0 * stdV1 T 0 + stdM2 T 3 1 * stdV1 T 1 +
              stdM2 T 3 2 * stdV1 T 2 + stdM2 T 3 3 * stdV1 T 3 =
            stereoRotMat (stdU1 T) 2 0 * stdV1 T 1 +
              stereoRotMat (stdU1 T) 2 1 * stdV1 T 2 +
              stereoRotMat (stdU1 T) 2 2 * stdV1 T 3 := by
          simp [stdM2]
        rw [hrow, hv1, hv2, hv3]
        change _ = -stdR1 T
        calc stereoRotMat (stdU1 T) 2 0 * (stdR1 T * -stdU1 T 0) +
              stereoRotMat (stdU1 T) 2 1 * (stdR1 T * -stdU1 T 1) +
              stereoRotMat (stdU1 T) 2 2 * (stdR1 T * -stdU1 T 2)
          _ = stdR1 T * (stereoRotMat (stdU1 T) 2 0 * (-stdU1 T 0) +
                stereoRotMat (stdU1 T) 2 1 * (-stdU1 T 1) +
                stereoRotMat (stdU1 T) 2 2 * (-stdU1 T 2)) := by ring
          _ = -stdR1 T := by rw [hr2]; ring
    rw [hmul]
    ext i; fin_cases i <;> simp [ofHyperboloidFun, sub_neg_eq_add]
  have hcs3 : (stdT2 T 2 0 / stdR2 T) ^ 2 + (-(stdT2 T 2 1 / stdR2 T)) ^ 2 = 1 := by
    have hr2_sq : stdR2 T ^ 2 = stdT2 T 2 0 ^ 2 + stdT2 T 2 1 ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [ne_of_gt hr2_pos]; linarith [hr2_sq]
  let g₃ : IsomPos := rotXY (stdT2 T 2 0 / stdR2 T) (-(stdT2 T 2 1 / stdR2 T)) hcs3
  let g : IsomPos := g₃.comp (g₂.comp g₁)
  have hg_eq : g.actTetra T = P.toTetra := by
    have hstep (k : Fin 4) : g.actTetra T k =
        ![stdT2 T 2 0 / stdR2 T * stdT2 T k 0 - -(stdT2 T 2 1 / stdR2 T) * stdT2 T k 1,
          -(stdT2 T 2 1 / stdR2 T) * stdT2 T k 0 + stdT2 T 2 0 / stdR2 T * stdT2 T k 1,
          stdT2 T k 2] := by
      change (g₃.comp (g₂.comp g₁)).actFun (T k) = _
      rw [IsomPos.comp_actFun g₃ (g₂.comp g₁) (hT.1 k),
        IsomPos.comp_actFun g₂ g₁ (hT.1 k), hg₁_eq k, hg₂_eq k,
        rotXY_actFun _ _ hcs3 (hT2_uhs k)]
    refine fin4_ext ?_ ?_ ?_ ?_
    · rw [hstep 0, hT2_0']; refine fin3_ext ?_ ?_ ?_ <;> simp [P, StdParams.toTetra]
    · rw [hstep 1, hT2_1']; refine fin3_ext ?_ ?_ ?_ <;> simp [P, StdParams.toTetra, stdParamMap]
    · rw [hstep 2]
      have hr2_sq : stdR2 T ^ 2 = stdT2 T 2 0 ^ 2 + stdT2 T 2 1 ^ 2 := Real.sq_sqrt (by positivity)
      refine fin3_ext ?_ ?_ ?_
      · change stdT2 T 2 0 / stdR2 T * stdT2 T 2 0 - -(stdT2 T 2 1 / stdR2 T) * stdT2 T 2 1 =
          stdR2 T
        field_simp [ne_of_gt hr2_pos]; linarith [hr2_sq]
      · change -(stdT2 T 2 1 / stdR2 T) * stdT2 T 2 0 + stdT2 T 2 0 / stdR2 T * stdT2 T 2 1 = 0
        ring
      · rfl
    · rw [hstep 3]; exact fin3_ext rfl rfl rfl
  rw [← hg_eq, g.tetraVolume_actTetra hK hT]

private lemma differentiableAt_tetraVolume_std (P₀ : StdParams) {K : ℝ} (hK : K < 0) :
    DifferentiableAt ℝ (tetraVolume K) P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hparam_cd := contDiffAt_stdParamMap P₀
  have hrf_cd := contDiffAt_stdR1 P₀
  have huf2_cd := contDiffAt_stdU1_coord P₀ 2
  have hr2_cd := contDiffAt_stdR2 P₀
  have hparam_0 := stdParamMap_at_std P₀
  have hrf_pos0 : 0 < stdR1 T₀ := by
    rw [stdR1_at_std]; exact div_pos (by nlinarith [P₀.hq0, P₀.hq1]) (mul_pos two_pos P₀.hq0)
  have hcomp_diff : DifferentiableAt ℝ (fun T => stdVolFun K (stdParamMap T)) T₀ := by
    have h1 : DifferentiableAt ℝ (stdVolFun K) (stdParamMap T₀) := by
      rw [hparam_0]; exact differentiableAt_stdVolFun P₀ hK
    exact h1.comp T₀ (hparam_cd.differentiableAt (by simp))
  refine hcomp_diff.congr_of_eventuallyEq ?_
  have hcont_param := hparam_cd.continuousAt
  have hopen_param : ∀ᶠ T in 𝓝 T₀,
      0 < stdParamMap T 0 ∧ stdParamMap T 0 < 1 ∧ 0 < stdParamMap T 1 ∧
      0 < stdParamMap T 2 ∧ 0 < stdParamMap T 4 ∧ 0 < stdParamMap T 5 := by
    have h1 : ∀ᶠ T in 𝓝 T₀, 0 < stdParamMap T 0 :=
      ((continuous_apply 0).continuousAt.comp hcont_param).eventually
        (isOpen_Ioi.mem_nhds (by
          change 0 < stdParamMap T₀ 0; rw [hparam_0]; exact P₀.hq0))
    have h2 : ∀ᶠ T in 𝓝 T₀, stdParamMap T 0 < 1 :=
      ((continuous_apply 0).continuousAt.comp hcont_param).eventually
        (isOpen_Iio.mem_nhds (by
          change stdParamMap T₀ 0 < 1; rw [hparam_0]; exact P₀.hq1))
    have h3 : ∀ᶠ T in 𝓝 T₀, 0 < stdParamMap T 1 :=
      ((continuous_apply 1).continuousAt.comp hcont_param).eventually
        (isOpen_Ioi.mem_nhds (by
          change 0 < stdParamMap T₀ 1; rw [hparam_0]; exact P₀.hx₂))
    have h4 : ∀ᶠ T in 𝓝 T₀, 0 < stdParamMap T 2 :=
      ((continuous_apply 2).continuousAt.comp hcont_param).eventually
        (isOpen_Ioi.mem_nhds (by
          change 0 < stdParamMap T₀ 2; rw [hparam_0]; exact P₀.hz₂))
    have h5 : ∀ᶠ T in 𝓝 T₀, 0 < stdParamMap T 4 :=
      ((continuous_apply 4).continuousAt.comp hcont_param).eventually
        (isOpen_Ioi.mem_nhds (by
          change 0 < stdParamMap T₀ 4; rw [hparam_0]; exact P₀.hy₃))
    have h6 : ∀ᶠ T in 𝓝 T₀, 0 < stdParamMap T 5 :=
      ((continuous_apply 5).continuousAt.comp hcont_param).eventually
        (isOpen_Ioi.mem_nhds (by
          change 0 < stdParamMap T₀ 5; rw [hparam_0]; exact P₀.hz₃))
    filter_upwards [h1, h2, h3, h4, h5, h6] with T a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  have hopen_aux : ∀ᶠ T in 𝓝 T₀,
      T ∈ tetraSpace ∧ 0 < stdR1 T ∧ 0 < 1 + stdU1 T 2 ∧ 0 < stdR2 T := by
    have ha := isOpen_tetraSpace.mem_nhds P₀.toTetra_mem_tetraSpace
    have hb : ∀ᶠ T in 𝓝 T₀, 0 < stdR1 T :=
      hrf_cd.continuousAt.eventually (isOpen_Ioi.mem_nhds hrf_pos0)
    have hc : ∀ᶠ T in 𝓝 T₀, 0 < 1 + stdU1 T 2 :=
      (continuousAt_const.add huf2_cd.continuousAt).eventually
        (isOpen_Ioi.mem_nhds (by
          change 0 < 1 + stdU1 T₀ 2; rw [stdU1_at_std]; norm_num))
    have hd : ∀ᶠ T in 𝓝 T₀, 0 < stdR2 T :=
      hr2_cd.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [stdR2_at_std]; exact P₀.hx₂))
    filter_upwards [ha, hb, hc, hd] with T a b c d
    exact ⟨a, b, c, d⟩
  filter_upwards [hopen_param, hopen_aux] with T ⟨hq0, hq1, hx2, hz2, hy3, hz3⟩
    ⟨hT, hrf_pos, hu2_pos, hr2_pos⟩
  exact tetraVolume_eq_stdVolFun_of_stdParamMap hK hT hrf_pos hu2_pos hr2_pos
    hq0 hq1 hx2 hz2 hy3 hz3

/-- Section 2.5: Fréchet differentiability of hyperbolic volume `V_K` at every point of `𝒰`.

Раздел 2.5: дифференцируемость гиперболического объема `V_K` в каждой точке `𝒰`. -/
theorem differentiableAt_tetraVolume {K : ℝ} (hK : K < 0)
    {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    DifferentiableAt ℝ (tetraVolume K) T := by
  rcases exists_isom_to_standardPosition hT (by decide : (0 : Fin 4) ≠ 1) with ⟨g, σ, P, _, _, hact⟩
  let Φ : (Fin 4 → Fin 3 → ℝ) → (Fin 4 → Fin 3 → ℝ) := fun S => g.actTetra (S ∘ σ)
  have hΦT : Φ T = P.toTetra := by
    funext m; change g.actFun (T (σ m)) = P.toTetra m; exact hact m
  have hΦ_diff : DifferentiableAt ℝ Φ T := by
    refine differentiableAt_pi.mpr fun k => ?_
    have hg_diff : DifferentiableAt ℝ g.actFun (T (σ k)) :=
      (g.actFun_contDiffOn.contDiffAt
        (isOpen_upperHalfSpace.mem_nhds (hT.1 (σ k)))).differentiableAt (by simp)
    have hproj : DifferentiableAt ℝ (fun S : Fin 4 → Fin 3 → ℝ => S (σ k)) T :=
      (ContinuousLinearMap.proj (σ k) : (Fin 4 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).differentiableAt
    change DifferentiableAt ℝ (g.actFun ∘ fun S : Fin 4 → Fin 3 → ℝ => S (σ k)) T
    exact hg_diff.comp T hproj
  have hcomp : DifferentiableAt ℝ (fun S => tetraVolume K (Φ S)) T :=
    (by rw [hΦT]; exact differentiableAt_tetraVolume_std P hK :
      DifferentiableAt ℝ (tetraVolume K) (Φ T)).comp T hΦ_diff
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_tetraSpace.mem_nhds hT] with S hS
  have hSσ : (S ∘ σ) ∈ tetraSpace := tetraSpace_comp_perm hS σ
  change tetraVolume K S = tetraVolume K (g.actTetra (S ∘ σ))
  rw [g.tetraVolume_actTetra hK hSσ, tetraVolume_comp_perm K hS σ]

end HyperbolicSchlafli

end
