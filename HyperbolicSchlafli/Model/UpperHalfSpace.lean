/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import SingularStokes
public import HyperbolicSchlafli.MathlibAux
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# UpperHalfSpace

Poincaré upper half-space model `ℝ³₊ = {p : Fin 3 → ℝ | 0 < p 2}`, hyperbolic volume
density for constant negative curvature `K < 0`, and Sabitov's exact 2-form `ω = dx ∧ dy / z²`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory SingularStokes

namespace HyperbolicSchlafli

/-- Section 1.1: open Poincaré upper half-space `ℝ³₊ = {(x, y, z) | z > 0}`.

Раздел 1.1: открытое верхнее полупространство Пуанкаре `ℝ³₊ = {(x, y, z) | z > 0}`. -/
def upperHalfSpace : Set (Fin 3 → ℝ) :=
  {p | 0 < p 2}

/-- Section 1.1: the upper half-space `ℝ³₊` is open in `ℝ³`.

Раздел 1.1: верхнее полупространство `ℝ³₊` открыто в `ℝ³`. -/
theorem isOpen_upperHalfSpace : IsOpen upperHalfSpace :=
  isOpen_lt continuous_const (continuous_apply 2)

/-- Section 1.1: point of `ℍ³` in the conformal Poincaré upper half-space model.

Раздел 1.1: точка пространства `ℍ³` в конформной модели Пуанкаре. -/
abbrev H3 :=
  {p : Fin 3 → ℝ // p ∈ upperHalfSpace}

namespace H3

/-- Координата x точки в модели Пуанкаре. -/
def x (p : H3) : ℝ := p.1 0

/-- Координата y точки в модели Пуанкаре. -/
def y (p : H3) : ℝ := p.1 1

/-- Координата z > 0 точки в модели Пуанкаре. -/
def z (p : H3) : ℝ := p.1 2

/-- Положительность третьей координаты точки в ℍ³. -/
theorem z_pos (p : H3) : 0 < p.z := p.2

/-- Конструктор точки ℍ³ по тройке координат (x, y, z) с z > 0. -/
def mk' (x y z : ℝ) (hz : 0 < z) : H3 :=
  ⟨![x, y, z], hz⟩

end H3

/-- Eq. (1.5): hyperbolic volume density `((-K)^(3/2) · z³)⁻¹` for curvature `K < 0`.

Формула (1.5): плотность формы объема `((-K)^(3/2) · z³)⁻¹` при кривизне `K < 0`. -/
def volumeDensity (K : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (Real.sqrt (-K) ^ 3 * (p 2) ^ 3)⁻¹

/-- Section 1.5: hyperbolic volume `V_K(S)` of a subset `S ⊆ ℝ³₊` for curvature `K < 0`.

Раздел 1.5: гиперболический объем `V_K(S)` множества `S ⊆ ℝ³₊` при кривизне `K < 0`. -/
def hypVolume (K : ℝ) (S : Set (Fin 3 → ℝ)) : ℝ :=
  ∫ p in S, volumeDensity K p

/-- Eq. (1.6): Sabitov's differential 2-form `ω = (dx ∧ dy) / z²` on `ℝ³₊`.

Формула (1.6): дифференциальная 2-форма И. Х. Сабитова `ω = (dx ∧ dy) / z²` на `ℝ³₊`. -/
def sabitovForm : DiffForm 2 3 :=
  mkForm2_dim3 (fun _ => 0) (fun _ => 0) (fun p => ((p 2) ^ 2)⁻¹)

private lemma inv_z_sq_contDiffOn :
    ContDiffOn ℝ ⊤ (fun p : Fin 3 → ℝ => ((p 2) ^ 2)⁻¹) upperHalfSpace := by
  have hz : ContDiffOn ℝ ⊤ (fun p : Fin 3 → ℝ => p 2) upperHalfSpace :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (i := (2 : Fin 3))).contDiffOn
  exact (hz.pow 2).inv fun p hp => pow_ne_zero 2 (ne_of_gt hp)

/-- Section 1.5: Sabitov's 2-form `ω` is smooth (`C^∞`) on the open set `ℝ³₊`.

Раздел 1.5: 2-форма Сабитова `ω` бесконечно дифференцируема на открытом `ℝ³₊`. -/
theorem sabitovForm_contDiffOn : ContDiffOn ℝ ⊤ sabitovForm upperHalfSpace :=
  mkForm2_dim3_contDiffOn contDiffOn_const contDiffOn_const inv_z_sq_contDiffOn

/-- Section 1.5: exterior derivative of Sabitov's 2-form, `dω(e₀, e₁, e₂) = -2 / z³`.

Раздел 1.5: внешний дифференциал формы Сабитова: `dω(e₀, e₁, e₂) = -2 / z³`. -/
theorem extDeriv_sabitovForm {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    extDeriv sabitovForm p (fun j => Pi.single j 1) = -2 / (p 2) ^ 3 := by
  have hmain := extDeriv_mkForm2_dim3 isOpen_upperHalfSpace
    (contDiffOn_const (c := (0 : ℝ))) (contDiffOn_const (c := (0 : ℝ)))
    inv_z_sq_contDiffOn hp
  rw [sabitovForm, hmain]
  have hzero0 : fderiv ℝ (fun _ : Fin 3 → ℝ => (0 : ℝ)) p = 0 :=
    (hasFDerivAt_const (0 : ℝ) p).fderiv
  have hp0 : p 2 ≠ 0 := ne_of_gt hp
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 2) (p 2) := by
    have h1 := (hasDerivAt_id' (p 2)).mul (hasDerivAt_id' (p 2))
    convert h1 using 1
    · funext t; simp only [Pi.mul_apply]; ring
    · ring
  have hd : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-2 / (p 2) ^ 3) (p 2) := by
    convert hsq.inv (pow_ne_zero 2 hp0) using 1
    field_simp [hp0]
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (2 : Fin 3)
  have hcomp_aux := hd.comp_hasFDerivAt p L.hasFDerivAt
  have hfderiv : fderiv ℝ (fun q : Fin 3 → ℝ => ((q 2) ^ 2)⁻¹) p =
      (-2 / (p 2) ^ 3) • L := hcomp_aux.fderiv
  rw [hzero0, hfderiv]
  simp [L]

/-- Eq. (1.7): exactness of the hyperbolic volume form, `μ = -(2 · (-K)^(3/2))⁻¹ · dω`.

Формула (1.7): точность формы объема: `μ = -(2 · (-K)^(3/2))⁻¹ · dω` на `ℝ³₊`. -/
theorem volumeDensity_eq_extDeriv {K : ℝ} (hK : K < 0)
    {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    volumeDensity K p =
      -(2 * Real.sqrt (-K) ^ 3)⁻¹ * extDeriv sabitovForm p (fun j => Pi.single j 1) := by
  rw [extDeriv_sabitovForm hp, volumeDensity]
  have hsq : Real.sqrt (-K) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hK))
  have hp0 : p 2 ≠ 0 := ne_of_gt hp
  field_simp [hsq, hp0]

end HyperbolicSchlafli

end
