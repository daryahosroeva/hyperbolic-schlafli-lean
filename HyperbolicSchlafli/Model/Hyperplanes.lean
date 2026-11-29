/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Model.KleinModel
public import HyperbolicSchlafli.Model.HyperboloidModel
public import HyperbolicSchlafli.Model.UpperHalfSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Hyperplanes

Oriented hyperbolic planes in `ℍ³` represented by unit spacelike normals in `𝔼^{3,1}`,
vertical half-planes and hemispheres in `ℝ³₊`, affine planes in `𝕂³`, and dihedral angles.
-/

@[expose] public section

noncomputable section

open Set

namespace HyperbolicSchlafli

/-- Section 1.1: oriented hyperbolic plane given by a unit spacelike outward normal in `𝔼^{3,1}`.

Раздел 1.1: ориентированная гиперболическая плоскость, заданная внешней нормалью в `𝔼^{3,1}`. -/
structure HyperbolicPlane where
  normal : Fin 4 → ℝ
  norm_eq : minkowskiInner normal normal = 1

namespace HyperbolicPlane

/-- Плоскость с противоположной ориентацией (противоположным полупространством). -/
def neg (H : HyperbolicPlane) : HyperbolicPlane where
  normal := -H.normal
  norm_eq := by
    calc minkowskiInner (-H.normal) (-H.normal)
      _ = minkowskiInner H.normal H.normal := by
          simp only [minkowskiInner, Pi.neg_apply]
          ring
      _ = 1 := H.norm_eq

/-- Множество точек плоскости H в модели Пуанкаре. -/
def planeSet (H : HyperbolicPlane) : Set H3 :=
  {p | minkowskiInner H.normal (toHyperboloid p).1 = 0}

/-- Замкнутое полупространство H⁻ = {p ∈ ℍ³ | ⟨e, Ψ(p)⟩ ≤ 0}. -/
def halfSpace (H : HyperbolicPlane) : Set H3 :=
  {p | minkowskiInner H.normal (toHyperboloid p).1 ≤ 0}

/-- Вертикальная полуплоскость ax + by + c = 0 с единичной внешней нормалью (a, b, 0). -/
def vertical (a b c : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : HyperbolicPlane where
  normal := ![-c, a, b, -c]
  norm_eq := by
    simp only [minkowskiInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith

/-- Полусфера (x - a)² + (y - b)² + z² = R² (R > 0) с внешней нормалью от центра. -/
def hemisphere (a b R : ℝ) (hR : 0 < R) : HyperbolicPlane where
  normal := ![(R ^ 2 - a ^ 2 - b ^ 2 - 1) / (2 * R), -a / R, -b / R,
    (R ^ 2 - a ^ 2 - b ^ 2 + 1) / (2 * R)]
  norm_eq := by
    have hR0 : R ≠ 0 := ne_of_gt hR
    simp only [minkowskiInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hR0]
    ring

end HyperbolicPlane

/-- Section 1.1: characterization of a vertical half-plane in Poincaré coordinates.

Раздел 1.1: принадлежность вертикальной полуплоскости в координатах Пуанкаре. -/
theorem mem_vertical_iff (a b c : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (p : H3) :
    p ∈ (HyperbolicPlane.vertical a b c hab).planeSet ↔ a * p.x + b * p.y + c = 0 := by
  have hz : p.1 2 ≠ 0 := ne_of_gt p.2
  have hval : minkowskiInner (HyperbolicPlane.vertical a b c hab).normal (toHyperboloid p).1 =
      (a * p.x + b * p.y + c) / p.1 2 := by
    simp only [minkowskiInner, HyperbolicPlane.vertical, toHyperboloid, H3.x, H3.y,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hz]
    ring
  change minkowskiInner (HyperbolicPlane.vertical a b c hab).normal (toHyperboloid p).1 = 0 ↔ _
  rw [hval, div_eq_zero_iff]
  simp [hz]

/-- Section 1.1: characterization of a Euclidean hemisphere in Poincaré coordinates.

Раздел 1.1: принадлежность полусфере в координатах Пуанкаре. -/
theorem mem_hemisphere_iff (a b R : ℝ) (hR : 0 < R) (p : H3) :
    p ∈ (HyperbolicPlane.hemisphere a b R hR).planeSet ↔
      (p.x - a) ^ 2 + (p.y - b) ^ 2 + p.z ^ 2 = R ^ 2 := by
  have hz : p.1 2 ≠ 0 := ne_of_gt p.2
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hval : minkowskiInner (HyperbolicPlane.hemisphere a b R hR).normal (toHyperboloid p).1 =
      ((p.x - a) ^ 2 + (p.y - b) ^ 2 + p.z ^ 2 - R ^ 2) / (2 * R * p.1 2) := by
    simp only [minkowskiInner, HyperbolicPlane.hemisphere, toHyperboloid, H3.x, H3.y, H3.z,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hz, hR0]
    ring
  change minkowskiInner (HyperbolicPlane.hemisphere a b R hR).normal (toHyperboloid p).1 = 0 ↔ _
  rw [hval, div_eq_zero_iff]
  have hden : 2 * R * p.1 2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hR0) hz
  simp [hden, sub_eq_zero]

/-- Definition 1.3.1, Eqs. (1.3)–(1.4): interior dihedral angle `θ = arccos(-⟨e₁, e₂⟩)`.

Определение 1.3.1, формулы (1.3)–(1.4): внутренний двугранный угол `θ = arccos(-⟨e₁, e₂⟩)`. -/
def dihedralAngle (H₁ H₂ : HyperbolicPlane) : ℝ :=
  Real.arccos (-minkowskiInner H₁.normal H₂.normal)

/-- Eq. (1.4): cosine of the dihedral angle between a hemisphere and a vertical plane.

Формула (1.4): косинус двугранного угла между полусферой и вертикальной плоскостью. -/
theorem cos_dihedralAngle_hemisphere_vertical (a b R : ℝ) (hR : 0 < R)
    (u v c : ℝ) (huv : u ^ 2 + v ^ 2 = 1) :
    -minkowskiInner (HyperbolicPlane.hemisphere a b R hR).normal
        (HyperbolicPlane.vertical u v c huv).normal =
      (u * a + v * b + c) / R := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  simp only [minkowskiInner, HyperbolicPlane.hemisphere, HyperbolicPlane.vertical,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hR0]
  ring

/-- Eq. (1.4): cosine of the dihedral angle between two oppositely oriented hemispheres.

Формула (1.4): косинус двугранного угла между двумя противоположно ориентированными
полусферами. -/
theorem cos_dihedralAngle_hemispheres (a₀ b₀ R₀ a₁ b₁ R₁ : ℝ)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) :
    -minkowskiInner (HyperbolicPlane.hemisphere a₀ b₀ R₀ hR₀).normal
        (HyperbolicPlane.hemisphere a₁ b₁ R₁ hR₁).neg.normal =
      (R₀ ^ 2 + R₁ ^ 2 - ((a₁ - a₀) ^ 2 + (b₁ - b₀) ^ 2)) / (2 * R₀ * R₁) := by
  have h0 : R₀ ≠ 0 := ne_of_gt hR₀
  have h1 : R₁ ≠ 0 := ne_of_gt hR₁
  simp only [minkowskiInner, HyperbolicPlane.hemisphere, HyperbolicPlane.neg, Pi.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [h0, h1]
  ring

/-- Remark 1.2.1: in the Klein ball `𝕂³`, a hyperbolic plane is an affine Euclidean plane.

Замечание 1.2.1: в модели Клейна гиперболическая плоскость высекается аффинной плоскостью. -/
theorem mem_planeSet_iff_klein (H : HyperbolicPlane) (p : H3) :
    p ∈ H.planeSet ↔
      -H.normal 0 + H.normal 1 * (toKlein p).1 0 + H.normal 2 * (toKlein p).1 1 +
        H.normal 3 * (toKlein p).1 2 = 0 := by
  have hv0 : 0 < (toHyperboloid p).1 0 := (toHyperboloid p).2.2
  have hz : p.1 2 ≠ 0 := ne_of_gt p.2
  have hs : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + 1 ≠ 0 := by positivity
  have hrel : minkowskiInner H.normal (toHyperboloid p).1 =
      (toHyperboloid p).1 0 *
        (-H.normal 0 + H.normal 1 * (toKlein p).1 0 + H.normal 2 * (toKlein p).1 1 +
          H.normal 3 * (toKlein p).1 2) := by
    simp only [minkowskiInner, toHyperboloid, toKlein,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      toKleinFun_zero, toKleinFun_one, toKleinFun_two]
    field_simp [hz, hs]
  change minkowskiInner H.normal (toHyperboloid p).1 = 0 ↔ _
  rw [hrel, mul_eq_zero]
  simp [ne_of_gt hv0]

end HyperbolicSchlafli

end
