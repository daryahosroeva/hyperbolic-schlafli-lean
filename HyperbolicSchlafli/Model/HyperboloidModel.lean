/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.MathlibAux
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic

/-!
# HyperboloidModel

Minkowski space `𝔼^{3,1}` (with 0-indexed timelike coordinate `v 0`), upper sheet
of the hyperboloid `ℋ³`, explicit bijection `Ψ : ℝ³₊ ≃ ℋ³`, and closed-form hyperbolic distance.
-/

@[expose] public section

noncomputable section

open Set

namespace HyperbolicSchlafli

/-- Section 4.1: diagonal Minkowski metric matrix `J = diag(-1, 1, 1, 1)` on `𝔼^{3,1}`.

Раздел 4.1: диагональная матрица метрики Минковского `J = diag(-1, 1, 1, 1)`. -/
def minkowskiMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-- Section 4.1: Minkowski inner product `⟨u, v⟩ = -u₀v₀ + u₁v₁ + u₂v₂ + u₃v₃` on `𝔼^{3,1}`.

Раздел 4.1: псевдоевклидово скалярное произведение в `𝔼^{3,1}`. -/
def minkowskiInner (u v : Fin 4 → ℝ) : ℝ :=
  -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

/-- Section 4.1: upper sheet of the hyperboloid `ℋ³ = {v ∈ 𝔼^{3,1} | ⟨v, v⟩ = -1, v₀ > 0}`.

Раздел 4.1: верхняя полость гиперболоида `ℋ³ = {v ∈ 𝔼^{3,1} | ⟨v, v⟩ = -1, v₀ > 0}`. -/
def hyperboloidSet : Set (Fin 4 → ℝ) :=
  {v | minkowskiInner v v = -1 ∧ 0 < v 0}

/-! ### Алгебраические свойства скалярного произведения Минковского -/

lemma minkowskiMat_transpose : minkowskiMat.transpose = minkowskiMat := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma minkowskiMat_mul_self : minkowskiMat * minkowskiMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiMat, Matrix.mul_apply, Fin.sum_univ_four]

lemma minkowskiMat_det : minkowskiMat.det = -1 := by
  simp [minkowskiMat, Matrix.det_diagonal, Fin.prod_univ_four]

lemma minkowskiInner_comm (u v : Fin 4 → ℝ) :
    minkowskiInner u v = minkowskiInner v u := by
  unfold minkowskiInner; ring

lemma minkowskiInner_add_left (u v w : Fin 4 → ℝ) :
    minkowskiInner (u + v) w = minkowskiInner u w + minkowskiInner v w := by
  simp only [minkowskiInner, Pi.add_apply]; ring

lemma minkowskiInner_add_right (u v w : Fin 4 → ℝ) :
    minkowskiInner u (v + w) = minkowskiInner u v + minkowskiInner u w := by
  simp only [minkowskiInner, Pi.add_apply]; ring

lemma minkowskiInner_neg_left (u v : Fin 4 → ℝ) :
    minkowskiInner (-u) v = -minkowskiInner u v := by
  simp only [minkowskiInner, Pi.neg_apply]; ring

lemma minkowskiInner_neg_right (u v : Fin 4 → ℝ) :
    minkowskiInner u (-v) = -minkowskiInner u v := by
  simp only [minkowskiInner, Pi.neg_apply]; ring

lemma minkowskiInner_smul_left (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiInner (c • u) v = c * minkowskiInner u v := by
  simp only [minkowskiInner, Pi.smul_apply, smul_eq_mul]; ring

lemma minkowskiInner_smul_right (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiInner u (c • v) = c * minkowskiInner u v := by
  simp only [minkowskiInner, Pi.smul_apply, smul_eq_mul]; ring

lemma minkowskiInner_eq_dotProduct (u v : Fin 4 → ℝ) :
    minkowskiInner u v = dotProduct u (minkowskiMat.mulVec v) := by
  simp only [minkowskiInner, dotProduct, Matrix.mulVec_diagonal, minkowskiMat, Fin.sum_univ_four]
  simp

/-- Точка в векторной модели гиперболоида ℋ³. -/
abbrev Hyperboloid3 :=
  {v : Fin 4 → ℝ // v ∈ hyperboloidSet}

/-- Section 4.1: explicit bijection `Ψ : ℝ³₊ → ℋ³` from the Poincaré to the hyperboloid model.

Раздел 4.1: явное отображение `Ψ : ℝ³₊ → ℋ³` из модели Пуанкаре в модель гиперболоида. -/
def toHyperboloidFun (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1) / (2 * p 2),
    p 0 / p 2,
    p 1 / p 2,
    (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - 1) / (2 * p 2)]

/-- Section 4.1: inverse map `Ψ⁻¹ : ℋ³ → ℝ³₊` from the hyperboloid to the Poincaré model.

Раздел 4.1: обратное отображение `Ψ⁻¹ : ℋ³ → ℝ³₊`. -/
def ofHyperboloidFun (v : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![v 1 / (v 0 - v 3), v 2 / (v 0 - v 3), 1 / (v 0 - v 3)]

@[simp] theorem toHyperboloidFun_zero (p : Fin 3 → ℝ) :
    toHyperboloidFun p 0 = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1) / (2 * p 2) := rfl
@[simp] theorem toHyperboloidFun_one (p : Fin 3 → ℝ) :
    toHyperboloidFun p 1 = p 0 / p 2 := rfl
@[simp] theorem toHyperboloidFun_two (p : Fin 3 → ℝ) :
    toHyperboloidFun p 2 = p 1 / p 2 := rfl
@[simp] theorem toHyperboloidFun_three (p : Fin 3 → ℝ) :
    toHyperboloidFun p 3 = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - 1) / (2 * p 2) := rfl

@[simp] theorem ofHyperboloidFun_zero (v : Fin 4 → ℝ) :
    ofHyperboloidFun v 0 = v 1 / (v 0 - v 3) := rfl
@[simp] theorem ofHyperboloidFun_one (v : Fin 4 → ℝ) :
    ofHyperboloidFun v 1 = v 2 / (v 0 - v 3) := rfl
@[simp] theorem ofHyperboloidFun_two (v : Fin 4 → ℝ) :
    ofHyperboloidFun v 2 = 1 / (v 0 - v 3) := rfl

/-- Для любой точки верхней полости гиперболоида ℋ³ выполнено v₀ - v₃ > 0. -/
theorem sub_pos_of_mem_hyperboloid {v : Fin 4 → ℝ} (hv : v ∈ hyperboloidSet) :
    0 < v 0 - v 3 := by
  have h1 : v 0 ^ 2 - v 3 ^ 2 = 1 + v 1 ^ 2 + v 2 ^ 2 := by
    have h := hv.1
    unfold minkowskiInner at h
    linarith
  have hprod : 0 < (v 0 - v 3) * (v 0 + v 3) := by
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  by_contra hle
  push Not at hle
  have hpos : 0 < v 0 + v 3 := by linarith [hv.2]
  nlinarith

/-- Отображение Ψ переводит ℝ³₊ в верхнюю полость гиперболоида ℋ³. -/
theorem toHyperboloidFun_mem {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    toHyperboloidFun p ∈ hyperboloidSet := by
  have hz : p 2 ≠ 0 := ne_of_gt hp
  constructor
  · simp only [minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
      toHyperboloidFun_two, toHyperboloidFun_three]
    field_simp [hz]
    ring
  · rw [toHyperboloidFun_zero]
    have hpos : 0 < p 2 := hp
    positivity

/-- Отображение Ψ⁻¹ переводит верхнюю полость гиперболоида ℋ³ в ℝ³₊. -/
theorem ofHyperboloidFun_mem {v : Fin 4 → ℝ} (hv : v ∈ hyperboloidSet) :
    ofHyperboloidFun v ∈ upperHalfSpace := by
  change 0 < ofHyperboloidFun v 2
  rw [ofHyperboloidFun_two]
  have hsub := sub_pos_of_mem_hyperboloid hv
  positivity

/-- Биекция Ψ : H3 → Hyperboloid3. -/
def toHyperboloid (p : H3) : Hyperboloid3 :=
  ⟨toHyperboloidFun p.1, toHyperboloidFun_mem p.2⟩

/-- Обратная биекция Ψ⁻¹ : Hyperboloid3 → H3. -/
def ofHyperboloid (v : Hyperboloid3) : H3 :=
  ⟨ofHyperboloidFun v.1, ofHyperboloidFun_mem v.2⟩

/-- Section 4.1: left inverse identity `Ψ⁻¹(Ψ(p)) = p` on `ℝ³₊`.

Раздел 4.1: левое обращение `Ψ⁻¹(Ψ(p)) = p` на `ℝ³₊`. -/
theorem ofHyperboloid_toHyperboloid (p : H3) : ofHyperboloid (toHyperboloid p) = p := by
  have hz : p.1 2 ≠ 0 := ne_of_gt p.2
  ext i
  fin_cases i
  · change ofHyperboloidFun (toHyperboloidFun p.1) 0 = p.1 0
    simp only [ofHyperboloidFun_zero, toHyperboloidFun_zero, toHyperboloidFun_one,
      toHyperboloidFun_three]
    field_simp [hz]
    ring
  · change ofHyperboloidFun (toHyperboloidFun p.1) 1 = p.1 1
    simp only [ofHyperboloidFun_one, toHyperboloidFun_zero, toHyperboloidFun_two,
      toHyperboloidFun_three]
    field_simp [hz]
    ring
  · change ofHyperboloidFun (toHyperboloidFun p.1) 2 = p.1 2
    simp only [ofHyperboloidFun_two, toHyperboloidFun_zero, toHyperboloidFun_three]
    field_simp [hz]
    ring

/-- Section 4.1: right inverse identity `Ψ(Ψ⁻¹(v)) = v` on `ℋ³`.

Раздел 4.1: правое обращение `Ψ(Ψ⁻¹(v)) = v` на `ℋ³`. -/
theorem toHyperboloid_ofHyperboloid (v : Hyperboloid3) : toHyperboloid (ofHyperboloid v) = v := by
  have hsub : v.1 0 - v.1 3 ≠ 0 := ne_of_gt (sub_pos_of_mem_hyperboloid v.2)
  have hsq : v.1 1 ^ 2 + v.1 2 ^ 2 = v.1 0 ^ 2 - v.1 3 ^ 2 - 1 := by
    have h := v.2.1
    unfold minkowskiInner at h
    linarith
  ext i
  fin_cases i
  · change toHyperboloidFun (ofHyperboloidFun v.1) 0 = v.1 0
    simp only [toHyperboloidFun_zero, ofHyperboloidFun_zero, ofHyperboloidFun_one,
      ofHyperboloidFun_two]
    field_simp [hsub]
    linear_combination hsq
  · change toHyperboloidFun (ofHyperboloidFun v.1) 1 = v.1 1
    simp only [toHyperboloidFun_one, ofHyperboloidFun_zero, ofHyperboloidFun_two]
    field_simp [hsub]
  · change toHyperboloidFun (ofHyperboloidFun v.1) 2 = v.1 2
    simp only [toHyperboloidFun_two, ofHyperboloidFun_one, ofHyperboloidFun_two]
    field_simp [hsub]
  · change toHyperboloidFun (ofHyperboloidFun v.1) 3 = v.1 3
    simp only [toHyperboloidFun_three, ofHyperboloidFun_zero, ofHyperboloidFun_one,
      ofHyperboloidFun_two]
    field_simp [hsub]
    linear_combination hsq

/-- Гиперболическое расстояние в нормировке кривизны K = -1. -/
def hypDist (p q : H3) : ℝ :=
  arcosh (-minkowskiInner (toHyperboloid p).1 (toHyperboloid q).1)

/-- Section 1.1: hyperbolic distance `d_K(p, q)` in the metric of curvature `K < 0`.

Раздел 1.1: гиперболическое расстояние `d_K(p, q)` в метрике кривизны `K < 0`. -/
def hypDistK (K : ℝ) (p q : H3) : ℝ :=
  hypDist p q / Real.sqrt (-K)

/-- Явная формула скалярного произведения в координатах Пуанкаре. -/
theorem neg_minkowskiInner_toHyperboloid (p q : H3) :
    -minkowskiInner (toHyperboloid p).1 (toHyperboloid q).1 =
      1 + ((p.x - q.x) ^ 2 + (p.y - q.y) ^ 2 + (p.z - q.z) ^ 2) / (2 * p.z * q.z) := by
  have hp : p.1 2 ≠ 0 := ne_of_gt p.2
  have hq : q.1 2 ≠ 0 := ne_of_gt q.2
  simp only [toHyperboloid, H3.x, H3.y, H3.z, minkowskiInner,
    toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three]
  field_simp [hp, hq]
  ring

/-- Section 4.1: hyperbolic cosine of distance, `cosh(d(p, q)) = -⟨Ψ(p), Ψ(q)⟩`.

Раздел 4.1: формула гиперболического косинуса расстояния `ch(d(p, q)) = -⟨Ψ(p), Ψ(q)⟩`. -/
theorem cosh_hypDist (p q : H3) :
    Real.cosh (hypDist p q) = -minkowskiInner (toHyperboloid p).1 (toHyperboloid q).1 := by
  rw [hypDist, cosh_arcosh]
  rw [neg_minkowskiInner_toHyperboloid]
  have hp : 0 < p.z := p.z_pos
  have hq : 0 < q.z := q.z_pos
  have hnonneg : 0 ≤ ((p.x - q.x) ^ 2 + (p.y - q.y) ^ 2 + (p.z - q.z) ^ 2) / (2 * p.z * q.z) := by
    positivity
  linarith

/-- Section 1.1: distance along a vertical geodesic in `ℝ³₊`, `l = ln(z₂ / z₁) / √(-K)`.

Раздел 1.1: расстояние вдоль вертикальной геодезической в `ℝ³₊`: `l = ln(z₂/z₁) / √(-K)`. -/
theorem hypDistK_vertical {K : ℝ} (_hK : K < 0)
    (x y z₁ z₂ : ℝ) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hle : z₁ ≤ z₂) :
    hypDistK K (H3.mk' x y z₁ hz₁) (H3.mk' x y z₂ hz₂) =
      Real.log (z₂ / z₁) / Real.sqrt (-K) := by
  unfold hypDistK hypDist
  congr 1
  rw [neg_minkowskiInner_toHyperboloid]
  have hge : 1 ≤ z₂ / z₁ := (one_le_div hz₁).mpr hle
  have hlog_nonneg : 0 ≤ Real.log (z₂ / z₁) := Real.log_nonneg hge
  have hcosh : Real.cosh (Real.log (z₂ / z₁)) =
      1 + (((H3.mk' x y z₁ hz₁).x - (H3.mk' x y z₂ hz₂).x) ^ 2 +
           ((H3.mk' x y z₁ hz₁).y - (H3.mk' x y z₂ hz₂).y) ^ 2 +
           ((H3.mk' x y z₁ hz₁).z - (H3.mk' x y z₂ hz₂).z) ^ 2) /
          (2 * (H3.mk' x y z₁ hz₁).z * (H3.mk' x y z₂ hz₂).z) := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (div_pos hz₂ hz₁)]
    change (z₂ / z₁ + (z₂ / z₁)⁻¹) / 2 =
      1 + ((x - x) ^ 2 + (y - y) ^ 2 + (z₁ - z₂) ^ 2) / (2 * z₁ * z₂)
    field_simp [ne_of_gt hz₁, ne_of_gt hz₂]
    ring
  rw [← hcosh, arcosh_cosh hlog_nonneg]

end HyperbolicSchlafli

end
