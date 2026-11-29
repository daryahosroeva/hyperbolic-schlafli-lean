/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
import HyperbolicSchlafli.Model.UpperHalfSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic

/-!
# HyperboloidModel

Minkowski space `𝔼^{3,1}` (with 0-indexed timelike coordinate `v 0`), upper sheet
of the hyperboloid `ℋ³`, explicit bijection `Ψ : ℝ³₊ ≃ ℋ³`, and closed-form hyperbolic distance.
-/

noncomputable section

open Set

namespace HyperbolicSchlafli

/-- Диагональная матрица метрики Минковского J = diag(-1, 1, 1, 1). -/
def minkowskiMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-- Псевдоевклидово скалярное произведение в 𝔼^{3,1}: ⟨u, v⟩ = -u₀v₀ + u₁v₁ + u₂v₂ + u₃v₃. -/
def minkowskiInner (u v : Fin 4 → ℝ) : ℝ :=
  -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

/-- Верхняя полость гиперболоида ℋ³ = {v ∈ 𝔼^{3,1} | ⟨v, v⟩ = -1, v₀ > 0}. -/
def hyperboloidSet : Set (Fin 4 → ℝ) :=
  {v | minkowskiInner v v = -1 ∧ 0 < v 0}

/-- Точка в векторной модели гиперболоида ℋ³. -/
abbrev Hyperboloid3 :=
  {v : Fin 4 → ℝ // v ∈ hyperboloidSet}

/-- Явное отображение Ψ : ℝ³₊ → 𝔼^{3,1} из модели Пуанкаре в модель гиперболоида. -/
def toHyperboloidFun (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1) / (2 * p 2),
    p 0 / p 2,
    p 1 / p 2,
    (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - 1) / (2 * p 2)]

/-- Обратное отображение Ψ⁻¹ : ℋ³ → ℝ³₊. -/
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

/-- Левое обращение: Ψ⁻¹(Ψ(p)) = p. -/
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

/-- Правое обращение: Ψ(Ψ⁻¹(v)) = v. -/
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

/-- Ареакосинус arch(x) = ln(x + √(x² - 1)) для x ≥ 1. -/
def arcosh (x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (x ^ 2 - 1))

/-- Тождество ch(arch(x)) = x при x ≥ 1. -/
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

/-- Тождество arch(ch(t)) = t при t ≥ 0. -/
theorem arcosh_cosh {t : ℝ} (ht : 0 ≤ t) : arcosh (Real.cosh t) = t := by
  unfold arcosh
  have hsq : Real.cosh t ^ 2 - 1 = Real.sinh t ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq t]
  have hsinh : 0 ≤ Real.sinh t := by
    rw [Real.sinh_eq]
    have hle : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [hsq, Real.sqrt_sq hsinh, Real.cosh_add_sinh, Real.log_exp]

/-- Гиперболическое расстояние в нормировке кривизны K = -1. -/
def hypDist (p q : H3) : ℝ :=
  arcosh (-minkowskiInner (toHyperboloid p).1 (toHyperboloid q).1)

/-- Гиперболическое расстояние в метрике кривизны K < 0. -/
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

/-- Формула гиперболического косинуса расстояния: ch(d(p, q)) = -⟨Ψ(p), Ψ(q)⟩. -/
theorem cosh_hypDist (p q : H3) :
    Real.cosh (hypDist p q) = -minkowskiInner (toHyperboloid p).1 (toHyperboloid q).1 := by
  rw [hypDist, cosh_arcosh]
  rw [neg_minkowskiInner_toHyperboloid]
  have hp : 0 < p.z := p.z_pos
  have hq : 0 < q.z := q.z_pos
  have hnonneg : 0 ≤ ((p.x - q.x) ^ 2 + (p.y - q.y) ^ 2 + (p.z - q.z) ^ 2) / (2 * p.z * q.z) := by
    positivity
  linarith

/-- Расстояние вдоль вертикальной геодезической в ℝ³₊: l = ln(z₂ / z₁) / √(-K). -/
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
