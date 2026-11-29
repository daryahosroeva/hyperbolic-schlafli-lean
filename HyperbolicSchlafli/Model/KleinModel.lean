/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Model.HyperboloidModel
public import HyperbolicSchlafli.Model.UpperHalfSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# KleinModel

Projective Klein ball model `𝕂³ = {u ∈ ℝ³ | ‖u‖² < 1}` and explicit smooth diffeomorphisms
`Φ : ℝ³₊ ≃ 𝕂³`, used for tangent space bases (Chapter 2) and convex polyhedra (Chapter 3).
-/

@[expose] public section

noncomputable section

open Set

namespace HyperbolicSchlafli

/-- Remark 1.2.1: open unit ball `𝕂³ ⊂ ℝ³` of the projective Klein model.

Замечание 1.2.1: открытый единичный шар проективной модели Клейна `𝕂³ ⊂ ℝ³`. -/
def kleinBall : Set (Fin 3 → ℝ) :=
  {u | u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 < 1}

/-- Remark 1.2.1: the Klein ball `𝕂³` is open in `ℝ³`.

Замечание 1.2.1: открытость шара Клейна `𝕂³` в `ℝ³`. -/
theorem isOpen_kleinBall : IsOpen kleinBall :=
  isOpen_lt
    ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add
      ((continuous_apply 2).pow 2))
    continuous_const

/-- Точка пространства ℍ³ в проективной модели Клейна. -/
abbrev Klein3 :=
  {u : Fin 3 → ℝ // u ∈ kleinBall}

/-- Remark 1.2.1: diffeomorphism `Φ : ℝ³₊ → 𝕂³` from the Poincaré to the Klein model.

Замечание 1.2.1: проекция из модели Пуанкаре в модель Клейна `Φ : ℝ³₊ → 𝕂³`. -/
def toKleinFun (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let s := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1
  ![2 * p 0 / s, 2 * p 1 / s, (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - 1) / s]

/-- Remark 1.2.1: inverse diffeomorphism `Φ⁻¹ : 𝕂³ → ℝ³₊` from the Klein to the Poincaré model.

Замечание 1.2.1: обратное отображение из модели Клейна в модель Пуанкаре `Φ⁻¹ : 𝕂³ → ℝ³₊`. -/
def ofKleinFun (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 0 / (1 - u 2), u 1 / (1 - u 2),
    Real.sqrt (1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) / (1 - u 2)]

@[simp] theorem toKleinFun_zero (p : Fin 3 → ℝ) :
    toKleinFun p 0 = 2 * p 0 / (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1) := rfl
@[simp] theorem toKleinFun_one (p : Fin 3 → ℝ) :
    toKleinFun p 1 = 2 * p 1 / (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1) := rfl
@[simp] theorem toKleinFun_two (p : Fin 3 → ℝ) :
    toKleinFun p 2 = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - 1) / (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1) := rfl

@[simp] theorem ofKleinFun_zero (u : Fin 3 → ℝ) :
    ofKleinFun u 0 = u 0 / (1 - u 2) := rfl
@[simp] theorem ofKleinFun_one (u : Fin 3 → ℝ) :
    ofKleinFun u 1 = u 1 / (1 - u 2) := rfl
@[simp] theorem ofKleinFun_two (u : Fin 3 → ℝ) :
    ofKleinFun u 2 = Real.sqrt (1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) / (1 - u 2) := rfl

/-- Для любой точки шара Клейна 𝕂³ выполнено 1 - u₂ > 0. -/
theorem one_sub_last_pos_of_mem_kleinBall {u : Fin 3 → ℝ} (hu : u ∈ kleinBall) :
    0 < 1 - u 2 := by
  have h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 < 1 := hu
  have hlt : u 2 ^ 2 < 1 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  nlinarith

/-- Образ ℝ³₊ при отображении Φ лежит в открытом шаре 𝕂³. -/
theorem toKleinFun_mem {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    toKleinFun p ∈ kleinBall := by
  change toKleinFun p 0 ^ 2 + toKleinFun p 1 ^ 2 + toKleinFun p 2 ^ 2 < 1
  simp only [toKleinFun_zero, toKleinFun_one, toKleinFun_two]
  set s := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1
  have hs : 0 < s := by positivity
  have hdiff : 1 - ((2 * p 0 / s) ^ 2 + (2 * p 1 / s) ^ 2 +
      ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - 1) / s) ^ 2) = 4 * p 2 ^ 2 / s ^ 2 := by
    field_simp [ne_of_gt hs]
    ring
  have hpos : 0 < 4 * p 2 ^ 2 / s ^ 2 := by
    have hz : 0 < p 2 := hp
    positivity
  linarith

/-- Образ 𝕂³ при отображении Φ⁻¹ лежит в верхнем полупространстве ℝ³₊. -/
theorem ofKleinFun_mem {u : Fin 3 → ℝ} (hu : u ∈ kleinBall) :
    ofKleinFun u ∈ upperHalfSpace := by
  change 0 < ofKleinFun u 2
  rw [ofKleinFun_two]
  have hd : 0 < 1 - u 2 := one_sub_last_pos_of_mem_kleinBall hu
  have hr : 0 < 1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := sub_pos.mpr hu
  positivity

/-- Биекция Φ : H3 → Klein3. -/
def toKlein (p : H3) : Klein3 :=
  ⟨toKleinFun p.1, toKleinFun_mem p.2⟩

/-- Обратная биекция Φ⁻¹ : Klein3 → H3. -/
def ofKlein (u : Klein3) : H3 :=
  ⟨ofKleinFun u.1, ofKleinFun_mem u.2⟩

/-- Remark 1.2.1: left inverse identity `Φ⁻¹(Φ(p)) = p` on `ℝ³₊`.

Замечание 1.2.1: левое обращение `Φ⁻¹(Φ(p)) = p`. -/
theorem ofKlein_toKlein (p : H3) : ofKlein (toKlein p) = p := by
  set s := p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + 1
  have hs : 0 < s := by positivity
  have hz : 0 < p.1 2 := p.2
  ext i
  fin_cases i
  · change ofKleinFun (toKleinFun p.1) 0 = p.1 0
    simp only [ofKleinFun_zero, toKleinFun_zero, toKleinFun_two]
    field_simp [ne_of_gt hs]
    ring
  · change ofKleinFun (toKleinFun p.1) 1 = p.1 1
    simp only [ofKleinFun_one, toKleinFun_one, toKleinFun_two]
    field_simp [ne_of_gt hs]
    ring
  · change ofKleinFun (toKleinFun p.1) 2 = p.1 2
    simp only [ofKleinFun_two, toKleinFun_zero, toKleinFun_one, toKleinFun_two]
    have hrad : 1 - ((2 * p.1 0 / s) ^ 2 + (2 * p.1 1 / s) ^ 2 +
        ((p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 - 1) / s) ^ 2) = (2 * p.1 2 / s) ^ 2 := by
      field_simp [ne_of_gt hs]
      ring
    rw [hrad, Real.sqrt_sq (by positivity)]
    field_simp [ne_of_gt hs]
    ring

/-- Remark 1.2.1: right inverse identity `Φ(Φ⁻¹(u)) = u` on `𝕂³`.

Замечание 1.2.1: правое обращение `Φ(Φ⁻¹(u)) = u`. -/
theorem toKlein_ofKlein (u : Klein3) : toKlein (ofKlein u) = u := by
  have hd : 0 < 1 - u.1 2 := one_sub_last_pos_of_mem_kleinBall u.2
  have hr : 0 ≤ 1 - (u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2) := le_of_lt (sub_pos.mpr u.2)
  have hsq : Real.sqrt (1 - (u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2)) ^ 2 =
      1 - (u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2) := Real.sq_sqrt hr
  have hsum_eq :
      ofKleinFun u.1 0 ^ 2 + ofKleinFun u.1 1 ^ 2 + ofKleinFun u.1 2 ^ 2 =
        (1 + u.1 2) / (1 - u.1 2) := by
    simp only [ofKleinFun_zero, ofKleinFun_one, ofKleinFun_two, div_pow, hsq]
    field_simp [ne_of_gt hd]
    ring
  ext i
  fin_cases i
  · change toKleinFun (ofKleinFun u.1) 0 = u.1 0
    rw [toKleinFun_zero, hsum_eq, ofKleinFun_zero]
    field_simp [ne_of_gt hd]
    ring
  · change toKleinFun (ofKleinFun u.1) 1 = u.1 1
    rw [toKleinFun_one, hsum_eq, ofKleinFun_one]
    field_simp [ne_of_gt hd]
    ring
  · change toKleinFun (ofKleinFun u.1) 2 = u.1 2
    rw [toKleinFun_two, hsum_eq]
    field_simp [ne_of_gt hd]
    ring

/-- Remark 1.2.1: smoothness (`C^∞`) of the diffeomorphism `Φ : ℝ³₊ → 𝕂³`.

Замечание 1.2.1: гладкость диффеоморфизма `Φ : ℝ³₊ → 𝕂³`. -/
theorem toKleinFun_contDiffOn : ContDiffOn ℝ ⊤ toKleinFun upperHalfSpace := by
  have hc (k : Fin 3) : ContDiffOn ℝ ⊤ (fun p : Fin 3 → ℝ => p k) upperHalfSpace :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (i := k)).contDiffOn
  have hsum : ContDiffOn ℝ ⊤ (fun p : Fin 3 → ℝ => p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) upperHalfSpace :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)
  have hden : ContDiffOn ℝ ⊤ (fun p : Fin 3 → ℝ => p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1)
      upperHalfSpace :=
    hsum.add contDiffOn_const
  have hne : ∀ p ∈ upperHalfSpace, p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1 ≠ 0 := fun p _ => by
    positivity
  refine contDiffOn_pi.mpr fun i => ?_
  fin_cases i
  · exact (contDiffOn_const.mul (hc 0)).div hden hne
  · exact (contDiffOn_const.mul (hc 1)).div hden hne
  · exact (hsum.sub contDiffOn_const).div hden hne

/-- Remark 1.2.1: smoothness (`C^∞`) of the inverse diffeomorphism `Φ⁻¹ : 𝕂³ → ℝ³₊`.

Замечание 1.2.1: гладкость обратного диффеоморфизма `Φ⁻¹ : 𝕂³ → ℝ³₊`. -/
theorem ofKleinFun_contDiffOn : ContDiffOn ℝ ⊤ ofKleinFun kleinBall := by
  have hc (k : Fin 3) : ContDiffOn ℝ ⊤ (fun u : Fin 3 → ℝ => u k) kleinBall :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (i := k)).contDiffOn
  have hden : ContDiffOn ℝ ⊤ (fun u : Fin 3 → ℝ => 1 - u 2) kleinBall :=
    contDiffOn_const.sub (hc 2)
  have hden_ne : ∀ u ∈ kleinBall, 1 - u 2 ≠ 0 := fun u hu =>
    ne_of_gt (one_sub_last_pos_of_mem_kleinBall hu)
  have hrad : ContDiffOn ℝ ⊤
      (fun u : Fin 3 → ℝ => 1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) kleinBall :=
    contDiffOn_const.sub ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2))
  have hrad_ne : ∀ u ∈ kleinBall, 1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) ≠ 0 := fun u hu =>
    ne_of_gt (sub_pos.mpr hu)
  refine contDiffOn_pi.mpr fun i => ?_
  fin_cases i
  · exact (hc 0).div hden hden_ne
  · exact (hc 1).div hden hden_ne
  · exact (hrad.sqrt hrad_ne).div hden hden_ne

end HyperbolicSchlafli

end
