/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
import HyperbolicSchlafli.Tetrahedron.StandardPosition

/-!
# HemisphereParams

Centers `(a_i, b_i)`, radii `R_i`, height functions `z_i(x, y) = √(R_i² - r_i²)` of the two
hemispherical faces `S₀, S₁`, the projection triangle `Ω = O A'₂ A'₃`, strict height bounds
(Lemma 2.2.1), and explicit identification of all four outward face normals in standard position.
-/

noncomputable section

open Set

namespace HyperbolicSchlafli

private lemma minkowskiMat_mul_self'' : minkowskiMat * minkowskiMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiMat, Matrix.mul_apply, Fin.sum_univ_four]

private lemma minkowskiInner_comm' (u v : Fin 4 → ℝ) :
    minkowskiInner u v = minkowskiInner v u := by
  unfold minkowskiInner; ring

private lemma minkowskiInner_smul_left' (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiInner (c • u) v = c * minkowskiInner u v := by
  simp only [minkowskiInner, Pi.smul_apply, smul_eq_mul]; ring

private lemma minkowskiInner_smul_right' (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiInner u (c • v) = c * minkowskiInner u v := by
  simp only [minkowskiInner, Pi.smul_apply, smul_eq_mul]; ring

private lemma minkowskiInner_eq_dotProduct'' (u v : Fin 4 → ℝ) :
    minkowskiInner u v = dotProduct u (minkowskiMat.mulVec v) := by
  simp only [minkowskiInner, dotProduct, Matrix.mulVec_diagonal, minkowskiMat, Fin.sum_univ_four]
  simp

/-- Единственность внешней единичной нормали грани тетраэдра: любая `H : HyperbolicPlane`,
проходящая через 3 вершины `m ≠ k` и имеющая строго отрицательное скалярное произведение
с вершиной `k`, совпадает с `oppFaceNormal T k`. -/
theorem oppFaceNormal_eq_of_plane {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (k : Fin 4) (H : HyperbolicPlane)
    (horth : ∀ m : Fin 4, m ≠ k → minkowskiInner H.normal (toHyperboloidFun (T m)) = 0)
    (hneg : minkowskiInner H.normal (toHyperboloidFun (T k)) < 0) :
    oppFaceNormal T k = H.normal := by
  set c := minkowskiInner H.normal (toHyperboloidFun (T k))
  let u : Fin 4 → ℝ := minkowskiMat.mulVec H.normal
  have hmul : (hyperboloidVertMat T).mulVec u = c • Pi.single k 1 := by
    ext m
    have hm : (hyperboloidVertMat T).mulVec u m =
        minkowskiInner H.normal (toHyperboloidFun (T m)) := by
      rw [minkowskiInner_comm', minkowskiInner_eq_dotProduct'']
      rfl
    rw [hm]
    by_cases hmk : m = k
    · subst hmk; simp [c]
    · simp [horth m hmk, hmk]
  have hunit : IsUnit (hyperboloidVertMat T).det :=
    isUnit_iff_ne_zero.mpr (hyperboloidVertMat_det_ne_zero hT)
  have hu : u = c • (fun r => (hyperboloidVertMat T)⁻¹ r k) := by
    calc u = ((hyperboloidVertMat T)⁻¹ * hyperboloidVertMat T).mulVec u := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = (hyperboloidVertMat T)⁻¹.mulVec ((hyperboloidVertMat T).mulVec u) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = c • (hyperboloidVertMat T)⁻¹.mulVec (Pi.single k 1) := by
          rw [hmul, Matrix.mulVec_smul]
      _ = c • (fun r => (hyperboloidVertMat T)⁻¹ r k) := by
          congr 1; ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hH : H.normal = c • rawOppNormal T k := by
    calc H.normal = (minkowskiMat * minkowskiMat).mulVec H.normal := by
          rw [minkowskiMat_mul_self'', Matrix.one_mulVec]
      _ = minkowskiMat.mulVec u := (Matrix.mulVec_mulVec _ _ _).symm
      _ = c • rawOppNormal T k := by rw [hu, Matrix.mulVec_smul]; rfl
  have hnorm := H.norm_eq
  rw [hH, minkowskiInner_smul_left', minkowskiInner_smul_right', ← mul_assoc, ← sq] at hnorm
  have hc_neg : c < 0 := hneg
  have hpos_raw : 0 < minkowskiInner (rawOppNormal T k) (rawOppNormal T k) := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_neg hc_neg
    nlinarith
  have hsq : (-c) ^ 2 = (minkowskiInner (rawOppNormal T k) (rawOppNormal T k))⁻¹ := by
    have hne : minkowskiInner (rawOppNormal T k) (rawOppNormal T k) ≠ 0 := ne_of_gt hpos_raw
    field_simp [hne]
    nlinarith
  have hc_eq : c = -(Real.sqrt (minkowskiInner (rawOppNormal T k) (rawOppNormal T k)))⁻¹ := by
    have h1 : -c = Real.sqrt (minkowskiInner (rawOppNormal T k) (rawOppNormal T k))⁻¹ := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ -c), hsq]
    rw [Real.sqrt_inv] at h1
    linarith
  rw [hH, hc_eq]
  rfl

private lemma hemisphere_minkowskiInner (a b R : ℝ) (hR : 0 < R)
    {p : Fin 3 → ℝ} (hp : p 2 ≠ 0) :
    minkowskiInner (HyperbolicPlane.hemisphere a b R hR).normal (toHyperboloidFun p) =
      ((p 0 - a) ^ 2 + (p 1 - b) ^ 2 + p 2 ^ 2 - R ^ 2) / (2 * R * p 2) := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  simp only [minkowskiInner, HyperbolicPlane.hemisphere,
    toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hp, hR0]
  ring

private lemma vertical_minkowskiInner (a b c : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    {p : Fin 3 → ℝ} (hp : p 2 ≠ 0) :
    minkowskiInner (HyperbolicPlane.vertical a b c hab).normal (toHyperboloidFun p) =
      (a * p 0 + b * p 1 + c) / p 2 := by
  simp only [minkowskiInner, HyperbolicPlane.vertical,
    toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hp]
  ring

namespace StdParams

/-- Координата a₀ центра верхней полусферы S₀. -/
def a0 (P : StdParams) : ℝ :=
  (P.x₂ ^ 2 + P.z₂ ^ 2 - 1) / (2 * P.x₂)

/-- Координата b₀ центра верхней полусферы S₀. -/
def b0 (P : StdParams) : ℝ :=
  (P.x₃ ^ 2 + P.y₃ ^ 2 + P.z₃ ^ 2 - 1) / (2 * P.y₃) -
    P.x₃ * (P.x₂ ^ 2 + P.z₂ ^ 2 - 1) / (2 * P.x₂ * P.y₃)

/-- Квадрат радиуса R₀² верхней полусферы S₀. -/
def R0Sq (P : StdParams) : ℝ :=
  P.a0 ^ 2 + P.b0 ^ 2 + 1

/-- Радиус R₀ > 0 верхней полусферы S₀. -/
def R0 (P : StdParams) : ℝ :=
  Real.sqrt P.R0Sq

theorem R0_pos (P : StdParams) : 0 < P.R0 := by
  apply Real.sqrt_pos.mpr
  unfold R0Sq
  positivity

theorem R0_sq (P : StdParams) : P.R0 ^ 2 = P.R0Sq :=
  Real.sq_sqrt (by unfold R0Sq; positivity)

/-- Координата a₁ центра нижней полусферы S₁. -/
def a1 (P : StdParams) : ℝ :=
  (P.x₂ ^ 2 + P.z₂ ^ 2 - P.q ^ 2) / (2 * P.x₂)

/-- Координата b₁ центра нижней полусферы S₁. -/
def b1 (P : StdParams) : ℝ :=
  (P.x₃ ^ 2 + P.y₃ ^ 2 + P.z₃ ^ 2 - P.q ^ 2) / (2 * P.y₃) -
    P.x₃ * (P.x₂ ^ 2 + P.z₂ ^ 2 - P.q ^ 2) / (2 * P.x₂ * P.y₃)

/-- Квадрат радиуса R₁² нижней полусферы S₁. -/
def R1Sq (P : StdParams) : ℝ :=
  P.a1 ^ 2 + P.b1 ^ 2 + P.q ^ 2

/-- Радиус R₁ > 0 нижней полусферы S₁. -/
def R1 (P : StdParams) : ℝ :=
  Real.sqrt P.R1Sq

theorem R1_pos (P : StdParams) : 0 < P.R1 := by
  apply Real.sqrt_pos.mpr
  unfold R1Sq
  have hq : 0 < P.q := P.hq0
  positivity

theorem R1_sq (P : StdParams) : P.R1 ^ 2 = P.R1Sq :=
  Real.sq_sqrt (by unfold R1Sq; have hq := P.hq0; positivity)

/-- Разность центров Δa = a₁ - a₀ = (1 - q²) / (2 x₂) > 0. -/
def deltaA (P : StdParams) : ℝ := P.a1 - P.a0

/-- Разность центров Δb = b₁ - b₀ = (x₂ - x₃)(1 - q²) / (2 x₂ y₃). -/
def deltaB (P : StdParams) : ℝ := P.b1 - P.b0

theorem deltaA_eq (P : StdParams) : P.deltaA = (1 - P.q ^ 2) / (2 * P.x₂) := by
  unfold deltaA a1 a0
  field_simp [ne_of_gt P.hx₂]
  ring

theorem deltaA_pos (P : StdParams) : 0 < P.deltaA := by
  rw [deltaA_eq]
  have hq : 0 < 1 - P.q ^ 2 := by nlinarith [P.hq0, P.hq1]
  have hx : 0 < P.x₂ := P.hx₂
  positivity

theorem deltaB_eq (P : StdParams) :
    P.deltaB = (P.x₂ - P.x₃) * (1 - P.q ^ 2) / (2 * P.x₂ * P.y₃) := by
  unfold deltaB b1 b0
  field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃]
  ring

/-- Подкоренное выражение D₀(x, y) = R₀² - (x - a₀)² - (y - b₀)² для верхней грани F₀. -/
def D0 (P : StdParams) (u : Fin 2 → ℝ) : ℝ :=
  P.R0Sq - ((u 0 - P.a0) ^ 2 + (u 1 - P.b0) ^ 2)

/-- Подкоренное выражение D₁(x, y) = R₁² - (x - a₁)² - (y - b₁)² для нижней грани F₁. -/
def D1 (P : StdParams) (u : Fin 2 → ℝ) : ℝ :=
  P.R1Sq - ((u 0 - P.a1) ^ 2 + (u 1 - P.b1) ^ 2)

/-- Функция высоты верхней полусферы z₀(x, y) = √D₀(x, y). -/
def z0 (P : StdParams) (u : Fin 2 → ℝ) : ℝ := Real.sqrt (P.D0 u)

/-- Функция высоты нижней полусферы z₁(x, y) = √D₁(x, y). -/
def z1 (P : StdParams) (u : Fin 2 → ℝ) : ℝ := Real.sqrt (P.D1 u)

/-- Замкнутый треугольник ортогональной проекции Ω = O A'₂ A'₃ на плоскости z = 0. -/
def omegaTriangle (P : StdParams) : Set (Fin 2 → ℝ) :=
  {u | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₁ + t₂ ≤ 1 ∧ u = ![t₁ * P.x₂ + t₂ * P.x₃, t₂ * P.y₃]}

private lemma D0_zero (P : StdParams) : P.D0 ![0, 0] = 1 := by
  unfold D0 R0Sq; simp

private lemma D0_v2 (P : StdParams) : P.D0 ![P.x₂, 0] = P.z₂ ^ 2 := by
  unfold D0 R0Sq a0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [ne_of_gt P.hx₂]
  ring

private lemma D0_v3 (P : StdParams) : P.D0 ![P.x₃, P.y₃] = P.z₃ ^ 2 := by
  unfold D0 R0Sq a0 b0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃]
  ring

private lemma D1_zero (P : StdParams) : P.D1 ![0, 0] = P.q ^ 2 := by
  unfold D1 R1Sq; simp

private lemma D1_v2 (P : StdParams) : P.D1 ![P.x₂, 0] = P.z₂ ^ 2 := by
  unfold D1 R1Sq a1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [ne_of_gt P.hx₂]
  ring

private lemma D1_v3 (P : StdParams) : P.D1 ![P.x₃, P.y₃] = P.z₃ ^ 2 := by
  unfold D1 R1Sq a1 b1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃]
  ring

private lemma quad_concave_ge_min (a b r2 x₂ x₃ y₃ t₁ t₂ : ℝ)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hsum : t₁ + t₂ ≤ 1) :
    let f := fun x y : ℝ => r2 - ((x - a) ^ 2 + (y - b) ^ 2)
    min (f 0 0) (min (f x₂ 0) (f x₃ y₃)) ≤ f (t₁ * x₂ + t₂ * x₃) (t₂ * y₃) := by
  intro f
  set t₀ := 1 - t₁ - t₂
  have ht₀ : 0 ≤ t₀ := by linarith
  have hdecomp :
      f (t₁ * x₂ + t₂ * x₃) (t₂ * y₃) =
        t₀ * f 0 0 + t₁ * f x₂ 0 + t₂ * f x₃ y₃ +
          t₀ * t₁ * x₂ ^ 2 + t₀ * t₂ * (x₃ ^ 2 + y₃ ^ 2) +
          t₁ * t₂ * ((x₂ - x₃) ^ 2 + y₃ ^ 2) := by
    simp only [f, t₀]
    ring
  have hexcess :
      0 ≤ t₀ * t₁ * x₂ ^ 2 + t₀ * t₂ * (x₃ ^ 2 + y₃ ^ 2) +
        t₁ * t₂ * ((x₂ - x₃) ^ 2 + y₃ ^ 2) := by
    positivity
  set m := min (f 0 0) (min (f x₂ 0) (f x₃ y₃))
  have hm0 : m ≤ f 0 0 := min_le_left _ _
  have hm1 : m ≤ f x₂ 0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm2 : m ≤ f x₃ y₃ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hconv : m ≤ t₀ * f 0 0 + t₁ * f x₂ 0 + t₂ * f x₃ y₃ := by
    have h1 : t₀ * m ≤ t₀ * f 0 0 := mul_le_mul_of_nonneg_left hm0 ht₀
    have h2 : t₁ * m ≤ t₁ * f x₂ 0 := mul_le_mul_of_nonneg_left hm1 ht₁
    have h3 : t₂ * m ≤ t₂ * f x₃ y₃ := mul_le_mul_of_nonneg_left hm2 ht₂
    have hsum1 : t₀ + t₁ + t₂ = 1 := by simp only [t₀]; ring
    nlinarith
  linarith

/-- Лемма 2.2.1 (часть 1, S₀): D₀(x, y) ≥ min(1, z₂², z₃²) > 0 на треугольнике Ω. -/
theorem D0_ge_min (P : StdParams) {u : Fin 2 → ℝ} (hu : u ∈ P.omegaTriangle) :
    min 1 (min (P.z₂ ^ 2) (P.z₃ ^ 2)) ≤ P.D0 u := by
  rcases hu with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
  have h := quad_concave_ge_min P.a0 P.b0 P.R0Sq P.x₂ P.x₃ P.y₃ t₁ t₂ ht₁ ht₂ hsum
  dsimp only at h
  have h0 : P.R0Sq - ((0 - P.a0) ^ 2 + (0 - P.b0) ^ 2) = 1 := P.D0_zero
  have h2 : P.R0Sq - ((P.x₂ - P.a0) ^ 2 + (0 - P.b0) ^ 2) = P.z₂ ^ 2 := P.D0_v2
  have h3 : P.R0Sq - ((P.x₃ - P.a0) ^ 2 + (P.y₃ - P.b0) ^ 2) = P.z₃ ^ 2 := P.D0_v3
  rw [h0, h2, h3] at h
  exact h

/-- Лемма 2.2.1 (часть 1, S₁): D₁(x, y) ≥ min(q², z₂², z₃²) > 0 на треугольнике Ω. -/
theorem D1_ge_min (P : StdParams) {u : Fin 2 → ℝ} (hu : u ∈ P.omegaTriangle) :
    min (P.q ^ 2) (min (P.z₂ ^ 2) (P.z₃ ^ 2)) ≤ P.D1 u := by
  rcases hu with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
  have h := quad_concave_ge_min P.a1 P.b1 P.R1Sq P.x₂ P.x₃ P.y₃ t₁ t₂ ht₁ ht₂ hsum
  dsimp only at h
  have h0 : P.R1Sq - ((0 - P.a1) ^ 2 + (0 - P.b1) ^ 2) = P.q ^ 2 := P.D1_zero
  have h2 : P.R1Sq - ((P.x₂ - P.a1) ^ 2 + (0 - P.b1) ^ 2) = P.z₂ ^ 2 := P.D1_v2
  have h3 : P.R1Sq - ((P.x₃ - P.a1) ^ 2 + (P.y₃ - P.b1) ^ 2) = P.z₃ ^ 2 := P.D1_v3
  rw [h0, h2, h3] at h
  exact h

theorem D0_pos_on_omega (P : StdParams) {u : Fin 2 → ℝ} (hu : u ∈ P.omegaTriangle) :
    0 < P.D0 u := by
  have hmin : 0 < min 1 (min (P.z₂ ^ 2) (P.z₃ ^ 2)) := by
    refine lt_min zero_lt_one (lt_min (sq_pos_of_pos P.hz₂) (sq_pos_of_pos P.hz₃))
  exact lt_of_lt_of_le hmin (P.D0_ge_min hu)

theorem D1_pos_on_omega (P : StdParams) {u : Fin 2 → ℝ} (hu : u ∈ P.omegaTriangle) :
    0 < P.D1 u := by
  have hmin : 0 < min (P.q ^ 2) (min (P.z₂ ^ 2) (P.z₃ ^ 2)) := by
    refine lt_min (sq_pos_of_pos P.hq0) (lt_min (sq_pos_of_pos P.hz₂) (sq_pos_of_pos P.hz₃))
  exact lt_of_lt_of_le hmin (P.D1_ge_min hu)

/-- Аффинная формула разности квадратов аппликат: D₀ - D₁ = (1 - q²) - 2Δa·x - 2Δb·y. -/
theorem D0_sub_D1_eq (P : StdParams) (u : Fin 2 → ℝ) :
    P.D0 u - P.D1 u = (1 - P.q ^ 2) - 2 * P.deltaA * u 0 - 2 * P.deltaB * u 1 := by
  unfold D0 D1 R0Sq R1Sq deltaA deltaB
  ring

theorem D0_sub_D1_bary (P : StdParams) (t₁ t₂ : ℝ) :
    P.D0 ![t₁ * P.x₂ + t₂ * P.x₃, t₂ * P.y₃] - P.D1 ![t₁ * P.x₂ + t₂ * P.x₃, t₂ * P.y₃] =
      (1 - P.q ^ 2) * (1 - t₁ - t₂) := by
  rw [D0_sub_D1_eq, deltaA_eq, deltaB_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃]
  ring

/-- Лемма 2.2.1 (часть 2): z₁(x, y) ≤ z₀(x, y) на всем замкнутом треугольнике Ω. -/
theorem z1_le_z0_on_omega (P : StdParams) {u : Fin 2 → ℝ} (hu : u ∈ P.omegaTriangle) :
    P.z1 u ≤ P.z0 u := by
  rcases hu with ⟨t₁, t₂, _, _, hsum, rfl⟩
  apply Real.sqrt_le_sqrt
  have hdiff := P.D0_sub_D1_bary t₁ t₂
  have hq : 0 < 1 - P.q ^ 2 := by nlinarith [P.hq0, P.hq1]
  have hnn : 0 ≤ (1 - P.q ^ 2) * (1 - t₁ - t₂) := mul_nonneg (le_of_lt hq) (by linarith)
  linarith

/-- Лемма 2.2.1 (строгое неравенство): z₁(x, y) < z₀(x, y) на Ω вне отрезка A'₂ A'₃. -/
theorem z1_lt_z0_of_lt_one (P : StdParams) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hsum : t₁ + t₂ < 1) :
    P.z1 ![t₁ * P.x₂ + t₂ * P.x₃, t₂ * P.y₃] < P.z0 ![t₁ * P.x₂ + t₂ * P.x₃, t₂ * P.y₃] := by
  have hu : ![t₁ * P.x₂ + t₂ * P.x₃, t₂ * P.y₃] ∈ P.omegaTriangle :=
    ⟨t₁, t₂, ht₁, ht₂, le_of_lt hsum, rfl⟩
  apply Real.sqrt_lt_sqrt (le_of_lt (P.D1_pos_on_omega hu))
  have hdiff := P.D0_sub_D1_bary t₁ t₂
  have hq : 0 < 1 - P.q ^ 2 := by nlinarith [P.hq0, P.hq1]
  have hpos : 0 < (1 - P.q ^ 2) * (1 - t₁ - t₂) := mul_pos hq (by linarith)
  linarith

/-- Длина проекции OA'₃: d₃ = √(x₃² + y₃²) > 0. -/
def d3 (P : StdParams) : ℝ :=
  Real.sqrt (P.x₃ ^ 2 + P.y₃ ^ 2)

theorem d3_pos (P : StdParams) : 0 < P.d3 := by
  apply Real.sqrt_pos.mpr
  have hy : 0 < P.y₃ := P.hy₃
  positivity

theorem d3_unit_sq (P : StdParams) :
    (-P.y₃ / P.d3) ^ 2 + (P.x₃ / P.d3) ^ 2 = 1 := by
  have hpos : 0 < P.x₃ ^ 2 + P.y₃ ^ 2 := by
    have hy : 0 < P.y₃ := P.hy₃
    positivity
  have hd : P.d3 ≠ 0 := ne_of_gt P.d3_pos
  have hsq : P.d3 ^ 2 = P.x₃ ^ 2 + P.y₃ ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  field_simp [hd]
  rw [hsq]
  ring

/-- Внешняя нормаль грани F₁ (противоположной A₀) задается полусферой S₁
с обращенной ориентацией. -/
theorem oppFaceNormal_std_0 (P : StdParams) :
    oppFaceNormal P.toTetra 0 =
      (HyperbolicPlane.hemisphere P.a1 P.b1 P.R1 P.R1_pos).neg.normal := by
  refine oppFaceNormal_eq_of_plane P.toTetra_mem_tetraSpace 0 _ ?_ ?_
  · intro m hm
    have hval (p : Fin 3 → ℝ) (hp : p 2 ≠ 0) :
        minkowskiInner (HyperbolicPlane.hemisphere P.a1 P.b1 P.R1 P.R1_pos).neg.normal
          (toHyperboloidFun p) = (P.D1 ![p 0, p 1] - p 2 ^ 2) / (2 * P.R1 * p 2) := by
      change minkowskiInner (-((HyperbolicPlane.hemisphere P.a1 P.b1 P.R1 P.R1_pos).normal))
        (toHyperboloidFun p) = _
      rw [show -(HyperbolicPlane.hemisphere P.a1 P.b1 P.R1 P.R1_pos).normal =
        (-1 : ℝ) • (HyperbolicPlane.hemisphere P.a1 P.b1 P.R1 P.R1_pos).normal by ext i; simp]
      rw [minkowskiInner_smul_left', hemisphere_minkowskiInner _ _ _ P.R1_pos hp, P.R1_sq]
      unfold D1; simp; ring
    fin_cases m
    · exact absurd rfl hm
    · rw [hval _ (ne_of_gt P.hq0)]
      change (P.D1 ![0, 0] - P.q ^ 2) / _ = 0
      rw [P.D1_zero, sub_self, zero_div]
    · rw [hval _ (ne_of_gt P.hz₂)]
      change (P.D1 ![P.x₂, 0] - P.z₂ ^ 2) / _ = 0
      rw [P.D1_v2, sub_self, zero_div]
    · rw [hval _ (ne_of_gt P.hz₃)]
      change (P.D1 ![P.x₃, P.y₃] - P.z₃ ^ 2) / _ = 0
      rw [P.D1_v3, sub_self, zero_div]
  · change minkowskiInner (-((HyperbolicPlane.hemisphere P.a1 P.b1 P.R1 P.R1_pos).normal))
      (toHyperboloidFun ![0, 0, 1]) < 0
    rw [show -(HyperbolicPlane.hemisphere P.a1 P.b1 P.R1 P.R1_pos).normal =
      (-1 : ℝ) • (HyperbolicPlane.hemisphere P.a1 P.b1 P.R1 P.R1_pos).normal by ext i; simp]
    rw [minkowskiInner_smul_left', hemisphere_minkowskiInner _ _ _ P.R1_pos (by simp), P.R1_sq]
    have hnum : (0 - P.a1) ^ 2 + (0 - P.b1) ^ 2 + 1 ^ 2 - P.R1Sq = 1 - P.q ^ 2 := by
      unfold R1Sq; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hnum, mul_one,
      neg_one_mul]
    have hpos : 0 < (1 - P.q ^ 2) / (2 * P.R1) :=
      div_pos (by nlinarith [P.hq0, P.hq1]) (mul_pos two_pos P.R1_pos)
    linarith

/-- Внешняя нормаль грани F₀ (противоположной A₁) задается полусферой S₀. -/
theorem oppFaceNormal_std_1 (P : StdParams) :
    oppFaceNormal P.toTetra 1 =
      (HyperbolicPlane.hemisphere P.a0 P.b0 P.R0 P.R0_pos).normal := by
  refine oppFaceNormal_eq_of_plane P.toTetra_mem_tetraSpace 1 _ ?_ ?_
  · intro m hm
    have hval (p : Fin 3 → ℝ) (hp : p 2 ≠ 0) :
        minkowskiInner (HyperbolicPlane.hemisphere P.a0 P.b0 P.R0 P.R0_pos).normal
          (toHyperboloidFun p) = (p 2 ^ 2 - P.D0 ![p 0, p 1]) / (2 * P.R0 * p 2) := by
      rw [hemisphere_minkowskiInner _ _ _ P.R0_pos hp, P.R0_sq]
      unfold D0; simp; ring
    fin_cases m
    · rw [hval _ (by simp [toTetra])]
      change (1 ^ 2 - P.D0 ![0, 0]) / _ = 0
      rw [P.D0_zero]; simp
    · exact absurd rfl hm
    · rw [hval _ (ne_of_gt P.hz₂)]
      change (P.z₂ ^ 2 - P.D0 ![P.x₂, 0]) / _ = 0
      rw [P.D0_v2, sub_self, zero_div]
    · rw [hval _ (ne_of_gt P.hz₃)]
      change (P.z₃ ^ 2 - P.D0 ![P.x₃, P.y₃]) / _ = 0
      rw [P.D0_v3, sub_self, zero_div]
  · rw [hemisphere_minkowskiInner _ _ _ P.R0_pos (ne_of_gt P.hq0), P.R0_sq]
    have hnum : (0 - P.a0) ^ 2 + (0 - P.b0) ^ 2 + P.q ^ 2 - P.R0Sq = P.q ^ 2 - 1 := by
      unfold R0Sq; ring
    simp only [toTetra, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hnum]
    exact div_neg_of_neg_of_pos (by nlinarith [P.hq0, P.hq1])
      (mul_pos (mul_pos two_pos P.R0_pos) P.hq0)

/-- Внешняя нормаль грани F₃ (противоположной A₂) задается вертикальной плоскостью y₃x - x₃y = 0. -/
theorem oppFaceNormal_std_2 (P : StdParams) :
    oppFaceNormal P.toTetra 2 =
      (HyperbolicPlane.vertical (-P.y₃ / P.d3) (P.x₃ / P.d3) 0 P.d3_unit_sq).normal := by
  refine oppFaceNormal_eq_of_plane P.toTetra_mem_tetraSpace 2 _ ?_ ?_
  · intro m hm
    fin_cases m
    · rw [vertical_minkowskiInner _ _ _ P.d3_unit_sq (by simp [toTetra])]
      simp [toTetra]
    · rw [vertical_minkowskiInner _ _ _ P.d3_unit_sq (ne_of_gt P.hq0)]
      simp [toTetra]
    · exact absurd rfl hm
    · rw [vertical_minkowskiInner _ _ _ P.d3_unit_sq (ne_of_gt P.hz₃)]
      change (-P.y₃ / P.d3 * P.x₃ + P.x₃ / P.d3 * P.y₃ + 0) / P.z₃ = 0
      ring
  · rw [vertical_minkowskiInner _ _ _ P.d3_unit_sq (ne_of_gt P.hz₂)]
    change (-P.y₃ / P.d3 * P.x₂ + P.x₃ / P.d3 * 0 + 0) / P.z₂ < 0
    have hnum : -P.y₃ / P.d3 * P.x₂ + P.x₃ / P.d3 * 0 + 0 < 0 := by
      have h1 : 0 < P.y₃ / P.d3 * P.x₂ := mul_pos (div_pos P.hy₃ P.d3_pos) P.hx₂
      have heq : -P.y₃ / P.d3 * P.x₂ + P.x₃ / P.d3 * 0 + 0 = -(P.y₃ / P.d3 * P.x₂) := by ring
      linarith
    exact div_neg_of_neg_of_pos hnum P.hz₂

/-- Внешняя нормаль грани F₂ (противоположной A₃) задается вертикальной плоскостью y = 0. -/
theorem oppFaceNormal_std_3 (P : StdParams) :
    oppFaceNormal P.toTetra 3 =
      (HyperbolicPlane.vertical 0 (-1) 0 (by norm_num)).normal := by
  refine oppFaceNormal_eq_of_plane P.toTetra_mem_tetraSpace 3 _ ?_ ?_
  · intro m hm
    fin_cases m
    · rw [vertical_minkowskiInner _ _ _ _ (by simp [toTetra])]; simp [toTetra]
    · rw [vertical_minkowskiInner _ _ _ _ (ne_of_gt P.hq0)]; simp [toTetra]
    · rw [vertical_minkowskiInner _ _ _ _ (ne_of_gt P.hz₂)]; simp [toTetra]
    · exact absurd rfl hm
  · rw [vertical_minkowskiInner _ _ _ _ (ne_of_gt P.hz₃)]
    simp only [toTetra, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      zero_add, add_zero, neg_one_mul]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr P.hy₃) P.hz₃

/-- Описание тетраэдра в стандартной позиции в виде цилиндрической области над Ω между z₁ и z₀. -/
theorem mem_tetraSet_std_iff (P : StdParams) (p : Fin 3 → ℝ) :
    p ∈ tetraSet P.toTetra ↔
      ![p 0, p 1] ∈ P.omegaTriangle ∧ P.z1 ![p 0, p 1] ≤ p 2 ∧ p 2 ≤ P.z0 ![p 0, p 1] := by
  have h0_eq (hp : p 2 ≠ 0) :
      minkowskiInner (oppFaceNormal P.toTetra 0) (toHyperboloidFun p) =
        (P.D1 ![p 0, p 1] - p 2 ^ 2) / (2 * P.R1 * p 2) := by
    rw [P.oppFaceNormal_std_0]
    change minkowskiInner (-((HyperbolicPlane.hemisphere P.a1 P.b1 P.R1 P.R1_pos).normal))
      (toHyperboloidFun p) = _
    rw [show -(HyperbolicPlane.hemisphere P.a1 P.b1 P.R1 P.R1_pos).normal =
      (-1 : ℝ) • (HyperbolicPlane.hemisphere P.a1 P.b1 P.R1 P.R1_pos).normal by ext i; simp]
    rw [minkowskiInner_smul_left', hemisphere_minkowskiInner _ _ _ P.R1_pos hp, P.R1_sq]
    unfold D1; simp; ring
  have h1_eq (hp : p 2 ≠ 0) :
      minkowskiInner (oppFaceNormal P.toTetra 1) (toHyperboloidFun p) =
        (p 2 ^ 2 - P.D0 ![p 0, p 1]) / (2 * P.R0 * p 2) := by
    rw [P.oppFaceNormal_std_1, hemisphere_minkowskiInner _ _ _ P.R0_pos hp, P.R0_sq]
    unfold D0; simp; ring
  have h2_eq (hp : p 2 ≠ 0) :
      minkowskiInner (oppFaceNormal P.toTetra 2) (toHyperboloidFun p) =
        (P.x₃ * p 1 - P.y₃ * p 0) / (P.d3 * p 2) := by
    rw [P.oppFaceNormal_std_2, vertical_minkowskiInner _ _ _ P.d3_unit_sq hp]
    field_simp [ne_of_gt P.d3_pos, hp]
    ring
  have h3_eq (hp : p 2 ≠ 0) :
      minkowskiInner (oppFaceNormal P.toTetra 3) (toHyperboloidFun p) = -p 1 / p 2 := by
    rw [P.oppFaceNormal_std_3, vertical_minkowskiInner _ _ _ _ hp]
    ring
  constructor
  · rintro ⟨hp, hall⟩
    have hpz : 0 < p 2 := hp
    have hp0 : p 2 ≠ 0 := ne_of_gt hpz
    have hc0 : P.D1 ![p 0, p 1] ≤ p 2 ^ 2 := by
      have h := hall 0
      rw [h0_eq hp0, div_nonpos_iff] at h
      have hden : 0 < 2 * P.R1 * p 2 := mul_pos (mul_pos two_pos P.R1_pos) hpz
      rcases h with ⟨hnum, _⟩ | ⟨_, hle⟩ <;> linarith
    have hc1 : p 2 ^ 2 ≤ P.D0 ![p 0, p 1] := by
      have h := hall 1
      rw [h1_eq hp0, div_nonpos_iff] at h
      have hden : 0 < 2 * P.R0 * p 2 := mul_pos (mul_pos two_pos P.R0_pos) hpz
      rcases h with ⟨hnum, _⟩ | ⟨_, hle⟩ <;> linarith
    have hc2 : P.x₃ * p 1 ≤ P.y₃ * p 0 := by
      have h := hall 2
      rw [h2_eq hp0, div_nonpos_iff] at h
      have hden : 0 < P.d3 * p 2 := mul_pos P.d3_pos hpz
      rcases h with ⟨hnum, _⟩ | ⟨_, hle⟩ <;> linarith
    have hc3 : 0 ≤ p 1 := by
      have h := hall 3
      rw [h3_eq hp0, div_nonpos_iff] at h
      rcases h with ⟨_, hle⟩ | ⟨hnum, _⟩ <;> linarith
    let t₂ : ℝ := p 1 / P.y₃
    let t₁ : ℝ := (P.y₃ * p 0 - P.x₃ * p 1) / (P.x₂ * P.y₃)
    have hu_eq : ![p 0, p 1] = ![t₁ * P.x₂ + t₂ * P.x₃, t₂ * P.y₃] := by
      ext i
      fin_cases i
      · change p 0 = t₁ * P.x₂ + t₂ * P.x₃
        dsimp only [t₁, t₂]
        field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃]; ring
      · change p 1 = t₂ * P.y₃
        dsimp only [t₂]
        field_simp [ne_of_gt P.hy₃]
    have ht₂ : 0 ≤ t₂ := div_nonneg hc3 (le_of_lt P.hy₃)
    have ht₁ : 0 ≤ t₁ := div_nonneg (by linarith) (le_of_lt (mul_pos P.hx₂ P.hy₃))
    have hsum : t₁ + t₂ ≤ 1 := by
      have hdiff : 0 ≤ P.D0 ![p 0, p 1] - P.D1 ![p 0, p 1] := by linarith
      rw [hu_eq, P.D0_sub_D1_bary] at hdiff
      have hq : 0 < 1 - P.q ^ 2 := by nlinarith [P.hq0, P.hq1]
      have h1 : 0 ≤ 1 - t₁ - t₂ := nonneg_of_mul_nonneg_right hdiff hq
      linarith
    have homega : ![p 0, p 1] ∈ P.omegaTriangle := ⟨t₁, t₂, ht₁, ht₂, hsum, hu_eq⟩
    refine ⟨homega, ?_, ?_⟩
    · unfold z1
      rw [Real.sqrt_le_left (le_of_lt hpz)]
      exact hc0
    · unfold z0
      rw [Real.le_sqrt (le_of_lt hpz) (le_of_lt (P.D0_pos_on_omega homega))]
      exact hc1
  · rintro ⟨homega, hz1, hz0⟩
    have hD1_pos : 0 < P.D1 ![p 0, p 1] := P.D1_pos_on_omega homega
    have hD0_pos : 0 < P.D0 ![p 0, p 1] := P.D0_pos_on_omega homega
    have hz1_pos : 0 < P.z1 ![p 0, p 1] := Real.sqrt_pos.mpr hD1_pos
    have hp : p ∈ upperHalfSpace := lt_of_lt_of_le hz1_pos hz1
    have hpz : 0 < p 2 := hp
    have hp0 : p 2 ≠ 0 := ne_of_gt hpz
    refine ⟨hp, fun k => ?_⟩
    rcases homega with ⟨t₁, t₂, ht₁, ht₂, _, hu_eq⟩
    have hp0_eq : p 0 = t₁ * P.x₂ + t₂ * P.x₃ := by
      simpa using congrFun hu_eq 0
    have hp1_eq : p 1 = t₂ * P.y₃ := by
      simpa using congrFun hu_eq 1
    fin_cases k
    · change minkowskiInner (oppFaceNormal P.toTetra 0) (toHyperboloidFun p) ≤ 0
      rw [h0_eq hp0]
      have hsq : P.D1 ![p 0, p 1] ≤ p 2 ^ 2 := by
        rw [← Real.sq_sqrt (le_of_lt hD1_pos)]
        exact pow_le_pow_left₀ (le_of_lt hz1_pos) hz1 2
      exact div_nonpos_of_nonpos_of_nonneg (by linarith)
        (le_of_lt (mul_pos (mul_pos two_pos P.R1_pos) hpz))
    · change minkowskiInner (oppFaceNormal P.toTetra 1) (toHyperboloidFun p) ≤ 0
      rw [h1_eq hp0]
      have hsq : p 2 ^ 2 ≤ P.D0 ![p 0, p 1] := by
        rw [← Real.sq_sqrt (le_of_lt hD0_pos)]
        exact pow_le_pow_left₀ (le_of_lt hpz) hz0 2
      exact div_nonpos_of_nonpos_of_nonneg (by linarith)
        (le_of_lt (mul_pos (mul_pos two_pos P.R0_pos) hpz))
    · change minkowskiInner (oppFaceNormal P.toTetra 2) (toHyperboloidFun p) ≤ 0
      rw [h2_eq hp0]
      have hnum : P.x₃ * p 1 - P.y₃ * p 0 = -(t₁ * P.x₂ * P.y₃) := by
        rw [hp0_eq, hp1_eq]; ring
      rw [hnum]
      exact div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [mul_nonneg ht₁ (le_of_lt (mul_pos P.hx₂ P.hy₃))])
        (le_of_lt (mul_pos P.d3_pos hpz))
    · change minkowskiInner (oppFaceNormal P.toTetra 3) (toHyperboloidFun p) ≤ 0
      rw [h3_eq hp0]
      exact div_nonpos_of_nonpos_of_nonneg
        (by rw [hp1_eq]; nlinarith [mul_nonneg ht₂ (le_of_lt P.hy₃)])
        (le_of_lt hpz)

end StdParams

end HyperbolicSchlafli

end
