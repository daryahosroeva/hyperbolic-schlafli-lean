/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.MathlibAux
public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.Model.HyperboloidModel
public import HyperbolicSchlafli.Model.Isometries
public import HyperbolicSchlafli.Tetrahedron.Space
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# GramMatrix

Gram matrix `G(T)` of a compact hyperbolic tetrahedron (Eq. (4.1.1)), cofactor/adjugate
matrix `H = adjugate G`, Cauchy–Schwarz bound `|⟨e_i, e_j⟩| ≤ 1` on `p^⊥`, and curvature
scaling relations for edge lengths and volume (Eq. (4.1.2)).
-/

@[expose] public section

noncomputable section

set_option linter.style.longLine false

open Finset Set MeasureTheory

namespace HyperbolicSchlafli

/-! ### Угловая матрица Грама `G(A, B, C, D, E, F)` -/

/-- Eq. (4.1): angular Gram matrix `G(A, B, C, D, E, F)` of a hyperbolic tetrahedron.

Формула (4.1): угловая матрица Грама `G(A, B, C, D, E, F)` гиперболического тетраэдра. -/
def angleGramMatrix (A B C D E F : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1, -Real.cos A, -Real.cos B, -Real.cos F],
      ![-Real.cos A, 1, -Real.cos C, -Real.cos E],
      ![-Real.cos B, -Real.cos C, 1, -Real.cos D],
      ![-Real.cos F, -Real.cos E, -Real.cos D, 1]]

lemma angleGramMatrix_transpose (A B C D E F : ℝ) :
    (angleGramMatrix A B C D E F).transpose = angleGramMatrix A B C D E F := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma angleGramMatrix_diag (A B C D E F : ℝ) (i : Fin 4) :
    angleGramMatrix A B C D E F i i = 1 := by
  fin_cases i <;> rfl

/-! ### Геометрическая матрица Грама тетраэдра `T ∈ 𝒰` -/

/-- Section 4.1: geometric Gram matrix `G(T)_{ij} = ⟨e_i, e_j⟩` of outward unit face normals.

Раздел 4.1: геометрическая матрица Грама `G(T)_{ij} = ⟨e_i, e_j⟩` внешних нормалей граней. -/
def tetraGramMatrix (T : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => minkowskiInner (oppFaceNormal T i) (oppFaceNormal T j)

lemma tetraGramMatrix_apply (T : Fin 4 → Fin 3 → ℝ) (i j : Fin 4) :
    tetraGramMatrix T i j = minkowskiInner (oppFaceNormal T i) (oppFaceNormal T j) := rfl

lemma tetraGramMatrix_transpose (T : Fin 4 → Fin 3 → ℝ) :
    (tetraGramMatrix T).transpose = tetraGramMatrix T := by
  ext i j
  exact minkowskiInner_comm _ _

lemma tetraGramMatrix_diag {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) (i : Fin 4) :
    tetraGramMatrix T i i = 1 :=
  oppFaceNormal_norm_eq hT i

/-- Section 4.1: cofactor/adjugate matrix `H = ⟨c_{ij}⟩` of a symmetric matrix.

Раздел 4.1: присоединенная матрица алгебраических дополнений `H = ⟨c_{ij}⟩`. -/
abbrev cofactorMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M.adjugate

lemma cofactorMat_transpose_of_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.transpose = M) :
    (cofactorMat M).transpose = cofactorMat M := by
  unfold cofactorMat
  rw [Matrix.adjugate_transpose, hM]

/-! ### Неравенство Коши–Буняковского на ортогональном дополнении `p^⊥` в `𝔼^{3,1}` -/

/-- На ортогональном дополнении к времениподобному вектору `p` (`⟨p, p⟩ = -1`)
квадратичная форма Минковского неотрицательна. -/
lemma minkowskiInner_self_nonneg_of_orth_hyperboloid {p w : Fin 4 → ℝ}
    (hp : minkowskiInner p p = -1) (horth : minkowskiInner w p = 0) :
    0 ≤ minkowskiInner w w := by
  unfold minkowskiInner at hp horth ⊢
  have hdot : p 0 * w 0 = p 1 * w 1 + p 2 * w 2 + p 3 * w 3 := by linarith
  have hcs : (p 1 * w 1 + p 2 * w 2 + p 3 * w 3) ^ 2 ≤
      (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := by
    nlinarith [sq_nonneg (p 1 * w 2 - p 2 * w 1), sq_nonneg (p 1 * w 3 - p 3 * w 1),
      sq_nonneg (p 2 * w 3 - p 3 * w 2)]
  have hp_sq : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = p 0 ^ 2 - 1 := by linarith
  have hp0_sq : 1 ≤ p 0 ^ 2 := by
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  have hwnn : 0 ≤ w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by positivity
  have hmul : p 0 ^ 2 * w 0 ^ 2 ≤ p 0 ^ 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := by
    calc p 0 ^ 2 * w 0 ^ 2 = (p 0 * w 0) ^ 2 := by ring
      _ = (p 1 * w 1 + p 2 * w 2 + p 3 * w 3) ^ 2 := by rw [hdot]
      _ ≤ (p 0 ^ 2 - 1) * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := by rwa [hp_sq] at hcs
      _ ≤ p 0 ^ 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := by nlinarith
  have hle : w 0 ^ 2 ≤ w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by nlinarith
  linarith

/-- Для любых двух различных граней невырожденного тетраэдра `T ∈ 𝒰` скалярное произведение
внешних единичных нормалей лежит в `[-1, 1]`. -/
lemma oppFaceNormal_inner_bounds {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {i j : Fin 4} (hij : i ≠ j) :
    -1 ≤ minkowskiInner (oppFaceNormal T i) (oppFaceNormal T j) ∧
    minkowskiInner (oppFaceNormal T i) (oppFaceNormal T j) ≤ 1 := by
  have hk_ex : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  rcases hk_ex with ⟨k, hki, hkj⟩
  set p := toHyperboloidFun (T k)
  have hp : minkowskiInner p p = -1 := (toHyperboloidFun_mem (hT.1 k)).1
  have hi_p : minkowskiInner (oppFaceNormal T i) p = 0 := oppFaceNormal_inner_vertex hT hki
  have hj_p : minkowskiInner (oppFaceNormal T j) p = 0 := oppFaceNormal_inner_vertex hT hkj
  have hi_n : minkowskiInner (oppFaceNormal T i) (oppFaceNormal T i) = 1 :=
    oppFaceNormal_norm_eq hT i
  have hj_n : minkowskiInner (oppFaceNormal T j) (oppFaceNormal T j) = 1 :=
    oppFaceNormal_norm_eq hT j
  have hplus_orth : minkowskiInner (oppFaceNormal T i + oppFaceNormal T j) p = 0 := by
    rw [minkowskiInner_add_left, hi_p, hj_p, add_zero]
  have hminus_orth : minkowskiInner (oppFaceNormal T i - oppFaceNormal T j) p = 0 := by
    rw [sub_eq_add_neg, minkowskiInner_add_left, minkowskiInner_neg_left, hi_p, hj_p]; ring
  have hplus := minkowskiInner_self_nonneg_of_orth_hyperboloid hp hplus_orth
  have hminus := minkowskiInner_self_nonneg_of_orth_hyperboloid hp hminus_orth
  have hexp_p : minkowskiInner (oppFaceNormal T i + oppFaceNormal T j)
      (oppFaceNormal T i + oppFaceNormal T j) =
      2 + 2 * minkowskiInner (oppFaceNormal T i) (oppFaceNormal T j) := by
    rw [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
      hi_n, hj_n, minkowskiInner_comm (oppFaceNormal T j)]
    ring
  have hexp_m : minkowskiInner (oppFaceNormal T i - oppFaceNormal T j)
      (oppFaceNormal T i - oppFaceNormal T j) =
      2 - 2 * minkowskiInner (oppFaceNormal T i) (oppFaceNormal T j) := by
    calc minkowskiInner (oppFaceNormal T i - oppFaceNormal T j) (oppFaceNormal T i - oppFaceNormal T j)
      _ = minkowskiInner (oppFaceNormal T i + -oppFaceNormal T j) (oppFaceNormal T i + -oppFaceNormal T j) := by rfl
      _ = minkowskiInner (oppFaceNormal T i) (oppFaceNormal T i) +
          minkowskiInner (oppFaceNormal T i) (-oppFaceNormal T j) +
          minkowskiInner (-oppFaceNormal T j) (oppFaceNormal T i) +
          minkowskiInner (-oppFaceNormal T j) (-oppFaceNormal T j) := by
          rw [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right]; ring
      _ = 1 - minkowskiInner (oppFaceNormal T i) (oppFaceNormal T j) -
          minkowskiInner (oppFaceNormal T j) (oppFaceNormal T i) + 1 := by
          rw [hi_n, minkowskiInner_neg_right, minkowskiInner_neg_left, minkowskiInner_neg_left,
              minkowskiInner_neg_right, neg_neg, hj_n]
          ring
      _ = 2 - 2 * minkowskiInner (oppFaceNormal T i) (oppFaceNormal T j) := by
          rw [minkowskiInner_comm (oppFaceNormal T j)]
          ring
  rw [hexp_p] at hplus
  rw [hexp_m] at hminus
  exact ⟨by linarith, by linarith⟩

/-- Связь внедиагонального элемента матрицы Грама с двугранным углом при ребре `(a, b)`. -/
lemma tetraGramMatrix_eq_neg_cos_edgeDihedralAngle {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {a b : Fin 4} (hab : a ≠ b) :
    tetraGramMatrix T (otherVerts a b).1 (otherVerts a b).2 =
      -Real.cos (edgeDihedralAngle a b T) := by
  unfold tetraGramMatrix edgeDihedralAngle
  simp only [Matrix.of_apply]
  have hb := oppFaceNormal_inner_bounds hT (otherVerts_ne hab)
  rw [Real.cos_arccos (by linarith [hb.2]) (by linarith [hb.1]), neg_neg]

/-- Eq. (4.1): identification of the geometric Gram matrix `G(T)` with `angleGramMatrix`.

Формула (4.1): совпадение геометрической матрицы Грама `G(T)` с угловой матрицей Грама. -/
theorem tetraGramMatrix_eq_angleGramMatrix {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    tetraGramMatrix T =
      angleGramMatrix
        (edgeDihedralAngle 2 3 T) (edgeDihedralAngle 1 3 T) (edgeDihedralAngle 0 3 T)
        (edgeDihedralAngle 0 1 T) (edgeDihedralAngle 0 2 T) (edgeDihedralAngle 1 2 T) := by
  have hdiag (i : Fin 4) : tetraGramMatrix T i i = 1 := tetraGramMatrix_diag hT i
  have h01 : tetraGramMatrix T 0 1 = -Real.cos (edgeDihedralAngle 2 3 T) :=
    tetraGramMatrix_eq_neg_cos_edgeDihedralAngle hT (a := 2) (b := 3) (by decide)
  have h02 : tetraGramMatrix T 0 2 = -Real.cos (edgeDihedralAngle 1 3 T) :=
    tetraGramMatrix_eq_neg_cos_edgeDihedralAngle hT (a := 1) (b := 3) (by decide)
  have h12 : tetraGramMatrix T 1 2 = -Real.cos (edgeDihedralAngle 0 3 T) :=
    tetraGramMatrix_eq_neg_cos_edgeDihedralAngle hT (a := 0) (b := 3) (by decide)
  have h23 : tetraGramMatrix T 2 3 = -Real.cos (edgeDihedralAngle 0 1 T) :=
    tetraGramMatrix_eq_neg_cos_edgeDihedralAngle hT (a := 0) (b := 1) (by decide)
  have h13 : tetraGramMatrix T 1 3 = -Real.cos (edgeDihedralAngle 0 2 T) :=
    tetraGramMatrix_eq_neg_cos_edgeDihedralAngle hT (a := 0) (b := 2) (by decide)
  have h03 : tetraGramMatrix T 0 3 = -Real.cos (edgeDihedralAngle 1 2 T) :=
    tetraGramMatrix_eq_neg_cos_edgeDihedralAngle hT (a := 1) (b := 2) (by decide)
  have hsym (i j : Fin 4) : tetraGramMatrix T j i = tetraGramMatrix T i j :=
    minkowskiInner_comm _ _
  ext i j
  fin_cases i <;> fin_cases j
  · exact hdiag 0
  · exact h01
  · exact h02
  · exact h03
  · exact (hsym 0 1).trans h01
  · exact hdiag 1
  · exact h12
  · exact h13
  · exact (hsym 0 2).trans h02
  · exact (hsym 1 2).trans h12
  · exact hdiag 2
  · exact h23
  · exact (hsym 0 3).trans h03
  · exact (hsym 1 3).trans h13
  · exact (hsym 2 3).trans h23
  · exact hdiag 3

/-! ### Масштабирование по кривизне `K < 0` (формула (4.1.2)) -/

/-- Eq. (4.2): curvature scaling for edge lengths, `l_{ij}(K) · √(-K) = l_{ij}(-1)`.

Формула (4.2): масштабирование длин ребер по кривизне: `l_{ij}(K) · √(-K) = l_{ij}(-1)`. -/
theorem edgeLength_mul_sqrt_neg_K {K : ℝ} (hK : K < 0) (i j : Fin 4) (T : Fin 4 → Fin 3 → ℝ) :
    edgeLength K i j T * Real.sqrt (-K) = edgeLength (-1) i j T := by
  have hsq : Real.sqrt (-K) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hK))
  unfold edgeLength
  rw [div_mul_cancel₀ _ hsq]
  norm_num

/-- Eq. (4.2): curvature scaling for hyperbolic volume, `(-K)^{3/2} · V_K(T) = V_{-1}(T)`.

Формула (4.2): масштабирование объема по кривизне: `(-K)^{3/2} · V_K(T) = V_{-1}(T)`. -/
theorem tetraVolume_mul_pow_sqrt_neg_K {K : ℝ} (hK : K < 0) (T : Fin 4 → Fin 3 → ℝ) :
    Real.sqrt (-K) ^ 3 * tetraVolume K T = tetraVolume (-1) T := by
  have hsq : Real.sqrt (-K) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hK))
  unfold tetraVolume hypVolume
  rw [← integral_const_mul]
  congr 1
  funext p
  unfold volumeDensity
  have h1 : Real.sqrt (-(-1 : ℝ)) = 1 := by norm_num
  rw [h1, one_pow, one_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hsq), one_mul]

end HyperbolicSchlafli

end
