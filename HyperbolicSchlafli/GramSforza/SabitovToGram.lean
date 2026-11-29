/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.MathlibAux
public import HyperbolicSchlafli.Tetrahedron.StandardPosition
public import HyperbolicSchlafli.GramSforza.GramMatrix
public import HyperbolicSchlafli.GramSforza.JacobiIdentity
public import HyperbolicSchlafli.GramSforza.GramHyperboloid

import HyperbolicSchlafli.Model.UpperHalfSpace
import HyperbolicSchlafli.Model.HyperboloidModel
import HyperbolicSchlafli.Model.Hyperplanes
import HyperbolicSchlafli.Model.Isometries
import HyperbolicSchlafli.Tetrahedron.Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SabitovToGram

Explicit algebraic dictionary between Sabitov's standard-position coordinates (`StdParams`)
and the Gram matrix formalism:
- vertex identification `(V₁, V₂, V₃, V₄) = (A₂, A₃, A₀, A₁)` (Eq. (4.2.1));
- Proposition 4.2.1: all six dihedral cosines in terms of `(a₀, b₀, R₀, a₁, b₁, R₁)`
  (Eqs. (4.2.2)–(4.2.3));
- explicit expression of the deformation parameter `q` via cofactors `c₃₄, c₃₃, c₄₄` and `Δ = det G`
  (Eqs. (4.2.5)–(4.2.6)).
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace HyperbolicSchlafli

/-! ### Критерий единственности внешней нормали грани тетраэдра -/

/-- Внешняя единичная нормаль `oppFaceNormal T k` однозначно определяется нормировкой `⟨n, n⟩ = 1`,
ортогональностью трем вершинам `T i` (`i ≠ k`) и строгой отрицательностью на `T k`. -/
lemma oppFaceNormal_eq_of_props {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (k : Fin 4) {n : Fin 4 → ℝ}
    (hnorm : minkowskiInner n n = 1)
    (horth : ∀ i : Fin 4, i ≠ k → minkowskiInner n (toHyperboloidFun (T i)) = 0)
    (hneg : minkowskiInner n (toHyperboloidFun (T k)) < 0) :
    oppFaceNormal T k = n := by
  set e := oppFaceNormal T k
  set de := minkowskiInner e (toHyperboloidFun (T k))
  set dn := minkowskiInner n (toHyperboloidFun (T k))
  have hde : de < 0 := oppFaceNormal_inner_self_neg hT k
  have hdn : dn < 0 := hneg
  let w : Fin 4 → ℝ := dn • e - de • n
  have hw_orth (i : Fin 4) : minkowskiInner (toHyperboloidFun (T i)) w = 0 := by
    rw [minkowskiInner_comm]
    simp only [w, sub_eq_add_neg, minkowskiInner_add_left, minkowskiInner_neg_left,
      minkowskiInner_smul_left]
    by_cases hik : i = k
    · subst hik; dsimp only [de, dn]; ring
    · rw [oppFaceNormal_inner_vertex hT hik, horth i hik]; ring
  have hV_mul : (hyperboloidVertMat T).mulVec (minkowskiMat.mulVec w) = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    change ∑ j : Fin 4, toHyperboloidFun (T i) j * (minkowskiMat.mulVec w) j = 0
    rw [← dotProduct, ← minkowskiInner_eq_dotProduct]
    exact hw_orth i
  have hunit : IsUnit (hyperboloidVertMat T).det :=
    isUnit_iff_ne_zero.mpr (hyperboloidVertMat_det_ne_zero hT)
  have hJw : minkowskiMat.mulVec w = 0 := by
    calc minkowskiMat.mulVec w
      _ = ((hyperboloidVertMat T)⁻¹ * hyperboloidVertMat T).mulVec (minkowskiMat.mulVec w) := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = (hyperboloidVertMat T)⁻¹.mulVec ((hyperboloidVertMat T).mulVec (minkowskiMat.mulVec w)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hV_mul, Matrix.mulVec_zero]
  have hw0 : w = 0 := by
    calc w = (minkowskiMat * minkowskiMat).mulVec w := by
          rw [minkowskiMat_mul_self, Matrix.one_mulVec]
      _ = minkowskiMat.mulVec (minkowskiMat.mulVec w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hJw, Matrix.mulVec_zero]
  have he_smul : e = (de / dn) • n := by
    have hdn_ne : dn ≠ 0 := ne_of_lt hdn
    ext r
    have hr := congrFun hw0 r
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
    change e r = (de / dn) * n r
    field_simp [hdn_ne]
    linarith
  have hratio_pos : 0 < de / dn := div_pos_of_neg_of_neg hde hdn
  have hratio_sq : (de / dn) ^ 2 = 1 := by
    have he1 : minkowskiInner e e = 1 := oppFaceNormal_norm_eq hT k
    rw [he_smul, minkowskiInner_smul_left, minkowskiInner_smul_right, hnorm] at he1
    nlinarith
  have hratio_one : de / dn = 1 := by nlinarith
  rw [he_smul, hratio_one, one_smul]

/-! ### Отождествление вершин `(V₁, V₂, V₃, V₄) = (A₂, A₃, A₀, A₁)` и параметры полусфер -/

namespace StdParams

/-- Eq. (4.5): standard-position tetrahedron with Gram vertex ordering
`(V₁, V₂, V₃, V₄) = (A₂, A₃, A₀, A₁)`.

Формула (4.5): тетраэдр в стандартной позиции с нумерацией вершин для матрицы Грама. -/
def gramTetra (P : StdParams) : Fin 4 → Fin 3 → ℝ :=
  ![![P.x₂, 0, P.z₂], ![P.x₃, P.y₃, P.z₃], ![0, 0, 1], ![0, 0, P.q]]

/-- Eqs. (2.3)–(2.4): hemisphere center/radius coordinates `(a₀, b₀, R₀, a₁, b₁, R₁)` in standard
position.

Формулы (2.3)–(2.4): параметры полусфер `S₀` и `S₁` в стандартной позиции. -/
def a0Coord (P : StdParams) : ℝ := (P.x₂ ^ 2 + P.z₂ ^ 2 - 1) / (2 * P.x₂)

def b0Coord (P : StdParams) : ℝ :=
  (P.x₃ ^ 2 + P.y₃ ^ 2 + P.z₃ ^ 2 - 1) / (2 * P.y₃) -
    P.x₃ * (P.x₂ ^ 2 + P.z₂ ^ 2 - 1) / (2 * P.x₂ * P.y₃)

def R0Coord (P : StdParams) : ℝ := Real.sqrt (P.a0Coord ^ 2 + P.b0Coord ^ 2 + 1)

def a1Coord (P : StdParams) : ℝ := (P.x₂ ^ 2 + P.z₂ ^ 2 - P.q ^ 2) / (2 * P.x₂)

def b1Coord (P : StdParams) : ℝ :=
  (P.x₃ ^ 2 + P.y₃ ^ 2 + P.z₃ ^ 2 - P.q ^ 2) / (2 * P.y₃) -
    P.x₃ * (P.x₂ ^ 2 + P.z₂ ^ 2 - P.q ^ 2) / (2 * P.x₂ * P.y₃)

def R1Coord (P : StdParams) : ℝ := Real.sqrt (P.a1Coord ^ 2 + P.b1Coord ^ 2 + P.q ^ 2)

def d3Coord (P : StdParams) : ℝ := Real.sqrt (P.x₃ ^ 2 + P.y₃ ^ 2)

lemma R0Coord_pos (P : StdParams) : 0 < P.R0Coord :=
  Real.sqrt_pos.mpr (by positivity)

lemma R1Coord_pos (P : StdParams) : 0 < P.R1Coord :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg P.a1Coord, sq_nonneg P.b1Coord, sq_pos_of_pos P.hq0])

lemma d3Coord_pos (P : StdParams) : 0 < P.d3Coord :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg P.x₃, sq_pos_of_pos P.hy₃])

lemma R0Coord_sq (P : StdParams) : P.R0Coord ^ 2 = P.a0Coord ^ 2 + P.b0Coord ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

lemma R1Coord_sq (P : StdParams) : P.R1Coord ^ 2 = P.a1Coord ^ 2 + P.b1Coord ^ 2 + P.q ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma d3Coord_sq (P : StdParams) : P.d3Coord ^ 2 = P.x₃ ^ 2 + P.y₃ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Тетраэдр `P.gramTetra` невырожден (`P.gramTetra ∈ 𝒰`). -/
lemma gramTetra_mem_tetraSpace (P : StdParams) : P.gramTetra ∈ tetraSpace := by
  have hpos : ∀ k : Fin 4, P.gramTetra k ∈ upperHalfSpace := by
    intro k; fin_cases k
    · exact P.hz₂
    · exact P.hz₃
    · change (0 : ℝ) < 1; norm_num
    · exact P.hq0
  rw [mem_tetraSpace_iff_not_coplanar hpos]
  intro H hmem
  have h2 : minkowskiInner H.normal (toHyperboloidFun ![0, 0, 1]) = 0 := hmem 2
  have h3 : minkowskiInner H.normal (toHyperboloidFun ![0, 0, P.q]) = 0 := hmem 3
  have h0 : minkowskiInner H.normal (toHyperboloidFun ![P.x₂, 0, P.z₂]) = 0 := hmem 0
  have h1 : minkowskiInner H.normal (toHyperboloidFun ![P.x₃, P.y₃, P.z₃]) = 0 := hmem 1
  have hn0 : H.normal 0 = 0 := by
    simp only [minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
      toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h2
    linarith
  have hn3 : H.normal 3 = 0 := by
    simp only [minkowskiInner, hn0, toHyperboloidFun_zero, toHyperboloidFun_one,
      toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, neg_zero, zero_mul, zero_div, mul_zero, zero_add] at h3
    have hqne : (0 ^ 2 + 0 ^ 2 + P.q ^ 2 - 1) / (2 * P.q) ≠ 0 :=
      div_ne_zero (by nlinarith [P.hq0, P.hq1]) (by positivity [P.hq0])
    exact (mul_eq_zero.mp h3).resolve_right hqne
  have hn1 : H.normal 1 = 0 := by
    simp only [minkowskiInner, hn0, hn3, toHyperboloidFun_zero, toHyperboloidFun_one,
      toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, neg_zero, zero_mul, zero_div, mul_zero, zero_add, add_zero] at h0
    have hne : P.x₂ / P.z₂ ≠ 0 := div_ne_zero (ne_of_gt P.hx₂) (ne_of_gt P.hz₂)
    exact (mul_eq_zero.mp h0).resolve_right hne
  have hn2 : H.normal 2 = 0 := by
    simp only [minkowskiInner, hn0, hn1, hn3, toHyperboloidFun_zero,
      toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, neg_zero, zero_mul, zero_add,
      add_zero] at h1
    have hne : P.y₃ / P.z₃ ≠ 0 := div_ne_zero (ne_of_gt P.hy₃) (ne_of_gt P.hz₃)
    exact (mul_eq_zero.mp h1).resolve_right hne
  have hnorm := H.norm_eq
  unfold minkowskiInner at hnorm
  rw [hn0, hn1, hn2, hn3] at hnorm
  norm_num at hnorm

/-! ### Явные внешние единичные нормали четырех граней `P.gramTetra` -/

lemma oppFaceNormal_gramTetra_0 (P : StdParams) :
    oppFaceNormal P.gramTetra 0 = ![0, -P.y₃ / P.d3Coord, P.x₃ / P.d3Coord, 0] := by
  have hd3 : P.d3Coord ≠ 0 := ne_of_gt P.d3Coord_pos
  refine oppFaceNormal_eq_of_props P.gramTetra_mem_tetraSpace 0 ?_ ?_ ?_
  · simp only [minkowskiInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq := P.d3Coord_sq
    field_simp [hd3]; linarith
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · change minkowskiInner _ (toHyperboloidFun ![P.x₃, P.y₃, P.z₃]) = 0
      simp only [minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
        toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    · change minkowskiInner _ (toHyperboloidFun ![0, 0, 1]) = 0
      simp only [minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
        toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    · change minkowskiInner _ (toHyperboloidFun ![0, 0, P.q]) = 0
      simp only [minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
        toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
  · change minkowskiInner _ (toHyperboloidFun ![P.x₂, 0, P.z₂]) < 0
    simp only [minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
      toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, neg_zero, zero_mul, zero_div, mul_zero, zero_add, add_zero]
    rw [neg_div, neg_mul]
    exact neg_lt_zero.mpr (mul_pos (div_pos P.hy₃ P.d3Coord_pos) (div_pos P.hx₂ P.hz₂))

lemma oppFaceNormal_gramTetra_1 (P : StdParams) :
    oppFaceNormal P.gramTetra 1 = ![0, 0, -1, 0] := by
  refine oppFaceNormal_eq_of_props P.gramTetra_mem_tetraSpace 1 ?_ ?_ ?_
  · simp [minkowskiInner]
  · intro i hi
    fin_cases i
    · simp [gramTetra, minkowskiInner, toHyperboloidFun]
    · exact absurd rfl hi
    · simp [gramTetra, minkowskiInner, toHyperboloidFun]
    · simp [gramTetra, minkowskiInner, toHyperboloidFun]
  · simp only [gramTetra, minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
      toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, neg_zero, zero_mul, zero_add, add_zero, neg_mul, one_mul]
    exact neg_lt_zero.mpr (div_pos P.hy₃ P.hz₃)

lemma oppFaceNormal_gramTetra_2 (P : StdParams) :
    oppFaceNormal P.gramTetra 2 =
      ![(1 - P.q ^ 2) / (2 * P.R1Coord), P.a1Coord / P.R1Coord,
        P.b1Coord / P.R1Coord, -(1 + P.q ^ 2) / (2 * P.R1Coord)] := by
  have hR1 : P.R1Coord ≠ 0 := ne_of_gt P.R1Coord_pos
  have hx2 : P.x₂ ≠ 0 := ne_of_gt P.hx₂
  have hy3 : P.y₃ ≠ 0 := ne_of_gt P.hy₃
  have hz2 : P.z₂ ≠ 0 := ne_of_gt P.hz₂
  have hz3 : P.z₃ ≠ 0 := ne_of_gt P.hz₃
  have hq : P.q ≠ 0 := ne_of_gt P.hq0
  refine oppFaceNormal_eq_of_props P.gramTetra_mem_tetraSpace 2 ?_ ?_ ?_
  · simp only [minkowskiInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq := P.R1Coord_sq
    field_simp [hR1]; nlinarith
  · intro i hi
    fin_cases i
    · change minkowskiInner _ (toHyperboloidFun ![P.x₂, 0, P.z₂]) = 0
      simp only [minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
        toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      unfold a1Coord
      field_simp [hR1, hx2, hz2]; ring
    · change minkowskiInner _ (toHyperboloidFun ![P.x₃, P.y₃, P.z₃]) = 0
      simp only [minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
        toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      unfold a1Coord b1Coord
      field_simp [hR1, hx2, hy3, hz3]; ring
    · exact absurd rfl hi
    · change minkowskiInner _ (toHyperboloidFun ![0, 0, P.q]) = 0
      simp only [minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
        toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp [hR1, hq]; ring
  · simp only [gramTetra, minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
      toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hval :
        -((1 - P.q ^ 2) / (2 * P.R1Coord)) * ((0 ^ 2 + 0 ^ 2 + 1 ^ 2 + 1) / (2 * 1)) +
          P.a1Coord / P.R1Coord * (0 / 1) + P.b1Coord / P.R1Coord * (0 / 1) +
          -(1 + P.q ^ 2) / (2 * P.R1Coord) * ((0 ^ 2 + 0 ^ 2 + 1 ^ 2 - 1) / (2 * 1)) =
        -(1 - P.q ^ 2) / (2 * P.R1Coord) := by field_simp [hR1]; ring
    rw [hval]
    exact div_neg_of_neg_of_pos (by nlinarith [P.hq0, P.hq1]) (by positivity [P.R1Coord_pos])

lemma oppFaceNormal_gramTetra_3 (P : StdParams) :
    oppFaceNormal P.gramTetra 3 =
      ![0, -P.a0Coord / P.R0Coord, -P.b0Coord / P.R0Coord, 1 / P.R0Coord] := by
  have hR0 : P.R0Coord ≠ 0 := ne_of_gt P.R0Coord_pos
  have hx2 : P.x₂ ≠ 0 := ne_of_gt P.hx₂
  have hy3 : P.y₃ ≠ 0 := ne_of_gt P.hy₃
  have hz2 : P.z₂ ≠ 0 := ne_of_gt P.hz₂
  have hz3 : P.z₃ ≠ 0 := ne_of_gt P.hz₃
  have hq : P.q ≠ 0 := ne_of_gt P.hq0
  refine oppFaceNormal_eq_of_props P.gramTetra_mem_tetraSpace 3 ?_ ?_ ?_
  · simp only [minkowskiInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq := P.R0Coord_sq
    field_simp [hR0]; nlinarith
  · intro i hi
    fin_cases i
    · change minkowskiInner _ (toHyperboloidFun ![P.x₂, 0, P.z₂]) = 0
      simp only [minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
        toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      unfold a0Coord
      field_simp [hR0, hx2, hz2]; ring
    · change minkowskiInner _ (toHyperboloidFun ![P.x₃, P.y₃, P.z₃]) = 0
      simp only [minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
        toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      unfold a0Coord b0Coord
      field_simp [hR0, hx2, hy3, hz3]; ring
    · change minkowskiInner _ (toHyperboloidFun ![0, 0, 1]) = 0
      simp only [minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
        toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    · exact absurd rfl hi
  · simp only [gramTetra, minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
      toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hval :
        -0 * ((0 ^ 2 + 0 ^ 2 + P.q ^ 2 + 1) / (2 * P.q)) +
          -P.a0Coord / P.R0Coord * (0 / P.q) + -P.b0Coord / P.R0Coord * (0 / P.q) +
          1 / P.R0Coord * ((0 ^ 2 + 0 ^ 2 + P.q ^ 2 - 1) / (2 * P.q)) =
        (P.q ^ 2 - 1) / (2 * P.q * P.R0Coord) := by field_simp [hR0, hq]; ring
    rw [hval]
    exact div_neg_of_neg_of_pos (by nlinarith [P.hq0, P.hq1])
      (by positivity [P.hq0, P.R0Coord_pos])

/-! ### Предложение 4.2.1: шесть косинусов матрицы Грама в координатах Сабитова -/

/-- Proposition 4.2.1, Eqs. (4.6)–(4.7): all six dihedral cosines in Sabitov's standard
coordinates.

Предложение 4.2.1, формулы (4.6)–(4.7): шесть косинусов матрицы Грама в координатах Сабитова. -/
theorem gram_cosines_in_sabitov (P : StdParams) :
    let T := P.gramTetra
    let dsq := (P.a1Coord - P.a0Coord) ^ 2 + (P.b1Coord - P.b0Coord) ^ 2
    Real.cos (edgeDihedralAngle 2 3 T) = P.x₃ / P.d3Coord ∧
    Real.cos (edgeDihedralAngle 1 3 T) =
      (P.a1Coord * P.y₃ - P.b1Coord * P.x₃) / (P.R1Coord * P.d3Coord) ∧
    Real.cos (edgeDihedralAngle 0 3 T) = P.b1Coord / P.R1Coord ∧
    Real.cos (edgeDihedralAngle 0 1 T) =
      (P.R0Coord ^ 2 + P.R1Coord ^ 2 - dsq) / (2 * P.R0Coord * P.R1Coord) ∧
    Real.cos (edgeDihedralAngle 0 2 T) = -P.b0Coord / P.R0Coord ∧
    Real.cos (edgeDihedralAngle 1 2 T) =
      (P.b0Coord * P.x₃ - P.a0Coord * P.y₃) / (P.R0Coord * P.d3Coord) := by
  intro T dsq
  have hT := P.gramTetra_mem_tetraSpace
  have hcos (a b : Fin 4) (hab : a ≠ b) :
      Real.cos (edgeDihedralAngle a b T) =
        -minkowskiInner (oppFaceNormal T (otherVerts a b).1)
          (oppFaceNormal T (otherVerts a b).2) := by
    have h := tetraGramMatrix_eq_neg_cos_edgeDihedralAngle hT hab
    rw [tetraGramMatrix_apply] at h
    linarith
  have hd3 : P.d3Coord ≠ 0 := ne_of_gt P.d3Coord_pos
  have hR0 : P.R0Coord ≠ 0 := ne_of_gt P.R0Coord_pos
  have hR1 : P.R1Coord ≠ 0 := ne_of_gt P.R1Coord_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cos A = x₃ / √(x₃² + y₃²)
    rw [hcos 2 3 (by decide)]
    change -minkowskiInner (oppFaceNormal P.gramTetra 0) (oppFaceNormal P.gramTetra 1) = _
    rw [P.oppFaceNormal_gramTetra_0, P.oppFaceNormal_gramTetra_1]
    simp only [minkowskiInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · -- cos B = (a₁ y₃ - b₁ x₃) / (R₁ √(x₃² + y₃²))
    rw [hcos 1 3 (by decide)]
    change -minkowskiInner (oppFaceNormal P.gramTetra 0) (oppFaceNormal P.gramTetra 2) = _
    rw [P.oppFaceNormal_gramTetra_0, P.oppFaceNormal_gramTetra_2]
    simp only [minkowskiInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hR1, hd3]; ring
  · -- cos C = b₁ / R₁
    rw [hcos 0 3 (by decide)]
    change -minkowskiInner (oppFaceNormal P.gramTetra 1) (oppFaceNormal P.gramTetra 2) = _
    rw [P.oppFaceNormal_gramTetra_1, P.oppFaceNormal_gramTetra_2]
    simp only [minkowskiInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · -- cos D = (R₀² + R₁² - d²) / (2 R₀ R₁)
    rw [hcos 0 1 (by decide)]
    change -minkowskiInner (oppFaceNormal P.gramTetra 2) (oppFaceNormal P.gramTetra 3) = _
    rw [P.oppFaceNormal_gramTetra_2, P.oppFaceNormal_gramTetra_3]
    simp only [minkowskiInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [P.R0Coord_sq, P.R1Coord_sq]
    dsimp only [dsq]
    field_simp [hR0, hR1]; ring
  · -- cos E = -b₀ / R₀
    rw [hcos 0 2 (by decide)]
    change -minkowskiInner (oppFaceNormal P.gramTetra 1) (oppFaceNormal P.gramTetra 3) = _
    rw [P.oppFaceNormal_gramTetra_1, P.oppFaceNormal_gramTetra_3]
    simp only [minkowskiInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · -- cos F = (b₀ x₃ - a₀ y₃) / (R₀ √(x₃² + y₃²))
    rw [hcos 1 2 (by decide)]
    change -minkowskiInner (oppFaceNormal P.gramTetra 0) (oppFaceNormal P.gramTetra 3) = _
    rw [P.oppFaceNormal_gramTetra_0, P.oppFaceNormal_gramTetra_3]
    simp only [minkowskiInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hR0, hd3]; ring

/-! ### Связь параметра деформации `q` с алгебраическими дополнениями `c₃₄` и `Δ` -/

/-- Eq. (4.9): relation `(1 + q²) / (2q) = c₃₄ / √(c₃₃ c₄₄)` (0-indexed `c₂₃ / √(c₂₂ c₃₃)`).

Формула (4.9): соотношение `(1 + q²) / (2q) = c₃₄ / √(c₃₃ c₄₄)`. -/
theorem q_cosh_eq_gram_cofactor (P : StdParams) :
    let G := tetraGramMatrix P.gramTetra
    (1 + P.q ^ 2) / (2 * P.q) =
      cofactorMat G 2 3 / Real.sqrt (cofactorMat G 2 2 * cofactorMat G 3 3) := by
  intro G
  have hT := P.gramTetra_mem_tetraSpace
  have hch := tetraGramMatrix_cosh_edgeLength hT (K := -1) (by norm_num) 2 3
  have hinner :
      -minkowskiInner (toHyperboloidFun (P.gramTetra 2)) (toHyperboloidFun (P.gramTetra 3)) =
        (1 + P.q ^ 2) / (2 * P.q) := by
    simp only [gramTetra, minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
      toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [ne_of_gt P.hq0]; ring
  have hge1 : 1 ≤ (1 + P.q ^ 2) / (2 * P.q) := by
    rw [le_div_iff₀ (by positivity [P.hq0])]
    nlinarith [sq_nonneg (1 - P.q)]
  have hlhs : Real.cosh (edgeLength (-1) 2 3 P.gramTetra * Real.sqrt (-(-1 : ℝ))) =
      (1 + P.q ^ 2) / (2 * P.q) := by
    unfold edgeLength
    have h1 : Real.sqrt (-(-1 : ℝ)) = 1 := by norm_num
    rw [h1, div_one, mul_one, hinner]
    exact cosh_arcosh hge1
  rw [hlhs] at hch
  exact hch

/-- Eq. (4.10): explicit expression `q = (c₃₄ - √(-Δ) · sin A) / √(c₃₃ c₄₄)` via cofactors and
`det G`.

Формула (4.10): явное выражение параметра `q ∈ (0, 1)` через дополнения и `Δ = det G`. -/
theorem q_eq_gram_explicit (P : StdParams) :
    let G := tetraGramMatrix P.gramTetra
    let A := edgeDihedralAngle 2 3 P.gramTetra
    P.q = (cofactorMat G 2 3 - Real.sqrt (-G.det) * Real.sin A) /
      Real.sqrt (cofactorMat G 2 2 * cofactorMat G 3 3) := by
  intro G A
  have hT := P.gramTetra_mem_tetraSpace
  have hq0 : 0 < P.q := P.hq0
  have hq1 : P.q < 1 := P.hq1
  have hdet_neg : G.det < 0 := tetraGramMatrix_det_neg hT
  have hc22 : 0 < cofactorMat G 2 2 := tetraGramMatrix_cofactor_pos hT 2 2
  have hc33 : 0 < cofactorMat G 3 3 := tetraGramMatrix_cofactor_pos hT 3 3
  have hprod_pos : 0 < cofactorMat G 2 2 * cofactorMat G 3 3 := mul_pos hc22 hc33
  have hden_pos : 0 < Real.sqrt (cofactorMat G 2 2 * cofactorMat G 3 3) :=
    Real.sqrt_pos.mpr hprod_pos
  have hcosh := P.q_cosh_eq_gram_cofactor
  have hjac : cofactorMat G 2 2 * cofactorMat G 3 3 - cofactorMat G 2 3 ^ 2 =
      G.det * Real.sin A ^ 2 := by
    have hG_ang := tetraGramMatrix_eq_angleGramMatrix hT
    have hj := jacobi_gram_34
      (edgeDihedralAngle 2 3 P.gramTetra) (edgeDihedralAngle 1 3 P.gramTetra)
      (edgeDihedralAngle 0 3 P.gramTetra) (edgeDihedralAngle 0 1 P.gramTetra)
      (edgeDihedralAngle 0 2 P.gramTetra) (edgeDihedralAngle 1 2 P.gramTetra)
    simpa only [G, A, hG_ang] using hj
  have hsin_nn : 0 ≤ Real.sin A := by
    unfold A edgeDihedralAngle
    rw [Real.sin_arccos]
    exact Real.sqrt_nonneg _
  have hsinh_sq :
      ((1 - P.q ^ 2) / (2 * P.q)) ^ 2 =
        (Real.sqrt (-G.det) * Real.sin A /
          Real.sqrt (cofactorMat G 2 2 * cofactorMat G 3 3)) ^ 2 := by
    have hid : ((1 - P.q ^ 2) / (2 * P.q)) ^ 2 = ((1 + P.q ^ 2) / (2 * P.q)) ^ 2 - 1 := by
      field_simp [ne_of_gt hq0]; ring
    rw [hid, hcosh, div_pow, div_pow, mul_pow,
      Real.sq_sqrt (le_of_lt (neg_pos.mpr hdet_neg)),
      Real.sq_sqrt (le_of_lt hprod_pos)]
    have hne : cofactorMat G 2 2 * cofactorMat G 3 3 ≠ 0 := ne_of_gt hprod_pos
    field_simp [hne]
    linarith [hjac]
  have hsinh_pos : 0 ≤ (1 - P.q ^ 2) / (2 * P.q) :=
    div_nonneg (by nlinarith) (by positivity)
  have hrhs_nn : 0 ≤ Real.sqrt (-G.det) * Real.sin A /
      Real.sqrt (cofactorMat G 2 2 * cofactorMat G 3 3) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hsin_nn) (le_of_lt hden_pos)
  have hsinh : (1 - P.q ^ 2) / (2 * P.q) =
      Real.sqrt (-G.det) * Real.sin A / Real.sqrt (cofactorMat G 2 2 * cofactorMat G 3 3) := by
    nlinarith [hsinh_sq]
  have hsub : P.q = (1 + P.q ^ 2) / (2 * P.q) - (1 - P.q ^ 2) / (2 * P.q) := by
    field_simp [ne_of_gt hq0]; ring
  rw [hsub, hcosh, hsinh, sub_div]

end StdParams

end HyperbolicSchlafli

end
