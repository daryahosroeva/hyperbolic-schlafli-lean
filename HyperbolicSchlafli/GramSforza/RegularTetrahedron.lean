/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.MathlibAux
public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.Model.KleinModel
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.GramSforza.GramMatrix
public import HyperbolicSchlafli.GramSforza.Sforza
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import HyperbolicSchlafli.Model.HyperboloidModel
import HyperbolicSchlafli.Tetrahedron.CubeParam
import HyperbolicSchlafli.Tetrahedron.VolumeDiff
import HyperbolicSchlafli.Tetrahedron.Schlafli
import HyperbolicSchlafli.Polyhedron.ConvexPolyhedron
import HyperbolicSchlafli.Polyhedron.ConeTriangulation
import HyperbolicSchlafli.GramSforza.GramHyperboloid
import HyperbolicSchlafli.GramSforza.SabitovToGram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RegularTetrahedron

Proposition 4.4.1 (volume of a regular compact hyperbolic tetrahedron `T(A)`):
- determinant and all cofactors of the regular Gram matrix `G(α)`;
- equivalence of realizability conditions with `1/3 < cos A < 1/2`;
- explicit construction `regularTetra α ∈ 𝒰` in the Klein ball model `𝕂³` with all six dihedral
  angles equal to `α` and all six edge lengths equal to `arcosh (cos α / (1 - 2 cos α)) / √(-K)`;
- volume formula `V(T(A)) = -3 / (-K)^{3/2} ∫_{arccos(1/3)}^A arcosh (cos α / (1 - 2 cos α)) dα`
  (Eq. (4.4.1)).
-/

@[expose] public section

noncomputable section

open Finset Set MeasureTheory
open scoped Topology

namespace HyperbolicSchlafli

/-! ### Матрица Грама правильного тетраэдра: определитель, миноры и критерий `1/3 < cos α < 1/2` -/

/-- Section 4.4: Gram matrix `G(α)` of a regular hyperbolic tetrahedron with all dihedral angles
`α`.

Раздел 4.4: матрица Грама правильного гиперболического тетраэдра со всеми углами `α`. -/
def regularGramMatrix (α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  angleGramMatrix α α α α α α

/-- Proposition 4.4.1: determinant `det G(α) = (1 - 3 cos α)(1 + cos α)³` of the regular Gram
matrix.

Предложение 4.4.1: определитель матрицы Грама `det G(α) = (1 - 3 cos α)(1 + cos α)³`. -/
theorem regularGramMatrix_det (α : ℝ) :
    (regularGramMatrix α).det = (1 - 3 * Real.cos α) * (1 + Real.cos α) ^ 3 := by
  rw [regularGramMatrix, angleGramMatrix, det_fin4_expand]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Proposition 4.4.1: diagonal cofactors `c_{ii} = (1 - 2 cos α)(1 + cos α)²`.

Предложение 4.4.1: диагональные дополнения `c_{ii} = (1 - 2 cos α)(1 + cos α)²`. -/
theorem regularGramMatrix_cofactor_diag (α : ℝ) (i : Fin 4) :
    cofactorMat (regularGramMatrix α) i i = (1 - 2 * Real.cos α) * (1 + Real.cos α) ^ 2 := by
  rw [cofactorMat, Matrix.adjugate_apply, det_fin4_expand]
  fin_cases i <;>
    simp [regularGramMatrix, angleGramMatrix, Matrix.updateRow_apply] <;>
    ring

/-- Proposition 4.4.1: off-diagonal cofactors `c_{ij} = cos α · (1 + cos α)²` (`i ≠ j`).

Предложение 4.4.1: внедиагональные дополнения `c_{ij} = cos α · (1 + cos α)²` (`i ≠ j`). -/
theorem regularGramMatrix_cofactor_offdiag (α : ℝ) {i j : Fin 4} (hij : i ≠ j) :
    cofactorMat (regularGramMatrix α) i j = Real.cos α * (1 + Real.cos α) ^ 2 := by
  rw [cofactorMat, Matrix.adjugate_apply, det_fin4_expand]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp [regularGramMatrix, angleGramMatrix, Matrix.updateRow_apply]; ring)

/-- Proposition 4.4.1: algebraic realizability (`det G < 0`, `c_{ij} > 0`) iff
`1/3 < cos α < 1/2`.

Предложение 4.4.1: эквивалентность условий реализуемости неравенству `1/3 < cos α < 1/2`. -/
theorem regularGramMatrix_realizable_iff {α : ℝ} :
    ((regularGramMatrix α).det < 0 ∧ ∀ i j : Fin 4, 0 < cofactorMat (regularGramMatrix α) i j) ↔
      (1 / 3 : ℝ) < Real.cos α ∧ Real.cos α < 1 / 2 := by
  constructor
  · rintro ⟨hdet, hc⟩
    have h00 := hc 0 0
    have h01 := hc 0 1
    rw [regularGramMatrix_det] at hdet
    rw [regularGramMatrix_cofactor_diag] at h00
    rw [regularGramMatrix_cofactor_offdiag α (by decide)] at h01
    have h1c_ne : 1 + Real.cos α ≠ 0 := by
      intro h0; rw [h0] at hdet; norm_num at hdet
    have h1c_sq_pos : 0 < (1 + Real.cos α) ^ 2 := sq_pos_of_ne_zero h1c_ne
    have hcos_pos : 0 < Real.cos α := pos_of_mul_pos_left h01 (le_of_lt h1c_sq_pos)
    have h1c_pos : 0 < 1 + Real.cos α := by linarith
    have h12 : 0 < 1 - 2 * Real.cos α := pos_of_mul_pos_left h00 (le_of_lt h1c_sq_pos)
    have h13 : 1 - 3 * Real.cos α < 0 :=
      neg_of_mul_neg_left hdet (le_of_lt (pow_pos h1c_pos 3))
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    have h1c : 0 < 1 + Real.cos α := by linarith
    refine ⟨?_, fun i j => ?_⟩
    · rw [regularGramMatrix_det]
      exact mul_neg_of_neg_of_pos (by linarith) (pow_pos h1c 3)
    · by_cases hij : i = j
      · subst hij; rw [regularGramMatrix_cofactor_diag]
        exact mul_pos (by linarith) (sq_pos_of_pos h1c)
      · rw [regularGramMatrix_cofactor_offdiag α hij]
        exact mul_pos (by linarith) (sq_pos_of_pos h1c)

/-! ### Явная конструкция правильного тетраэдра `regularTetra α` в модели Клейна -/

/-- Знаковые вершины правильного евклидова тетраэдра `(±1, ±1, ±1)`. -/
def regSign : Fin 4 → Fin 3 → ℝ
  | ⟨0, _⟩ => ![1, 1, 1]
  | ⟨1, _⟩ => ![1, -1, -1]
  | ⟨2, _⟩ => ![-1, 1, -1]
  | ⟨3, _⟩ => ![-1, -1, 1]

private lemma regSign_sq_sum (k : Fin 4) :
    regSign k 0 ^ 2 + regSign k 1 ^ 2 + regSign k 2 ^ 2 = 3 := by
  fin_cases k <;> norm_num [regSign]

private lemma regSign_dot_ne {i j : Fin 4} (hij : i ≠ j) :
    regSign i 0 * regSign j 0 + regSign i 1 * regSign j 1 + regSign i 2 * regSign j 2 = -1 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [regSign]

private lemma regSign_bounds (k : Fin 4) (i : Fin 3) :
    -1 ≤ regSign k i ∧ regSign k i ≤ 1 := by
  fin_cases k <;> fin_cases i <;> norm_num [regSign]

/-- Радиус в модели Клейна `r(α) = √(3(3 cos α - 1) / (1 + cos α)) ∈ (0, 1)`. -/
def regularKleinRadius (α : ℝ) : ℝ :=
  Real.sqrt (3 * (3 * Real.cos α - 1) / (1 + Real.cos α))

/-- Четыре вершины правильного тетраэдра в открытом шаре Клейна `𝕂³`. -/
def regularKleinVert (α : ℝ) (k : Fin 4) : Fin 3 → ℝ :=
  (regularKleinRadius α / Real.sqrt 3) • regSign k

/-- Proposition 4.4.1: explicit Klein-ball construction of the regular tetrahedron `T(α) ⊂ ℝ³₊`.

Предложение 4.4.1: явная конструкция правильного гиперболического тетраэдра `T(α) ⊂ ℝ³₊`. -/
def regularTetra (α : ℝ) : Fin 4 → Fin 3 → ℝ :=
  fun k => ofKleinFun (regularKleinVert α k)

lemma regularKleinRadius_sq {α : ℝ} (hlo : (1 / 3 : ℝ) < Real.cos α) :
    regularKleinRadius α ^ 2 = 3 * (3 * Real.cos α - 1) / (1 + Real.cos α) :=
  Real.sq_sqrt (div_nonneg (by linarith) (by linarith))

lemma regularKleinRadius_pos {α : ℝ} (hlo : (1 / 3 : ℝ) < Real.cos α) :
    0 < regularKleinRadius α :=
  Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

lemma regularKleinRadius_lt_one {α : ℝ} (hlo : (1 / 3 : ℝ) < Real.cos α)
    (hhi : Real.cos α < 1 / 2) :
    regularKleinRadius α < 1 := by
  have hsq : regularKleinRadius α ^ 2 < 1 := by
    rw [regularKleinRadius_sq hlo, div_lt_one (by linarith)]
    linarith
  nlinarith [regularKleinRadius_pos hlo]

private lemma regularKleinVert_norm_sq (α : ℝ) (k : Fin 4) :
    regularKleinVert α k 0 ^ 2 + regularKleinVert α k 1 ^ 2 + regularKleinVert α k 2 ^ 2 =
      regularKleinRadius α ^ 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hreg := regSign_sq_sum k
  simp only [regularKleinVert, Pi.smul_apply, smul_eq_mul]
  field_simp [hne3]
  nlinarith [hreg, hsq3]

lemma regularKleinVert_mem_kleinBall {α : ℝ} (hlo : (1 / 3 : ℝ) < Real.cos α)
    (hhi : Real.cos α < 1 / 2) (k : Fin 4) :
    regularKleinVert α k ∈ kleinBall := by
  change regularKleinVert α k 0 ^ 2 + regularKleinVert α k 1 ^ 2 + regularKleinVert α k 2 ^ 2 < 1
  rw [regularKleinVert_norm_sq]
  nlinarith [regularKleinRadius_pos hlo, regularKleinRadius_lt_one hlo hhi]

/-- Образ точки `ofKleinFun u` на гиперболоиде:
`Φ(ofKleinFun u) = (1, u₀, u₁, u₂) / √(1 - ‖u‖²)`. -/
private lemma toHyperboloidFun_ofKleinFun {u : Fin 3 → ℝ} (hu : u ∈ kleinBall) :
    let s := Real.sqrt (1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2))
    toHyperboloidFun (ofKleinFun u) = ![s⁻¹, u 0 / s, u 1 / s, u 2 / s] := by
  intro s
  have hp : ofKleinFun u ∈ upperHalfSpace := ofKleinFun_mem hu
  have hto : toKleinFun (ofKleinFun u) = u := congrArg Subtype.val (toKlein_ofKlein ⟨u, hu⟩)
  have h1mu : 0 < 1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by
    have : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 < 1 := hu; linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mu
  have hs_sq : s ^ 2 = 1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := Real.sq_sqrt (le_of_lt h1mu)
  set v := toHyperboloidFun (ofKleinFun u)
  have hv_mem := toHyperboloidFun_mem hp
  have hv0_pos : 0 < v 0 := hv_mem.2
  have hv_coord (m : Fin 3) : v m.succ = v 0 * u m := by
    have h := toKleinFun_eq_div_toHyperboloidFun hp m
    rw [hto] at h
    exact ((eq_div_iff (ne_of_gt hv0_pos)).mp h).symm.trans (mul_comm _ _)
  have h1 : v 1 = v 0 * u 0 := hv_coord 0
  have h2 : v 2 = v 0 * u 1 := hv_coord 1
  have h3 : v 3 = v 0 * u 2 := hv_coord 2
  have hnorm : -v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 = -1 := hv_mem.1
  have hv0_sq : (v 0 * s) ^ 2 = 1 := by
    rw [mul_pow, hs_sq]
    rw [h1, h2, h3] at hnorm
    linear_combination -hnorm
  have hv0_eq : v 0 = s⁻¹ := by
    have hprod : v 0 * s = 1 := by nlinarith [mul_pos hv0_pos hs_pos]
    exact eq_inv_of_mul_eq_one_left hprod
  ext i
  fin_cases i
  · exact hv0_eq
  · change v 1 = u 0 / s
    rw [h1, hv0_eq, div_eq_mul_inv, mul_comm]
  · change v 2 = u 1 / s
    rw [h2, hv0_eq, div_eq_mul_inv, mul_comm]
  · change v 3 = u 2 / s
    rw [h3, hv0_eq, div_eq_mul_inv, mul_comm]

/-- Proposition 4.4.1: non-degeneracy (`regularTetra α ∈ 𝒰`) for `1/3 < cos α < 1/2`.

Предложение 4.4.1: невырожденность `regularTetra α ∈ 𝒰` при `1/3 < cos α < 1/2`. -/
theorem regularTetra_mem_tetraSpace {α : ℝ} (hlo : (1 / 3 : ℝ) < Real.cos α)
    (hhi : Real.cos α < 1 / 2) :
    regularTetra α ∈ tetraSpace := by
  refine mem_tetraSpace_of_klein_not_coplanar
    (fun k => ofKleinFun_mem (regularKleinVert_mem_kleinBall hlo hhi k)) ?_
  have hto (k : Fin 4) : toKleinFun (regularTetra α k) = regularKleinVert α k :=
    congrArg Subtype.val (toKlein_ofKlein ⟨_, regularKleinVert_mem_kleinBall hlo hhi k⟩)
  rw [hto 0, hto 1, hto 2, hto 3, det3_eq]
  have hdet_eq :
      (regularKleinVert α 1 - regularKleinVert α 0) 0 *
        (regularKleinVert α 2 - regularKleinVert α 0) 1 *
        (regularKleinVert α 3 - regularKleinVert α 0) 2 -
      (regularKleinVert α 1 - regularKleinVert α 0) 0 *
        (regularKleinVert α 2 - regularKleinVert α 0) 2 *
        (regularKleinVert α 3 - regularKleinVert α 0) 1 -
      (regularKleinVert α 1 - regularKleinVert α 0) 1 *
        (regularKleinVert α 2 - regularKleinVert α 0) 0 *
        (regularKleinVert α 3 - regularKleinVert α 0) 2 +
      (regularKleinVert α 1 - regularKleinVert α 0) 1 *
        (regularKleinVert α 2 - regularKleinVert α 0) 2 *
        (regularKleinVert α 3 - regularKleinVert α 0) 0 +
      (regularKleinVert α 1 - regularKleinVert α 0) 2 *
        (regularKleinVert α 2 - regularKleinVert α 0) 0 *
        (regularKleinVert α 3 - regularKleinVert α 0) 1 -
      (regularKleinVert α 1 - regularKleinVert α 0) 2 *
        (regularKleinVert α 2 - regularKleinVert α 0) 1 *
        (regularKleinVert α 3 - regularKleinVert α 0) 0 =
      -16 * (regularKleinRadius α / Real.sqrt 3) ^ 3 := by
    simp only [regularKleinVert, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    norm_num [regSign]
    ring
  rw [hdet_eq]
  have hpos : 0 < regularKleinRadius α / Real.sqrt 3 :=
    div_pos (regularKleinRadius_pos hlo) (Real.sqrt_pos.mpr (by norm_num))
  linarith [pow_pos hpos 3]

/-- Явная внешняя единичная нормаль `k`-й грани правильного тетраэдра `regularTetra α`. -/
private lemma oppFaceNormal_regularTetra {α : ℝ} (hlo : (1 / 3 : ℝ) < Real.cos α)
    (hhi : Real.cos α < 1 / 2) (k : Fin 4) :
    let r := regularKleinRadius α
    let s := Real.sqrt (9 - r ^ 2)
    oppFaceNormal (regularTetra α) k =
      ![r / s, -Real.sqrt 3 * regSign k 0 / s, -Real.sqrt 3 * regSign k 1 / s,
        -Real.sqrt 3 * regSign k 2 / s] := by
  intro r s
  have hr_pos : 0 < r := regularKleinRadius_pos hlo
  have hr_lt1 : r < 1 := regularKleinRadius_lt_one hlo hhi
  have hr2_lt1 : r ^ 2 < 1 := by nlinarith
  have h9r : 0 < 9 - r ^ 2 := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h9r
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 9 - r ^ 2 := Real.sq_sqrt (le_of_lt h9r)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h1r_ne : Real.sqrt (1 - r ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have hv (i : Fin 4) :
      toHyperboloidFun (regularTetra α i) =
        ![(Real.sqrt (1 - r ^ 2))⁻¹,
          r / Real.sqrt 3 * regSign i 0 / Real.sqrt (1 - r ^ 2),
          r / Real.sqrt 3 * regSign i 1 / Real.sqrt (1 - r ^ 2),
          r / Real.sqrt 3 * regSign i 2 / Real.sqrt (1 - r ^ 2)] := by
    have hu := regularKleinVert_mem_kleinBall hlo hhi i
    have hnorm := regularKleinVert_norm_sq α i
    have h := toHyperboloidFun_ofKleinFun hu
    dsimp only at h
    rw [hnorm] at h
    simpa only [regularTetra, regularKleinVert, Pi.smul_apply, smul_eq_mul] using h
  refine oppFaceNormal_eq_of_props (regularTetra_mem_tetraSpace hlo hhi) k ?_ ?_ ?_
  · have hreg := regSign_sq_sum k
    simp only [minkowskiInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hs_ne]
    nlinarith [hreg, hsq3, hs_sq]
  · intro i hi
    rw [hv i]
    have hdot := regSign_dot_ne hi.symm
    simp only [minkowskiInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hs_ne, hne3, h1r_ne]
    nlinarith [hdot]
  · rw [hv k]
    have hreg := regSign_sq_sum k
    have hval :
        minkowskiInner
          ![r / s, -Real.sqrt 3 * regSign k 0 / s, -Real.sqrt 3 * regSign k 1 / s,
            -Real.sqrt 3 * regSign k 2 / s]
          ![(Real.sqrt (1 - r ^ 2))⁻¹,
            r / Real.sqrt 3 * regSign k 0 / Real.sqrt (1 - r ^ 2),
            r / Real.sqrt 3 * regSign k 1 / Real.sqrt (1 - r ^ 2),
            r / Real.sqrt 3 * regSign k 2 / Real.sqrt (1 - r ^ 2)] =
        -4 * r / (s * Real.sqrt (1 - r ^ 2)) := by
      simp only [minkowskiInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hs_ne, hne3, h1r_ne]
      nlinarith [hreg]
    rw [hval]
    exact div_neg_of_neg_of_pos (by linarith) (mul_pos hs_pos (Real.sqrt_pos.mpr (by linarith)))

/-- Proposition 4.4.1: all six dihedral angles of `regularTetra α` equal `α`.

Предложение 4.4.1: все шесть двугранных углов `regularTetra α` равны `α`. -/
theorem edgeDihedralAngle_regularTetra {α : ℝ} (h0 : 0 ≤ α) (hpi : α ≤ Real.pi)
    (hlo : (1 / 3 : ℝ) < Real.cos α) (hhi : Real.cos α < 1 / 2)
    {a b : Fin 4} (hab : a ≠ b) :
    edgeDihedralAngle a b (regularTetra α) = α := by
  set c := (otherVerts a b).1
  set d := (otherVerts a b).2
  have hcd : c ≠ d := otherVerts_ne hab
  set r := regularKleinRadius α
  have hr2 := regularKleinRadius_sq hlo
  have h9r : 0 < 9 - r ^ 2 := by
    have := regularKleinRadius_lt_one hlo hhi
    nlinarith [regularKleinRadius_pos hlo]
  have hs_sq : Real.sqrt (9 - r ^ 2) ^ 2 = 9 - r ^ 2 := Real.sq_sqrt (le_of_lt h9r)
  have hs_ne : Real.sqrt (9 - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h9r)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinner :
      -minkowskiInner (oppFaceNormal (regularTetra α) c) (oppFaceNormal (regularTetra α) d) =
        Real.cos α := by
    rw [oppFaceNormal_regularTetra hlo hhi c, oppFaceNormal_regularTetra hlo hhi d]
    have hdot := regSign_dot_ne hcd
    have hstep :
        -minkowskiInner
          ![r / Real.sqrt (9 - r ^ 2), -Real.sqrt 3 * regSign c 0 / Real.sqrt (9 - r ^ 2),
            -Real.sqrt 3 * regSign c 1 / Real.sqrt (9 - r ^ 2),
            -Real.sqrt 3 * regSign c 2 / Real.sqrt (9 - r ^ 2)]
          ![r / Real.sqrt (9 - r ^ 2), -Real.sqrt 3 * regSign d 0 / Real.sqrt (9 - r ^ 2),
            -Real.sqrt 3 * regSign d 1 / Real.sqrt (9 - r ^ 2),
            -Real.sqrt 3 * regSign d 2 / Real.sqrt (9 - r ^ 2)] =
        (3 + r ^ 2) / (9 - r ^ 2) := by
      simp only [minkowskiInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hs_ne]
      rw [hsq3, hs_sq]
      linear_combination -3 * (9 - r ^ 2) * hdot
    rw [hstep, hr2]
    have h1c : 1 + Real.cos α ≠ 0 := by linarith
    have h9m : 9 - 3 * (3 * Real.cos α - 1) / (1 + Real.cos α) ≠ 0 := by
      have : 9 - 3 * (3 * Real.cos α - 1) / (1 + Real.cos α) = 12 / (1 + Real.cos α) := by
        field_simp [h1c]; ring
      rw [this]; exact div_ne_zero (by norm_num) h1c
    field_simp [h1c, h9m]; ring
  unfold edgeDihedralAngle
  change Real.arccos (-minkowskiInner (oppFaceNormal (regularTetra α) c)
    (oppFaceNormal (regularTetra α) d)) = α
  rw [hinner, Real.arccos_cos h0 hpi]

/-- Proposition 4.4.1: all six edge lengths equal `arcosh (cos α / (1 - 2 cos α)) / √(-K)`.

Предложение 4.4.1: длина каждого ребра равна `arch (cos α / (1 - 2 cos α)) / √(-K)`. -/
theorem edgeLength_regularTetra {K : ℝ} (hK : K < 0) {α : ℝ}
    (h0 : 0 ≤ α) (hpi : α ≤ Real.pi)
    (hlo : (1 / 3 : ℝ) < Real.cos α) (hhi : Real.cos α < 1 / 2)
    {i j : Fin 4} (hij : i ≠ j) :
    edgeLength K i j (regularTetra α) =
      arcosh (Real.cos α / (1 - 2 * Real.cos α)) / Real.sqrt (-K) := by
  have hT := regularTetra_mem_tetraSpace hlo hhi
  rw [tetraGramMatrix_edgeLength_eq_arcosh hT hK i j]
  have hG : tetraGramMatrix (regularTetra α) = regularGramMatrix α := by
    rw [tetraGramMatrix_eq_angleGramMatrix hT, regularGramMatrix]
    repeat rw [edgeDihedralAngle_regularTetra h0 hpi hlo hhi (by decide)]
  rw [hG, regularGramMatrix_cofactor_offdiag α hij, regularGramMatrix_cofactor_diag α i,
    regularGramMatrix_cofactor_diag α j]
  congr 2
  have h12 : 0 < 1 - 2 * Real.cos α := by linarith
  have h1c : 0 < 1 + Real.cos α := by linarith
  have hprod :
      (1 - 2 * Real.cos α) * (1 + Real.cos α) ^ 2 *
        ((1 - 2 * Real.cos α) * (1 + Real.cos α) ^ 2) =
      ((1 - 2 * Real.cos α) * (1 + Real.cos α) ^ 2) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (le_of_lt (mul_pos h12 (sq_pos_of_pos h1c)))]
  field_simp [ne_of_gt h12, ne_of_gt h1c]

/-- Гладкость семейства `α ↦ regularTetra α` на открытом интервале реализуемости. -/
private lemma differentiableAt_regularTetra {α : ℝ} (hlo : (1 / 3 : ℝ) < Real.cos α)
    (hhi : Real.cos α < 1 / 2) :
    DifferentiableAt ℝ regularTetra α := by
  have hratio_diff : DifferentiableAt ℝ (fun t => 3 * (3 * Real.cos t - 1) / (1 + Real.cos t)) α :=
    ((differentiableAt_const _).mul
      (((differentiableAt_const _).mul Real.differentiableAt_cos).sub
        (differentiableAt_const _))).div
      ((differentiableAt_const _).add Real.differentiableAt_cos) (by linarith)
  have hrad_pos : 0 < 3 * (3 * Real.cos α - 1) / (1 + Real.cos α) :=
    div_pos (by linarith) (by linarith)
  have hrad_diff : DifferentiableAt ℝ regularKleinRadius α :=
    DifferentiableAt.comp (g := Real.sqrt)
      (f := fun t => 3 * (3 * Real.cos t - 1) / (1 + Real.cos t)) α
      (hasDerivAt_sqrt_pos hrad_pos).differentiableAt hratio_diff
  refine differentiableAt_pi.mpr fun k => ?_
  have hvk_diff : DifferentiableAt ℝ (fun t => regularKleinVert t k) α := by
    refine differentiableAt_pi.mpr fun m => ?_
    change DifferentiableAt ℝ (fun t => regularKleinRadius t / Real.sqrt 3 * regSign k m) α
    exact (hrad_diff.div_const _).mul_const _
  have hofk_diff : DifferentiableAt ℝ ofKleinFun (regularKleinVert α k) :=
    (ofKleinFun_contDiffOn.contDiffAt
      (isOpen_kleinBall.mem_nhds (regularKleinVert_mem_kleinBall hlo hhi k))).differentiableAt
      (by simp)
  exact hofk_diff.comp α hvk_diff

/-- При `r(α) ≤ 1/2` правильный тетраэдр целиком лежит в евклидовом ящике
`[-2r, 2r] × [-2r, 2r] × [1/3, 2]`. -/
private lemma tetraSet_regularTetra_subset_box {α : ℝ}
    (hlo : (1 / 3 : ℝ) < Real.cos α) (hhi : Real.cos α < 1 / 2)
    (hr_le : regularKleinRadius α ≤ 1 / 2) :
    let r := regularKleinRadius α
    tetraSet (regularTetra α) ⊆ Icc ![-2 * r, -2 * r, 1 / 3] ![2 * r, 2 * r, 2] := by
  intro r p hp
  have hT := regularTetra_mem_tetraSpace hlo hhi
  have hr_pos : 0 < r := regularKleinRadius_pos hlo
  have hu_hull : toKleinFun p ∈
      convexHull ℝ (Set.range (fun k : Fin 4 => toKleinFun (regularTetra α k))) := by
    rw [← toKleinFun_image_tetraSet hT]; exact ⟨p, hp, rfl⟩
  have hu_box : ∀ i : Fin 3, -r ≤ toKleinFun p i ∧ toKleinFun p i ≤ r := by
    have hconv : Convex ℝ {u : Fin 3 → ℝ | ∀ i : Fin 3, -r ≤ u i ∧ u i ≤ r} := by
      intro u₁ hu₁ u₂ hu₂ s t hs ht hst i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [(hu₁ i).1, (hu₂ i).1], by nlinarith [(hu₁ i).2, (hu₂ i).2]⟩
    refine convexHull_min (fun u hu => ?_) hconv hu_hull
    rcases hu with ⟨k, rfl⟩
    have htk : toKleinFun (regularTetra α k) = regularKleinVert α k :=
      congrArg Subtype.val (toKlein_ofKlein ⟨_, regularKleinVert_mem_kleinBall hlo hhi k⟩)
    change ∀ i : Fin 3, -r ≤ toKleinFun (regularTetra α k) i ∧ toKleinFun (regularTetra α k) i ≤ r
    rw [htk]
    have hsq3_ge : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hr_div_le : r / Real.sqrt 3 ≤ r := div_le_self (le_of_lt hr_pos) hsq3_ge
    have hr_div_nn : 0 ≤ r / Real.sqrt 3 := div_nonneg (le_of_lt hr_pos) (Real.sqrt_nonneg 3)
    intro i
    have hb := regSign_bounds k i
    simp only [regularKleinVert, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  set u := toKleinFun p
  have hp_uhs : 0 < p 2 := hp.1
  have hS_pos : 0 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1 := by positivity
  have hu0 : u 0 = 2 * p 0 / (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1) := toKleinFun_zero p
  have hu1 : u 1 = 2 * p 1 / (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1) := toKleinFun_one p
  have hu2 : u 2 = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - 1) / (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1) :=
    toKleinFun_two p
  have h1mu2 : 1 - u 2 = 2 / (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1) := by
    rw [hu2]; field_simp [ne_of_gt hS_pos]; ring
  have h1mu2_lo : (1 / 2 : ℝ) ≤ 1 - u 2 := by linarith [(hu_box 2).2, hr_le]
  have h1mu2_hi : 1 - u 2 ≤ 3 / 2 := by linarith [(hu_box 2).1, hr_le]
  have hS_le : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1 ≤ 4 := by
    have hmul : (1 - u 2) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1) = 2 :=
      (eq_div_iff (ne_of_gt hS_pos)).mp h1mu2
    have h1 := mul_le_mul_of_nonneg_right h1mu2_lo (le_of_lt hS_pos)
    linarith
  have hp0_eq : p 0 = u 0 / (1 - u 2) := by
    rw [h1mu2, hu0]; field_simp [ne_of_gt hS_pos]
  have hp1_eq : p 1 = u 1 / (1 - u 2) := by
    rw [h1mu2, hu1]; field_simp [ne_of_gt hS_pos]
  have hp2_sq : p 2 ^ 2 = (1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) / (1 - u 2) ^ 2 := by
    rw [h1mu2, hu0, hu1, hu2]; field_simp [ne_of_gt hS_pos]; ring
  have hu_norm_le : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≤ 3 / 4 := by
    have hsq (i : Fin 3) : u i ^ 2 ≤ 1 / 4 := by
      have habs : |u i| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [(hu_box i).1, hr_le], by linarith [(hu_box i).2, hr_le]⟩
      have h := mul_self_le_mul_self (abs_nonneg (u i)) habs
      rw [← sq, sq_abs] at h
      linarith
    linarith [hsq 0, hsq 1, hsq 2]
  have hp2_lo : (1 / 3 : ℝ) ≤ p 2 := by
    have hden_pos : 0 < (1 - u 2) ^ 2 := sq_pos_of_pos (by linarith [h1mu2_lo])
    have hden_le : (1 - u 2) ^ 2 ≤ 9 / 4 := by
      have h := mul_self_le_mul_self (by linarith [h1mu2_lo]) h1mu2_hi
      rw [← sq] at h; linarith
    have hsq : (1 / 9 : ℝ) ≤ p 2 ^ 2 := by
      rw [hp2_sq, le_div_iff₀ hden_pos]
      linarith [hu_norm_le, hden_le]
    by_contra hlt
    push Not at hlt
    have h := mul_self_lt_mul_self (le_of_lt hp_uhs) hlt
    rw [← sq] at h; linarith
  have hp2_hi : p 2 ≤ 2 := by
    have hsq : p 2 ^ 2 ≤ 4 := by linarith [hS_le, sq_nonneg (p 0), sq_nonneg (p 1)]
    by_contra hgt
    push Not at hgt
    have h := mul_self_lt_mul_self (by norm_num) hgt
    rw [← sq] at h; linarith
  constructor <;> intro i <;> fin_cases i
  · change -2 * r ≤ p 0
    rw [hp0_eq, le_div_iff₀ (by linarith [h1mu2_lo])]
    have h := mul_le_mul_of_nonpos_left h1mu2_lo (by linarith [hr_pos] : -2 * r ≤ 0)
    linarith [(hu_box 0).1, h]
  · change -2 * r ≤ p 1
    rw [hp1_eq, le_div_iff₀ (by linarith [h1mu2_lo])]
    have h := mul_le_mul_of_nonpos_left h1mu2_lo (by linarith [hr_pos] : -2 * r ≤ 0)
    linarith [(hu_box 1).1, h]
  · exact hp2_lo
  · change p 0 ≤ 2 * r
    rw [hp0_eq, div_le_iff₀ (by linarith [h1mu2_lo])]
    have h := mul_le_mul_of_nonneg_left h1mu2_lo (by linarith [hr_pos] : 0 ≤ 2 * r)
    linarith [(hu_box 0).2, h]
  · change p 1 ≤ 2 * r
    rw [hp1_eq, div_le_iff₀ (by linarith [h1mu2_lo])]
    have h := mul_le_mul_of_nonneg_left h1mu2_lo (by linarith [hr_pos] : 0 ≤ 2 * r)
    linarith [(hu_box 1).2, h]
  · exact hp2_hi

/-- Стремление объема `regularTetra α` к нулю при `α → arccos(1/3)` (стягивание в точку
`(0, 0, 1) ∈ ℝ³₊` со скоростью `O(r(α)²)`). -/
private lemma tendsto_regularTetra_volume_zero {K : ℝ} (hK : K < 0) :
    Filter.Tendsto (fun α => tetraVolume K (regularTetra α))
      (𝓝[<] (Real.arccos (1 / 3 : ℝ))) (𝓝 0) := by
  set A₀ := Real.arccos (1 / 3 : ℝ)
  have hA0_pos : 0 < A₀ := Real.arccos_pos.mpr (by norm_num)
  have hA0_lt_pi : A₀ < Real.pi := Real.arccos_lt_pi.mpr (by norm_num)
  have hcos_A0 : Real.cos A₀ = 1 / 3 := Real.cos_arccos (by norm_num) (by norm_num)
  let A_lo := Real.arccos (11 / 30 : ℝ)
  have hAlo_lt : A_lo < A₀ := Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have hAlo_pos : 0 < A_lo := Real.arccos_pos.mpr (by norm_num)
  have hsqK_pos : 0 < Real.sqrt (-K) := Real.sqrt_pos.mpr (neg_pos.mpr hK)
  have hIoo_mem : Ioo A_lo A₀ ∈ 𝓝[<] A₀ := by
    rw [← Set.Ioi_inter_Iio, Set.inter_comm]
    exact inter_mem_nhdsWithin (Iio A₀) (isOpen_Ioi.mem_nhds hAlo_lt)
  let C : ℝ := 720 / Real.sqrt (-K) ^ 3
  have hbound : ∀ᶠ α in 𝓝[<] A₀,
      0 ≤ tetraVolume K (regularTetra α) ∧
      tetraVolume K (regularTetra α) ≤ C * regularKleinRadius α ^ 2 := by
    filter_upwards [hIoo_mem] with α hα
    have hcos_gt : (1 / 3 : ℝ) < Real.cos α := by
      rw [← hcos_A0]
      exact Real.strictAntiOn_cos ⟨le_of_lt (lt_trans hAlo_pos hα.1),
        le_of_lt (lt_trans hα.2 hA0_lt_pi)⟩
        ⟨le_of_lt hA0_pos, le_of_lt hA0_lt_pi⟩ hα.2
    have hcos_lt : Real.cos α < 11 / 30 := by
      have hcos_Alo : Real.cos A_lo = 11 / 30 := Real.cos_arccos (by norm_num) (by norm_num)
      rw [← hcos_Alo]
      exact Real.strictAntiOn_cos ⟨le_of_lt hAlo_pos, le_of_lt (lt_trans hAlo_lt hA0_lt_pi)⟩
        ⟨le_of_lt (lt_trans hAlo_pos hα.1), le_of_lt (lt_trans hα.2 hA0_lt_pi)⟩ hα.1
    have hcos_lt_half : Real.cos α < 1 / 2 := by linarith
    have hT := regularTetra_mem_tetraSpace hcos_gt hcos_lt_half
    set r := regularKleinRadius α
    have hr_pos : 0 < r := regularKleinRadius_pos hcos_gt
    have hr2_eq := regularKleinRadius_sq hcos_gt
    have hr_le_half : r ≤ 1 / 2 := by
      have hr2_le : r ^ 2 ≤ 1 / 4 := by
        rw [hr2_eq, div_le_iff₀ (by linarith)]
        linarith
      nlinarith
    let box : Set (Fin 3 → ℝ) := Icc ![-2 * r, -2 * r, 1 / 3] ![2 * r, 2 * r, 2]
    have hsub_box : tetraSet (regularTetra α) ⊆ box :=
      tetraSet_regularTetra_subset_box hcos_gt hcos_lt_half hr_le_half
    have hvol_nn : 0 ≤ tetraVolume K (regularTetra α) := by
      unfold tetraVolume hypVolume
      refine setIntegral_nonneg (isCompact_tetraSet hT).measurableSet fun p hp => ?_
      unfold volumeDensity
      have hz : 0 < p 2 := hp.1
      positivity
    have hvol_box : volume box = ENNReal.ofReal ((80 / 3 : ℝ) * r ^ 2) := by
      have hpi : box = Set.pi Set.univ (fun i : Fin 3 =>
          Icc ((![-2 * r, -2 * r, 1 / 3] : Fin 3 → ℝ) i)
              ((![2 * r, 2 * r, 2] : Fin 3 → ℝ) i)) := by
        ext x; simp [box, Set.mem_Icc, Pi.le_def]
      rw [hpi]
      change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) _ = _
      rw [Measure.pi_pi, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.volume_Icc]
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith)]
      congr 1; ring
    have hvol_le : tetraVolume K (regularTetra α) ≤ C * r ^ 2 := by
      let M : ℝ := 27 / Real.sqrt (-K) ^ 3
      have hint_V : IntegrableOn (volumeDensity K) (tetraSet (regularTetra α)) volume := by
        refine ContinuousOn.integrableOn_compact (isCompact_tetraSet hT) ?_
        unfold volumeDensity
        refine ContinuousOn.inv₀
          (continuousOn_const.mul ((continuous_apply 2).continuousOn.pow 3)) fun p hp => ?_
        have hz : 0 < p 2 := hp.1
        exact ne_of_gt (mul_pos (pow_pos hsqK_pos 3) (pow_pos hz 3))
      have hint_M : IntegrableOn (fun _ : Fin 3 → ℝ => M) (tetraSet (regularTetra α)) volume :=
        integrableOn_const (isCompact_tetraSet hT).measure_lt_top.ne
      have hle_M : tetraVolume K (regularTetra α) ≤ ∫ _ in tetraSet (regularTetra α), M := by
        refine setIntegral_mono_on hint_V hint_M (isCompact_tetraSet hT).measurableSet fun p hp => ?_
        have hp_box := hsub_box hp
        have hz : (1 / 3 : ℝ) ≤ p 2 := hp_box.1 2
        unfold volumeDensity
        dsimp only [M]
        rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos (pow_pos hsqK_pos 3) (pow_pos hp.1 3))
          (pow_pos hsqK_pos 3)]
        have hz3 : (1 / 27 : ℝ) ≤ p 2 ^ 3 := by
          calc (1 / 27 : ℝ) = (1 / 3 : ℝ) ^ 3 := by norm_num
            _ ≤ p 2 ^ 3 := pow_le_pow_left₀ (by norm_num) hz 3
        have hmul := mul_le_mul_of_nonneg_left hz3 (le_of_lt (pow_pos hsqK_pos 3))
        linarith
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def] at hle_M
      have hm_le : (volume (tetraSet (regularTetra α))).toReal ≤ (80 / 3 : ℝ) * r ^ 2 := by
        have h1 : (volume (tetraSet (regularTetra α))).toReal ≤ (volume box).toReal :=
          ENNReal.toReal_mono (by rw [hvol_box]; exact ENNReal.ofReal_ne_top)
            (measure_mono hsub_box)
        rw [hvol_box, ENNReal.toReal_ofReal (by positivity)] at h1
        exact h1
      calc tetraVolume K (regularTetra α)
        _ ≤ (volume (tetraSet (regularTetra α))).toReal * M := hle_M
        _ ≤ ((80 / 3 : ℝ) * r ^ 2) * M := mul_le_mul_of_nonneg_right hm_le (by positivity)
        _ = C * r ^ 2 := by dsimp only [C, M]; ring
    exact ⟨hvol_nn, hvol_le⟩
  have hr2_tendsto : Filter.Tendsto (fun α => C * regularKleinRadius α ^ 2) (𝓝[<] A₀) (𝓝 0) := by
    have hcont : ContinuousAt (fun α => C * (3 * (3 * Real.cos α - 1) / (1 + Real.cos α))) A₀ := by
      refine ContinuousAt.mul continuousAt_const ?_
      refine ContinuousAt.div ?_ (continuousAt_const.add Real.continuous_cos.continuousAt) ?_
      · exact continuousAt_const.mul
          ((continuousAt_const.mul Real.continuous_cos.continuousAt).sub continuousAt_const)
      · rw [hcos_A0]; norm_num
    have hval0 : C * (3 * (3 * Real.cos A₀ - 1) / (1 + Real.cos A₀)) = 0 := by
      rw [hcos_A0]; ring
    have hten := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio A₀))
    rw [hval0] at hten
    refine hten.congr' ?_
    filter_upwards [hIoo_mem] with α hα
    have hcos_gt : (1 / 3 : ℝ) < Real.cos α := by
      rw [← hcos_A0]
      exact Real.strictAntiOn_cos ⟨le_of_lt (lt_trans hAlo_pos hα.1),
        le_of_lt (lt_trans hα.2 hA0_lt_pi)⟩
        ⟨le_of_lt hA0_pos, le_of_lt hA0_lt_pi⟩ hα.2
    rw [regularKleinRadius_sq hcos_gt]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr2_tendsto
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

/-! ### Предложение 4.4.1: объем правильного гиперболического тетраэдра (формула (4.4.1)) -/

/-- Proposition 4.4.1, Eq. (4.15): integral volume formula for a regular hyperbolic tetrahedron.

Предложение 4.4.1, формула (4.15): интегральная формула объема правильного тетраэдра. -/
theorem regularTetra_volume_eq {K : ℝ} (hK : K < 0) {A : ℝ}
    (h0 : 0 < A) (hpi : A < Real.pi)
    (hlo : (1 / 3 : ℝ) < Real.cos A) (hhi : Real.cos A < 1 / 2) :
    tetraVolume K (regularTetra A) =
      -(3 / Real.sqrt (-K) ^ 3) *
        ∫ α in Real.arccos (1 / 3 : ℝ)..A,
          arcosh (Real.cos α / (1 - 2 * Real.cos α)) := by
  set A₀ := Real.arccos (1 / 3 : ℝ)
  set sK := Real.sqrt (-K)
  have hsqK_pos : 0 < sK := Real.sqrt_pos.mpr (neg_pos.mpr hK)
  have hA0_pos : 0 < A₀ := Real.arccos_pos.mpr (by norm_num)
  have hA0_lt_pi : A₀ < Real.pi := Real.arccos_lt_pi.mpr (by norm_num)
  have hcos_A0 : Real.cos A₀ = 1 / 3 := Real.cos_arccos (by norm_num) (by norm_num)
  have hA_lt_A0 : A < A₀ := by
    have h : A = Real.arccos (Real.cos A) := (Real.arccos_cos (le_of_lt h0) (le_of_lt hpi)).symm
    rw [h]
    exact Real.arccos_lt_arccos (by norm_num) hlo (by linarith)
  have hcos_on_Ioo (α : ℝ) (hα : α ∈ Ioo A A₀) :
      (1 / 3 : ℝ) < Real.cos α ∧ Real.cos α < 1 / 2 := by
    have hgt : (1 / 3 : ℝ) < Real.cos α := by
      rw [← hcos_A0]
      exact Real.strictAntiOn_cos ⟨le_of_lt (lt_trans h0 hα.1), le_of_lt (lt_trans hα.2 hA0_lt_pi)⟩
        ⟨le_of_lt hA0_pos, le_of_lt hA0_lt_pi⟩ hα.2
    have hlt : Real.cos α < Real.cos A :=
      Real.strictAntiOn_cos ⟨le_of_lt h0, le_of_lt hpi⟩
        ⟨le_of_lt (lt_trans h0 hα.1), le_of_lt (lt_trans hα.2 hA0_lt_pi)⟩ hα.1
    exact ⟨hgt, lt_trans hlt hhi⟩
  let vExt : ℝ → ℝ := fun α => if α = A₀ then 0 else tetraVolume K (regularTetra α)
  let f' : ℝ → ℝ := fun α =>
    -(3 / sK ^ 3) * arcosh (Real.cos α / (1 - 2 * Real.cos α))
  have hderiv_Ioo : ∀ α ∈ Ioo A A₀, HasDerivAt vExt (f' α) α := by
    intro α hα
    have ⟨hloα, hhiα⟩ := hcos_on_Ioo α hα
    have hTα := regularTetra_mem_tetraSpace hloα hhiα
    have hdiffα := differentiableAt_regularTetra hloα hhiα
    have hnbhd : Ioo A A₀ ∈ 𝓝 α := isOpen_Ioo.mem_nhds hα
    have hev_v : vExt =ᶠ[𝓝 α] fun s => tetraVolume K (regularTetra s) := by
      filter_upwards [hnbhd] with s hs
      simp [vExt, ne_of_lt hs.2]
    have hV_diff : DifferentiableAt ℝ (fun s => tetraVolume K (regularTetra s)) α :=
      (differentiableAt_tetraVolume hK hTα).comp α hdiffα
    have hsch := schlafli_tetrahedron_family hK hTα hdiffα
    have hsum6 :
        ∑ e ∈ tetraEdges, edgeLength K e.1 e.2 (regularTetra α) *
            deriv (fun s => edgeDihedralAngle e.1 e.2 (regularTetra s)) α =
          6 * (arcosh (Real.cos α / (1 - 2 * Real.cos α)) / sK) := by
      have hterm : ∀ e ∈ tetraEdges,
          edgeLength K e.1 e.2 (regularTetra α) *
              deriv (fun s => edgeDihedralAngle e.1 e.2 (regularTetra s)) α =
            arcosh (Real.cos α / (1 - 2 * Real.cos α)) / sK := by
        intro e he
        have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp he).2
        have hlen := edgeLength_regularTetra hK
          (le_of_lt (lt_trans h0 hα.1)) (le_of_lt (lt_trans hα.2 hA0_lt_pi)) hloα hhiα hne
        have hev_ang : (fun s => edgeDihedralAngle e.1 e.2 (regularTetra s)) =ᶠ[𝓝 α] id := by
          filter_upwards [hnbhd] with s hs
          have ⟨hs_lo, hs_hi⟩ := hcos_on_Ioo s hs
          exact edgeDihedralAngle_regularTetra
            (le_of_lt (lt_trans h0 hs.1)) (le_of_lt (lt_trans hs.2 hA0_lt_pi)) hs_lo hs_hi hne
        rw [hlen, hev_ang.deriv_eq, deriv_id, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const]
      have hcard : tetraEdges.card = 6 := by decide
      rw [hcard, nsmul_eq_mul]; norm_num
    rw [hsum6] at hsch
    have hderiv_val : deriv (fun s => tetraVolume K (regularTetra s)) α = f' α := by
      have hK_eq : K = -(sK ^ 2) := by
        dsimp only [sK]; rw [Real.sq_sqrt (le_of_lt (neg_pos.mpr hK))]; ring
      apply mul_left_cancel₀ (ne_of_lt hK)
      rw [hsch]
      dsimp only [f']
      rw [hK_eq]
      field_simp [ne_of_gt hsqK_pos]
      ring
    exact (hV_diff.hasDerivAt.congr_deriv hderiv_val).congr_of_eventuallyEq hev_v
  have hf'_cont : ContinuousOn f' (Icc A A₀) := by
    have hcos_Icc (α : ℝ) (hα : α ∈ Icc A A₀) : (1 / 3 : ℝ) ≤ Real.cos α ∧ Real.cos α < 1 / 2 := by
      have hge : (1 / 3 : ℝ) ≤ Real.cos α := by
        rw [← hcos_A0]
        exact Real.antitoneOn_cos
          ⟨le_of_lt (lt_of_lt_of_le h0 hα.1), le_of_lt (lt_of_le_of_lt hα.2 hA0_lt_pi)⟩
          ⟨le_of_lt hA0_pos, le_of_lt hA0_lt_pi⟩ hα.2
      have hle : Real.cos α ≤ Real.cos A :=
        Real.antitoneOn_cos ⟨le_of_lt h0, le_of_lt hpi⟩
          ⟨le_of_lt (lt_of_lt_of_le h0 hα.1), le_of_lt (lt_of_le_of_lt hα.2 hA0_lt_pi)⟩ hα.1
      exact ⟨hge, lt_of_le_of_lt hle hhi⟩
    let g : ℝ → ℝ := fun α => Real.cos α / (1 - 2 * Real.cos α)
    have hg_cont : ContinuousOn g (Icc A A₀) :=
      Real.continuous_cos.continuousOn.div
        (continuousOn_const.sub (continuousOn_const.mul Real.continuous_cos.continuousOn))
        fun α hα => by linarith [(hcos_Icc α hα).2]
    have hg_ge1 (α : ℝ) (hα : α ∈ Icc A A₀) : 1 ≤ g α := by
      dsimp only [g]
      rw [one_le_div (by linarith [(hcos_Icc α hα).2])]
      linarith [(hcos_Icc α hα).1]
    have harg_cont : ContinuousOn (fun α => g α + Real.sqrt (g α ^ 2 - 1)) (Icc A A₀) :=
      hg_cont.add (Real.continuous_sqrt.comp_continuousOn ((hg_cont.pow 2).sub continuousOn_const))
    have harcosh_cont : ContinuousOn (fun α => arcosh (g α)) (Icc A A₀) :=
      harg_cont.log fun α hα => by
        have := hg_ge1 α hα
        linarith [Real.sqrt_nonneg (g α ^ 2 - 1)]
    exact continuousOn_const.mul harcosh_cont
  have hcont_v : ContinuousOn vExt (Icc A A₀) := by
    intro x hx
    by_cases hxA : x = A
    · rw [hxA]
      have hdiffA : DifferentiableAt ℝ (fun s => tetraVolume K (regularTetra s)) A :=
        (differentiableAt_tetraVolume hK (regularTetra_mem_tetraSpace hlo hhi)).comp A
          (differentiableAt_regularTetra hlo hhi)
      have hev : vExt =ᶠ[𝓝 A] fun s => tetraVolume K (regularTetra s) := by
        filter_upwards [isOpen_Iio.mem_nhds hA_lt_A0] with s hs
        simp [vExt, ne_of_lt hs]
      exact (hdiffA.continuousAt.congr hev.symm).continuousWithinAt
    · by_cases hx0 : x = A₀
      · rw [hx0]
        rw [ContinuousWithinAt, Metric.tendsto_nhds]
        intro ε hε
        have h1 := Metric.tendsto_nhds.mp (tendsto_regularTetra_volume_zero hK) ε hε
        rw [eventually_nhdsWithin_iff] at h1 ⊢
        filter_upwards [h1] with y hy hyIcc
        by_cases hy0 : y = A₀
        · rw [hy0, dist_self]; exact hε
        · have hy_lt : y < A₀ := lt_of_le_of_ne hyIcc.2 hy0
          have hvy : vExt y = tetraVolume K (regularTetra y) := by simp [vExt, hy0]
          have hv0 : vExt A₀ = 0 := by simp [vExt]
          rw [hvy, hv0]
          exact hy hy_lt
      · have hx_ioo : x ∈ Ioo A A₀ :=
          ⟨lt_of_le_of_ne hx.1 (Ne.symm hxA), lt_of_le_of_ne hx.2 hx0⟩
        exact (hderiv_Ioo x hx_ioo).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hA_lt_A0)
    hcont_v hderiv_Ioo (hf'_cont.intervalIntegrable_of_Icc (le_of_lt hA_lt_A0))
  have hvA : vExt A = tetraVolume K (regularTetra A) := by simp [vExt, ne_of_lt hA_lt_A0]
  have hv0 : vExt A₀ = 0 := by simp [vExt]
  rw [hvA, hv0, zero_sub] at hftc
  have hsym : ∫ α in A₀..A, f' α = tetraVolume K (regularTetra A) := by
    rw [intervalIntegral.integral_symm, hftc, neg_neg]
  rw [← hsym]
  dsimp only [f']
  rw [intervalIntegral.integral_const_mul]

end HyperbolicSchlafli

end
