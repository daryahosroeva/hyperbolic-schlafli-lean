/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.MathlibAux
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.GramSforza.GramMatrix

import HyperbolicSchlafli.Model.UpperHalfSpace
import HyperbolicSchlafli.Model.HyperboloidModel
import HyperbolicSchlafli.Model.Isometries
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GramHyperboloid

Complete proof of Theorem 4.1.1 for any compact non-degenerate hyperbolic tetrahedron `T ∈ 𝒰`:
- `(i)` `det G(T) < 0`;
- `(ii)` all cofactors `c_{ij}` of `G(T)` are strictly positive (`c_{ii} > 0`);
- `(iii)` `cosh (l_{ij} · √(-K)) = c_{ij} / √(c_{ii} c_{jj})` (Eq. (4.1.3)).
-/

@[expose] public section

noncomputable section

set_option linter.style.longLine false

open Finset Matrix

namespace HyperbolicSchlafli

private lemma mul_eq_one_of_mul_eq_one {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (h : A * B = 1) : B * A = 1 := by
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hBne : B.det ≠ 0 := fun hb => by rw [hb, mul_zero] at hdet; norm_num at hdet
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr hBne
  have hAeq : A = B⁻¹ := by
    calc A = A * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv B hB, Matrix.mul_one]
      _ = (A * B) * B⁻¹ := by rw [Matrix.mul_assoc]
      _ = B⁻¹ := by rw [h, Matrix.one_mul]
  rw [hAeq]
  exact Matrix.mul_nonsing_inv B hB

/-- Неравенство Коши–Буняковского на верхней полости гиперболоида:
`-⟨Φ(p), Φ(q)⟩ ≥ 1` для любых `p, q ∈ ℝ³₊`. -/
lemma neg_minkowskiInner_toHyperboloid_ge_one {p q : Fin 3 → ℝ}
    (hp : p ∈ upperHalfSpace) (hq : q ∈ upperHalfSpace) :
    1 ≤ -minkowskiInner (toHyperboloidFun p) (toHyperboloidFun q) := by
  set u := toHyperboloidFun p
  set v := toHyperboloidFun q
  have hu := toHyperboloidFun_mem hp
  have hv := toHyperboloidFun_mem hq
  have hu_eq : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = u 0 ^ 2 - 1 := by
    have := hu.1; unfold minkowskiInner at this; linarith
  have hv_eq : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = v 0 ^ 2 - 1 := by
    have := hv.1; unfold minkowskiInner at this; linarith
  have hu0_ge : 1 ≤ u 0 := by
    have hsq : 1 ≤ u 0 ^ 2 := by
      nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
    nlinarith [hu.2]
  have hv0_ge : 1 ≤ v 0 := by
    have hsq : 1 ≤ v 0 ^ 2 := by
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    nlinarith [hv.2]
  have hcs : (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤
      (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 1 * v 3 - u 3 * v 1),
      sq_nonneg (u 2 * v 3 - u 3 * v 2)]
  have hbound : (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤ (u 0 * v 0 - 1) ^ 2 := by
    rw [hu_eq, hv_eq] at hcs
    nlinarith [sq_nonneg (u 0 - v 0)]
  have huv_nn : 0 ≤ u 0 * v 0 - 1 := by nlinarith
  have hdot_le : u 1 * v 1 + u 2 * v 2 + u 3 * v 3 ≤ u 0 * v 0 - 1 := by nlinarith
  unfold minkowskiInner
  linarith

/-- Основное двойственное тождество между матрицей Грама граней `G(T)` и матрицей Грама
вершин `G_V(T)` на гиперболоиде. -/
private lemma tetraGramMatrix_duality {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    (tetraGramMatrix T).det < 0 ∧
    ∃ d : Fin 4 → ℝ, (∀ i, 0 < d i) ∧
      ∀ i j : Fin 4,
        cofactorMat (tetraGramMatrix T) i j =
          (-(tetraGramMatrix T).det / (d i * d j)) *
            (-minkowskiInner (toHyperboloidFun (T i)) (toHyperboloidFun (T j))) := by
  let E : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (oppFaceNormal T)
  let V : Matrix (Fin 4) (Fin 4) ℝ := hyperboloidVertMat T
  let d : Fin 4 → ℝ := fun i => -minkowskiInner (oppFaceNormal T i) (toHyperboloidFun (T i))
  have hd_pos (i : Fin 4) : 0 < d i := neg_pos.mpr (oppFaceNormal_inner_self_neg hT i)
  let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d
  let Dinv : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal (fun i => (d i)⁻¹)
  let GV : Matrix (Fin 4) (Fin 4) ℝ := V * minkowskiMat * V.transpose
  have hG_eq : tetraGramMatrix T = E * minkowskiMat * E.transpose := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, tetraGramMatrix_apply, minkowskiInner_eq_dotProduct]
    rfl
  have hGV_apply (i j : Fin 4) :
      GV i j = minkowskiInner (toHyperboloidFun (T i)) (toHyperboloidFun (T j)) := by
    dsimp only [GV]
    rw [Matrix.mul_assoc, Matrix.mul_apply, minkowskiInner_eq_dotProduct]
    rfl
  have hEJV : E * minkowskiMat * V.transpose = -D := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hdot : ∑ r : Fin 4, E i r * (minkowskiMat * V.transpose) r j =
        dotProduct (oppFaceNormal T i) (minkowskiMat.mulVec (toHyperboloidFun (T j))) := rfl
    rw [hdot, ← minkowskiInner_eq_dotProduct]
    simp only [D, Matrix.neg_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [d]
    · simp only [hij, ↓reduceIte, neg_zero]
      exact oppFaceNormal_inner_vertex hT (Ne.symm hij)
  have hdet_EJV : (E * minkowskiMat * V.transpose).det = (-D).det := congrArg Matrix.det hEJV
  rw [Matrix.det_mul, Matrix.det_mul, minkowskiMat_det, Matrix.det_transpose, Matrix.det_neg,
    Fintype.card_fin] at hdet_EJV
  have hD_det_pos : 0 < D.det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => hd_pos i
  have hE_det_ne : E.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hdet_EJV
    norm_num at hdet_EJV
    linarith
  have hG_det : (tetraGramMatrix T).det = -(E.det ^ 2) := by
    rw [hG_eq, Matrix.det_mul, Matrix.det_mul, minkowskiMat_det, Matrix.det_transpose]
    ring
  have hG_det_neg : (tetraGramMatrix T).det < 0 := by
    rw [hG_det]
    linarith [sq_pos_of_ne_zero hE_det_ne]
  have hD_Dinv : D * Dinv = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (ne_of_gt (hd_pos i))
    · rfl
  have hDinv_D : Dinv * D = 1 := mul_eq_one_of_mul_eq_one hD_Dinv
  have hleft_one : (-(Dinv * E * minkowskiMat)) * V.transpose = 1 := by
    calc (-(Dinv * E * minkowskiMat)) * V.transpose
      _ = -(Dinv * (E * minkowskiMat * V.transpose)) := by simp [Matrix.mul_assoc]
      _ = -(Dinv * (-D)) := by rw [hEJV]
      _ = Dinv * D := by simp
      _ = 1 := hDinv_D
  have hright_one : V.transpose * (-(Dinv * E * minkowskiMat)) = 1 :=
    mul_eq_one_of_mul_eq_one hleft_one
  have hVt_Dinv_E : V.transpose * Dinv * E = -minkowskiMat := by
    calc V.transpose * Dinv * E
      _ = (V.transpose * Dinv * E) * (minkowskiMat * minkowskiMat) := by
          rw [minkowskiMat_mul_self, Matrix.mul_one]
      _ = -(V.transpose * (-(Dinv * E * minkowskiMat))) * minkowskiMat := by
          simp [Matrix.mul_assoc]
      _ = -1 * minkowskiMat := by rw [hright_one]
      _ = -minkowskiMat := by simp
  have hEt_Dinv_V : E.transpose * Dinv * V = -minkowskiMat := by
    have h := congrArg Matrix.transpose hVt_Dinv_E
    have hDinvT : Dinv.transpose = Dinv := Matrix.diagonal_transpose _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDinvT, Matrix.transpose_neg,
      minkowskiMat_transpose, Matrix.mul_assoc] at h
    simpa only [Matrix.mul_assoc] using h
  have hG_inv_eq : tetraGramMatrix T * (Dinv * GV * Dinv) = 1 := by
    calc tetraGramMatrix T * (Dinv * GV * Dinv)
      _ = E * minkowskiMat * (E.transpose * Dinv * V) * minkowskiMat * V.transpose * Dinv := by
          simp only [hG_eq, GV, Matrix.mul_assoc]
      _ = E * minkowskiMat * (-minkowskiMat) * minkowskiMat * V.transpose * Dinv := by
          rw [hEt_Dinv_V]
      _ = -(E * (minkowskiMat * minkowskiMat) * minkowskiMat * V.transpose * Dinv) := by
          simp [Matrix.mul_assoc]
      _ = -(E * minkowskiMat * V.transpose) * Dinv := by
          rw [minkowskiMat_mul_self, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = -(-D) * Dinv := by rw [hEJV]
      _ = D * Dinv := by simp
      _ = 1 := hD_Dinv
  have hG_inv_left : (Dinv * GV * Dinv) * tetraGramMatrix T = 1 :=
    mul_eq_one_of_mul_eq_one hG_inv_eq
  have hadj : cofactorMat (tetraGramMatrix T) =
      (tetraGramMatrix T).det • (Dinv * GV * Dinv) := by
    calc cofactorMat (tetraGramMatrix T)
      _ = 1 * (tetraGramMatrix T).adjugate := (Matrix.one_mul _).symm
      _ = ((Dinv * GV * Dinv) * tetraGramMatrix T) * (tetraGramMatrix T).adjugate := by
          rw [hG_inv_left]
      _ = (Dinv * GV * Dinv) * (tetraGramMatrix T * (tetraGramMatrix T).adjugate) := by
          rw [Matrix.mul_assoc]
      _ = (Dinv * GV * Dinv) * ((tetraGramMatrix T).det • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
          rw [Matrix.mul_adjugate]
      _ = (tetraGramMatrix T).det • (Dinv * GV * Dinv) := by
          rw [Matrix.mul_smul, Matrix.mul_one]
  refine ⟨hG_det_neg, d, hd_pos, fun i j => ?_⟩
  rw [hadj]
  simp only [Matrix.smul_apply, smul_eq_mul, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal,
    hGV_apply]
  rw [div_eq_mul_inv, mul_inv]
  ring

/-! ### Теорема 4.1.1: знак `det G`, положительность `c_{ij}` и формула длин ребер -/

/-- Theorem 4.1.1 (i): the Gram matrix determinant of a compact tetrahedron is negative
(`det G < 0`).

Теорема 4.1.1 (i): определитель матрицы Грама компактного тетраэдра строго отрицателен. -/
theorem tetraGramMatrix_det_neg {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    (tetraGramMatrix T).det < 0 :=
  (tetraGramMatrix_duality hT).1

/-- Theorem 4.1.1 (ii): all cofactors `c_{ij}` of `G(T)` are strictly positive (`c_{ii} > 0`).

Теорема 4.1.1 (ii): все алгебраические дополнения `c_{ij}` матрицы Грама строго положительны. -/
theorem tetraGramMatrix_cofactor_pos {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (i j : Fin 4) :
    0 < cofactorMat (tetraGramMatrix T) i j := by
  rcases tetraGramMatrix_duality hT with ⟨hdet, d, hd_pos, hadj⟩
  rw [hadj i j]
  have hscale : 0 < -(tetraGramMatrix T).det / (d i * d j) :=
    div_pos (neg_pos.mpr hdet) (mul_pos (hd_pos i) (hd_pos j))
  have hge1 : 1 ≤ -minkowskiInner (toHyperboloidFun (T i)) (toHyperboloidFun (T j)) :=
    neg_minkowskiInner_toHyperboloid_ge_one (hT.1 i) (hT.1 j)
  exact mul_pos hscale (by linarith)

/-- Theorem 4.1.1 (iii), Eq. (4.3): `cosh(l_{ij} · √(-K)) = c_{ij} / √(c_{ii} c_{jj})`.

Теорема 4.1.1 (iii), формула (4.3): `ch(l_{ij} · √(-K)) = c_{ij} / √(c_{ii} c_{jj})`. -/
theorem tetraGramMatrix_cosh_edgeLength {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {K : ℝ} (hK : K < 0) (i j : Fin 4) :
    Real.cosh (edgeLength K i j T * Real.sqrt (-K)) =
      cofactorMat (tetraGramMatrix T) i j /
        Real.sqrt (cofactorMat (tetraGramMatrix T) i i *
          cofactorMat (tetraGramMatrix T) j j) := by
  rcases tetraGramMatrix_duality hT with ⟨hdet, d, hd_pos, hadj⟩
  have hsqK : Real.sqrt (-K) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hK))
  have hlhs : Real.cosh (edgeLength K i j T * Real.sqrt (-K)) =
      -minkowskiInner (toHyperboloidFun (T i)) (toHyperboloidFun (T j)) := by
    unfold edgeLength
    rw [div_mul_cancel₀ _ hsqK]
    exact cosh_arcosh (neg_minkowskiInner_toHyperboloid_ge_one (hT.1 i) (hT.1 j))
  rw [hlhs, hadj i j, hadj i i, hadj j j, (toHyperboloidFun_mem (hT.1 i)).1,
    (toHyperboloidFun_mem (hT.1 j)).1]
  simp only [neg_neg, mul_one]
  have hscale_pos : 0 < -(tetraGramMatrix T).det / (d i * d j) :=
    div_pos (neg_pos.mpr hdet) (mul_pos (hd_pos i) (hd_pos j))
  have hprod :
      (-(tetraGramMatrix T).det / (d i * d i)) * (-(tetraGramMatrix T).det / (d j * d j)) =
        (-(tetraGramMatrix T).det / (d i * d j)) ^ 2 := by
    field_simp [ne_of_gt (hd_pos i), ne_of_gt (hd_pos j)]
  rw [hprod, Real.sqrt_sq (le_of_lt hscale_pos),
    mul_div_cancel_left₀ _ (ne_of_gt hscale_pos)]

/-- Theorem 4.1.1 (corollary): explicit edge-length formula via `arcosh` and cofactors.

Теорема 4.1.1 (следствие): явное выражение длины ребра через `arch` и дополнения `c_{ij}`. -/
theorem tetraGramMatrix_edgeLength_eq_arcosh {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {K : ℝ} (hK : K < 0) (i j : Fin 4) :
    edgeLength K i j T =
      arcosh (cofactorMat (tetraGramMatrix T) i j /
        Real.sqrt (cofactorMat (tetraGramMatrix T) i i *
          cofactorMat (tetraGramMatrix T) j j)) / Real.sqrt (-K) := by
  have hsqK_pos : 0 < Real.sqrt (-K) := Real.sqrt_pos.mpr (neg_pos.mpr hK)
  have hcosh := tetraGramMatrix_cosh_edgeLength hT hK i j
  rw [← hcosh]
  have hlen_nn : 0 ≤ edgeLength K i j T * Real.sqrt (-K) := by
    unfold edgeLength
    rw [div_mul_cancel₀ _ (ne_of_gt hsqK_pos)]
    unfold arcosh
    have hge1 := neg_minkowskiInner_toHyperboloid_ge_one (hT.1 i) (hT.1 j)
    have hinner := -minkowskiInner (toHyperboloidFun (T i)) (toHyperboloidFun (T j))
    have hge1 := neg_minkowskiInner_toHyperboloid_ge_one (hT.1 i) (hT.1 j)
    have hsqrt_nn :
        0 ≤ Real.sqrt ((-minkowskiInner (toHyperboloidFun (T i)) (toHyperboloidFun (T j))) ^ 2 - 1)
        := Real.sqrt_nonneg _
    exact Real.log_nonneg (by linarith)
  rw [arcosh_cosh hlen_nn, mul_div_cancel_right₀ _ (ne_of_gt hsqK_pos)]

/-- Theorem 4.1.1, Eq. (4.3): combined statement of Gram determinant sign, cofactors, and edge
lengths.

Теорема 4.1.1, формула (4.3): сводная формулировка о знаке `det G`, минорах и длинах ребер. -/
theorem gram_lengths_theorem {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {K : ℝ} (hK : K < 0) :
    (tetraGramMatrix T).det < 0 ∧
    (∀ i : Fin 4, 0 < cofactorMat (tetraGramMatrix T) i i) ∧
    (∀ i j : Fin 4,
      Real.cosh (edgeLength K i j T * Real.sqrt (-K)) =
        cofactorMat (tetraGramMatrix T) i j /
          Real.sqrt (cofactorMat (tetraGramMatrix T) i i *
            cofactorMat (tetraGramMatrix T) j j)) :=
  ⟨tetraGramMatrix_det_neg hT, fun i => tetraGramMatrix_cofactor_pos hT i i,
    fun i j => tetraGramMatrix_cosh_edgeLength hT hK i j⟩

end HyperbolicSchlafli

end
