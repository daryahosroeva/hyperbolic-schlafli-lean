/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
import HyperbolicSchlafli.Model.Hyperplanes
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Isometries

Orientation-preserving hyperbolic isometries `Isom⁺(ℍ³) ≃ SO⁺(3, 1)`, elementary generators
in `ℝ³₊`, stabilizer of `(0, 0, 1)`, and invariance of hyperbolic distances, dihedral angles,
and hyperbolic volume.
-/

noncomputable section

open Set MeasureTheory
open scoped Topology

namespace HyperbolicSchlafli

private lemma minkowskiMat_transpose : minkowskiMat.transpose = minkowskiMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiMat]

private lemma minkowskiMat_mul_self : minkowskiMat * minkowskiMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiMat, Matrix.mul_apply, Fin.sum_univ_four]

private lemma minkowskiMat_det : minkowskiMat.det = -1 := by
  simp [minkowskiMat, Matrix.det_diagonal, Fin.prod_univ_four]

private lemma minkowskiInner_eq_dotProduct (u v : Fin 4 → ℝ) :
    minkowskiInner u v = dotProduct u (minkowskiMat.mulVec v) := by
  simp only [minkowskiInner, dotProduct, Matrix.mulVec_diagonal, minkowskiMat, Fin.sum_univ_four]
  simp

private lemma transpose_mul_minkowski_mul_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (M.transpose * minkowskiMat * M) i j =
      -M 0 i * M 0 j + M 1 i * M 1 j + M 2 i * M 2 j + M 3 i * M 3 j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiMat, Matrix.diagonal_apply,
    Fin.sum_univ_four]
  simp

private lemma mul_minkowski_mul_transpose_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (M * minkowskiMat * M.transpose) i j =
      -M i 0 * M j 0 + M i 1 * M j 1 + M i 2 * M j 2 + M i 3 * M j 3 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiMat, Matrix.diagonal_apply,
    Fin.sum_univ_four]
  simp

private lemma neg_minkowskiInner_pos_of_mem {u v : Fin 4 → ℝ}
    (hu : u ∈ hyperboloidSet) (hv : v ∈ hyperboloidSet) :
    0 < -minkowskiInner u v := by
  have hu1 : u 0 ^ 2 = 1 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
    have h := hu.1; unfold minkowskiInner at h; nlinarith
  have hv1 : v 0 ^ 2 = 1 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    have h := hv.1; unfold minkowskiInner at h; nlinarith
  have hcs : (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤
      (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 1 * v 3 - u 3 * v 1),
      sq_nonneg (u 2 * v 3 - u 3 * v 2)]
  have hprod : (u 0 * v 0) ^ 2 =
      (1 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (1 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    rw [mul_pow, hu1, hv1]
  have hlt : (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 < (u 0 * v 0) ^ 2 := by
    nlinarith [hprod, hcs, sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3),
      sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have hpos : 0 < u 0 * v 0 := mul_pos hu.2 hv.2
  have hlt2 : u 1 * v 1 + u 2 * v 2 + u 3 * v 3 < u 0 * v 0 := by nlinarith
  unfold minkowskiInner
  linarith

private lemma det_fin4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det -
      M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det +
      M 0 2 * (M.submatrix Fin.succ (Fin.succAbove 2)).det -
      M 0 3 * (M.submatrix Fin.succ (Fin.succAbove 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

private lemma det_fin4_expand (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
               M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
               M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
               M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
               M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
               M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
               M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  have h0 : M.submatrix Fin.succ (Fin.succAbove 0) =
      Matrix.of ![![M 1 1, M 1 2, M 1 3], ![M 2 1, M 2 2, M 2 3], ![M 3 1, M 3 2, M 3 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h1 : M.submatrix Fin.succ (Fin.succAbove 1) =
      Matrix.of ![![M 1 0, M 1 2, M 1 3], ![M 2 0, M 2 2, M 2 3], ![M 3 0, M 3 2, M 3 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : M.submatrix Fin.succ (Fin.succAbove 2) =
      Matrix.of ![![M 1 0, M 1 1, M 1 3], ![M 2 0, M 2 1, M 2 3], ![M 3 0, M 3 1, M 3 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h3 : M.submatrix Fin.succ (Fin.succAbove 3) =
      Matrix.of ![![M 1 0, M 1 1, M 1 2], ![M 2 0, M 2 1, M 2 2], ![M 3 0, M 3 1, M 3 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [det_fin4, h0, h1, h2, h3]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]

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

private lemma hasFDerivAt_eq_of {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {f' g' : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f f' x) (hfun : f = g) (hder : f' = g') : HasFDerivAt g g' x := by
  subst hfun; subst hder; exact h

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y)
      ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    (hasDerivAt_inv hx).comp_hasFDerivAt x hg
  refine hasFDerivAt_eq_of (hf.mul hinv) ?_ ?_
  · funext y; simp [div_eq_mul_inv]
  · ext v; simp; field_simp [hx]; ring

/-- Сохраняющая ориентацию изометрия пространства ℍ³ как элемент SO⁺(3, 1). -/
@[ext]
structure IsomPos where
  mat : Matrix (Fin 4) (Fin 4) ℝ
  preserves_minkowski : mat.transpose * minkowskiMat * mat = minkowskiMat
  det_eq_one : mat.det = 1
  pos_00 : 0 < mat 0 0

namespace IsomPos

private lemma mul_minkowski_mul_transpose (g : IsomPos) :
    g.mat * minkowskiMat * g.mat.transpose = minkowskiMat := by
  have hL : (minkowskiMat * g.mat.transpose * minkowskiMat) * g.mat = 1 := by
    calc (minkowskiMat * g.mat.transpose * minkowskiMat) * g.mat
      _ = minkowskiMat * (g.mat.transpose * minkowskiMat * g.mat) := by
          simp only [Matrix.mul_assoc]
      _ = minkowskiMat * minkowskiMat := by rw [g.preserves_minkowski]
      _ = 1 := minkowskiMat_mul_self
  have hR : g.mat * (minkowskiMat * g.mat.transpose * minkowskiMat) = 1 :=
    mul_eq_one_of_mul_eq_one hL
  calc g.mat * minkowskiMat * g.mat.transpose
    _ = (g.mat * (minkowskiMat * g.mat.transpose * minkowskiMat)) * minkowskiMat := by
        simp only [Matrix.mul_assoc, minkowskiMat_mul_self, Matrix.mul_one]
    _ = minkowskiMat := by rw [hR, Matrix.one_mul]

private lemma col0_mem (g : IsomPos) : (fun i => g.mat i 0) ∈ hyperboloidSet := by
  refine ⟨?_, g.pos_00⟩
  have h00 := congrFun (congrFun g.preserves_minkowski 0) 0
  rw [transpose_mul_minkowski_mul_apply] at h00
  simpa [minkowskiInner, minkowskiMat] using h00

private lemma row0_neg_mem (g : IsomPos) :
    ![g.mat 0 0, -g.mat 0 1, -g.mat 0 2, -g.mat 0 3] ∈ hyperboloidSet := by
  refine ⟨?_, g.pos_00⟩
  have h00 := congrFun (congrFun g.mul_minkowski_mul_transpose 0) 0
  rw [mul_minkowski_mul_transpose_apply] at h00
  have h00' : -g.mat 0 0 * g.mat 0 0 + g.mat 0 1 * g.mat 0 1 +
      g.mat 0 2 * g.mat 0 2 + g.mat 0 3 * g.mat 0 3 = -1 := by
    simpa [minkowskiMat] using h00
  change -g.mat 0 0 * g.mat 0 0 + (-g.mat 0 1) * (-g.mat 0 1) +
    (-g.mat 0 2) * (-g.mat 0 2) + (-g.mat 0 3) * (-g.mat 0 3) = -1
  linarith

private lemma mulVec_zero_pos (g : IsomPos) {v : Fin 4 → ℝ} (hv : v ∈ hyperboloidSet) :
    0 < g.mat.mulVec v 0 := by
  have hpos := neg_minkowskiInner_pos_of_mem g.row0_neg_mem hv
  have heq : g.mat.mulVec v 0 =
      -minkowskiInner ![g.mat 0 0, -g.mat 0 1, -g.mat 0 2, -g.mat 0 3] v := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, minkowskiInner,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [heq]
  exact hpos

/-- Тождественная изометрия. -/
def id : IsomPos where
  mat := 1
  preserves_minkowski := by simp
  det_eq_one := Matrix.det_one
  pos_00 := by simp

/-- Композиция изометрий. -/
def comp (g₁ g₂ : IsomPos) : IsomPos where
  mat := g₁.mat * g₂.mat
  preserves_minkowski := by
    calc (g₁.mat * g₂.mat).transpose * minkowskiMat * (g₁.mat * g₂.mat)
      _ = g₂.mat.transpose * (g₁.mat.transpose * minkowskiMat * g₁.mat) * g₂.mat := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = g₂.mat.transpose * minkowskiMat * g₂.mat := by rw [g₁.preserves_minkowski]
      _ = minkowskiMat := g₂.preserves_minkowski
  det_eq_one := by rw [Matrix.det_mul, g₁.det_eq_one, g₂.det_eq_one, mul_one]
  pos_00 := by
    have heq : (g₁.mat * g₂.mat) 0 0 = g₁.mat.mulVec (fun i => g₂.mat i 0) 0 := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact g₁.mulVec_zero_pos g₂.col0_mem

/-- Обратная изометрия g⁻¹ = J · gᵀ · J. -/
def inv (g : IsomPos) : IsomPos where
  mat := minkowskiMat * g.mat.transpose * minkowskiMat
  preserves_minkowski := by
    have ht : (minkowskiMat * g.mat.transpose * minkowskiMat).transpose =
        minkowskiMat * g.mat * minkowskiMat := by
      simp only [Matrix.transpose_mul, minkowskiMat_transpose, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    rw [ht]
    calc (minkowskiMat * g.mat * minkowskiMat) * minkowskiMat *
          (minkowskiMat * g.mat.transpose * minkowskiMat)
      _ = minkowskiMat * (g.mat * (minkowskiMat * minkowskiMat) * minkowskiMat * g.mat.transpose) *
            minkowskiMat := by simp only [Matrix.mul_assoc]
      _ = minkowskiMat * (g.mat * minkowskiMat * g.mat.transpose) * minkowskiMat := by
          rw [minkowskiMat_mul_self, Matrix.mul_one]
      _ = minkowskiMat * minkowskiMat * minkowskiMat := by rw [g.mul_minkowski_mul_transpose]
      _ = minkowskiMat := by rw [minkowskiMat_mul_self, Matrix.one_mul]
  det_eq_one := by
    rw [Matrix.det_mul, Matrix.det_mul, minkowskiMat_det, Matrix.det_transpose, g.det_eq_one]
    norm_num
  pos_00 := by
    have heq : (minkowskiMat * g.mat.transpose * minkowskiMat) 0 0 = g.mat 0 0 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiMat, Matrix.diagonal_apply,
        Fin.sum_univ_four]
      simp
    rw [heq]
    exact g.pos_00

theorem inv_comp (g : IsomPos) : g.inv.comp g = IsomPos.id := by
  ext i j
  change ((minkowskiMat * g.mat.transpose * minkowskiMat) * g.mat) i j = (1 : Matrix _ _ ℝ) i j
  have h : (minkowskiMat * g.mat.transpose * minkowskiMat) * g.mat = 1 := by
    calc (minkowskiMat * g.mat.transpose * minkowskiMat) * g.mat
      _ = minkowskiMat * (g.mat.transpose * minkowskiMat * g.mat) := by
          simp only [Matrix.mul_assoc]
      _ = minkowskiMat * minkowskiMat := by rw [g.preserves_minkowski]
      _ = 1 := minkowskiMat_mul_self
  rw [h]

theorem comp_inv (g : IsomPos) : g.comp g.inv = IsomPos.id := by
  ext i j
  have hL : g.inv.mat * g.mat = 1 := congrArg IsomPos.mat g.inv_comp
  have hR : g.mat * g.inv.mat = 1 := mul_eq_one_of_mul_eq_one hL
  exact congrFun (congrFun hR i) j

/-- Изометрия сохраняет скалярное произведение Минковского. -/
theorem minkowskiInner_mulVec (g : IsomPos) (u v : Fin 4 → ℝ) :
    minkowskiInner (g.mat.mulVec u) (g.mat.mulVec v) = minkowskiInner u v := by
  rw [minkowskiInner_eq_dotProduct, minkowskiInner_eq_dotProduct]
  have hdot (w : Fin 4 → ℝ) :
      dotProduct (g.mat.mulVec u) w = dotProduct u (g.mat.transpose.mulVec w) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]
  rw [hdot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, g.preserves_minkowski]

/-- Действие изометрии на верхней полости гиперболоида ℋ³. -/
def actHyperboloid (g : IsomPos) (v : Hyperboloid3) : Hyperboloid3 :=
  ⟨g.mat.mulVec v.1, ⟨by rw [g.minkowskiInner_mulVec, v.2.1], g.mulVec_zero_pos v.2⟩⟩

/-- Действие изометрии в координатах верхнего полупространства ℝ³₊. -/
def actFun (g : IsomPos) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ofHyperboloidFun (g.mat.mulVec (toHyperboloidFun p))

/-- Действие изометрии на типе H3. -/
def actH3 (g : IsomPos) (p : H3) : H3 :=
  ofHyperboloid (g.actHyperboloid (toHyperboloid p))

theorem actFun_mem (g : IsomPos) {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    g.actFun p ∈ upperHalfSpace :=
  ofHyperboloidFun_mem (g.actHyperboloid (toHyperboloid ⟨p, hp⟩)).2

theorem id_actFun {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    IsomPos.id.actFun p = p := by
  have h := congrArg Subtype.val (ofHyperboloid_toHyperboloid ⟨p, hp⟩)
  simpa [actFun, IsomPos.id, ofHyperboloid, toHyperboloid] using h

theorem comp_actFun (g₁ g₂ : IsomPos) {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    (g₁.comp g₂).actFun p = g₁.actFun (g₂.actFun p) := by
  have hv : toHyperboloidFun (g₂.actFun p) = g₂.mat.mulVec (toHyperboloidFun p) :=
    congrArg Subtype.val (toHyperboloid_ofHyperboloid (g₂.actHyperboloid (toHyperboloid ⟨p, hp⟩)))
  have hstep : ofHyperboloidFun (g₁.mat.mulVec (toHyperboloidFun (g₂.actFun p))) =
      ofHyperboloidFun (g₁.mat.mulVec (g₂.mat.mulVec (toHyperboloidFun p))) := by
    rw [hv]
  change ofHyperboloidFun ((g₁.mat * g₂.mat).mulVec (toHyperboloidFun p)) =
    ofHyperboloidFun (g₁.mat.mulVec (toHyperboloidFun (g₂.actFun p)))
  rw [← Matrix.mulVec_mulVec]
  exact hstep.symm

theorem inv_actFun_actFun (g : IsomPos) {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    g.inv.actFun (g.actFun p) = p := by
  rw [← comp_actFun g.inv g hp, inv_comp, id_actFun hp]

theorem actFun_injOn (g : IsomPos) : InjOn g.actFun upperHalfSpace := fun p₁ hp₁ p₂ hp₂ h => by
  rw [← g.inv_actFun_actFun hp₁, ← g.inv_actFun_actFun hp₂, h]

/-- Действие изометрии на ориентированной гиперболической плоскости. -/
def actPlane (g : IsomPos) (H : HyperbolicPlane) : HyperbolicPlane where
  normal := g.mat.mulVec H.normal
  norm_eq := by rw [g.minkowskiInner_mulVec, H.norm_eq]

/-- Горизонтальный параболический сдвиг (x, y, z) ↦ (x + u, y + v, z). -/
def horizShift (u v : ℝ) : IsomPos where
  mat :=
    let r2 := u ^ 2 + v ^ 2
    Matrix.of
      ![![1 + r2 / 2, u, v, -r2 / 2],
        ![u, 1, 0, -u],
        ![v, 0, 1, -v],
        ![r2 / 2, u, v, 1 - r2 / 2]]
  preserves_minkowski := by
    ext i j
    rw [transpose_mul_minkowski_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [minkowskiMat] <;> ring
  det_eq_one := by
    rw [det_fin4_expand]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  pos_00 := by
    change 0 < 1 + (u ^ 2 + v ^ 2) / 2
    positivity

/-- Евклидова гомотетия (x, y, z) ↦ (λx, λy, λz), λ > 0. -/
def homothety (lam : ℝ) (hlam : 0 < lam) : IsomPos where
  mat :=
    let c := (lam + lam⁻¹) / 2
    let s := (lam - lam⁻¹) / 2
    Matrix.of
      ![![c, 0, 0, s],
        ![0, 1, 0, 0],
        ![0, 0, 1, 0],
        ![s, 0, 0, c]]
  preserves_minkowski := by
    have hl : lam ≠ 0 := ne_of_gt hlam
    ext i j
    rw [transpose_mul_minkowski_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [minkowskiMat] <;> field_simp [hl] <;> ring
  det_eq_one := by
    have hl : lam ≠ 0 := ne_of_gt hlam
    rw [det_fin4_expand]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hl]
    ring
  pos_00 := by
    change 0 < (lam + lam⁻¹) / 2
    positivity

/-- Поворот вокруг вертикальной оси Oz на угол φ. -/
def rotZ (φ : ℝ) : IsomPos where
  mat :=
    Matrix.of
      ![![1, 0, 0, 0],
        ![0, Real.cos φ, -Real.sin φ, 0],
        ![0, Real.sin φ, Real.cos φ, 0],
        ![0, 0, 0, 1]]
  preserves_minkowski := by
    have hsc := Real.sin_sq_add_cos_sq φ
    ext i j
    rw [transpose_mul_minkowski_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [minkowskiMat] <;> nlinarith
  det_eq_one := by
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [det_fin4_expand]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith
  pos_00 := by simp

/-- Гиперболическое вращение вокруг базовой точки A₀(0, 0, 1), заданное матрицей R ∈ SO(3). -/
def rotOrigin (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R.transpose * R = 1) (hdet : R.det = 1) : IsomPos where
  mat :=
    Matrix.of
      ![![1, 0, 0, 0],
        ![0, R 0 0, R 0 1, R 0 2],
        ![0, R 1 0, R 1 1, R 1 2],
        ![0, R 2 0, R 2 1, R 2 2]]
  preserves_minkowski := by
    have hentry (i' j' : Fin 3) :
        R 0 i' * R 0 j' + R 1 i' * R 1 j' + R 2 i' * R 2 j' =
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i' j' := by
      have h := congrFun (congrFun hR i') j'
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] using h
    ext i j
    rw [transpose_mul_minkowski_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [minkowskiMat]
    · simpa using hentry 0 0
    · simpa using hentry 0 1
    · simpa using hentry 0 2
    · simpa using hentry 1 0
    · simpa using hentry 1 1
    · simpa using hentry 1 2
    · simpa using hentry 2 0
    · simpa using hentry 2 1
    · simpa using hentry 2 2
  det_eq_one := by
    rw [det_fin4]
    have hsub : (Matrix.of
        ![![(1 : ℝ), 0, 0, 0],
          ![0, R 0 0, R 0 1, R 0 2],
          ![0, R 1 0, R 1 1, R 1 2],
          ![0, R 2 0, R 2 1, R 2 2]]).submatrix
        Fin.succ (Fin.succAbove 0) = R := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hsub, hdet]
    simp
  pos_00 := by simp

/-- Действие горизонтального сдвига в координатах ℝ³₊. -/
theorem horizShift_actFun (u v : ℝ) {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    (horizShift u v).actFun p = ![p 0 + u, p 1 + v, p 2] := by
  have hz : p 2 ≠ 0 := ne_of_gt hp
  ext i
  fin_cases i
  · change ofHyperboloidFun ((horizShift u v).mat.mulVec (toHyperboloidFun p)) 0 = p 0 + u
    simp only [ofHyperboloidFun_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      horizShift, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hz]
    ring
  · change ofHyperboloidFun ((horizShift u v).mat.mulVec (toHyperboloidFun p)) 1 = p 1 + v
    simp only [ofHyperboloidFun_one, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      horizShift, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hz]
    ring
  · change ofHyperboloidFun ((horizShift u v).mat.mulVec (toHyperboloidFun p)) 2 = p 2
    simp only [ofHyperboloidFun_two, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      horizShift, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hz]
    ring

/-- Действие гомотетии в координатах ℝ³₊. -/
theorem homothety_actFun {lam : ℝ} (hlam : 0 < lam) {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    (homothety lam hlam).actFun p = ![lam * p 0, lam * p 1, lam * p 2] := by
  have hz : p 2 ≠ 0 := ne_of_gt hp
  have hl : lam ≠ 0 := ne_of_gt hlam
  ext i
  fin_cases i
  · change ofHyperboloidFun ((homothety lam hlam).mat.mulVec (toHyperboloidFun p)) 0 = lam * p 0
    simp only [ofHyperboloidFun_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      homothety, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hz, hl]
    ring
  · change ofHyperboloidFun ((homothety lam hlam).mat.mulVec (toHyperboloidFun p)) 1 = lam * p 1
    simp only [ofHyperboloidFun_one, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      homothety, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hz, hl]
    ring
  · change ofHyperboloidFun ((homothety lam hlam).mat.mulVec (toHyperboloidFun p)) 2 = lam * p 2
    simp only [ofHyperboloidFun_two, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      homothety, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hz, hl]
    ring

/-- Действие поворота вокруг Oz в координатах ℝ³₊. -/
theorem rotZ_actFun (φ : ℝ) {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    (rotZ φ).actFun p =
      ![p 0 * Real.cos φ - p 1 * Real.sin φ, p 0 * Real.sin φ + p 1 * Real.cos φ, p 2] := by
  have hz : p 2 ≠ 0 := ne_of_gt hp
  ext i
  fin_cases i
  · change ofHyperboloidFun ((rotZ φ).mat.mulVec (toHyperboloidFun p)) 0 =
      p 0 * Real.cos φ - p 1 * Real.sin φ
    simp only [ofHyperboloidFun_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      rotZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hz]
    ring
  · change ofHyperboloidFun ((rotZ φ).mat.mulVec (toHyperboloidFun p)) 1 =
      p 0 * Real.sin φ + p 1 * Real.cos φ
    simp only [ofHyperboloidFun_one, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      rotZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hz]
    ring
  · change ofHyperboloidFun ((rotZ φ).mat.mulVec (toHyperboloidFun p)) 2 = p 2
    simp only [ofHyperboloidFun_two, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      rotZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hz]
    ring

/-- Гиперболическое вращение rotOrigin оставляет на месте точку (0, 0, 1). -/
theorem rotOrigin_fix_base (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R.transpose * R = 1) (hdet : R.det = 1) :
    (rotOrigin R hR hdet).actFun ![0, 0, 1] = ![0, 0, 1] := by
  have hmul : (rotOrigin R hR hdet).mat.mulVec (toHyperboloidFun ![0, 0, 1]) = ![1, 0, 0, 0] := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, toHyperboloidFun, rotOrigin]
  rw [actFun, hmul]
  ext i
  fin_cases i <;> simp [ofHyperboloidFun]

/-- Всякая изометрия, фиксирующая точку (0, 0, 1), является вращением `rotOrigin R`. -/
theorem eq_rotOrigin_of_fix_base (k : IsomPos) (hfix : k.actFun ![0, 0, 1] = ![0, 0, 1]) :
    ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (hdet : R.det = 1),
      k = rotOrigin R hR hdet := by
  have hbase_mem : (![0, 0, 1] : Fin 3 → ℝ) ∈ upperHalfSpace := by change (0 : ℝ) < 1; norm_num
  have hto_base : toHyperboloidFun ![0, 0, 1] = ![1, 0, 0, 0] := by
    ext i; fin_cases i <;> simp [toHyperboloidFun]
  have hv : toHyperboloidFun (k.actFun ![0, 0, 1]) =
      k.mat.mulVec (toHyperboloidFun ![0, 0, 1]) :=
    congrArg Subtype.val
      (toHyperboloid_ofHyperboloid (k.actHyperboloid (toHyperboloid ⟨![0, 0, 1], hbase_mem⟩)))
  have hmul : k.mat.mulVec ![1, 0, 0, 0] = ![1, 0, 0, 0] := by
    rw [hfix, hto_base] at hv
    exact hv.symm
  have hcol0 : k.mat 0 0 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hmul 0
  have hcol1 : k.mat 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hmul 1
  have hcol2 : k.mat 2 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hmul 2
  have hcol3 : k.mat 3 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hmul 3
  have hrow_succ (j : Fin 3) : k.mat 0 j.succ = 0 := by
    have h := congrFun (congrFun k.preserves_minkowski 0) j.succ
    rw [transpose_mul_minkowski_mul_apply, hcol0, hcol1, hcol2, hcol3] at h
    have h0 : minkowskiMat 0 j.succ = 0 := by fin_cases j <;> simp [minkowskiMat]
    rw [h0] at h
    linarith
  have hrow1 : k.mat 0 1 = 0 := hrow_succ 0
  have hrow2 : k.mat 0 2 = 0 := hrow_succ 1
  have hrow3 : k.mat 0 3 = 0 := hrow_succ 2
  let R : Matrix (Fin 3) (Fin 3) ℝ := k.mat.submatrix Fin.succ Fin.succ
  have hR : R.transpose * R = 1 := by
    ext i j
    have h := congrFun (congrFun k.preserves_minkowski i.succ) j.succ
    rw [transpose_mul_minkowski_mul_apply, hrow_succ i, hrow_succ j] at h
    have hdiag : minkowskiMat i.succ j.succ = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      fin_cases i <;> fin_cases j <;> simp [minkowskiMat]
    rw [hdiag] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, R,
      Matrix.submatrix_apply]
    change k.mat 1 i.succ * k.mat 1 j.succ + k.mat 2 i.succ * k.mat 2 j.succ +
      k.mat 3 i.succ * k.mat 3 j.succ = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    linarith
  have hdet : R.det = 1 := by
    have hsub : k.mat.submatrix Fin.succ (Fin.succAbove 0) = R := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hd := k.det_eq_one
    rw [det_fin4, hcol0, hrow1, hrow2, hrow3, hsub] at hd
    linarith
  refine ⟨R, hR, hdet, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotOrigin, R, hcol0, hcol1, hcol2, hcol3, hrow1, hrow2, hrow3]

private def mat3CLM (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    R i 0 • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) +
    R i 1 • (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) +
    R i 2 • (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ)

private lemma mat3CLM_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    mat3CLM R v i = R i 0 * v 0 + R i 1 * v 1 + R i 2 * v 2 := by
  simp [mat3CLM]

private def mat4CLM (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    M i 0 • (ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ) +
    M i 1 • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ) +
    M i 2 • (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ) +
    M i 3 • (ContinuousLinearMap.proj 3 : (Fin 4 → ℝ) →L[ℝ] ℝ)

private lemma mat4CLM_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) :
    mat4CLM M v = M.mulVec v := by
  ext i
  simp [mat4CLM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma det_mat3CLM (R : Matrix (Fin 3) (Fin 3) ℝ) :
    LinearMap.det (mat3CLM R : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = R.det := by
  let b := Pi.basisFun ℝ (Fin 3)
  rw [← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  simp only [b, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    ContinuousLinearMap.coe_coe, mat3CLM_apply]
  fin_cases j <;> simp

private lemma det_smul_id3 (c : ℝ) :
    LinearMap.det ((c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ) :
      (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = c ^ 3 := by
  let b := Pi.basisFun ℝ (Fin 3)
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b
      ((c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ) :
        (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      Matrix.diagonal (fun _ : Fin 3 => c) := by
    ext i j
    simp only [b, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
      ContinuousLinearMap.coe_coe, smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
  ring

/-- Изометрия действует гладко на верхнем полупространстве ℝ³₊. -/
theorem actFun_contDiffOn (g : IsomPos) : ContDiffOn ℝ ⊤ g.actFun upperHalfSpace := by
  have hc (k : Fin 3) : ContDiffOn ℝ ⊤ (fun p : Fin 3 → ℝ => p k) upperHalfSpace :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (i := k)).contDiffOn
  have hne_z : ∀ p ∈ upperHalfSpace, p 2 ≠ 0 := fun _ hp => ne_of_gt hp
  have hne_2z : ∀ p ∈ upperHalfSpace, 2 * p 2 ≠ 0 := fun _ hp =>
    mul_ne_zero two_ne_zero (ne_of_gt hp)
  have hsum : ContDiffOn ℝ ⊤ (fun p : Fin 3 → ℝ => p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) upperHalfSpace :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)
  have hto : ContDiffOn ℝ ⊤ toHyperboloidFun upperHalfSpace := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact (hsum.add contDiffOn_const).div (contDiffOn_const.mul (hc 2)) hne_2z
    · exact (hc 0).div (hc 2) hne_z
    · exact (hc 1).div (hc 2) hne_z
    · exact (hsum.sub contDiffOn_const).div (contDiffOn_const.mul (hc 2)) hne_2z
  have hmul : ContDiffOn ℝ ⊤ (fun p => g.mat.mulVec (toHyperboloidFun p)) upperHalfSpace := by
    have heq : (fun p => g.mat.mulVec (toHyperboloidFun p)) =
        fun p => mat4CLM g.mat (toHyperboloidFun p) := by
      funext p; exact (mat4CLM_apply g.mat _).symm
    rw [heq]
    exact (mat4CLM g.mat).contDiff.comp_contDiffOn hto
  have hm_coord (k : Fin 4) :
      ContDiffOn ℝ ⊤ (fun p => g.mat.mulVec (toHyperboloidFun p) k) upperHalfSpace :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (i := k)).comp_contDiffOn hmul
  have hden : ContDiffOn ℝ ⊤
      (fun p => g.mat.mulVec (toHyperboloidFun p) 0 - g.mat.mulVec (toHyperboloidFun p) 3)
      upperHalfSpace :=
    (hm_coord 0).sub (hm_coord 3)
  have hden_ne : ∀ p ∈ upperHalfSpace,
      g.mat.mulVec (toHyperboloidFun p) 0 - g.mat.mulVec (toHyperboloidFun p) 3 ≠ 0 :=
    fun p hp => ne_of_gt (sub_pos_of_mem_hyperboloid (g.actHyperboloid (toHyperboloid ⟨p, hp⟩)).2)
  refine contDiffOn_pi.mpr fun i => ?_
  fin_cases i
  · exact (hm_coord 1).div hden hden_ne
  · exact (hm_coord 2).div hden hden_ne
  · exact contDiffOn_const.div hden hden_ne

private lemma hasFDerivAt_rotOrigin_base (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R.transpose * R = 1) (hdet : R.det = 1) :
    HasFDerivAt (rotOrigin R hR hdet).actFun (mat3CLM R) ![0, 0, 1] := by
  let basePt : Fin 3 → ℝ := ![0, 0, 1]
  let baseHyp : Fin 4 → ℝ := ![1, 0, 0, 0]
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  let L_to_c : Fin 4 → (Fin 3 → ℝ) →L[ℝ] ℝ := ![0, p0, p1, p2]
  let L_to : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi L_to_c
  have h_to : HasFDerivAt toHyperboloidFun L_to basePt := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · have hnum := ((((p0.hasFDerivAt (x := basePt)).pow 2).add
        ((p1.hasFDerivAt (x := basePt)).pow 2)).add
        ((p2.hasFDerivAt (x := basePt)).pow 2)).add (hasFDerivAt_const (1 : ℝ) basePt)
      have hden := (p2.hasFDerivAt (x := basePt)).const_mul (2 : ℝ)
      refine hasFDerivAt_eq_of (hasFDerivAt_div_real hnum hden (by simp [p2, basePt])) ?_ ?_
      · funext x; simp [toHyperboloidFun, p0, p1, p2]
      · ext v; simp [L_to_c, p0, p1, p2, basePt]; ring
    · refine hasFDerivAt_eq_of
        (hasFDerivAt_div_real (p0.hasFDerivAt (x := basePt)) (p2.hasFDerivAt (x := basePt))
          (by simp [p2, basePt])) ?_ ?_
      · funext x; simp [toHyperboloidFun, p0, p2]
      · ext v; simp [L_to_c, p0, p2, basePt]
    · refine hasFDerivAt_eq_of
        (hasFDerivAt_div_real (p1.hasFDerivAt (x := basePt)) (p2.hasFDerivAt (x := basePt))
          (by simp [p2, basePt])) ?_ ?_
      · funext x; simp [toHyperboloidFun, p1, p2]
      · ext v; simp [L_to_c, p1, p2, basePt]
    · have hnum := ((((p0.hasFDerivAt (x := basePt)).pow 2).add
        ((p1.hasFDerivAt (x := basePt)).pow 2)).add
        ((p2.hasFDerivAt (x := basePt)).pow 2)).sub (hasFDerivAt_const (1 : ℝ) basePt)
      have hden := (p2.hasFDerivAt (x := basePt)).const_mul (2 : ℝ)
      refine hasFDerivAt_eq_of (hasFDerivAt_div_real hnum hden (by simp [p2, basePt])) ?_ ?_
      · funext x; simp [toHyperboloidFun, p0, p1, p2]
      · ext v; simp [L_to_c, p0, p1, p2, basePt]
  let q0 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let q1 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let q2 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  let q3 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 3
  let L_of_c : Fin 3 → (Fin 4 → ℝ) →L[ℝ] ℝ := ![q1, q2, q3 - q0]
  let L_of : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi L_of_c
  have h_of : HasFDerivAt ofHyperboloidFun L_of baseHyp := by
    have hden := (q0.hasFDerivAt (x := baseHyp)).sub (q3.hasFDerivAt (x := baseHyp))
    refine hasFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · refine hasFDerivAt_eq_of
        (hasFDerivAt_div_real (q1.hasFDerivAt (x := baseHyp)) hden (by simp [q0, q3, baseHyp]))
        ?_ ?_
      · funext y; simp [ofHyperboloidFun, q0, q1, q3]
      · ext v; simp [L_of_c, q0, q1, q3, baseHyp]
    · refine hasFDerivAt_eq_of
        (hasFDerivAt_div_real (q2.hasFDerivAt (x := baseHyp)) hden (by simp [q0, q3, baseHyp]))
        ?_ ?_
      · funext y; simp [ofHyperboloidFun, q0, q2, q3]
      · ext v; simp [L_of_c, q0, q2, q3, baseHyp]
    · refine hasFDerivAt_eq_of
        (hasFDerivAt_div_real (hasFDerivAt_const (1 : ℝ) baseHyp) hden (by simp [q0, q3, baseHyp]))
        ?_ ?_
      · funext y; simp [ofHyperboloidFun, q0, q3]
      · ext v; simp [L_of_c, q0, q3, baseHyp]
  have h_to_base : toHyperboloidFun basePt = baseHyp := by
    ext i; fin_cases i <;> simp [toHyperboloidFun, basePt, baseHyp]
  have h_mid_base : (rotOrigin R hR hdet).mat.mulVec baseHyp = baseHyp := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, rotOrigin, baseHyp]
  have h_mid : HasFDerivAt (fun p => (rotOrigin R hR hdet).mat.mulVec (toHyperboloidFun p))
      ((mat4CLM (rotOrigin R hR hdet).mat).comp L_to) basePt := by
    have h1 : HasFDerivAt (fun v => (rotOrigin R hR hdet).mat.mulVec v)
        (mat4CLM (rotOrigin R hR hdet).mat) (toHyperboloidFun basePt) := by
      have heq : (fun v => (rotOrigin R hR hdet).mat.mulVec v) =
          mat4CLM (rotOrigin R hR hdet).mat := by
        funext v; exact (mat4CLM_apply _ v).symm
      rw [heq]
      exact (mat4CLM (rotOrigin R hR hdet).mat).hasFDerivAt
    exact h1.comp basePt h_to
  have h_comp : HasFDerivAt (rotOrigin R hR hdet).actFun
      (L_of.comp ((mat4CLM (rotOrigin R hR hdet).mat).comp L_to)) basePt := by
    have hof' : HasFDerivAt ofHyperboloidFun L_of
        ((rotOrigin R hR hdet).mat.mulVec (toHyperboloidFun basePt)) := by
      rw [h_to_base, h_mid_base]; exact h_of
    exact hof'.comp basePt h_mid
  refine hasFDerivAt_eq_of h_comp rfl ?_
  ext v i
  fin_cases i <;>
    simp [L_of, L_of_c, L_to, L_to_c, mat4CLM_apply, mat3CLM_apply, dotProduct,
      Fin.sum_univ_four, rotOrigin, p0, p1, p2, q0, q1, q2, q3]

/-- Якобиан действия любой изометрии `g ∈ Isom⁺(ℍ³)` в точке `p ∈ ℝ³₊` равен `(g(p)_z / p_z)³`. -/
theorem det_fderiv_actFun (g : IsomPos) {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    LinearMap.det (fderiv ℝ g.actFun p : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      (g.actFun p 2 / p 2) ^ 3 := by
  have hpz : 0 < p 2 := hp
  set q := g.actFun p
  have hqz : 0 < q 2 := g.actFun_mem hp
  have hbase_mem : (![0, 0, 1] : Fin 3 → ℝ) ∈ upperHalfSpace := by change (0 : ℝ) < 1; norm_num
  let t_p : IsomPos := (horizShift (p 0) (p 1)).comp (homothety (p 2) hpz)
  let t_q : IsomPos := (horizShift (q 0) (q 1)).comp (homothety (q 2) hqz)
  have ht_p_eq : ∀ x ∈ upperHalfSpace,
      t_p.actFun x = p 2 • x + ![p 0, p 1, 0] := by
    intro x hx
    have hx2 : 0 < x 2 := hx
    rw [comp_actFun _ _ hx, homothety_actFun hpz hx,
      horizShift_actFun _ _ (by change 0 < p 2 * x 2; positivity)]
    ext i; fin_cases i <;> simp
  have ht_q_eq : ∀ x ∈ upperHalfSpace,
      t_q.actFun x = q 2 • x + ![q 0, q 1, 0] := by
    intro x hx
    have hx2 : 0 < x 2 := hx
    rw [comp_actFun _ _ hx, homothety_actFun hqz hx,
      horizShift_actFun _ _ (by change 0 < q 2 * x 2; positivity)]
    ext i; fin_cases i <;> simp
  have ht_p_base : t_p.actFun ![0, 0, 1] = p := by
    rw [ht_p_eq _ hbase_mem]; ext i; fin_cases i <;> simp
  have ht_q_base : t_q.actFun ![0, 0, 1] = q := by
    rw [ht_q_eq _ hbase_mem]; ext i; fin_cases i <;> simp
  have ht_p_inv_eq : ∀ x ∈ upperHalfSpace,
      t_p.inv.actFun x = (p 2)⁻¹ • (x - ![p 0, p 1, 0]) := by
    intro x hx
    let y : Fin 3 → ℝ := (p 2)⁻¹ • (x - ![p 0, p 1, 0])
    have hy : y ∈ upperHalfSpace := by
      change 0 < (p 2)⁻¹ * (x 2 - 0)
      have hx2 : 0 < x 2 := hx
      positivity
    have hty : t_p.actFun y = x := by
      rw [ht_p_eq y hy]
      ext i
      fin_cases i
      · change p 2 * ((p 2)⁻¹ * (x 0 - p 0)) + p 0 = x 0
        field_simp [ne_of_gt hpz]; ring
      · change p 2 * ((p 2)⁻¹ * (x 1 - p 1)) + p 1 = x 1
        field_simp [ne_of_gt hpz]; ring
      · change p 2 * ((p 2)⁻¹ * (x 2 - 0)) + 0 = x 2
        field_simp [ne_of_gt hpz]; ring
    have hinv := t_p.inv_actFun_actFun hy
    rw [hty] at hinv
    exact hinv
  have ht_p_inv_p : t_p.inv.actFun p = ![0, 0, 1] := by
    rw [ht_p_inv_eq p hp]
    ext i
    fin_cases i
    · change (p 2)⁻¹ * (p 0 - p 0) = 0; simp
    · change (p 2)⁻¹ * (p 1 - p 1) = 0; simp
    · change (p 2)⁻¹ * (p 2 - 0) = 1; simp [inv_mul_cancel₀ (ne_of_gt hpz)]
  let k : IsomPos := t_q.inv.comp (g.comp t_p)
  have hk_fix : k.actFun ![0, 0, 1] = ![0, 0, 1] := by
    rw [comp_actFun _ _ hbase_mem, comp_actFun _ _ hbase_mem, ht_p_base]
    change t_q.inv.actFun q = ![0, 0, 1]
    rw [← ht_q_base, t_q.inv_actFun_actFun hbase_mem]
  rcases eq_rotOrigin_of_fix_base k hk_fix with ⟨R, hR, hdetR, hk_eq⟩
  have hfactor : EqOn g.actFun (t_q.actFun ∘ k.actFun ∘ t_p.inv.actFun) upperHalfSpace := by
    intro x hx
    have h1 : t_q.comp (k.comp t_p.inv) = g := by
      ext i j
      have hm : t_q.mat * ((t_q.inv.mat * (g.mat * t_p.mat)) * t_p.inv.mat) = g.mat := by
        have hqI : t_q.mat * t_q.inv.mat = 1 := congrArg IsomPos.mat t_q.comp_inv
        have hpI : t_p.mat * t_p.inv.mat = 1 := congrArg IsomPos.mat t_p.comp_inv
        calc t_q.mat * ((t_q.inv.mat * (g.mat * t_p.mat)) * t_p.inv.mat)
          _ = (t_q.mat * t_q.inv.mat) * g.mat * (t_p.mat * t_p.inv.mat) := by
              simp only [Matrix.mul_assoc]
          _ = g.mat := by rw [hqI, hpI, Matrix.one_mul, Matrix.mul_one]
      exact hm ▸ rfl
    change g.actFun x = t_q.actFun (k.actFun (t_p.inv.actFun x))
    rw [← h1, comp_actFun t_q (k.comp t_p.inv) hx, comp_actFun k t_p.inv hx]
  have hd_tpinv : HasFDerivAt t_p.inv.actFun
      ((p 2)⁻¹ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) p := by
    have haff : HasFDerivAt (fun x : Fin 3 → ℝ => (p 2)⁻¹ • (x - ![p 0, p 1, 0]))
        ((p 2)⁻¹ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) p :=
      hasFDerivAt_eq_of
        (((hasFDerivAt_id p).sub (hasFDerivAt_const (![p 0, p 1, 0] : Fin 3 → ℝ) p)).const_smul
          (p 2)⁻¹)
        (by funext x; rfl)
        (by ext v i; simp)
    exact haff.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_upperHalfSpace.mem_nhds hp) ht_p_inv_eq)
  have hd_k : HasFDerivAt k.actFun (mat3CLM R) (t_p.inv.actFun p) := by
    rw [ht_p_inv_p, hk_eq]
    exact hasFDerivAt_rotOrigin_base R hR hdetR
  have hd_tq : HasFDerivAt t_q.actFun
      (q 2 • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (k.actFun (t_p.inv.actFun p)) := by
    rw [ht_p_inv_p, hk_fix]
    have haff : HasFDerivAt (fun x : Fin 3 → ℝ => q 2 • x + ![q 0, q 1, 0])
        (q 2 • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) ![0, 0, 1] :=
      hasFDerivAt_eq_of
        (((hasFDerivAt_id (![0, 0, 1] : Fin 3 → ℝ)).const_smul (q 2)).add
          (hasFDerivAt_const (![q 0, q 1, 0] : Fin 3 → ℝ) ![0, 0, 1]))
        (by funext x; rfl)
        (by ext v i; simp)
    exact haff.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_upperHalfSpace.mem_nhds hbase_mem) ht_q_eq)
  have hd_g : HasFDerivAt g.actFun
      ((q 2 • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).comp
        ((mat3CLM R).comp ((p 2)⁻¹ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)))) p :=
    (hd_tq.comp p (hd_k.comp p hd_tpinv)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_upperHalfSpace.mem_nhds hp) hfactor)
  rw [hd_g.fderiv]
  let A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := q 2 • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
  let B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := mat3CLM R
  let C : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (p 2)⁻¹ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
  have hcomp_lin :
      ((A.comp (B.comp C) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).comp
        ((B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).comp (C : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) := by
    ext x; rfl
  change LinearMap.det
      ((A.comp (B.comp C) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = _
  rw [hcomp_lin, LinearMap.det_comp, LinearMap.det_comp, det_smul_id3, det_mat3CLM, hdetR,
    det_smul_id3]
  field_simp [ne_of_gt hpz]

/-- Инвариантность гиперболического расстояния относительно Isom⁺(ℍ³). -/
theorem hypDistK_map (g : IsomPos) (K : ℝ) (p q : H3) :
    hypDistK K (g.actH3 p) (g.actH3 q) = hypDistK K p q := by
  unfold hypDistK hypDist actH3
  rw [toHyperboloid_ofHyperboloid, toHyperboloid_ofHyperboloid]
  change arcosh (-minkowskiInner (g.mat.mulVec (toHyperboloid p).1)
      (g.mat.mulVec (toHyperboloid q).1)) / Real.sqrt (-K) = _
  rw [g.minkowskiInner_mulVec]

/-- Инвариантность двугранных углов относительно Isom⁺(ℍ³). -/
theorem dihedralAngle_map (g : IsomPos) (H₁ H₂ : HyperbolicPlane) :
    dihedralAngle (g.actPlane H₁) (g.actPlane H₂) = dihedralAngle H₁ H₂ := by
  unfold dihedralAngle actPlane
  rw [g.minkowskiInner_mulVec]

/-- Инвариантность гиперболического объема относительно Isom⁺(ℍ³). -/
theorem hypVolume_image (g : IsomPos) {K : ℝ} (hK : K < 0)
    {S : Set (Fin 3 → ℝ)} (hS : S ⊆ upperHalfSpace) (hm : MeasurableSet S) :
    hypVolume K (g.actFun '' S) = hypVolume K S := by
  unfold hypVolume
  have hf' : ∀ p ∈ S, HasFDerivWithinAt g.actFun (fderiv ℝ g.actFun p) S p := fun p hp =>
    ((g.actFun_contDiffOn.contDiffAt (isOpen_upperHalfSpace.mem_nhds (hS hp))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hm hf'
    (g.actFun_injOn.mono hS)]
  refine setIntegral_congr_fun hm fun p hp => ?_
  have hpz : 0 < p 2 := hS hp
  have hqz : 0 < g.actFun p 2 := g.actFun_mem (hS hp)
  have hdet := g.det_fderiv_actFun (hS hp)
  change |LinearMap.det (fderiv ℝ g.actFun p : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))| *
      volumeDensity K (g.actFun p) = volumeDensity K p
  rw [hdet, abs_of_pos (by positivity)]
  unfold volumeDensity
  have hsq : Real.sqrt (-K) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hK))
  field_simp [ne_of_gt hpz, ne_of_gt hqz, hsq]

end IsomPos

end HyperbolicSchlafli

end
