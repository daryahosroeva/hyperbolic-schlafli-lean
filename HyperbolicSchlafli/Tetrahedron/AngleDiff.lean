/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Tetrahedron.HemisphereParams
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.Model.HyperboloidModel
public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.Model.Isometries
public import HyperbolicSchlafli.Model.Hyperplanes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# AngleDiff

Smoothness of outward face normals and differentiability of dihedral angles on `𝒰`.
-/

@[expose] public section

noncomputable section

open Finset Set
open scoped Topology

namespace HyperbolicSchlafli

private lemma det_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {M : E → Matrix (Fin n) (Fin n) ℝ} {x : E}
    (hM : ∀ i j, ContDiffAt ℝ ⊤ (fun y => M y i j) x) :
    ContDiffAt ℝ ⊤ (fun y => (M y).det) x := by
  have heq : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M y (σ i) i := by
    funext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have hprod : ∀ s : Finset (Fin n), ContDiffAt ℝ ⊤ (fun y => ∏ i ∈ s, M y (σ i) i) x := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simpa using (contDiffAt_const : ContDiffAt ℝ ⊤ (fun _ : E => (1 : ℝ)) x)
    | insert a s ha ih =>
      have hmul : (fun y => ∏ i ∈ insert a s, M y (σ i) i) =
          fun y => M y (σ a) a * ∏ i ∈ s, M y (σ i) i := by
        funext y; exact Finset.prod_insert ha
      rw [hmul]
      exact (hM (σ a) a).mul ih
  exact hprod Finset.univ

lemma contDiffAt_toHyperboloidFun {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    ContDiffAt ℝ ⊤ toHyperboloidFun p := by
  have hc (k : Fin 3) : ContDiffAt ℝ ⊤ (fun q : Fin 3 → ℝ => q k) p :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (i := k)).contDiffAt
  have hsum : ContDiffAt ℝ ⊤ (fun q : Fin 3 → ℝ => q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) p :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)
  have hz : p 2 ≠ 0 := ne_of_gt hp
  have h2z : 2 * p 2 ≠ 0 := mul_ne_zero two_ne_zero hz
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (hsum.add contDiffAt_const).div (contDiffAt_const.mul (hc 2)) h2z
  · exact (hc 0).div (hc 2) hz
  · exact (hc 1).div (hc 2) hz
  · exact (hsum.sub contDiffAt_const).div (contDiffAt_const.mul (hc 2)) h2z

private lemma contDiffAt_oppFaceNormal {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) (k : Fin 4) :
    ContDiffAt ℝ ⊤ (fun S => oppFaceNormal S k) T := by
  have hV_entry (i j : Fin 4) :
      ContDiffAt ℝ ⊤ (fun S : Fin 4 → Fin 3 → ℝ => hyperboloidVertMat S i j) T :=
    ((contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (i := j)).contDiffAt.comp _
      (contDiffAt_toHyperboloidFun (hT.1 i))).comp T
      (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => Fin 3 → ℝ) (i := i)).contDiffAt
  have hdet_cd : ContDiffAt ℝ ⊤ (fun S => (hyperboloidVertMat S).det) T :=
    det_contDiffAt hV_entry
  have hdet_ne : (hyperboloidVertMat T).det ≠ 0 := hyperboloidVertMat_det_ne_zero hT
  have hadj_entry (r c : Fin 4) :
      ContDiffAt ℝ ⊤ (fun S => (hyperboloidVertMat S).adjugate r c) T := by
    let er : Fin 4 → ℝ := Pi.single r 1
    have heq : (fun S => (hyperboloidVertMat S).adjugate r c) =
        fun S => ((hyperboloidVertMat S).updateRow c er).det := by
      funext S; exact Matrix.adjugate_apply _ r c
    rw [heq]
    refine det_contDiffAt fun i j => ?_
    by_cases hic : i = c
    · subst hic
      have hconst : (fun S : Fin 4 → Fin 3 → ℝ =>
          (hyperboloidVertMat S).updateRow i er i j) = fun _ => er j := by
        funext S; simp
      rw [hconst]; exact contDiffAt_const
    · have hsame : (fun S : Fin 4 → Fin 3 → ℝ =>
          (hyperboloidVertMat S).updateRow c er i j) =
          fun S => hyperboloidVertMat S i j := by
        funext S; simp [Matrix.updateRow_ne hic]
      rw [hsame]; exact hV_entry i j
  have hinv_entry (r : Fin 4) :
      ContDiffAt ℝ ⊤ (fun S => (hyperboloidVertMat S)⁻¹ r k) T := by
    have heq : (fun S => (hyperboloidVertMat S)⁻¹ r k) =
        fun S => ((hyperboloidVertMat S).det)⁻¹ * (hyperboloidVertMat S).adjugate r k := by
      funext S
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact (hdet_cd.inv hdet_ne).mul (hadj_entry r k)
  have hraw : ContDiffAt ℝ ⊤ (fun S => rawOppNormal S k) T := by
    refine contDiffAt_pi.mpr fun i => ?_
    have heq : (fun S => rawOppNormal S k i) =
        fun S => (if i = 0 then (-1 : ℝ) else 1) * (hyperboloidVertMat S)⁻¹ i k := by
      funext S
      fin_cases i <;> simp [rawOppNormal, minkowskiMat, Matrix.mulVec_diagonal]
    rw [heq]
    exact contDiffAt_const.mul (hinv_entry i)
  have hraw_coord (i : Fin 4) : ContDiffAt ℝ ⊤ (fun S => rawOppNormal S k i) T :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (i := i)).contDiffAt.comp T hraw
  have hnorm_cd : ContDiffAt ℝ ⊤
      (fun S => minkowskiInner (rawOppNormal S k) (rawOppNormal S k)) T := by
    have heq : (fun S => minkowskiInner (rawOppNormal S k) (rawOppNormal S k)) =
        fun S => -(rawOppNormal S k 0 * rawOppNormal S k 0) +
          rawOppNormal S k 1 * rawOppNormal S k 1 +
          rawOppNormal S k 2 * rawOppNormal S k 2 +
          rawOppNormal S k 3 * rawOppNormal S k 3 := by
      funext S; unfold minkowskiInner; ring
    rw [heq]
    exact (((((hraw_coord 0).mul (hraw_coord 0)).neg).add ((hraw_coord 1).mul (hraw_coord 1))).add
      ((hraw_coord 2).mul (hraw_coord 2))).add ((hraw_coord 3).mul (hraw_coord 3))
  have hnorm_pos : 0 < minkowskiInner (rawOppNormal T k) (rawOppNormal T k) := by
    by_contra hle
    have hle' : minkowskiInner (rawOppNormal T k) (rawOppNormal T k) ≤ 0 := not_lt.mp hle
    have hsq0 : Real.sqrt (minkowskiInner (rawOppNormal T k) (rawOppNormal T k)) = 0 :=
      Real.sqrt_eq_zero_of_nonpos hle'
    have h0 : oppFaceNormal T k = 0 := by
      unfold oppFaceNormal; rw [hsq0, inv_zero, neg_zero, zero_smul]
    have h1 := oppFaceNormal_norm_eq hT k
    rw [h0] at h1
    simp [minkowskiInner] at h1
  unfold oppFaceNormal
  exact ((hnorm_cd.sqrt (ne_of_gt hnorm_pos)).inv
    (ne_of_gt (Real.sqrt_pos.mpr hnorm_pos))).neg.smul hraw

private lemma minkowskiInner_sq_lt_one_of_orth_hyperboloid
    {v nr ns : Fin 4 → ℝ} (hv : v ∈ hyperboloidSet)
    (hnr : minkowskiInner nr nr = 1) (hns : minkowskiInner ns ns = 1)
    (hvi_r : minkowskiInner nr v = 0) (hvi_s : minkowskiInner ns v = 0)
    (hne : nr ≠ ns) (hne_neg : nr ≠ -ns) :
    (-minkowskiInner nr ns) ^ 2 < 1 := by
  let c := minkowskiInner nr ns
  let w : Fin 4 → ℝ := nr - c • ns
  have hw_coord (m : Fin 4) : w m = nr m - c * ns m := rfl
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hlin : ∀ m : Fin 4, nr m = c * ns m := fun m => by
      have hm : nr m - c * ns m = 0 := congrFun hw0 m
      linarith
    have hc2 : c ^ 2 = 1 := by
      have h1 : minkowskiInner nr nr = c ^ 2 * minkowskiInner ns ns := by
        unfold minkowskiInner
        simp only [hlin]
        ring
      rw [hnr, hns, mul_one] at h1
      exact h1.symm
    have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hc1 : c = 1 := sub_eq_zero.mp h1
      apply hne; ext m; rw [hlin m, hc1, one_mul]
    · have hcm1 : c = -1 := eq_neg_of_add_eq_zero_left h2
      apply hne_neg; ext m; change nr m = -ns m; rw [hlin m, hcm1, neg_one_mul]
  have horth : minkowskiInner w v = 0 := by
    have hexp : minkowskiInner w v = minkowskiInner nr v - c * minkowskiInner ns v := by
      unfold minkowskiInner
      simp only [hw_coord]
      ring
    rw [hexp, hvi_r, hvi_s, mul_zero, sub_zero]
  have hww_pos : 0 < minkowskiInner w w :=
    minkowskiInner_pos_of_orth_hyperboloid hv hw_ne horth
  have hww_eq : minkowskiInner w w = 1 - c ^ 2 := by
    have hexp : minkowskiInner w w =
        minkowskiInner nr nr - 2 * c * minkowskiInner nr ns + c ^ 2 * minkowskiInner ns ns := by
      unfold minkowskiInner
      simp only [hw_coord]
      ring
    rw [hexp, hnr, hns]
    change 1 - 2 * c * c + c ^ 2 * 1 = 1 - c ^ 2
    ring
  change (-c) ^ 2 < 1
  rw [neg_sq]
  linarith

private lemma abs_cos_dihedral_lt_one {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {i j : Fin 4} (hij : i ≠ j) :
    (-minkowskiInner (oppFaceNormal T (otherVerts i j).1)
      (oppFaceNormal T (otherVerts i j).2)) ^ 2 < 1 := by
  let r := (otherVerts i j).1
  let s := (otherVerts i j).2
  have hir : i ≠ r := by
    dsimp only [r]
    fin_cases i <;> fin_cases j <;> simp_all [otherVerts]
  have his : i ≠ s := by
    dsimp only [s]
    fin_cases i <;> fin_cases j <;> simp_all [otherVerts]
  have hrs : r ≠ s := otherVerts_ne hij
  have hne : oppFaceNormal T r ≠ oppFaceNormal T s := by
    intro h
    have h1 := oppFaceNormal_inner_self_neg hT r
    rw [h, oppFaceNormal_inner_vertex hT hrs] at h1
    exact lt_irrefl 0 h1
  have hne_neg : oppFaceNormal T r ≠ -oppFaceNormal T s := by
    intro h
    have h1 := oppFaceNormal_inner_self_neg hT r
    rw [h, minkowskiInner_neg_left, oppFaceNormal_inner_vertex hT hrs, neg_zero] at h1
    exact lt_irrefl 0 h1
  exact minkowskiInner_sq_lt_one_of_orth_hyperboloid
    (toHyperboloidFun_mem (hT.1 i))
    (oppFaceNormal_norm_eq hT r)
    (oppFaceNormal_norm_eq hT s)
    (oppFaceNormal_inner_vertex hT hir)
    (oppFaceNormal_inner_vertex hT his)
    hne hne_neg

private lemma differentiableAt_mul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => f y * g y) x :=
  hf.mul hg

private lemma differentiableAt_arccos_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (h1 : f x ≠ 1) (hm1 : f x ≠ -1) :
    DifferentiableAt ℝ (fun y => Real.arccos (f y)) x :=
  ((Real.hasDerivAt_arccos hm1 h1).hasFDerivAt.comp x hf.hasFDerivAt).differentiableAt

/-- Section 2.5: Fréchet differentiability of dihedral angle `θᵢⱼ` at every point of `𝒰`.

Раздел 2.5: дифференцируемость двугранного угла `θᵢⱼ` в каждой точке пространства `𝒰`. -/
theorem differentiableAt_edgeDihedralAngle {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {i j : Fin 4} (hij : i ≠ j) :
    DifferentiableAt ℝ (edgeDihedralAngle i j) T := by
  let r := (otherVerts i j).1
  let s := (otherVerts i j).2
  have hr : DifferentiableAt ℝ (fun S => oppFaceNormal S r) T :=
    (contDiffAt_oppFaceNormal hT r).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun S => oppFaceNormal S s) T :=
    (contDiffAt_oppFaceNormal hT s).differentiableAt (by simp)
  have hrc (m : Fin 4) : DifferentiableAt ℝ (fun S => oppFaceNormal S r m) T :=
    (ContinuousLinearMap.proj m : (Fin 4 → ℝ) →L[ℝ] ℝ).differentiableAt.comp T hr
  have hsc (m : Fin 4) : DifferentiableAt ℝ (fun S => oppFaceNormal S s m) T :=
    (ContinuousLinearMap.proj m : (Fin 4 → ℝ) →L[ℝ] ℝ).differentiableAt.comp T hs
  have hcos_diff : DifferentiableAt ℝ
      (fun S => -minkowskiInner (oppFaceNormal S r) (oppFaceNormal S s)) T := by
    have heq : (fun S => -minkowskiInner (oppFaceNormal S r) (oppFaceNormal S s)) =
        fun S => oppFaceNormal S r 0 * oppFaceNormal S s 0 -
          oppFaceNormal S r 1 * oppFaceNormal S s 1 -
          oppFaceNormal S r 2 * oppFaceNormal S s 2 -
          oppFaceNormal S r 3 * oppFaceNormal S s 3 := by
      funext S; unfold minkowskiInner; ring
    rw [heq]
    exact (((differentiableAt_mul_real (hrc 0) (hsc 0)).sub
      (differentiableAt_mul_real (hrc 1) (hsc 1))).sub
      (differentiableAt_mul_real (hrc 2) (hsc 2))).sub
      (differentiableAt_mul_real (hrc 3) (hsc 3))
  have hlt1 : (-minkowskiInner (oppFaceNormal T r) (oppFaceNormal T s)) ^ 2 < 1 :=
    abs_cos_dihedral_lt_one hT hij
  have hne1 : -minkowskiInner (oppFaceNormal T r) (oppFaceNormal T s) ≠ 1 := by
    intro h; rw [h] at hlt1; norm_num at hlt1
  have hnem1 : -minkowskiInner (oppFaceNormal T r) (oppFaceNormal T s) ≠ -1 := by
    intro h; rw [h] at hlt1; norm_num at hlt1
  have hedge_eq : edgeDihedralAngle i j =
      fun S => Real.arccos (-minkowskiInner (oppFaceNormal S r) (oppFaceNormal S s)) := by
    funext S; rfl
  rw [hedge_eq]
  exact differentiableAt_arccos_comp hcos_diff hne1 hnem1

end HyperbolicSchlafli

end
