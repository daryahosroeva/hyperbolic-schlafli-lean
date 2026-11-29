/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Polyhedron.AbstractComplex
public import HyperbolicSchlafli.Polyhedron.ConvexPolyhedron
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.Model.KleinModel
public import HyperbolicSchlafli.Tetrahedron.CubeParam
public import HyperbolicSchlafli.Model.HyperboloidModel
public import HyperbolicSchlafli.MathlibAux
public import HyperbolicSchlafli.Model.Isometries
public import HyperbolicSchlafli.Model.Hyperplanes
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# ConeTriangulation

Layer 2 (concrete geometry) for Chapter 3:
- constructive cone triangulation of a compact convex hyperbolic polyhedron `P` from a base
  vertex `v₀ ∈ 𝒱(P)` via fan triangulation of opposite faces in the Klein ball model
  (Proposition 3.1.1).
-/

@[expose] public section

noncomputable section

open Finset Set MeasureTheory
open scoped Topology

namespace HyperbolicSchlafli

/-! ### Алгебра 3D-определителя и веерная триангуляция строго выпуклого многоугольника в 𝕂³ -/

lemma det3_eq (a b c : Fin 3 → ℝ) :
    det3 a b c =
      a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 +
        a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0 := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]

lemma det3_self_right (a b : Fin 3 → ℝ) : det3 a b b = 0 := by
  simp only [det3_eq]; ring

lemma det3_self_left_right (a b : Fin 3 → ℝ) : det3 a b a = 0 := by
  simp only [det3_eq]; ring

lemma pair_symm_fun_eq {α : Type*} [DecidableEq α] (f : α → α → ℝ)
    (hf : ∀ x y, f x y = f y x) {a b u v : α}
    (hpair : ({a, b} : Finset α) = {u, v}) :
    f a b = f u v := by
  have hm1 : a ∈ ({u, v} : Finset α) := by rw [← hpair]; simp
  have hm2 : b ∈ ({u, v} : Finset α) := by rw [← hpair]; simp
  have hu : u ∈ ({a, b} : Finset α) := by rw [hpair]; simp
  have hv : v ∈ ({a, b} : Finset α) := by rw [hpair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hu hv
  rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
  · rcases hv with rfl | rfl <;> rfl
  · rfl
  · exact hf _ _
  · rcases hu with rfl | rfl <;> rfl

private lemma det3_sum_right {ι : Type*} (s : Finset ι) (a b : Fin 3 → ℝ)
    (w : ι → ℝ) (u : ι → Fin 3 → ℝ) :
    det3 a b (∑ j ∈ s, w j • u j) = ∑ j ∈ s, w j * det3 a b (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det3_eq]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
    simp only [det3_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma det3_orth_factor {ν a b c : Fin 3 → ℝ}
    (hb : ν 0 * b 0 + ν 1 * b 1 + ν 2 * b 2 = 0)
    (hc : ν 0 * c 0 + ν 1 * c 1 + ν 2 * c 2 = 0) :
    (ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2) * det3 a b c =
      (ν 0 * a 0 + ν 1 * a 1 + ν 2 * a 2) * det3 ν b c := by
  simp only [det3_eq]
  linear_combination
    (a 0 * ν 1 * c 2 - a 0 * ν 2 * c 1 - a 1 * ν 0 * c 2 +
      a 1 * ν 2 * c 0 + a 2 * ν 0 * c 1 - a 2 * ν 1 * c 0) * hb -
    (a 0 * ν 1 * b 2 - a 0 * ν 2 * b 1 - a 1 * ν 0 * b 2 +
      a 1 * ν 2 * b 0 + a 2 * ν 0 * b 1 - a 2 * ν 1 * b 0) * hc

lemma cramer_in_plane {ν v e₁ e₂ : Fin 3 → ℝ}
    (hν : 0 < ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2)
    (hv : ν 0 * v 0 + ν 1 * v 1 + ν 2 * v 2 = 0)
    (h1 : ν 0 * e₁ 0 + ν 1 * e₁ 1 + ν 2 * e₁ 2 = 0)
    (h2 : ν 0 * e₂ 0 + ν 1 * e₂ 1 + ν 2 * e₂ 2 = 0) :
    det3 ν e₁ e₂ • v = det3 ν v e₂ • e₁ + det3 ν e₁ v • e₂ := by
  have hdet0 : det3 v e₁ e₂ = 0 := by
    have hfac := det3_orth_factor (a := v) h1 h2
    rw [hv, zero_mul] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hν)
  ext i
  fin_cases i
  · change det3 ν e₁ e₂ * v 0 = det3 ν v e₂ * e₁ 0 + det3 ν e₁ v * e₂ 0
    have hid : det3 ν e₁ e₂ * v 0 - (det3 ν v e₂ * e₁ 0 + det3 ν e₁ v * e₂ 0) =
        det3 v e₁ e₂ * ν 0 := by simp only [det3_eq]; ring
    rw [hdet0, zero_mul] at hid; linarith
  · change det3 ν e₁ e₂ * v 1 = det3 ν v e₂ * e₁ 1 + det3 ν e₁ v * e₂ 1
    have hid : det3 ν e₁ e₂ * v 1 - (det3 ν v e₂ * e₁ 1 + det3 ν e₁ v * e₂ 1) =
        det3 v e₁ e₂ * ν 1 := by simp only [det3_eq]; ring
    rw [hdet0, zero_mul] at hid; linarith
  · change det3 ν e₁ e₂ * v 2 = det3 ν v e₂ * e₁ 2 + det3 ν e₁ v * e₂ 2
    have hid : det3 ν e₁ e₂ * v 2 - (det3 ν v e₂ * e₁ 2 + det3 ν e₁ v * e₂ 2) =
        det3 v e₁ e₂ * ν 2 := by simp only [det3_eq]; ring
    rw [hdet0, zero_mul] at hid; linarith

private lemma discrete_ivt {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ)
    (h0 : 0 ≤ f 0) (hn_le : f n ≤ 0) :
    ∃ r < n, 0 ≤ f r ∧ f (r + 1) ≤ 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; exact ⟨0, by omega, h0, hn_le⟩
    · by_cases hfk : f k ≤ 0
      · rcases ih (by omega) hfk with ⟨r, hr, hr0, hr1⟩
        exact ⟨r, by omega, hr0, hr1⟩
      · exact ⟨k, by omega, le_of_lt (not_le.mp hfk), hn_le⟩

lemma mem_convexHull_range_iff_exists_weights {m : ℕ} (u : Fin m → Fin 3 → ℝ)
    (y : Fin 3 → ℝ) :
    y ∈ convexHull ℝ (Set.range u) →
      ∃ w : Fin m → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j : Fin m, w j = 1) ∧
        ∑ j : Fin m, w j • u j = y := by
  let S : Set (Fin 3 → ℝ) :=
    {x | ∃ w : Fin m → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j : Fin m, w j = 1) ∧ ∑ j : Fin m, w j • u j = x}
  have hsub : Set.range u ⊆ S := by
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, fun j => by by_cases h : j = i <;> simp [h], by simp, ?_⟩
    simp
  have hconv : Convex ℝ S := by
    rintro _ ⟨w₁, hw₁, hs₁, rfl⟩ _ ⟨w₂, hw₂, hs₂, rfl⟩ a b ha hb hab
    refine ⟨fun j => a * w₁ j + b * w₂ j, fun j => by nlinarith [hw₁ j, hw₂ j], ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs₁, hs₂, mul_one, hab]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  exact fun hy => convexHull_min hsub hconv hy

/-- Веерная триангуляция строго выпуклой грани `f`: всякая точка выпуклой оболочки ее вершин
лежит в одном из треугольников `conv(w₀, w_{r+1}, w_{r+2})`. -/
private lemma fan_triangulation_cover (P : HyperbolicConvexPolyhedron) (f : P.FaceIdx)
    {y : Fin 3 → ℝ}
    (hy : y ∈ convexHull ℝ
      (Set.range (fun r : Fin (P.faceCard f) => toKleinFun (P.vert (P.faceVert f r))))) :
    ∃ r : Fin (P.faceCard f - 2),
      y ∈ convexHull ℝ
        ({toKleinFun (P.vert (P.faceVert f ⟨0, by have := P.faceCard_ge_three f; omega⟩)),
          toKleinFun (P.vert (P.faceVert f ⟨r.1 + 1, by have := P.faceCard_ge_three f; omega⟩)),
          toKleinFun (P.vert (P.faceVert f ⟨r.1 + 2, by have := P.faceCard_ge_three f; omega⟩))} :
          Set (Fin 3 → ℝ)) := by
  set m := P.faceCard f
  have hm3 : 3 ≤ m := P.faceCard_ge_three f
  let u : Fin m → Fin 3 → ℝ := fun j => toKleinFun (P.vert (P.faceVert f j))
  let H : HyperbolicPlane := P.plane f
  let ν : Fin 3 → ℝ := kleinPlaneNormal H
  have hν_pos : 0 < ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 := kleinPlaneNormal_sq_pos H
  have hu_plane (j : Fin m) : kleinAff H (u j) = 0 :=
    (minkowskiInner_eq_zero_iff_klein H (P.vert_mem_uhs _)).mp
      ((P.vert_on_face_iff f _).mpr ⟨j, rfl⟩)
  have hu_orth (i j : Fin m) :
      ν 0 * (u j - u i) 0 + ν 1 * (u j - u i) 1 + ν 2 * (u j - u i) 2 = 0 := by
    have hsub := kleinAff_sub H (u j) (u i)
    rw [hu_plane j, hu_plane i, sub_self] at hsub
    simpa [ν, kleinPlaneNormal, kleinLin] using hsub.symm
  rcases mem_convexHull_range_iff_exists_weights u y hy with ⟨w, hw_nn, hw_sum, hw_eq⟩
  let u0 := u ⟨0, by omega⟩
  have hy_sub : y - u0 = ∑ j : Fin m, w j • (u j - u0) := by
    rw [← hw_eq]
    ext c
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  have hy_orth : ν 0 * (y - u0) 0 + ν 1 * (y - u0) 1 + ν 2 * (y - u0) 2 = 0 := by
    rw [hy_sub]
    have hsum : ∀ s : Finset (Fin m),
        ν 0 * (∑ j ∈ s, w j • (u j - u0)) 0 + ν 1 * (∑ j ∈ s, w j • (u j - u0)) 1 +
          ν 2 * (∑ j ∈ s, w j • (u j - u0)) 2 = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination w a * hu_orth ⟨0, by omega⟩ a + ih
    exact hsum Finset.univ
  let D : ℕ → ℝ := fun k =>
    if hk : k + 1 < m then det3 ν (u ⟨k + 1, hk⟩ - u0) (y - u0) else 0
  have hD0 : 0 ≤ D 0 := by
    have h1 : 0 + 1 < m := by omega
    simp only [D, h1, ↓reduceDIte, hy_sub, det3_sum_right]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (hw_nn j) ?_
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq, sub_self]; simp [det3_eq]
    · by_cases hj1 : j.1 = 1
      · have hj_eq : j = ⟨0 + 1, h1⟩ := Fin.ext hj1
        rw [hj_eq, det3_self_right]
      · exact le_of_lt (P.face_strictly_convex f ⟨0, by omega⟩ ⟨1, h1⟩ j
          (by change 0 < 1; omega) (by change 1 < j.1; omega))
  have hDlast : D (m - 2) ≤ 0 := by
    have hl : (m - 2) + 1 < m := by omega
    simp only [D, hl, ↓reduceDIte, hy_sub, det3_sum_right]
    refine Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw_nn j) ?_
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq, sub_self]; simp [det3_eq]
    · by_cases hjl : j.1 = (m - 2) + 1
      · have hj_eq : j = ⟨(m - 2) + 1, hl⟩ := Fin.ext hjl
        rw [hj_eq, det3_self_right]
      · have hpos := P.face_strictly_convex f ⟨0, by omega⟩ j ⟨(m - 2) + 1, hl⟩
          (by change 0 < j.1; omega) (by change j.1 < (m - 2) + 1; omega)
        have hswap : det3 ν (u ⟨(m - 2) + 1, hl⟩ - u0) (u j - u0) =
            -det3 ν (u j - u0) (u ⟨(m - 2) + 1, hl⟩ - u0) := by
          simp only [det3_eq]; ring
        linarith
  rcases discrete_ivt (n := m - 2) (by omega) D hD0 hDlast with ⟨r, hr, hDr0, hDr1⟩
  have hr1 : r + 1 < m := by omega
  have hr2 : r + 2 < m := by omega
  let i₁ : Fin m := ⟨r + 1, hr1⟩
  let i₂ : Fin m := ⟨r + 2, hr2⟩
  have hDr0' : 0 ≤ det3 ν (u i₁ - u0) (y - u0) := by
    simpa [D, hr1, i₁] using hDr0
  have hDr1' : det3 ν (u i₂ - u0) (y - u0) ≤ 0 := by
    simpa [D, hr2, i₂] using hDr1
  have harea : 0 < det3 ν (u i₁ - u0) (u i₂ - u0) :=
    P.face_strictly_convex f ⟨0, by omega⟩ i₁ i₂ (by change 0 < r + 1; omega)
      (by change r + 1 < r + 2; omega)
  let α : ℝ := det3 ν (y - u0) (u i₂ - u0) / det3 ν (u i₁ - u0) (u i₂ - u0)
  let β : ℝ := det3 ν (u i₁ - u0) (y - u0) / det3 ν (u i₁ - u0) (u i₂ - u0)
  have hα_nn : 0 ≤ α := by
    apply div_nonneg _ (le_of_lt harea)
    have hswap : det3 ν (y - u0) (u i₂ - u0) = -det3 ν (u i₂ - u0) (y - u0) := by
      simp only [det3_eq]; ring
    linarith
  have hβ_nn : 0 ≤ β := div_nonneg hDr0' (le_of_lt harea)
  have hsum_le : α + β ≤ 1 := by
    have hnum_eq :
        det3 ν (u i₁ - u0) (u i₂ - u0) - det3 ν (y - u0) (u i₂ - u0) -
          det3 ν (u i₁ - u0) (y - u0) =
        det3 ν (u i₂ - u i₁) (y - u i₁) := by
      simp only [det3_eq, Pi.sub_apply]; ring
    have hy_sub1 : y - u i₁ = ∑ j : Fin m, w j • (u j - u i₁) := by
      rw [← hw_eq]
      ext c
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    have hnum_nn : 0 ≤ det3 ν (u i₂ - u i₁) (y - u i₁) := by
      rw [hy_sub1, det3_sum_right]
      refine Finset.sum_nonneg fun j _ => mul_nonneg (hw_nn j) ?_
      rcases lt_trichotomy j i₁ with hjlt | rfl | hjgt
      · have hpos := P.face_strictly_convex f j i₁ i₂ hjlt (by change r + 1 < r + 2; omega)
        have heq : det3 ν (u i₂ - u i₁) (u j - u i₁) =
            det3 ν (u i₁ - u j) (u i₂ - u j) := by
          simp only [det3_eq, Pi.sub_apply]; ring
        linarith
      · rw [sub_self]; simp [det3_eq]
      · rcases lt_trichotomy j i₂ with hjlt2 | rfl | hjgt2
        · have h1' : r + 1 < j.1 := hjgt
          have h2' : j.1 < r + 2 := hjlt2
          omega
        · rw [det3_self_right]
        · exact le_of_lt (P.face_strictly_convex f i₁ i₂ j (by change r + 1 < r + 2; omega) hjgt2)
    have h1 : α + β =
        (det3 ν (y - u0) (u i₂ - u0) + det3 ν (u i₁ - u0) (y - u0)) /
          det3 ν (u i₁ - u0) (u i₂ - u0) := (add_div _ _ _).symm
    rw [h1, div_le_one harea]
    linarith
  have hcomb : (1 - α - β) • u0 + α • u i₁ + β • u i₂ = y := by
    have hcram := cramer_in_plane hν_pos hy_orth (hu_orth ⟨0, by omega⟩ i₁)
      (hu_orth ⟨0, by omega⟩ i₂)
    have hdiv : y - u0 = α • (u i₁ - u0) + β • (u i₂ - u0) := by
      ext c
      have hc := congrFun hcram c
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hc ⊢
      dsimp only [α, β]
      field_simp [ne_of_gt harea]
      linarith
    ext c
    have hc := congrFun hdiv c
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢
    linarith
  refine ⟨⟨r, hr⟩, ?_⟩
  let S3 : Set (Fin 3 → ℝ) := {u0, u i₁, u i₂}
  have hmem0 : u0 ∈ convexHull ℝ S3 := subset_convexHull ℝ S3 (by simp [S3])
  have hmem1 : u i₁ ∈ convexHull ℝ S3 := subset_convexHull ℝ S3 (by simp [S3])
  have hmem2 : u i₂ ∈ convexHull ℝ S3 := subset_convexHull ℝ S3 (by simp [S3])
  have hval : (∑ k : Fin 3, (![1 - α - β, α, β] : Fin 3 → ℝ) k • ![u0, u i₁, u i₂] k) = y := by
    rw [Fin.sum_univ_three]
    simpa [add_assoc] using hcomb
  rw [← hval]
  refine (convex_convexHull ℝ S3).sum_mem (fun k _ => ?_) (by rw [Fin.sum_univ_three]; simp; ring)
    (fun k _ => ?_)
  · fin_cases k
    · change 0 ≤ 1 - α - β; linarith
    · exact hα_nn
    · exact hβ_nn
  · fin_cases k <;> assumption

/-! ### Нулевая мера прообраза гиперплоскости в модели Клейна -/

private lemma volume_eq_zero_of_toKlein_image_null {S : Set (Fin 3 → ℝ)}
    (hcomp : IsCompact S) (hsub : S ⊆ upperHalfSpace) (hnull : volume (toKleinFun '' S) = 0) :
    volume S = 0 := by
  have hinj : InjOn toKleinFun S := fun p₁ hp₁ p₂ hp₂ heq => by
    have h1 := congrArg Subtype.val (ofKlein_toKlein ⟨p₁, hsub hp₁⟩)
    have h2 := congrArg Subtype.val (ofKlein_toKlein ⟨p₂, hsub hp₂⟩)
    change ofKleinFun (toKleinFun p₁) = p₁ at h1
    change ofKleinFun (toKleinFun p₂) = p₂ at h2
    rw [← h1, heq, h2]
  have hf' : ∀ p ∈ S, HasFDerivWithinAt toKleinFun (fderiv ℝ toKleinFun p) S p := fun p hp =>
    ((toKleinFun_contDiffOn.contDiffAt (isOpen_upperHalfSpace.mem_nhds (hsub hp))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have himg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    hcomp.measurableSet hf' hinj (fun _ : Fin 3 → ℝ => (1 : ℝ))
  have hrhs0 : (∫ _ in toKleinFun '' S, (1 : ℝ)) = 0 := by
    rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
  rw [hrhs0] at himg
  let J : (Fin 3 → ℝ) → ℝ := fun p =>
    |LinearMap.det (fderiv ℝ toKleinFun p : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))|
  have hJ_pos : ∀ p ∈ S, 0 < J p := by
    intro p hp
    have hp_uhs : p ∈ upperHalfSpace := hsub hp
    let L1 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fderiv ℝ toKleinFun p
    let L2 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fderiv ℝ ofKleinFun (toKleinFun p)
    have h1 : HasFDerivAt toKleinFun L1 p :=
      ((toKleinFun_contDiffOn.contDiffAt (isOpen_upperHalfSpace.mem_nhds hp_uhs)).differentiableAt
        (by simp)).hasFDerivAt
    have h2 : HasFDerivAt ofKleinFun L2 (toKleinFun p) :=
      ((ofKleinFun_contDiffOn.contDiffAt
        (isOpen_kleinBall.mem_nhds (toKleinFun_mem hp_uhs))).differentiableAt (by simp)).hasFDerivAt
    have hev : (ofKleinFun ∘ toKleinFun) =ᶠ[𝓝 p] id := by
      filter_upwards [isOpen_upperHalfSpace.mem_nhds hp_uhs] with q hq
      exact congrArg Subtype.val (ofKlein_toKlein ⟨q, hq⟩)
    have hcomp_id : L2.comp L1 = ContinuousLinearMap.id ℝ (Fin 3 → ℝ) :=
      ((h2.comp p h1).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id p)
    have hdet_mul :
        LinearMap.det (L2 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) *
          LinearMap.det (L1 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = 1 := by
      rw [← LinearMap.det_comp]
      have hlin : (L2 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).comp
          (L1 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = LinearMap.id := by
        apply LinearMap.ext; intro v
        exact congrFun (congrArg DFunLike.coe hcomp_id) v
      rw [hlin, LinearMap.det_id]
    have hne : LinearMap.det (L1 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hdet_mul; norm_num at hdet_mul
    exact abs_pos.mpr hne
  have hJ_cont : ContinuousOn J S := by
    have hfd : ContinuousOn (fderiv ℝ toKleinFun) upperHalfSpace :=
      toKleinFun_contDiffOn.continuousOn_fderiv_of_isOpen isOpen_upperHalfSpace (by simp)
    let entry : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ :=
      fun i j p => fderiv ℝ toKleinFun p (Pi.single j 1) i
    have hentry (i j : Fin 3) : ContinuousOn (entry i j) S := by
      have h1 : Continuous (fun L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) => L (Pi.single j 1) i) :=
        (continuous_apply i).comp
          (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (Pi.single j 1)).continuous
      exact h1.comp_continuousOn (hfd.mono hsub)
    have ht1 : ContinuousOn (fun p => entry 0 0 p * entry 1 1 p * entry 2 2 p) S :=
      ((hentry 0 0).mul (hentry 1 1)).mul (hentry 2 2)
    have ht2 : ContinuousOn (fun p => entry 0 0 p * entry 1 2 p * entry 2 1 p) S :=
      ((hentry 0 0).mul (hentry 1 2)).mul (hentry 2 1)
    have ht3 : ContinuousOn (fun p => entry 0 1 p * entry 1 0 p * entry 2 2 p) S :=
      ((hentry 0 1).mul (hentry 1 0)).mul (hentry 2 2)
    have ht4 : ContinuousOn (fun p => entry 0 1 p * entry 1 2 p * entry 2 0 p) S :=
      ((hentry 0 1).mul (hentry 1 2)).mul (hentry 2 0)
    have ht5 : ContinuousOn (fun p => entry 0 2 p * entry 1 0 p * entry 2 1 p) S :=
      ((hentry 0 2).mul (hentry 1 0)).mul (hentry 2 1)
    have ht6 : ContinuousOn (fun p => entry 0 2 p * entry 1 1 p * entry 2 0 p) S :=
      ((hentry 0 2).mul (hentry 1 1)).mul (hentry 2 0)
    have heq : J = fun p =>
        |entry 0 0 p * entry 1 1 p * entry 2 2 p -
         entry 0 0 p * entry 1 2 p * entry 2 1 p -
         entry 0 1 p * entry 1 0 p * entry 2 2 p +
         entry 0 1 p * entry 1 2 p * entry 2 0 p +
         entry 0 2 p * entry 1 0 p * entry 2 1 p -
         entry 0 2 p * entry 1 1 p * entry 2 0 p| := by
      funext p
      dsimp only [J, entry]
      congr 1
      let b := Pi.basisFun ℝ (Fin 3)
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
      simp only [b, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
        ContinuousLinearMap.coe_coe]
    rw [heq]
    exact (((((ht1.sub ht2).sub ht3).add ht4).add ht5).sub ht6).abs
  have hJ_int : IntegrableOn J S volume := hJ_cont.integrableOn_compact hcomp
  have hJ_int0 : (∫ p in S, J p) = 0 := by
    simpa only [J, ContinuousLinearMap.det, smul_eq_mul, mul_one] using himg.symm
  have hae0 : J =ᵐ[volume.restrict S] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem hcomp.measurableSet fun p hp => le_of_lt (hJ_pos p hp))
      hJ_int).mp hJ_int0
  have hae_not : ∀ᵐ p ∂volume, p ∉ S := by
    filter_upwards [(ae_restrict_iff' hcomp.measurableSet).mp hae0] with p hp hmem
    exact ne_of_gt (hJ_pos p hmem) (hp hmem)
  rw [ae_iff] at hae_not
  have hset : {p | ¬ p ∉ S} = S := by ext p; simp
  rwa [hset] at hae_not

/-! ### Конструктивная конусная триангуляция (Предложение 3.1.1) -/

/-- Множество граней многогранника `P`, не содержащих базовую вершину `v₀`. -/
def oppFaces (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx) : Type :=
  {f : P.FaceIdx // ¬ ∃ r : Fin (P.faceCard f), P.faceVert f r = v₀}

instance (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx) : Fintype (oppFaces P v₀) :=
  Subtype.fintype _

instance (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx) : DecidableEq (oppFaces P v₀) :=
  Subtype.instDecidableEq

/-- Индексное множество тетраэдров конусной триангуляции из вершины `v₀`. -/
def ConeIdx (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx) : Type :=
  Σ f : oppFaces P v₀, Fin (P.faceCard f.1 - 2)

instance (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx) : Fintype (ConeIdx P v₀) :=
  Sigma.instFintype

instance (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx) : DecidableEq (ConeIdx P v₀) :=
  inferInstanceAs (DecidableEq (Σ f : oppFaces P v₀, Fin (P.faceCard f.1 - 2)))

/-- Индексы 4 вершин тетраэдра `k = ⟨f, r⟩` конусной триангуляции. -/
def coneTetraVerts (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx)
    (k : ConeIdx P v₀) : Fin 4 → P.VertIdx :=
  let f := k.1.1
  let r := k.2
  have hm : 3 ≤ P.faceCard f := P.faceCard_ge_three f
  have hr : r.1 < P.faceCard f - 2 := k.2.2
  ![v₀, P.faceVert f ⟨0, by omega⟩, P.faceVert f ⟨r.1 + 1, by omega⟩,
    P.faceVert f ⟨r.1 + 2, by omega⟩]

/-- Координаты 4 вершин тетраэдра `k` конусной триангуляции в `ℝ³₊`. -/
def coneTetra (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx)
    (k : ConeIdx P v₀) : Fin 4 → Fin 3 → ℝ :=
  fun m => P.vert (coneTetraVerts P v₀ k m)

lemma kleinAff_oppFace_v0_neg (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx)
    (f : oppFaces P v₀) :
    kleinAff (P.plane f.1) (toKleinFun (P.vert v₀)) < 0 := by
  have hle : kleinAff (P.plane f.1) (toKleinFun (P.vert v₀)) ≤ 0 :=
    (P.mem_kleinCarrier_iff _).mp ⟨P.vert v₀, P.vert_mem_carrier v₀, rfl⟩ |>.2 f.1
  refine lt_of_le_of_ne hle fun heq => f.2 ?_
  exact (P.vert_on_face_iff f.1 v₀).mp
    ((minkowskiInner_eq_zero_iff_klein (P.plane f.1) (P.vert_mem_uhs v₀)).mpr heq)

/-- Proposition 3.1.1: every tetrahedron in the cone triangulation is non-degenerate (`∈ 𝒰`).

Предложение 3.1.1: каждый тетраэдр конусной триангуляции невырожден (`∈ 𝒰`). -/
theorem coneTetra_mem_tetraSpace (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx)
    (k : ConeIdx P v₀) :
    coneTetra P v₀ k ∈ tetraSpace := by
  refine mem_tetraSpace_of_klein_not_coplanar (fun m => P.vert_mem_uhs _) ?_
  let f := k.1.1
  let r := k.2
  have hm : 3 ≤ P.faceCard f := P.faceCard_ge_three f
  have hr : r.1 < P.faceCard f - 2 := k.2.2
  let H := P.plane f
  let ν := kleinPlaneNormal H
  let u₀ := toKleinFun (P.vert v₀)
  let u₁ := toKleinFun (P.vert (P.faceVert f ⟨0, by omega⟩))
  let u₂ := toKleinFun (P.vert (P.faceVert f ⟨r.1 + 1, by omega⟩))
  let u₃ := toKleinFun (P.vert (P.faceVert f ⟨r.1 + 2, by omega⟩))
  have ha0 : kleinAff H u₀ < 0 := kleinAff_oppFace_v0_neg P v₀ k.1
  have ha1 : kleinAff H u₁ = 0 :=
    (minkowskiInner_eq_zero_iff_klein H (P.vert_mem_uhs _)).mp
      ((P.vert_on_face_iff f _).mpr ⟨⟨0, by omega⟩, rfl⟩)
  have ha2 : kleinAff H u₂ = 0 :=
    (minkowskiInner_eq_zero_iff_klein H (P.vert_mem_uhs _)).mp
      ((P.vert_on_face_iff f _).mpr ⟨⟨r.1 + 1, by omega⟩, rfl⟩)
  have ha3 : kleinAff H u₃ = 0 :=
    (minkowskiInner_eq_zero_iff_klein H (P.vert_mem_uhs _)).mp
      ((P.vert_on_face_iff f _).mpr ⟨⟨r.1 + 2, by omega⟩, rfl⟩)
  have hb : ν 0 * (u₂ - u₁) 0 + ν 1 * (u₂ - u₁) 1 + ν 2 * (u₂ - u₁) 2 = 0 := by
    have h := kleinAff_sub H u₂ u₁; rw [ha2, ha1, sub_self] at h
    simpa [ν, kleinPlaneNormal, kleinLin] using h.symm
  have hc : ν 0 * (u₃ - u₁) 0 + ν 1 * (u₃ - u₁) 1 + ν 2 * (u₃ - u₁) 2 = 0 := by
    have h := kleinAff_sub H u₃ u₁; rw [ha3, ha1, sub_self] at h
    simpa [ν, kleinPlaneNormal, kleinLin] using h.symm
  have ha_dot : ν 0 * (u₁ - u₀) 0 + ν 1 * (u₁ - u₀) 1 + ν 2 * (u₁ - u₀) 2 = -kleinAff H u₀ := by
    have h := kleinAff_sub H u₁ u₀; rw [ha1, zero_sub] at h
    simpa [ν, kleinPlaneNormal, kleinLin] using h.symm
  have hshift : det3 (u₁ - u₀) (u₂ - u₀) (u₃ - u₀) = det3 (u₁ - u₀) (u₂ - u₁) (u₃ - u₁) := by
    simp only [det3_eq, Pi.sub_apply]; ring
  have hfac := det3_orth_factor (a := u₁ - u₀) hb hc
  rw [ha_dot] at hfac
  have harea : 0 < det3 ν (u₂ - u₁) (u₃ - u₁) :=
    P.face_strictly_convex f ⟨0, by omega⟩ ⟨r.1 + 1, by omega⟩ ⟨r.1 + 2, by omega⟩
      (by change 0 < r.1 + 1; omega) (by change r.1 + 1 < r.1 + 2; omega)
  have hν_pos : 0 < ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 := kleinPlaneNormal_sq_pos H
  have hprod_pos : 0 < (ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2) * det3 (u₁ - u₀) (u₂ - u₁) (u₃ - u₁) := by
    rw [hfac]; exact mul_pos (neg_pos.mpr ha0) harea
  have hpos : 0 < det3 (u₁ - u₀) (u₂ - u₁) (u₃ - u₁) :=
    pos_of_mul_pos_right hprod_pos (le_of_lt hν_pos)
  change det3 (u₁ - u₀) (u₂ - u₀) (u₃ - u₀) ≠ 0
  rw [hshift]
  exact ne_of_gt hpos

private lemma nonempty_oppFaces (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx) :
    Nonempty (oppFaces P v₀) := by
  by_contra hnot
  have hall : ∀ f : P.FaceIdx, kleinAff (P.plane f) (toKleinFun (P.vert v₀)) = 0 := by
    intro f
    have hmem : ∃ r : Fin (P.faceCard f), P.faceVert f r = v₀ := by
      by_contra hf; exact hnot ⟨⟨f, hf⟩⟩
    exact (minkowskiInner_eq_zero_iff_klein (P.plane f) (P.vert_mem_uhs v₀)).mp
      ((P.vert_on_face_iff f v₀).mpr hmem)
  rcases P.nonempty_interior with ⟨q₀, hq₀⟩
  rcases Metric.isOpen_iff.mp isOpen_interior q₀ hq₀ with ⟨ε, hε, hball⟩
  let q : Fin 3 → ℝ :=
    if q₀ = P.vert v₀ then q₀ + ![ε / 2, 0, 0] else q₀
  have hq_mem : q ∈ P.carrier := by
    by_cases heq : q₀ = P.vert v₀
    · simp only [q, heq, ↓reduceIte]
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff hε, heq]
      intro i
      fin_cases i
      · change dist (P.vert v₀ 0 + ε / 2) (P.vert v₀ 0) < ε
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
      · change dist (P.vert v₀ 1 + 0) (P.vert v₀ 1) < ε
        simpa [add_zero, dist_self] using hε
      · change dist (P.vert v₀ 2 + 0) (P.vert v₀ 2) < ε
        simpa [add_zero, dist_self] using hε
    · simp only [q, heq, ↓reduceIte]; exact interior_subset hq₀
  have hq_ne : q ≠ P.vert v₀ := by
    by_cases heq : q₀ = P.vert v₀
    · simp only [q, heq, ↓reduceIte]
      intro h; have h0 := congrFun h 0; simp at h0; linarith
    · simp only [q, heq, ↓reduceIte]; exact heq
  let u₀ := toKleinFun (P.vert v₀)
  let w := toKleinFun q
  have hw_ne : w ≠ u₀ := by
    intro heq; apply hq_ne
    have heq' : toKleinFun q = toKleinFun (P.vert v₀) := heq
    have h1 := congrArg Subtype.val (ofKlein_toKlein ⟨q, P.carrier_subset_uhs hq_mem⟩)
    have h2 := congrArg Subtype.val (ofKlein_toKlein ⟨P.vert v₀, P.vert_mem_uhs v₀⟩)
    change ofKleinFun (toKleinFun q) = q at h1
    change ofKleinFun (toKleinFun (P.vert v₀)) = P.vert v₀ at h2
    rw [← h1, heq', h2]
  have hw_car : w ∈ P.kleinCarrier := ⟨q, hq_mem, rfl⟩
  let d : Fin 3 → ℝ := w - u₀
  have hd_sq : 0 < d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    by_contra hle
    have hle' : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 ≤ 0 := not_lt.mp hle
    have hd0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
    have hd1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
    have hd2 : d 2 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
    apply hw_ne; ext i
    fin_cases i
    · exact sub_eq_zero.mp hd0
    · exact sub_eq_zero.mp hd1
    · exact sub_eq_zero.mp hd2
  let R : ℝ → Fin 3 → ℝ := fun t => u₀ + t • d
  let Tset : Set ℝ := {t | 0 ≤ t ∧ R t ∈ P.kleinCarrier}
  have hR_cont : Continuous R := continuous_const.add (continuous_id.smul continuous_const)
  have hT_closed : IsClosed Tset :=
    isClosed_Ici.inter (P.isCompact_kleinCarrier.isClosed.preimage hR_cont)
  have hT_bdd : BddAbove Tset := by
    refine ⟨2 / Real.sqrt (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2), ?_⟩
    intro t ht
    have hRt : R t ∈ kleinBall := (P.mem_kleinCarrier_iff _).mp ht.2 |>.1
    have hu0_ball : u₀ ∈ kleinBall := toKleinFun_mem (P.vert_mem_uhs v₀)
    have hnorm_Rt : (R t 0) ^ 2 + (R t 1) ^ 2 + (R t 2) ^ 2 < 1 := hRt
    have hnorm_u0 : u₀ 0 ^ 2 + u₀ 1 ^ 2 + u₀ 2 ^ 2 < 1 := hu0_ball
    have htd : (t * d 0) ^ 2 + (t * d 1) ^ 2 + (t * d 2) ^ 2 < 4 := by
      have htri : (t * d 0) ^ 2 + (t * d 1) ^ 2 + (t * d 2) ^ 2 ≤
          2 * (R t 0 ^ 2 + R t 1 ^ 2 + R t 2 ^ 2) + 2 * (u₀ 0 ^ 2 + u₀ 1 ^ 2 + u₀ 2 ^ 2) := by
        simp only [R, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [sq_nonneg (u₀ 0 + t * d 0 + u₀ 0), sq_nonneg (u₀ 1 + t * d 1 + u₀ 1),
          sq_nonneg (u₀ 2 + t * d 2 + u₀ 2)]
      linarith
    have htsq : t ^ 2 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) < 4 := by linarith
    set s := Real.sqrt (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr hd_sq
    have hs2 : s ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := Real.sq_sqrt (le_of_lt hd_sq)
    have hts_lt : t * s < 2 := by
      have hsq : (t * s) ^ 2 < 2 ^ 2 := by rw [mul_pow, hs2]; linarith
      nlinarith [mul_nonneg ht.1 (le_of_lt hs)]
    exact (le_div_iff₀ hs).mpr (le_of_lt hts_lt)
  have hT_ne : Tset.Nonempty := ⟨1, zero_le_one, by
    change u₀ + (1 : ℝ) • (w - u₀) ∈ P.kleinCarrier
    simpa [one_smul] using hw_car⟩
  set tstar := sSup Tset
  have htstar_mem : tstar ∈ Tset := hT_closed.csSup_mem hT_ne hT_bdd
  have hRtstar_ball : R tstar ∈ kleinBall := (P.mem_kleinCarrier_iff _).mp htstar_mem.2 |>.1
  have hopen_pre : IsOpen (R ⁻¹' kleinBall) := isOpen_kleinBall.preimage hR_cont
  rcases Metric.isOpen_iff.mp hopen_pre tstar hRtstar_ball with ⟨δ, hδ, hδball⟩
  have hnext_ball : R (tstar + δ / 2) ∈ kleinBall := by
    have hdist : tstar + δ / 2 ∈ Metric.ball tstar δ := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith
    exact hδball hdist
  have hnext_mem : tstar + δ / 2 ∈ Tset := by
    refine ⟨by linarith [htstar_mem.1, hδ],
      (P.mem_kleinCarrier_iff _).mpr ⟨hnext_ball, fun f => ?_⟩⟩
    rw [kleinAff_add_smul, hall f, zero_add]
    have hwf : kleinAff (P.plane f) w ≤ 0 := (P.mem_kleinCarrier_iff _).mp hw_car |>.2 f
    have hlin : kleinLin (P.plane f) d ≤ 0 := by
      have h := kleinAff_sub (P.plane f) w u₀; rw [hall f, sub_zero] at h; linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [htstar_mem.1, hδ]) hlin
  have hle := le_csSup hT_bdd hnext_mem
  linarith

/-- Proposition 3.1.1: covering property `P.carrier = ⋃ k, tetraSet (coneTetra P v₀ k)`.

Предложение 3.1.1: покрытие многогранника `P.carrier = ⋃ k, tetraSet (coneTetra P v₀ k)`. -/
theorem coneTetra_cover (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx) :
    P.carrier = ⋃ k : ConeIdx P v₀, tetraSet (coneTetra P v₀ k) := by
  refine Subset.antisymm ?_ ?_
  · intro p hp
    have hp_uhs : p ∈ upperHalfSpace := P.carrier_subset_uhs hp
    let u₀ := toKleinFun (P.vert v₀)
    let u := toKleinFun p
    have hu_car : u ∈ P.kleinCarrier := ⟨p, hp, rfl⟩
    by_cases hu_eq : u = u₀
    · rcases nonempty_oppFaces P v₀ with ⟨f⟩
      have hm := P.faceCard_ge_three f.1
      let k : ConeIdx P v₀ := ⟨f, ⟨0, by omega⟩⟩
      refine mem_iUnion.mpr ⟨k, ?_⟩
      have hu_mem : u ∈ toKleinFun '' tetraSet (coneTetra P v₀ k) := by
        rw [toKleinFun_image_tetraSet (coneTetra_mem_tetraSpace P v₀ k), hu_eq]
        exact subset_convexHull ℝ _ ⟨0, rfl⟩
      rcases hu_mem with ⟨q, hq, hq_eq⟩
      have hqp : q = p := by
        have h1 := congrArg Subtype.val (ofKlein_toKlein ⟨q, hq.1⟩)
        have h2 := congrArg Subtype.val (ofKlein_toKlein ⟨p, hp_uhs⟩)
        change ofKleinFun (toKleinFun q) = q at h1
        change ofKleinFun (toKleinFun p) = p at h2
        rw [← h1, hq_eq, h2]
      rwa [← hqp]
    · let d : Fin 3 → ℝ := u - u₀
      have hd_sq : 0 < d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
        by_contra hle
        have hle' : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 ≤ 0 := not_lt.mp hle
        have hd0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
        have hd1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
        have hd2 : d 2 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
        apply hu_eq; ext i
        fin_cases i
        · exact sub_eq_zero.mp hd0
        · exact sub_eq_zero.mp hd1
        · exact sub_eq_zero.mp hd2
      let R : ℝ → Fin 3 → ℝ := fun t => u₀ + t • d
      let Tset : Set ℝ := {t | 0 ≤ t ∧ R t ∈ P.kleinCarrier}
      have hR_cont : Continuous R := continuous_const.add (continuous_id.smul continuous_const)
      have hT_closed : IsClosed Tset :=
        isClosed_Ici.inter (P.isCompact_kleinCarrier.isClosed.preimage hR_cont)
      have hT_bdd : BddAbove Tset := by
        refine ⟨2 / Real.sqrt (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2), ?_⟩
        intro t ht
        have hRt : R t ∈ kleinBall := (P.mem_kleinCarrier_iff _).mp ht.2 |>.1
        have hu0_ball : u₀ ∈ kleinBall := toKleinFun_mem (P.vert_mem_uhs v₀)
        have hnorm_Rt : (R t 0) ^ 2 + (R t 1) ^ 2 + (R t 2) ^ 2 < 1 := hRt
        have hnorm_u0 : u₀ 0 ^ 2 + u₀ 1 ^ 2 + u₀ 2 ^ 2 < 1 := hu0_ball
        have htd : (t * d 0) ^ 2 + (t * d 1) ^ 2 + (t * d 2) ^ 2 < 4 := by
          have htri : (t * d 0) ^ 2 + (t * d 1) ^ 2 + (t * d 2) ^ 2 ≤
              2 * (R t 0 ^ 2 + R t 1 ^ 2 + R t 2 ^ 2) + 2 * (u₀ 0 ^ 2 + u₀ 1 ^ 2 + u₀ 2 ^ 2) := by
            simp only [R, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            nlinarith [sq_nonneg (u₀ 0 + t * d 0 + u₀ 0), sq_nonneg (u₀ 1 + t * d 1 + u₀ 1),
              sq_nonneg (u₀ 2 + t * d 2 + u₀ 2)]
          linarith
        have htsq : t ^ 2 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) < 4 := by linarith
        set s := Real.sqrt (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)
        have hs : 0 < s := Real.sqrt_pos.mpr hd_sq
        have hs2 : s ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := Real.sq_sqrt (le_of_lt hd_sq)
        have hts_lt : t * s < 2 := by
          have hsq : (t * s) ^ 2 < 2 ^ 2 := by rw [mul_pow, hs2]; linarith
          nlinarith [mul_nonneg ht.1 (le_of_lt hs)]
        exact (le_div_iff₀ hs).mpr (le_of_lt hts_lt)
      have h1_mem : (1 : ℝ) ∈ Tset := ⟨zero_le_one, by
        change u₀ + (1 : ℝ) • (u - u₀) ∈ P.kleinCarrier
        simpa [one_smul] using hu_car⟩
      set tstar := sSup Tset
      have htstar_mem : tstar ∈ Tset := hT_closed.csSup_mem ⟨1, h1_mem⟩ hT_bdd
      have htstar_ge1 : 1 ≤ tstar := le_csSup hT_bdd h1_mem
      let y := R tstar
      have hy_car : y ∈ P.kleinCarrier := htstar_mem.2
      have hex_opp : ∃ f : oppFaces P v₀, kleinAff (P.plane f.1) y = 0 := by
        by_contra hnone
        have hall_lt : ∀ f : oppFaces P v₀, kleinAff (P.plane f.1) y < 0 := fun f =>
          lt_of_le_of_ne (((P.mem_kleinCarrier_iff y).mp hy_car).2 f.1) fun h0 => hnone ⟨f, h0⟩
        have hopen_f (f : oppFaces P v₀) :
            IsOpen {t : ℝ | kleinAff (P.plane f.1) (R t) < 0} := by
          have hcont : Continuous (fun t => kleinAff (P.plane f.1) (R t)) := by
            simp only [kleinAff, kleinLin]
            exact continuous_const.add
              (((continuous_const.mul ((continuous_apply 0).comp hR_cont)).add
                (continuous_const.mul ((continuous_apply 1).comp hR_cont))).add
                (continuous_const.mul ((continuous_apply 2).comp hR_cont)))
          exact isOpen_lt hcont continuous_const
        let U : Set ℝ := (R ⁻¹' kleinBall) ∩ ⋂ f : oppFaces P v₀,
          {t : ℝ | kleinAff (P.plane f.1) (R t) < 0}
        have hU_open : IsOpen U :=
          (isOpen_kleinBall.preimage hR_cont).inter (isOpen_iInter_of_finite hopen_f)
        have htstar_U : tstar ∈ U :=
          ⟨((P.mem_kleinCarrier_iff y).mp hy_car).1, mem_iInter.mpr hall_lt⟩
        rcases Metric.isOpen_iff.mp hU_open tstar htstar_U with ⟨δ, hδ, hδball⟩
        have hnext_U : tstar + δ / 2 ∈ U := by
          apply hδball
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
          linarith
        have hnext_mem : tstar + δ / 2 ∈ Tset := by
          refine ⟨by linarith, (P.mem_kleinCarrier_iff _).mpr ⟨hnext_U.1, fun f => ?_⟩⟩
          by_cases hf : ∃ r : Fin (P.faceCard f), P.faceVert f r = v₀
          · have h0 : kleinAff (P.plane f) u₀ = 0 :=
              (minkowskiInner_eq_zero_iff_klein (P.plane f) (P.vert_mem_uhs v₀)).mp
                ((P.vert_on_face_iff f v₀).mpr hf)
            have hy_le : kleinAff (P.plane f) y ≤ 0 := ((P.mem_kleinCarrier_iff y).mp hy_car).2 f
            have hlin : kleinLin (P.plane f) d ≤ 0 := by
              have h := kleinAff_add_smul (P.plane f) u₀ d tstar
              change kleinAff (P.plane f) y = _ at h
              rw [h0, zero_add] at h
              exact nonpos_of_mul_nonpos_right (h ▸ hy_le) (by linarith)
            rw [kleinAff_add_smul, h0, zero_add]
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hlin
          · exact le_of_lt (mem_iInter.mp hnext_U.2 ⟨f, hf⟩)
        have hle := le_csSup hT_bdd hnext_mem
        linarith
      rcases hex_opp with ⟨f, hf_eq⟩
      have hy_face : y ∈ convexHull ℝ
          (Set.range (fun r : Fin (P.faceCard f.1) => toKleinFun (P.vert (P.faceVert f.1 r)))) := by
        rw [← P.face_klein_eq_convexHull f.1]
        rcases hy_car with ⟨py, hpy, hpy_eq⟩
        refine ⟨py, ⟨hpy, ?_⟩, hpy_eq⟩
        rw [minkowskiInner_eq_zero_iff_klein (P.plane f.1) (P.carrier_subset_uhs hpy), hpy_eq]
        exact hf_eq
      rcases fan_triangulation_cover P f.1 hy_face with ⟨r, hy_tri⟩
      let k : ConeIdx P v₀ := ⟨f, r⟩
      refine mem_iUnion.mpr ⟨k, ?_⟩
      have hu_in : u ∈ toKleinFun '' tetraSet (coneTetra P v₀ k) := by
        rw [toKleinFun_image_tetraSet (coneTetra_mem_tetraSpace P v₀ k)]
        have hsub3 :
            ({toKleinFun (P.vert (P.faceVert f.1 ⟨0, by have := P.faceCard_ge_three f.1; omega⟩)),
              toKleinFun (P.vert (P.faceVert f.1
                ⟨r.1 + 1, by have := P.faceCard_ge_three f.1; omega⟩)),
              toKleinFun (P.vert (P.faceVert f.1
                ⟨r.1 + 2, by have := P.faceCard_ge_three f.1; omega⟩))} : Set (Fin 3 → ℝ)) ⊆
            Set.range (fun m : Fin 4 => toKleinFun (coneTetra P v₀ k m)) := by
          intro x hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        have hy_tetra : y ∈ convexHull ℝ
            (Set.range (fun m : Fin 4 => toKleinFun (coneTetra P v₀ k m))) :=
          convexHull_mono hsub3 hy_tri
        have hu0_tetra : u₀ ∈ convexHull ℝ
            (Set.range (fun m : Fin 4 => toKleinFun (coneTetra P v₀ k m))) :=
          subset_convexHull ℝ _ ⟨0, rfl⟩
        have hcomb : (1 - tstar⁻¹) • u₀ + tstar⁻¹ • y = u := by
          ext c
          have htne : tstar ≠ 0 := by linarith
          change (1 - tstar⁻¹) * u₀ c + tstar⁻¹ * (u₀ c + tstar * (u c - u₀ c)) = u c
          field_simp [htne]; ring
        rw [← hcomb]
        refine (convex_convexHull ℝ _) hu0_tetra hy_tetra ?_
          (inv_nonneg.mpr (by linarith)) (by ring)
        have hinv_le : tstar⁻¹ ≤ 1 := inv_le_one_of_one_le₀ htstar_ge1
        linarith
      rcases hu_in with ⟨q, hq, hq_eq⟩
      have hqp : q = p := by
        have h1 := congrArg Subtype.val (ofKlein_toKlein ⟨q, hq.1⟩)
        have h2 := congrArg Subtype.val (ofKlein_toKlein ⟨p, hp_uhs⟩)
        change ofKleinFun (toKleinFun q) = q at h1
        change ofKleinFun (toKleinFun p) = p at h2
        rw [← h1, hq_eq, h2]
      rwa [← hqp]
  · intro p hp
    rcases mem_iUnion.mp hp with ⟨k, hk⟩
    have hp_uhs : p ∈ upperHalfSpace := hk.1
    have hu_in : toKleinFun p ∈ P.kleinCarrier := by
      have hmem : toKleinFun p ∈ convexHull ℝ
          (Set.range (fun m : Fin 4 => toKleinFun (coneTetra P v₀ k m))) := by
        rw [← toKleinFun_image_tetraSet (coneTetra_mem_tetraSpace P v₀ k)]
        exact ⟨p, hk, rfl⟩
      have hsub :
          Set.range (fun m : Fin 4 => toKleinFun (coneTetra P v₀ k m)) ⊆ P.kleinCarrier := by
        rintro _ ⟨m, rfl⟩
        exact ⟨coneTetra P v₀ k m, P.vert_mem_carrier _, rfl⟩
      exact convexHull_min hsub P.convex_kleinCarrier hmem
    rcases hu_in with ⟨q, hq, hq_eq⟩
    have hqp : q = p := by
      have h1 := congrArg Subtype.val (ofKlein_toKlein ⟨q, P.carrier_subset_uhs hq⟩)
      have h2 := congrArg Subtype.val (ofKlein_toKlein ⟨p, hp_uhs⟩)
      change ofKleinFun (toKleinFun q) = q at h1
      change ofKleinFun (toKleinFun p) = p at h2
      rw [← h1, hq_eq, h2]
    rwa [← hqp]

private lemma convex_linear_ge (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {z : Fin 3 → ℝ | c ≤ L z} := fun x₁ hx₁ x₂ hx₂ s t hs ht hst => by
  have h1 : s * c ≤ s * L x₁ := mul_le_mul_of_nonneg_left hx₁ hs
  have h2 : t * c ≤ t * L x₂ := mul_le_mul_of_nonneg_left hx₂ ht
  have h3 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  change c ≤ L (s • x₁ + t • x₂)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith

private lemma convex_linear_le (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {z : Fin 3 → ℝ | L z ≤ c} := fun x₁ hx₁ x₂ hx₂ s t hs ht hst => by
  have h1 : s * L x₁ ≤ s * c := mul_le_mul_of_nonneg_left hx₁ hs
  have h2 : t * L x₂ ≤ t * c := mul_le_mul_of_nonneg_left hx₂ ht
  have h3 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  change L (s • x₁ + t • x₂) ≤ c
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith

private lemma coneTetra_inter_same_face_null (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx)
    (f : oppFaces P v₀) (a b : Fin (P.faceCard f.1 - 2)) (hlt : a.1 < b.1) :
    volume (toKleinFun ''
      (tetraSet (coneTetra P v₀ ⟨f, a⟩) ∩ tetraSet (coneTetra P v₀ ⟨f, b⟩))) = 0 := by
  have hTa := coneTetra_mem_tetraSpace P v₀ ⟨f, a⟩
  have hTb := coneTetra_mem_tetraSpace P v₀ ⟨f, b⟩
  have hm : 3 ≤ P.faceCard f.1 := P.faceCard_ge_three f.1
  have ha_lt : a.1 < P.faceCard f.1 - 2 := a.2
  have hb_lt : b.1 < P.faceCard f.1 - 2 := b.2
  let u₀ := toKleinFun (P.vert v₀)
  let u (j : Fin (P.faceCard f.1)) : Fin 3 → ℝ := toKleinFun (P.vert (P.faceVert f.1 j))
  let w₀ := u ⟨0, by omega⟩
  let w_sep := u ⟨a.1 + 2, by omega⟩
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => det3 (u₀ - w₀) (w_sep - w₀) x
      map_add' := fun x y => by simp only [det3_eq, Pi.add_apply]; ring
      map_smul' := fun c x => by
        simp only [det3_eq, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hL_val (x : Fin 3 → ℝ) : L x - L w₀ = det3 (u₀ - w₀) (w_sep - w₀) (x - w₀) := by
    change det3 (u₀ - w₀) (w_sep - w₀) x - det3 (u₀ - w₀) (w_sep - w₀) w₀ = _
    simp only [det3_eq, Pi.sub_apply]; ring
  have hν_pos : 0 < kleinPlaneNormal (P.plane f.1) 0 ^ 2 +
      kleinPlaneNormal (P.plane f.1) 1 ^ 2 + kleinPlaneNormal (P.plane f.1) 2 ^ 2 :=
    kleinPlaneNormal_sq_pos (P.plane f.1)
  have ha0 : kleinAff (P.plane f.1) u₀ < 0 := kleinAff_oppFace_v0_neg P v₀ f
  have hL_sign (j : Fin (P.faceCard f.1)) :
      (kleinPlaneNormal (P.plane f.1) 0 ^ 2 + kleinPlaneNormal (P.plane f.1) 1 ^ 2 +
        kleinPlaneNormal (P.plane f.1) 2 ^ 2) * (L (u j) - L w₀) =
      kleinAff (P.plane f.1) u₀ *
        det3 (kleinPlaneNormal (P.plane f.1)) (w_sep - w₀) (u j - w₀) := by
    rw [hL_val]
    let H := P.plane f.1
    let ν := kleinPlaneNormal H
    have ha_sep : kleinAff H w_sep = 0 :=
      (minkowskiInner_eq_zero_iff_klein H (P.vert_mem_uhs _)).mp
        ((P.vert_on_face_iff f.1 _).mpr ⟨⟨a.1 + 2, by omega⟩, rfl⟩)
    have ha_w0 : kleinAff H w₀ = 0 :=
      (minkowskiInner_eq_zero_iff_klein H (P.vert_mem_uhs _)).mp
        ((P.vert_on_face_iff f.1 _).mpr ⟨⟨0, by omega⟩, rfl⟩)
    have ha_j : kleinAff H (u j) = 0 :=
      (minkowskiInner_eq_zero_iff_klein H (P.vert_mem_uhs _)).mp
        ((P.vert_on_face_iff f.1 _).mpr ⟨j, rfl⟩)
    have hb : ν 0 * (w_sep - w₀) 0 + ν 1 * (w_sep - w₀) 1 + ν 2 * (w_sep - w₀) 2 = 0 := by
      have h := kleinAff_sub H w_sep w₀; rw [ha_sep, ha_w0, sub_self] at h
      simpa [ν, kleinPlaneNormal, kleinLin] using h.symm
    have hc : ν 0 * (u j - w₀) 0 + ν 1 * (u j - w₀) 1 + ν 2 * (u j - w₀) 2 = 0 := by
      have h := kleinAff_sub H (u j) w₀; rw [ha_j, ha_w0, sub_self] at h
      simpa [ν, kleinPlaneNormal, kleinLin] using h.symm
    have ha' : ν 0 * (u₀ - w₀) 0 + ν 1 * (u₀ - w₀) 1 + ν 2 * (u₀ - w₀) 2 = kleinAff H u₀ := by
      have h := kleinAff_sub H u₀ w₀; rw [ha_w0, sub_zero] at h
      simpa [ν, kleinPlaneNormal, kleinLin] using h.symm
    have hfac := det3_orth_factor (a := u₀ - w₀) hb hc
    rw [ha'] at hfac
    exact hfac
  have hL_ne : L ≠ 0 := by
    intro h0
    have h := hL_sign ⟨a.1 + 1, by omega⟩
    rw [h0] at h
    simp only [LinearMap.zero_apply, sub_self, mul_zero] at h
    have harea : 0 < det3 (kleinPlaneNormal (P.plane f.1))
        (u ⟨a.1 + 1, by omega⟩ - w₀) (w_sep - w₀) :=
      P.face_strictly_convex f.1 ⟨0, by omega⟩ ⟨a.1 + 1, by omega⟩ ⟨a.1 + 2, by omega⟩
        (by change 0 < a.1 + 1; omega) (by change a.1 + 1 < a.1 + 2; omega)
    have hswap : det3 (kleinPlaneNormal (P.plane f.1)) (w_sep - w₀)
        (u ⟨a.1 + 1, by omega⟩ - w₀) =
        -det3 (kleinPlaneNormal (P.plane f.1)) (u ⟨a.1 + 1, by omega⟩ - w₀) (w_sep - w₀) := by
      simp only [det3_eq]; ring
    nlinarith
  have hL_u0 : L u₀ = L w₀ := by
    have h0 : L u₀ - L w₀ = 0 := by rw [hL_val, det3_self_left_right]
    linarith
  have hL_sep : L w_sep = L w₀ := by
    have h0 : L w_sep - L w₀ = 0 := by rw [hL_val, det3_self_right]
    linarith
  have hL_ge : ∀ x ∈ toKleinFun '' tetraSet (coneTetra P v₀ ⟨f, a⟩), L w₀ ≤ L x := by
    intro x hx
    rw [toKleinFun_image_tetraSet hTa] at hx
    refine convexHull_min ?_ (convex_linear_ge L (L w₀)) hx
    rintro _ ⟨m, rfl⟩
    dsimp only
    have hm4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    rcases hm4 with rfl | rfl | rfl | rfl
    · change L w₀ ≤ L u₀; linarith [hL_u0]
    · change L w₀ ≤ L w₀; exact le_rfl
    · change L w₀ ≤ L (u ⟨a.1 + 1, by omega⟩)
      have hs := hL_sign ⟨a.1 + 1, by omega⟩
      have harea : 0 < det3 (kleinPlaneNormal (P.plane f.1))
          (u ⟨a.1 + 1, by omega⟩ - w₀) (w_sep - w₀) :=
        P.face_strictly_convex f.1 ⟨0, by omega⟩ ⟨a.1 + 1, by omega⟩ ⟨a.1 + 2, by omega⟩
          (by change 0 < a.1 + 1; omega) (by change a.1 + 1 < a.1 + 2; omega)
      have hswap : det3 (kleinPlaneNormal (P.plane f.1)) (w_sep - w₀)
          (u ⟨a.1 + 1, by omega⟩ - w₀) =
          -det3 (kleinPlaneNormal (P.plane f.1)) (u ⟨a.1 + 1, by omega⟩ - w₀) (w_sep - w₀) := by
        simp only [det3_eq]; ring
      nlinarith
    · change L w₀ ≤ L w_sep; linarith [hL_sep]
  have hL_le_of_pos {j : Fin (P.faceCard f.1)}
      (hpos : 0 < det3 (kleinPlaneNormal (P.plane f.1)) (w_sep - w₀) (u j - w₀)) :
      L (u j) ≤ L w₀ := by
    have hprod : (kleinPlaneNormal (P.plane f.1) 0 ^ 2 + kleinPlaneNormal (P.plane f.1) 1 ^ 2 +
        kleinPlaneNormal (P.plane f.1) 2 ^ 2) * (L (u j) - L w₀) < 0 := by
      rw [hL_sign j]; exact mul_neg_of_neg_of_pos ha0 hpos
    have hneg : L (u j) - L w₀ < 0 := neg_of_mul_neg_right hprod (le_of_lt hν_pos)
    linarith
  have hL_ge_of_neg {j : Fin (P.faceCard f.1)}
      (hneg : det3 (kleinPlaneNormal (P.plane f.1)) (w_sep - w₀) (u j - w₀) < 0) :
      L w₀ ≤ L (u j) := by
    have hprod : 0 < (kleinPlaneNormal (P.plane f.1) 0 ^ 2 + kleinPlaneNormal (P.plane f.1) 1 ^ 2 +
        kleinPlaneNormal (P.plane f.1) 2 ^ 2) * (L (u j) - L w₀) := by
      rw [hL_sign j]; exact mul_pos_of_neg_of_neg ha0 hneg
    have hpos : 0 < L (u j) - L w₀ := pos_of_mul_pos_right hprod (le_of_lt hν_pos)
    linarith
  have hL_ne : L ≠ 0 := by
    intro h0
    have harea : 0 < det3 (kleinPlaneNormal (P.plane f.1))
        (u ⟨a.1 + 1, by omega⟩ - w₀) (w_sep - w₀) :=
      P.face_strictly_convex f.1 ⟨0, by omega⟩ ⟨a.1 + 1, by omega⟩ ⟨a.1 + 2, by omega⟩
        (by change 0 < a.1 + 1; omega) (by change a.1 + 1 < a.1 + 2; omega)
    have hswap : det3 (kleinPlaneNormal (P.plane f.1)) (w_sep - w₀)
        (u ⟨a.1 + 1, by omega⟩ - w₀) =
        -det3 (kleinPlaneNormal (P.plane f.1)) (u ⟨a.1 + 1, by omega⟩ - w₀) (w_sep - w₀) := by
      simp only [det3_eq]; ring
    have h1 := hL_sign ⟨a.1 + 1, by omega⟩
    rw [h0, LinearMap.zero_apply, LinearMap.zero_apply, sub_self, mul_zero, hswap] at h1
    exact ne_of_gt (mul_pos_of_neg_of_neg ha0 (neg_lt_zero.mpr harea)) h1.symm
  have hL_u0 : L u₀ = L w₀ := by
    have h0 : L u₀ - L w₀ = 0 := by rw [hL_val, det3_self_left_right]
    linarith
  have hL_sep : L w_sep = L w₀ := by
    have h0 : L w_sep - L w₀ = 0 := by rw [hL_val, det3_self_right]
    linarith
  have hL_ge : ∀ x ∈ toKleinFun '' tetraSet (coneTetra P v₀ ⟨f, a⟩), L w₀ ≤ L x := by
    intro x hx
    rw [toKleinFun_image_tetraSet hTa] at hx
    refine convexHull_min ?_ (convex_linear_ge L (L w₀)) hx
    rintro _ ⟨m, rfl⟩
    dsimp only
    have hm4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    rcases hm4 with rfl | rfl | rfl | rfl
    · change L w₀ ≤ L u₀; linarith [hL_u0]
    · change L w₀ ≤ L w₀; exact le_rfl
    · change L w₀ ≤ L (u ⟨a.1 + 1, by omega⟩)
      apply hL_ge_of_neg
      have harea : 0 < det3 (kleinPlaneNormal (P.plane f.1))
          (u ⟨a.1 + 1, by omega⟩ - w₀) (w_sep - w₀) :=
        P.face_strictly_convex f.1 ⟨0, by omega⟩ ⟨a.1 + 1, by omega⟩ ⟨a.1 + 2, by omega⟩
          (by change 0 < a.1 + 1; omega) (by change a.1 + 1 < a.1 + 2; omega)
      have hswap : det3 (kleinPlaneNormal (P.plane f.1)) (w_sep - w₀)
          (u ⟨a.1 + 1, by omega⟩ - w₀) =
          -det3 (kleinPlaneNormal (P.plane f.1)) (u ⟨a.1 + 1, by omega⟩ - w₀) (w_sep - w₀) := by
        simp only [det3_eq]; ring
      linarith
    · change L w₀ ≤ L w_sep; linarith [hL_sep]
  have hL_le : ∀ x ∈ toKleinFun '' tetraSet (coneTetra P v₀ ⟨f, b⟩), L x ≤ L w₀ := by
    intro x hx
    rw [toKleinFun_image_tetraSet hTb] at hx
    refine convexHull_min ?_ (convex_linear_le L (L w₀)) hx
    rintro _ ⟨m, rfl⟩
    dsimp only
    have hm4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    rcases hm4 with rfl | rfl | rfl | rfl
    · change L u₀ ≤ L w₀; linarith [hL_u0]
    · change L w₀ ≤ L w₀; exact le_rfl
    · change L (u ⟨b.1 + 1, by omega⟩) ≤ L w₀
      by_cases heq : a.1 + 2 = b.1 + 1
      · have hw_eq : u ⟨b.1 + 1, by omega⟩ = w_sep := congrArg u (Fin.ext heq.symm)
        rw [hw_eq, hL_sep]
      · exact hL_le_of_pos (P.face_strictly_convex f.1 ⟨0, by omega⟩ ⟨a.1 + 2, by omega⟩
          ⟨b.1 + 1, by omega⟩ (by change 0 < a.1 + 2; omega) (by change a.1 + 2 < b.1 + 1; omega))
    · change L (u ⟨b.1 + 2, by omega⟩) ≤ L w₀
      exact hL_le_of_pos (P.face_strictly_convex f.1 ⟨0, by omega⟩ ⟨a.1 + 2, by omega⟩
        ⟨b.1 + 2, by omega⟩ (by change 0 < a.1 + 2; omega) (by change a.1 + 2 < b.1 + 2; omega))
  have hsub_plane :
      toKleinFun '' (tetraSet (coneTetra P v₀ ⟨f, a⟩) ∩ tetraSet (coneTetra P v₀ ⟨f, b⟩)) ⊆
        {x : Fin 3 → ℝ | L x = L w₀} := by
    rintro x ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
    exact le_antisymm (hL_le _ ⟨p, hp₂, rfl⟩) (hL_ge _ ⟨p, hp₁, rfl⟩)
  exact measure_mono_null hsub_plane (volume_linear_level_eq_zero L hL_ne (L w₀))

private lemma coneTetra_inter_diff_face_null (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx)
    {k₁ k₂ : ConeIdx P v₀} (hfne : k₁.1.1 ≠ k₂.1.1) :
    volume (toKleinFun ''
      (tetraSet (coneTetra P v₀ k₁) ∩ tetraSet (coneTetra P v₀ k₂))) = 0 := by
  have hT₁ := coneTetra_mem_tetraSpace P v₀ k₁
  have hT₂ := coneTetra_mem_tetraSpace P v₀ k₂
  let u₀ := toKleinFun (P.vert v₀)
  let f₁ := k₁.1
  let f₂ := k₂.1
  have hm1 : 3 ≤ P.faceCard f₁.1 := P.faceCard_ge_three f₁.1
  have hm2 : 3 ≤ P.faceCard f₂.1 := P.faceCard_ge_three f₂.1
  have hr1 : k₁.2.1 < P.faceCard f₁.1 - 2 := k₁.2.2
  have hr2 : k₂.2.1 < P.faceCard f₂.1 - 2 := k₂.2.2
  let H₁ := P.plane f₁.1
  let H₂ := P.plane f₂.1
  let a₁ := kleinAff H₁ u₀
  let a₂ := kleinAff H₂ u₀
  have ha₁ : a₁ < 0 := kleinAff_oppFace_v0_neg P v₀ f₁
  have ha₂ : a₂ < 0 := kleinAff_oppFace_v0_neg P v₀ f₂
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => a₂ * kleinLin H₁ x - a₁ * kleinLin H₂ x
      map_add' := fun x y => by simp only [kleinLin, Pi.add_apply]; ring
      map_smul' := fun c x => by
        simp only [kleinLin, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let c₀ : ℝ := a₂ * H₁.normal 0 - a₁ * H₂.normal 0
  have hLc (x : Fin 3 → ℝ) : L x - c₀ = a₂ * kleinAff H₁ x - a₁ * kleinAff H₂ x := by
    simp only [L, c₀, LinearMap.coe_mk, AddHom.coe_mk, kleinAff]; ring
  have hL_ne : L ≠ 0 := by
    intro h0
    rcases P.face_strict_other_faces f₁.1 f₂.1 hfne with ⟨r, hr⟩
    let ur := toKleinFun (P.vert (P.faceVert f₁.1 r))
    have h1 : kleinAff H₁ ur = 0 :=
      (minkowskiInner_eq_zero_iff_klein H₁ (P.vert_mem_uhs _)).mp
        ((P.vert_on_face_iff f₁.1 _).mpr ⟨r, rfl⟩)
    have h2 : kleinAff H₂ ur < 0 :=
      (mem_hypOpenHalfSpace_iff_klein H₂ (P.vert_mem_uhs _)).mp ⟨P.vert_mem_uhs _, hr⟩
    have hu0_eq : L u₀ - c₀ = 0 := by rw [hLc]; ring
    have hur_eq : L ur - c₀ = -a₁ * kleinAff H₂ ur := by rw [hLc, h1]; ring
    rw [h0] at hu0_eq hur_eq
    simp only [LinearMap.zero_apply] at hu0_eq hur_eq
    nlinarith
  have hL_u0 : L u₀ = c₀ := by
    have hval := hLc u₀
    have h0 : a₂ * kleinAff H₁ u₀ - a₁ * kleinAff H₂ u₀ = 0 := by dsimp only [a₁, a₂]; ring
    linarith
  have hL_le : ∀ x ∈ toKleinFun '' tetraSet (coneTetra P v₀ k₁), L x ≤ c₀ := by
    intro x hx
    rw [toKleinFun_image_tetraSet hT₁] at hx
    refine convexHull_min ?_ (convex_linear_le L c₀) hx
    rintro _ ⟨m, rfl⟩
    dsimp only
    have hm4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    have h_on_f1 (r : Fin (P.faceCard f₁.1)) :
        L (toKleinFun (P.vert (P.faceVert f₁.1 r))) ≤ c₀ := by
      have hval := hLc (toKleinFun (P.vert (P.faceVert f₁.1 r)))
      have h1 : kleinAff H₁ (toKleinFun (P.vert (P.faceVert f₁.1 r))) = 0 :=
        (minkowskiInner_eq_zero_iff_klein H₁ (P.vert_mem_uhs _)).mp
          ((P.vert_on_face_iff f₁.1 _).mpr ⟨r, rfl⟩)
      have h2 : kleinAff H₂ (toKleinFun (P.vert (P.faceVert f₁.1 r))) ≤ 0 :=
        (P.mem_kleinCarrier_iff _).mp ⟨_, P.vert_mem_carrier _, rfl⟩ |>.2 f₂.1
      rw [h1] at hval; nlinarith
    rcases hm4 with rfl | rfl | rfl | rfl
    · change L u₀ ≤ c₀; linarith [hL_u0]
    · exact h_on_f1 ⟨0, by omega⟩
    · exact h_on_f1 ⟨k₁.2.1 + 1, by omega⟩
    · exact h_on_f1 ⟨k₁.2.1 + 2, by omega⟩
  have hL_ge : ∀ x ∈ toKleinFun '' tetraSet (coneTetra P v₀ k₂), c₀ ≤ L x := by
    intro x hx
    rw [toKleinFun_image_tetraSet hT₂] at hx
    refine convexHull_min ?_ (convex_linear_ge L c₀) hx
    rintro _ ⟨m, rfl⟩
    dsimp only
    have hm4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    have h_on_f2 (r : Fin (P.faceCard f₂.1)) :
        c₀ ≤ L (toKleinFun (P.vert (P.faceVert f₂.1 r))) := by
      have hval := hLc (toKleinFun (P.vert (P.faceVert f₂.1 r)))
      have h2 : kleinAff H₂ (toKleinFun (P.vert (P.faceVert f₂.1 r))) = 0 :=
        (minkowskiInner_eq_zero_iff_klein H₂ (P.vert_mem_uhs _)).mp
          ((P.vert_on_face_iff f₂.1 _).mpr ⟨r, rfl⟩)
      have h1 : kleinAff H₁ (toKleinFun (P.vert (P.faceVert f₂.1 r))) ≤ 0 :=
        (P.mem_kleinCarrier_iff _).mp ⟨_, P.vert_mem_carrier _, rfl⟩ |>.2 f₁.1
      rw [h2] at hval; nlinarith
    rcases hm4 with rfl | rfl | rfl | rfl
    · change c₀ ≤ L u₀; linarith [hL_u0]
    · exact h_on_f2 ⟨0, by omega⟩
    · exact h_on_f2 ⟨k₂.2.1 + 1, by omega⟩
    · exact h_on_f2 ⟨k₂.2.1 + 2, by omega⟩
  have hsub_plane :
      toKleinFun '' (tetraSet (coneTetra P v₀ k₁) ∩ tetraSet (coneTetra P v₀ k₂)) ⊆
        {x : Fin 3 → ℝ | L x = c₀} := by
    rintro x ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
    exact le_antisymm (hL_le _ ⟨p, hp₁, rfl⟩) (hL_ge _ ⟨p, hp₂, rfl⟩)
  exact measure_mono_null hsub_plane (volume_linear_level_eq_zero L hL_ne c₀)

/-- Proposition 3.1.1: pairwise intersections of distinct cone tetrahedra have measure zero.

Предложение 3.1.1: попарные пересечения различных тетраэдров конуса имеют меру нуль. -/
theorem coneTetra_pairwise_inter_null (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx)
    {k₁ k₂ : ConeIdx P v₀} (hne : k₁ ≠ k₂) :
    volume (tetraSet (coneTetra P v₀ k₁) ∩ tetraSet (coneTetra P v₀ k₂)) = 0 := by
  have hT₁ := coneTetra_mem_tetraSpace P v₀ k₁
  have hT₂ := coneTetra_mem_tetraSpace P v₀ k₂
  have hcomp : IsCompact (tetraSet (coneTetra P v₀ k₁) ∩ tetraSet (coneTetra P v₀ k₂)) :=
    (isCompact_tetraSet hT₁).inter (isCompact_tetraSet hT₂)
  have hsub : tetraSet (coneTetra P v₀ k₁) ∩ tetraSet (coneTetra P v₀ k₂) ⊆ upperHalfSpace :=
    fun _ hp => hp.1.1
  refine volume_eq_zero_of_toKlein_image_null hcomp hsub ?_
  by_cases hf : k₁.1 = k₂.1
  · rcases k₁ with ⟨f, r₁⟩
    rcases k₂ with ⟨f', r₂⟩
    dsimp only at hf
    subst hf
    have hrne : r₁ ≠ r₂ := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrne) with hlt | hgt
    · exact coneTetra_inter_same_face_null P v₀ f r₁ r₂ hlt
    · rw [Set.inter_comm]
      exact coneTetra_inter_same_face_null P v₀ f r₂ r₁ hgt
  · exact coneTetra_inter_diff_face_null P v₀ fun h => hf (Subtype.ext h)

lemma coneTetraVerts_injective (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx)
    (k : ConeIdx P v₀) : Function.Injective (coneTetraVerts P v₀ k) := by
  intro a b hab
  by_contra hne
  have hT := coneTetra_mem_tetraSpace P v₀ k
  have hrow : coplanarityMat (coneTetra P v₀ k) a = coplanarityMat (coneTetra P v₀ k) b := by
    ext r; simp [coplanarityMat, coneTetra, hab]
  exact hT.2 (Matrix.det_zero_of_row_eq hne hrow)

/-- Proposition 3.1.1: existence of a proper cone triangulation without adding new vertices.

Предложение 3.1.1: существование правильной конусной триангуляции без добавления вершин. -/
theorem exists_cone_triangulation (P : HyperbolicConvexPolyhedron)
    (v₀ : P.VertIdx) :
    ∃ (C : SimplicialTetraComplex P.carrier),
      ∀ k : C.ι, ∀ m : Fin 4, ∃ v : P.VertIdx, C.tetra k m = P.vert v := by
  classical
  let edgeLenP : ℝ → Finset P.VertIdx → ℝ := fun K e =>
    if h : ∃ u v : P.VertIdx, e = {u, v} then
      let u := Classical.choose h
      let v := Classical.choose (Classical.choose_spec h)
      arcosh (-minkowskiInner (toHyperboloidFun (P.vert u)) (toHyperboloidFun (P.vert v))) /
        Real.sqrt (-K)
    else 0
  let C : SimplicialTetraComplex P.carrier :=
    { ι := ConeIdx P v₀
      E := Finset P.VertIdx
      tetra := coneTetra P v₀
      mem_space := coneTetra_mem_tetraSpace P v₀
      cover := coneTetra_cover P v₀
      pairwise_inter_null := fun _ _ hne => coneTetra_pairwise_inter_null P v₀ hne
      edgeOf := fun k loc => {coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2}
      edgeOf_injOn := by
        intro k e₁ he₁ e₂ he₂ heq
        dsimp only at heq
        have hlt₁ : e₁.1 < e₁.2 := (Finset.mem_filter.mp he₁).2
        have hlt₂ : e₂.1 < e₂.2 := (Finset.mem_filter.mp he₂).2
        have hinj := coneTetraVerts_injective P v₀ k
        have hmem1 : coneTetraVerts P v₀ k e₁.1 ∈
            ({coneTetraVerts P v₀ k e₂.1, coneTetraVerts P v₀ k e₂.2} : Finset P.VertIdx) := by
          rw [← heq]; simp
        have hmem2 : coneTetraVerts P v₀ k e₁.2 ∈
            ({coneTetraVerts P v₀ k e₂.1, coneTetraVerts P v₀ k e₂.2} : Finset P.VertIdx) := by
          rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
        · have := hinj h1; have := hinj h2; omega
        · exact Prod.ext (hinj h1) (hinj h2)
        · have := hinj h1; have := hinj h2; omega
        · have := hinj h1; have := hinj h2; omega
      edgeLen := edgeLenP
      edgeLen_eq := by
        intro K _ k loc _
        dsimp only [edgeLenP]
        have hex : ∃ u v : P.VertIdx,
            ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) =
              {u, v} :=
          ⟨coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2, rfl⟩
        simp only [hex, ↓reduceDIte]
        have hpair : ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} :
            Finset P.VertIdx) =
            {Classical.choose hex, Classical.choose (Classical.choose_spec hex)} :=
          Classical.choose_spec (Classical.choose_spec hex)
        exact pair_symm_fun_eq
          (fun a b => arcosh (-minkowskiInner (toHyperboloidFun (P.vert a))
            (toHyperboloidFun (P.vert b))) / Real.sqrt (-K))
          (fun a b => by rw [minkowskiInner_comm])
          hpair }
  exact ⟨C, fun k m => ⟨coneTetraVerts P v₀ k m, rfl⟩⟩

end HyperbolicSchlafli

end
