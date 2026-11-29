/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Tetrahedron.CubeParam
public import HyperbolicSchlafli.Model.HyperboloidModel
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.Model.KleinModel
public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.Model.Hyperplanes
public import HyperbolicSchlafli.MathlibAux
public import HyperbolicSchlafli.Model.Isometries
import Mathlib.Analysis.Convex.Hull

/-!
# ConvexPolyhedron

Layer 2 (concrete geometry) for Chapter 3:
- correspondence between hyperbolic half-spaces in `ℝ³₊` and Euclidean affine half-spaces
  in the Klein ball `𝕂³ ⊂ ℝ³`;
- identification of every hyperbolic tetrahedron `tetraSet T` with the Euclidean 3-simplex
  `convexHull ℝ {Φ(T₀), Φ(T₁), Φ(T₂), Φ(T₃)}` inside `𝕂³`;
- compact convex hyperbolic polyhedra `P = ⋂ H_i⁻ ⊂ ℝ³₊` (Definition 1.2.1, Remark 1.2.1,
  Section 1.3) and smooth combinatorially-constant deformations `P(t)` (Section 1.4).
-/

@[expose] public section

noncomputable section

open Finset Set
open scoped Topology

namespace HyperbolicSchlafli

/-- Замкнутое гиперболическое полупространство `H⁻` в модели `ℝ³₊`,
заданное внешней нормалью `H`. -/
def hypClosedHalfSpace (H : HyperbolicPlane) : Set (Fin 3 → ℝ) :=
  {p | p ∈ upperHalfSpace ∧ minkowskiInner H.normal (toHyperboloidFun p) ≤ 0}

/-- Открытое гиперболическое полупространство `(H⁻)°` в модели `ℝ³₊`. -/
def hypOpenHalfSpace (H : HyperbolicPlane) : Set (Fin 3 → ℝ) :=
  {p | p ∈ upperHalfSpace ∧ minkowskiInner H.normal (toHyperboloidFun p) < 0}

/-- Линейная часть аффинного функционала гиперболической плоскости `H` в модели Клейна `𝕂³`. -/
def kleinLin (H : HyperbolicPlane) (v : Fin 3 → ℝ) : ℝ :=
  H.normal 1 * v 0 + H.normal 2 * v 1 + H.normal 3 * v 2

/-- Аффинный функционал гиперболической плоскости `H` в модели Клейна `𝕂³`:
`a_H(u) = -e₀ + e₁ u₀ + e₂ u₁ + e₃ u₂`. -/
def kleinAff (H : HyperbolicPlane) (u : Fin 3 → ℝ) : ℝ :=
  -H.normal 0 + kleinLin H u

/-- Внешний ненулевой евклидов вектор нормали к плоскости `H` в модели Клейна `𝕂³`. -/
def kleinPlaneNormal (H : HyperbolicPlane) : Fin 3 → ℝ :=
  ![H.normal 1, H.normal 2, H.normal 3]

/-- Определитель `3 × 3` от трех векторов в `ℝ³` (ориентированный объем / площадь). -/
def det3 (a b c : Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![a, b, c]).det

theorem kleinPlaneNormal_sq_pos (H : HyperbolicPlane) :
    0 < H.normal 1 ^ 2 + H.normal 2 ^ 2 + H.normal 3 ^ 2 := by
  have h := H.norm_eq
  unfold minkowskiInner at h
  nlinarith [sq_nonneg (H.normal 0)]

theorem kleinAff_add_smul (H : HyperbolicPlane) (u v : Fin 3 → ℝ) (t : ℝ) :
    kleinAff H (u + t • v) = kleinAff H u + t * kleinLin H v := by
  simp only [kleinAff, kleinLin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem kleinAff_sub (H : HyperbolicPlane) (u v : Fin 3 → ℝ) :
    kleinAff H u - kleinAff H v = kleinLin H (u - v) := by
  simp only [kleinAff, kleinLin, Pi.sub_apply]
  ring

theorem kleinAff_convexCombo (H : HyperbolicPlane) {a b : ℝ} (hab : a + b = 1)
    (u v : Fin 3 → ℝ) :
    kleinAff H (a • u + b • v) = a * kleinAff H u + b * kleinAff H v := by
  simp only [kleinAff, kleinLin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination H.normal 0 * hab

theorem toKleinFun_eq_div_toHyperboloidFun {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace)
    (m : Fin 3) :
    toKleinFun p m = toHyperboloidFun p m.succ / toHyperboloidFun p 0 := by
  have hz : p 2 ≠ 0 := ne_of_gt hp
  have hs : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1 ≠ 0 := by positivity
  fin_cases m <;> simp [toKleinFun, toHyperboloidFun] <;> field_simp [hz, hs]

theorem minkowskiInner_eq_mul_kleinAff (H : HyperbolicPlane) {p : Fin 3 → ℝ}
    (hp : p ∈ upperHalfSpace) :
    minkowskiInner H.normal (toHyperboloidFun p) =
      toHyperboloidFun p 0 * kleinAff H (toKleinFun p) := by
  have hz : p 2 ≠ 0 := ne_of_gt hp
  have hs : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1 ≠ 0 := by positivity
  simp only [minkowskiInner, kleinAff, kleinLin, toHyperboloidFun_zero, toHyperboloidFun_one,
    toHyperboloidFun_two, toHyperboloidFun_three, toKleinFun_zero, toKleinFun_one, toKleinFun_two]
  field_simp [hz, hs]
  ring

theorem mem_hypClosedHalfSpace_iff_klein (H : HyperbolicPlane) {p : Fin 3 → ℝ}
    (hp : p ∈ upperHalfSpace) :
    p ∈ hypClosedHalfSpace H ↔ kleinAff H (toKleinFun p) ≤ 0 := by
  have hv0 : 0 < toHyperboloidFun p 0 := (toHyperboloidFun_mem hp).2
  simp only [hypClosedHalfSpace, mem_ofPred_eq, hp, true_and,
    minkowskiInner_eq_mul_kleinAff H hp]
  exact ⟨fun h => nonpos_of_mul_nonpos_right h hv0,
    fun h => mul_nonpos_of_nonneg_of_nonpos (le_of_lt hv0) h⟩

theorem mem_hypOpenHalfSpace_iff_klein (H : HyperbolicPlane) {p : Fin 3 → ℝ}
    (hp : p ∈ upperHalfSpace) :
    p ∈ hypOpenHalfSpace H ↔ kleinAff H (toKleinFun p) < 0 := by
  have hv0 : 0 < toHyperboloidFun p 0 := (toHyperboloidFun_mem hp).2
  simp only [hypOpenHalfSpace, mem_ofPred_eq, hp, true_and,
    minkowskiInner_eq_mul_kleinAff H hp]
  exact ⟨fun h => neg_of_mul_neg_right h (le_of_lt hv0),
    fun h => mul_neg_of_pos_of_neg hv0 h⟩

theorem minkowskiInner_eq_zero_iff_klein (H : HyperbolicPlane) {p : Fin 3 → ℝ}
    (hp : p ∈ upperHalfSpace) :
    minkowskiInner H.normal (toHyperboloidFun p) = 0 ↔ kleinAff H (toKleinFun p) = 0 := by
  have hv0 : toHyperboloidFun p 0 ≠ 0 := ne_of_gt (toHyperboloidFun_mem hp).2
  rw [minkowskiInner_eq_mul_kleinAff H hp, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hv0, fun h => Or.inr h⟩

/-- Открытый единичный шар модели Клейна `𝕂³` выпукл в `ℝ³`. -/
theorem convex_kleinBall : Convex ℝ kleinBall := by
  intro u hu v hv a b ha hb hab
  change (a * u 0 + b * v 0) ^ 2 + (a * u 1 + b * v 1) ^ 2 + (a * u 2 + b * v 2) ^ 2 < 1
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 < 1 := hu
  have hv' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 1 := hv
  have hid :
      (a * u 0 + b * v 0) ^ 2 + (a * u 1 + b * v 1) ^ 2 + (a * u 2 + b * v 2) ^ 2 =
        a * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) + b * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
          a * b * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2) := by
    have h1 : a ^ 2 = a - a * b := by nlinarith
    have h2 : b ^ 2 = b - a * b := by nlinarith
    nlinarith
  have hnn : 0 ≤ a * b * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2) := by positivity
  have hconv : a * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) + b * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) < 1 := by
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hlt1 : a * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) < a * 1 := mul_lt_mul_of_pos_left hu' ha_pos
      have hle2 : b * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ b * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt hv') hb
      linarith
  linarith

/-- Евклидово замкнутое полупространство `{u | kleinAff H u ≤ 0}` выпукло в `ℝ³`. -/
theorem convex_kleinHalfSpace (H : HyperbolicPlane) :
    Convex ℝ {u : Fin 3 → ℝ | kleinAff H u ≤ 0} := by
  intro u hu v hv a b ha hb hab
  have hu' : kleinAff H u ≤ 0 := hu
  have hv' : kleinAff H v ≤ 0 := hv
  change kleinAff H (a • u + b • v) ≤ 0
  rw [kleinAff_convexCombo H hab]
  nlinarith

/-- Remark 1.2.1: image of `tetraSet T` in `𝕂³` equals the Euclidean 3-simplex `convexHull`.

Замечание 1.2.1: образ тетраэдра `T ∈ 𝒰` в модели Клейна совпадает с евклидовым 3-симплексом. -/
theorem toKleinFun_image_tetraSet {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    toKleinFun '' tetraSet T = convexHull ℝ (Set.range (fun k : Fin 4 => toKleinFun (T k))) := by
  ext u
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp_uhs : p ∈ upperHalfSpace := hp.1
    let v : Fin 4 → ℝ := toHyperboloidFun p
    let V : Matrix (Fin 4) (Fin 4) ℝ := hyperboloidVertMat T
    have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr (hyperboloidVertMat_det_ne_zero hT)
    have hunitT : IsUnit V.transpose.det := by rw [Matrix.det_transpose]; exact hunit
    have hinvT : (V.transpose)⁻¹ = (V⁻¹).transpose := by
      have hmul : V.transpose * (V⁻¹).transpose = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul V hunit, Matrix.transpose_one]
      calc (V.transpose)⁻¹ = (V.transpose)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (V.transpose)⁻¹ * (V.transpose * (V⁻¹).transpose) := by rw [hmul]
        _ = ((V.transpose)⁻¹ * V.transpose) * (V⁻¹).transpose := (Matrix.mul_assoc _ _ _).symm
        _ = (V⁻¹).transpose := by rw [Matrix.nonsing_inv_mul _ hunitT, Matrix.one_mul]
    let α : Fin 4 → ℝ := (V.transpose)⁻¹.mulVec v
    have hVα : V.transpose.mulVec α = v := by
      simp only [α]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunitT, Matrix.one_mulVec]
    have hv_coord (r : Fin 4) : ∑ k : Fin 4, α k * toHyperboloidFun (T k) r = v r := by
      have h := congrFun hVα r
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, V, hyperboloidVertMat,
        Matrix.of_apply] at h
      rw [← h]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hα_eq (k : Fin 4) : α k = minkowskiInner (rawOppNormal T k) v := by
      rw [minkowskiInner_comm, minkowskiInner_eq_dotProduct, rawOppNormal, Matrix.mulVec_mulVec,
        minkowskiMat_mul_self, Matrix.one_mulVec]
      change ((V.transpose)⁻¹.mulVec v) k = dotProduct v (fun r => V⁻¹ r k)
      rw [hinvT]
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    have hα_nonneg (k : Fin 4) : 0 ≤ α k := by
      have hk := hp.2 k
      unfold oppFaceNormal at hk
      rw [minkowskiInner_smul_left] at hk
      set s := Real.sqrt (minkowskiInner (rawOppNormal T k) (rawOppNormal T k))
      have hs_pos : 0 < s := by
        refine lt_of_le_of_ne (Real.sqrt_nonneg _) ?_
        intro hs0
        have h0 : oppFaceNormal T k = 0 := by
          unfold oppFaceNormal
          change -s⁻¹ • rawOppNormal T k = 0
          rw [← hs0, inv_zero, neg_zero, zero_smul]
        have h1 := oppFaceNormal_norm_eq hT k
        rw [h0] at h1
        simp [minkowskiInner] at h1
      have hαk : minkowskiInner (rawOppNormal T k) v = α k := (hα_eq k).symm
      rw [hαk] at hk
      have hinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
      nlinarith
    have hv0_pos : 0 < v 0 := (toHyperboloidFun_mem hp_uhs).2
    let w : Fin 4 → ℝ := fun k => α k * toHyperboloidFun (T k) 0 / v 0
    have hw_nonneg (k : Fin 4) : 0 ≤ w k :=
      div_nonneg (mul_nonneg (hα_nonneg k) (le_of_lt (toHyperboloidFun_mem (hT.1 k)).2))
        (le_of_lt hv0_pos)
    have hw_sum : ∑ k : Fin 4, w k = 1 := by
      simp only [w, ← Finset.sum_div, hv_coord 0, div_self (ne_of_gt hv0_pos)]
    have hw_comb : ∑ k : Fin 4, w k • toKleinFun (T k) = toKleinFun p := by
      ext m
      rw [Finset.sum_apply, toKleinFun_eq_div_toHyperboloidFun hp_uhs m]
      have hterm (k : Fin 4) :
          (w k • toKleinFun (T k)) m = α k * toHyperboloidFun (T k) m.succ / v 0 := by
        simp only [Pi.smul_apply, smul_eq_mul, w, toKleinFun_eq_div_toHyperboloidFun (hT.1 k) m]
        have hk0 : toHyperboloidFun (T k) 0 ≠ 0 := ne_of_gt (toHyperboloidFun_mem (hT.1 k)).2
        field_simp [hk0, ne_of_gt hv0_pos]
      simp_rw [hterm, ← Finset.sum_div, hv_coord m.succ]
      rfl
    rw [← hw_comb]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => hw_nonneg k) hw_sum
      (fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩)
  · intro hu
    let S : Set (Fin 3 → ℝ) :=
      kleinBall ∩ ⋂ k : Fin 4, {w | kleinAff (oppFacePlane hT k) w ≤ 0}
    have hS_conv : Convex ℝ S :=
      convex_kleinBall.inter (convex_iInter fun k => convex_kleinHalfSpace _)
    have hrange_sub : Set.range (fun k : Fin 4 => toKleinFun (T k)) ⊆ S := by
      rintro _ ⟨m, rfl⟩
      refine ⟨toKleinFun_mem (hT.1 m), mem_iInter.mpr fun k => ?_⟩
      change kleinAff (oppFacePlane hT k) (toKleinFun (T m)) ≤ 0
      rw [← mem_hypClosedHalfSpace_iff_klein (oppFacePlane hT k) (hT.1 m)]
      refine ⟨hT.1 m, ?_⟩
      by_cases hmk : m = k
      · subst hmk; exact le_of_lt (oppFaceNormal_inner_self_neg hT m)
      · exact le_of_eq (oppFaceNormal_inner_vertex hT hmk)
    have huS : u ∈ S := convexHull_min hrange_sub hS_conv hu
    have hu_ball : u ∈ kleinBall := huS.1
    let p : Fin 3 → ℝ := ofKleinFun u
    have hp_uhs : p ∈ upperHalfSpace := ofKleinFun_mem hu_ball
    have hto_p : toKleinFun p = u := congrArg Subtype.val (toKlein_ofKlein ⟨u, hu_ball⟩)
    refine ⟨p, ⟨hp_uhs, fun k => ?_⟩, hto_p⟩
    have hk : kleinAff (oppFacePlane hT k) (toKleinFun p) ≤ 0 := by
      rw [hto_p]; exact mem_iInter.mp huS.2 k
    exact ((mem_hypClosedHalfSpace_iff_klein (oppFacePlane hT k) hp_uhs).mpr hk).2

/-- Критерий невырожденности 4 точек в `ℝ³₊` через некомпланарность их образов в `𝕂³`. -/
theorem mem_tetraSpace_of_klein_not_coplanar {T : Fin 4 → Fin 3 → ℝ}
    (hpos : ∀ k : Fin 4, T k ∈ upperHalfSpace)
    (hdet : det3 (toKleinFun (T 1) - toKleinFun (T 0))
        (toKleinFun (T 2) - toKleinFun (T 0))
        (toKleinFun (T 3) - toKleinFun (T 0)) ≠ 0) :
    T ∈ tetraSpace := by
  rw [mem_tetraSpace_iff_not_coplanar hpos]
  intro H hmem
  have ha (k : Fin 4) : kleinAff H (toKleinFun (T k)) = 0 :=
    (minkowskiInner_eq_zero_iff_klein H (hpos k)).mp (hmem k)
  let ν : Fin 3 → ℝ := kleinPlaneNormal H
  have hlin (k : Fin 4) :
      ν 0 * (toKleinFun (T k) 0 - toKleinFun (T 0) 0) +
      ν 1 * (toKleinFun (T k) 1 - toKleinFun (T 0) 1) +
      ν 2 * (toKleinFun (T k) 2 - toKleinFun (T 0) 2) = 0 := by
    have hsub := kleinAff_sub H (toKleinFun (T k)) (toKleinFun (T 0))
    rw [ha k, ha 0, sub_self] at hsub
    simpa [ν, kleinPlaneNormal, kleinLin] using hsub.symm
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
    ![toKleinFun (T 1) - toKleinFun (T 0),
      toKleinFun (T 2) - toKleinFun (T 0),
      toKleinFun (T 3) - toKleinFun (T 0)]
  have hmul : M.mulVec ν = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i
    · change (toKleinFun (T 1) 0 - toKleinFun (T 0) 0) * ν 0 +
        (toKleinFun (T 1) 1 - toKleinFun (T 0) 1) * ν 1 +
        (toKleinFun (T 1) 2 - toKleinFun (T 0) 2) * ν 2 = 0
      linarith [hlin 1]
    · change (toKleinFun (T 2) 0 - toKleinFun (T 0) 0) * ν 0 +
        (toKleinFun (T 2) 1 - toKleinFun (T 0) 1) * ν 1 +
        (toKleinFun (T 2) 2 - toKleinFun (T 0) 2) * ν 2 = 0
      linarith [hlin 2]
    · change (toKleinFun (T 3) 0 - toKleinFun (T 0) 0) * ν 0 +
        (toKleinFun (T 3) 1 - toKleinFun (T 0) 1) * ν 1 +
        (toKleinFun (T 3) 2 - toKleinFun (T 0) 2) * ν 2 = 0
      linarith [hlin 3]
  have hν_ne : ν ≠ 0 := by
    intro h0
    have hsq := kleinPlaneNormal_sq_pos H
    have h1 : H.normal 1 = 0 := by simpa [ν, kleinPlaneNormal] using congrFun h0 0
    have h2 : H.normal 2 = 0 := by simpa [ν, kleinPlaneNormal] using congrFun h0 1
    have h3 : H.normal 3 = 0 := by simpa [ν, kleinPlaneNormal] using congrFun h0 2
    rw [h1, h2, h3] at hsq
    norm_num at hsq
  have hdet0 : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨ν, hν_ne, hmul⟩
  exact hdet hdet0

/-- Definition 1.2.1, Eq. (1.2): compact convex hyperbolic polyhedron `P = ⋂ H_i⁻ ⊂ ℝ³₊`.

Определение 1.2.1, формула (1.2): компактный выпуклый многогранник `P = ⋂ H_i⁻ ⊂ ℝ³₊`. -/
structure HyperbolicConvexPolyhedron where
  /-- Индексное множество двумерных граней `ℱ(P)`. -/
  FaceIdx : Type
  [fintypeF : Fintype FaceIdx]
  [decEqF : DecidableEq FaceIdx]
  /-- Индексное множество вершин `𝒱(P)`. -/
  VertIdx : Type
  [fintypeV : Fintype VertIdx]
  [decEqV : DecidableEq VertIdx]
  /-- Индексное множество ребер `ℰ(P)`. -/
  EdgeIdx : Type
  [fintypeE : Fintype EdgeIdx]
  [decEqE : DecidableEq EdgeIdx]
  /-- Ограничивающие гиперплоскости `H_i` граней `i ∈ FaceIdx`. -/
  plane : FaceIdx → HyperbolicPlane
  /-- Координаты вершин в `ℝ³₊`. -/
  vert : VertIdx → (Fin 3 → ℝ)
  vert_mem_uhs : ∀ v : VertIdx, vert v ∈ upperHalfSpace
  vert_injective : Function.Injective vert
  /-- Число вершин и циклический порядок вершин вдоль каждой двумерной грани `f ∈ ℱ(P)`. -/
  faceCard : FaceIdx → ℕ
  faceCard_ge_three : ∀ f : FaceIdx, 3 ≤ faceCard f
  faceVert : ∀ f : FaceIdx, Fin (faceCard f) → VertIdx
  /-- Концы каждого ребра `e ∈ ℰ(P)` и две смежные грани, пересечением которых оно является. -/
  edgeEnds : EdgeIdx → VertIdx × VertIdx
  edgeEnds_ne : ∀ e : EdgeIdx, (edgeEnds e).1 ≠ (edgeEnds e).2
  edgeFaces : EdgeIdx → FaceIdx × FaceIdx
  edgeFaces_ne : ∀ e : EdgeIdx, (edgeFaces e).1 ≠ (edgeFaces e).2
  /-- Непустая внутренность, компактность и совпадение с выпуклой оболочкой вершин в `𝕂³`. -/
  nonempty_interior : (interior (⋂ i : FaceIdx, hypClosedHalfSpace (plane i))).Nonempty
  isCompact_set : IsCompact (⋂ i : FaceIdx, hypClosedHalfSpace (plane i))
  klein_eq_convexHull :
    toKleinFun '' (⋂ i : FaceIdx, hypClosedHalfSpace (plane i)) =
      convexHull ℝ (Set.range (fun v : VertIdx => toKleinFun (vert v)))
  /-- Вершина лежит на плоскости грани `f` тогда и только тогда, когда она принадлежит
  списку `faceVert f`. -/
  vert_on_face_iff : ∀ (f : FaceIdx) (v : VertIdx),
    minkowskiInner (plane f).normal (toHyperboloidFun (vert v)) = 0 ↔
      ∃ r : Fin (faceCard f), faceVert f r = v
  /-- Каждая грань `F_f = P ∩ H_f` в модели Клейна является выпуклой оболочкой своих вершин. -/
  face_klein_eq_convexHull : ∀ f : FaceIdx,
    toKleinFun ''
        {p ∈ ⋂ i : FaceIdx, hypClosedHalfSpace (plane i) |
          minkowskiInner (plane f).normal (toHyperboloidFun p) = 0} =
      convexHull ℝ (Set.range (fun r : Fin (faceCard f) => toKleinFun (vert (faceVert f r))))
  /-- Строгая выпуклость и положительный циклический порядок вершин каждой грани `f`
  при взгляде снаружи вдоль внешней нормали `kleinPlaneNormal (plane f)`. -/
  face_strictly_convex : ∀ (f : FaceIdx) (i j k : Fin (faceCard f)), i < j → j < k →
    0 < det3 (kleinPlaneNormal (plane f))
      (toKleinFun (vert (faceVert f j)) - toKleinFun (vert (faceVert f i)))
      (toKleinFun (vert (faceVert f k)) - toKleinFun (vert (faceVert f i)))
  /-- Вершины являются 0-гранями: для любых двух различных вершин `u ≠ v` существует грань `f`,
  содержащая `v` и не содержащая `u`. -/
  vert_sep_by_face : ∀ u v : VertIdx, u ≠ v →
    ∃ f : FaceIdx, (∃ r : Fin (faceCard f), faceVert f r = v) ∧
      ¬ (∃ r : Fin (faceCard f), faceVert f r = u)
  /-- Инцидентность концов ребра обеим смежным граням и строгая отделенность от остальных граней. -/
  edge_on_faces : ∀ e : EdgeIdx,
    minkowskiInner (plane (edgeFaces e).1).normal (toHyperboloidFun (vert (edgeEnds e).1)) = 0 ∧
    minkowskiInner (plane (edgeFaces e).1).normal (toHyperboloidFun (vert (edgeEnds e).2)) = 0 ∧
    minkowskiInner (plane (edgeFaces e).2).normal (toHyperboloidFun (vert (edgeEnds e).1)) = 0 ∧
    minkowskiInner (plane (edgeFaces e).2).normal (toHyperboloidFun (vert (edgeEnds e).2)) = 0
  edge_strict_other_faces : ∀ (e : EdgeIdx) (f : FaceIdx),
    f ≠ (edgeFaces e).1 → f ≠ (edgeFaces e).2 →
    minkowskiInner (plane f).normal (toHyperboloidFun (vert (edgeEnds e).1)) < 0 ∨
    minkowskiInner (plane f).normal (toHyperboloidFun (vert (edgeEnds e).2)) < 0
  /-- Неизбыточность: две различные грани не лежат в одной гиперплоскости, а каждая сторона
  грани является ребром `P`. -/
  face_strict_other_faces : ∀ (f f' : FaceIdx), f ≠ f' →
    ∃ r : Fin (faceCard f),
      minkowskiInner (plane f').normal (toHyperboloidFun (vert (faceVert f r))) < 0
  edge_unique_pair : ∀ e₁ e₂ : EdgeIdx,
    ({(edgeEnds e₁).1, (edgeEnds e₁).2} : Finset VertIdx) =
      {(edgeEnds e₂).1, (edgeEnds e₂).2} → e₁ = e₂
  face_side_is_edge : ∀ (f : FaceIdx) (r : Fin (faceCard f)),
    ∃ e : EdgeIdx,
      ({faceVert f r, faceVert f ⟨(r.1 + 1) % faceCard f,
          Nat.mod_lt _ (by have := faceCard_ge_three f; omega)⟩} : Finset VertIdx) =
        {(edgeEnds e).1, (edgeEnds e).2} ∧
      (f = (edgeFaces e).1 ∨ f = (edgeFaces e).2)

attribute [instance] HyperbolicConvexPolyhedron.fintypeF HyperbolicConvexPolyhedron.decEqF
  HyperbolicConvexPolyhedron.fintypeV HyperbolicConvexPolyhedron.decEqV
  HyperbolicConvexPolyhedron.fintypeE HyperbolicConvexPolyhedron.decEqE

namespace HyperbolicConvexPolyhedron

/-- Точечное множество многогранника `P = ⋂ H_i⁻ ⊂ ℝ³₊`. -/
def carrier (P : HyperbolicConvexPolyhedron) : Set (Fin 3 → ℝ) :=
  ⋂ i : P.FaceIdx, hypClosedHalfSpace (P.plane i)

/-- Образ многогранника `P` в проективной модели Клейна `𝕂³ ⊂ ℝ³`. -/
def kleinCarrier (P : HyperbolicConvexPolyhedron) : Set (Fin 3 → ℝ) :=
  toKleinFun '' P.carrier

/-- Двумерная грань `F_i = P ∩ H_i`. -/
def faceSet (P : HyperbolicConvexPolyhedron) (i : P.FaceIdx) : Set (Fin 3 → ℝ) :=
  {p ∈ P.carrier | minkowskiInner (P.plane i).normal (toHyperboloidFun p) = 0}

/-- Гиперболический объем многогранника `P` при кривизне `K < 0`. -/
def volume (K : ℝ) (P : HyperbolicConvexPolyhedron) : ℝ :=
  hypVolume K P.carrier

/-- Гиперболическая длина ребра `e ∈ ℰ(P)` при кривизне `K < 0`. -/
def polyEdgeLength (K : ℝ) (P : HyperbolicConvexPolyhedron) (e : P.EdgeIdx) : ℝ :=
  let (u, v) := P.edgeEnds e
  arcosh (-minkowskiInner (toHyperboloidFun (P.vert u)) (toHyperboloidFun (P.vert v))) /
    Real.sqrt (-K)

/-- Definition 1.3.1: interior dihedral angle `θ_e(P)` along a polyhedron edge `e = F_i ∩ F_j`.

Определение 1.3.1: внутренний двугранный угол `θ_e(P)` при ребре `e = F_i ∩ F_j`. -/
def polyDihedralAngle (P : HyperbolicConvexPolyhedron) (e : P.EdgeIdx) : ℝ :=
  let (i, j) := P.edgeFaces e
  Real.arccos (-minkowskiInner (P.plane i).normal (P.plane j).normal)

/-- Всякая точка `P.carrier` принадлежит верхнему полупространству `ℝ³₊`. -/
theorem carrier_subset_uhs (P : HyperbolicConvexPolyhedron) :
    P.carrier ⊆ upperHalfSpace := by
  intro p hp
  by_cases hne : Nonempty P.FaceIdx
  · rcases hne with ⟨f⟩
    exact (mem_iInter.mp hp f).1
  · exfalso
    have hcar : P.carrier = Set.univ := by
      ext x
      simp only [carrier, mem_iInter, mem_univ, iff_true]
      exact fun f => False.elim (hne ⟨f⟩)
    have hcomp : IsCompact (Set.univ : Set (Fin 3 → ℝ)) := hcar ▸ P.isCompact_set
    have hbdd : Bornology.IsBounded (Set.univ : Set (Fin 3 → ℝ)) := hcomp.isBounded
    rcases hbdd.subset_closedBall (0 : Fin 3 → ℝ) with ⟨R, hR⟩
    have hmem : (![|R| + 1, 0, 0] : Fin 3 → ℝ) ∈ Metric.closedBall (0 : Fin 3 → ℝ) R :=
      hR trivial
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hle : |R| + 1 ≤ ‖(![|R| + 1, 0, 0] : Fin 3 → ℝ)‖ := by
      have := norm_le_pi_norm (![|R| + 1, 0, 0] : Fin 3 → ℝ) 0
      simpa [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < |R| + 1)] using this
    linarith [le_abs_self R]

/-- Всякая вершина `P.vert v` принадлежит многограннику `P.carrier`. -/
theorem vert_mem_carrier (P : HyperbolicConvexPolyhedron) (v : P.VertIdx) :
    P.vert v ∈ P.carrier := by
  have hv_mem : toKleinFun (P.vert v) ∈ toKleinFun '' P.carrier := by
    unfold carrier
    rw [P.klein_eq_convexHull]
    exact subset_convexHull ℝ _ ⟨v, rfl⟩
  rcases hv_mem with ⟨p, hp, heq⟩
  have hp_uhs : p ∈ upperHalfSpace := P.carrier_subset_uhs hp
  have hp_eq : p = P.vert v := by
    have h1 := congrArg Subtype.val (ofKlein_toKlein ⟨p, hp_uhs⟩)
    have h2 := congrArg Subtype.val (ofKlein_toKlein ⟨P.vert v, P.vert_mem_uhs v⟩)
    change ofKleinFun (toKleinFun p) = p at h1
    change ofKleinFun (toKleinFun (P.vert v)) = P.vert v at h2
    rw [← h1, heq, h2]
  rwa [← hp_eq]

/-- В модели Клейна `kleinCarrier P` является выпуклым множеством внутри `𝕂³`. -/
theorem convex_kleinCarrier (P : HyperbolicConvexPolyhedron) :
    Convex ℝ P.kleinCarrier := by
  unfold kleinCarrier carrier
  rw [P.klein_eq_convexHull]
  exact convex_convexHull ℝ _

/-- В модели Клейна `kleinCarrier P` компактно. -/
theorem isCompact_kleinCarrier (P : HyperbolicConvexPolyhedron) :
    IsCompact P.kleinCarrier :=
  P.isCompact_set.image_of_continuousOn
    (toKleinFun_contDiffOn.continuousOn.mono P.carrier_subset_uhs)

/-- Точка `u ∈ 𝕂³` лежит в `kleinCarrier P` тогда и только тогда, когда все аффинные неравенства
`kleinAff (P.plane f) u ≤ 0` выполнены. -/
theorem mem_kleinCarrier_iff (P : HyperbolicConvexPolyhedron) (u : Fin 3 → ℝ) :
    u ∈ P.kleinCarrier ↔ u ∈ kleinBall ∧ ∀ f : P.FaceIdx, kleinAff (P.plane f) u ≤ 0 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp_uhs : p ∈ upperHalfSpace := P.carrier_subset_uhs hp
    refine ⟨toKleinFun_mem hp_uhs, fun f => ?_⟩
    exact (mem_hypClosedHalfSpace_iff_klein (P.plane f) hp_uhs).mp (mem_iInter.mp hp f)
  · rintro ⟨hu_ball, hall⟩
    let p := ofKleinFun u
    have hp_uhs : p ∈ upperHalfSpace := ofKleinFun_mem hu_ball
    have hto : toKleinFun p = u := congrArg Subtype.val (toKlein_ofKlein ⟨u, hu_ball⟩)
    refine ⟨p, mem_iInter.mpr fun f => ?_, hto⟩
    rw [mem_hypClosedHalfSpace_iff_klein (P.plane f) hp_uhs, hto]
    exact hall f

end HyperbolicConvexPolyhedron

/-- Section 1.4: smooth combinatorially-constant 1-parameter family of convex polyhedra `P(t)`.

Раздел 1.4: гладкое семейство выпуклых многогранников `P(t)` постоянного комбинаторного типа. -/
structure SmoothPolyhedronFamily where
  FaceIdx : Type
  [fintypeF : Fintype FaceIdx]
  [decEqF : DecidableEq FaceIdx]
  VertIdx : Type
  [fintypeV : Fintype VertIdx]
  [decEqV : DecidableEq VertIdx]
  EdgeIdx : Type
  [fintypeE : Fintype EdgeIdx]
  [decEqE : DecidableEq EdgeIdx]
  /-- Область изменения параметра `t` (открытая окрестность отрезка `[0, 1]`). -/
  domain : Set ℝ
  /-- Семейство многогранников `P(t)` фиксированного комбинаторного типа. -/
  poly : ∀ t ∈ domain, HyperbolicConvexPolyhedron
  /-- Фиксированные комбинаторные типы граней, вершин и ребер. -/
  faceEquiv : ∀ t (ht : t ∈ domain), (poly t ht).FaceIdx ≃ FaceIdx
  vertEquiv : ∀ t (ht : t ∈ domain), (poly t ht).VertIdx ≃ VertIdx
  edgeEquiv : ∀ t (ht : t ∈ domain), (poly t ht).EdgeIdx ≃ EdgeIdx
  /-- Инвариантность комбинаторных инцидентностей вдоль деформации. -/
  faceCard : FaceIdx → ℕ
  faceCard_eq : ∀ t (ht : t ∈ domain) (f : FaceIdx),
    (poly t ht).faceCard ((faceEquiv t ht).symm f) = faceCard f
  faceVert : ∀ f : FaceIdx, Fin (faceCard f) → VertIdx
  faceVert_eq : ∀ t (ht : t ∈ domain) (f : FaceIdx) (r : Fin (faceCard f)),
    vertEquiv t ht ((poly t ht).faceVert ((faceEquiv t ht).symm f)
      (r.cast (faceCard_eq t ht f).symm)) = faceVert f r
  edgeEnds : EdgeIdx → VertIdx × VertIdx
  edgeEnds_eq : ∀ t (ht : t ∈ domain) (e : EdgeIdx),
    (vertEquiv t ht ((poly t ht).edgeEnds ((edgeEquiv t ht).symm e)).1,
     vertEquiv t ht ((poly t ht).edgeEnds ((edgeEquiv t ht).symm e)).2) = edgeEnds e
  /-- Гладкие траектории вершин `v(t) ∈ ℝ³₊`. -/
  vertPos : VertIdx → ℝ → (Fin 3 → ℝ)
  vertPos_eq : ∀ t (ht : t ∈ domain) (v : VertIdx),
    vertPos v t = (poly t ht).vert ((vertEquiv t ht).symm v)
  vertPos_diff : ∀ t ∈ domain, ∀ v : VertIdx, DifferentiableAt ℝ (vertPos v) t
  /-- Значения объема, длин и двугранных углов как функций параметра `t`. -/
  volFun : ℝ → ℝ → ℝ
  volFun_eq : ∀ (K : ℝ), ∀ t (ht : t ∈ domain), volFun K t = (poly t ht).volume K
  edgeLenFun : ℝ → EdgeIdx → ℝ → ℝ
  edgeLenFun_eq : ∀ (K : ℝ), ∀ t (ht : t ∈ domain) (e : EdgeIdx),
    edgeLenFun K e t = (poly t ht).polyEdgeLength K ((edgeEquiv t ht).symm e)
  angleFun : EdgeIdx → ℝ → ℝ
  angleFun_eq : ∀ t (ht : t ∈ domain) (e : EdgeIdx),
    angleFun e t = (poly t ht).polyDihedralAngle ((edgeEquiv t ht).symm e)

attribute [instance] SmoothPolyhedronFamily.fintypeF SmoothPolyhedronFamily.decEqF
  SmoothPolyhedronFamily.fintypeV SmoothPolyhedronFamily.decEqV
  SmoothPolyhedronFamily.fintypeE SmoothPolyhedronFamily.decEqE

end HyperbolicSchlafli

end
