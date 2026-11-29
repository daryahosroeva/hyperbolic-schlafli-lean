/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Polyhedron.CircleMeasure
public import HyperbolicSchlafli.Polyhedron.ConeCombinatorics
public import HyperbolicSchlafli.Model.HyperboloidModel
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.Polyhedron.ConeTriangulation
public import HyperbolicSchlafli.Model.Isometries
public import HyperbolicSchlafli.Polyhedron.ConvexPolyhedron
public import HyperbolicSchlafli.Tetrahedron.PartialQ
public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.Tetrahedron.CubeParam
public import HyperbolicSchlafli.Model.KleinModel
public import HyperbolicSchlafli.Tetrahedron.StandardPosition
public import HyperbolicSchlafli.Model.Hyperplanes

/-!
# ConeAngleSums

Normal cross-section `N_x(e)` around an edge `e = {u, v}` of the cone triangulation
via `EdgeNormalFrame`, unified angular-measure identity for any set of incident faces `F_inc`,
and proof that dihedral angle sums equal `2π`, `π`, and `θ_e(P)` (Lemma 3.3.2).
-/

@[expose] public section

noncomputable section

open Finset Set MeasureTheory
open scoped Topology

namespace HyperbolicSchlafli

/-! ### Вспомогательные предикаты на окружности и в вертикальном сечении -/

def halfCircleSet (n : Fin 4 → ℝ) : Set ℝ :=
  {φ | n 1 * Real.cos φ + n 2 * Real.sin φ ≤ 0}

def openHalfCircleSet (n : Fin 4 → ℝ) : Set ℝ :=
  {φ | n 1 * Real.cos φ + n 2 * Real.sin φ < 0}

private lemma mem_halfCircleSet {n : Fin 4 → ℝ} {φ : ℝ} :
    φ ∈ halfCircleSet n ↔ n 1 * Real.cos φ + n 2 * Real.sin φ ≤ 0 := Iff.rfl

private lemma mem_openHalfCircleSet {n : Fin 4 → ℝ} {φ : ℝ} :
    φ ∈ openHalfCircleSet n ↔ n 1 * Real.cos φ + n 2 * Real.sin φ < 0 := Iff.rfl

private lemma measurableSet_halfCircleSet (n : Fin 4 → ℝ) :
    MeasurableSet (halfCircleSet n) :=
  (isClosed_le ((continuous_const.mul Real.continuous_cos).add
    (continuous_const.mul Real.continuous_sin)) continuous_const).measurableSet

private lemma volume_halfCircleSet (n : Fin 4 → ℝ) (hsq : n 1 ^ 2 + n 2 ^ 2 = 1) :
    volume (halfCircleSet n ∩ Ico 0 (2 * Real.pi)) = ENNReal.ofReal Real.pi :=
  volume_halfCircle_Ico hsq

private lemma volume_sectorSet (n₁ n₂ : Fin 4 → ℝ)
    (h1 : n₁ 1 ^ 2 + n₁ 2 ^ 2 = 1) (h2 : n₂ 1 ^ 2 + n₂ 2 ^ 2 = 1)
    (hne : ¬ (n₁ 1 = n₂ 1 ∧ n₁ 2 = n₂ 2)) (hne_neg : ¬ (n₁ 1 = -n₂ 1 ∧ n₁ 2 = -n₂ 2)) :
    volume ((halfCircleSet n₁ ∩ halfCircleSet n₂) ∩ Ico 0 (2 * Real.pi)) =
      ENNReal.ofReal (Real.arccos (-(n₁ 1 * n₂ 1 + n₁ 2 * n₂ 2))) ∧
    volume (((halfCircleSet n₁ ∩ halfCircleSet n₂) \
      (openHalfCircleSet n₁ ∩ openHalfCircleSet n₂)) ∩ Ico 0 (2 * Real.pi)) = 0 :=
  volume_sector_Ico h1 h2 hne hne_neg

private lemma edgeDihedralAngle_nonneg (a b : Fin 4) (T : Fin 4 → Fin 3 → ℝ) :
    0 ≤ edgeDihedralAngle a b T := Real.arccos_nonneg _

private lemma continuousOn_minkowskiInner_toHyperboloid (v : Fin 4 → ℝ) :
    ContinuousOn (fun p : Fin 3 → ℝ => minkowskiInner v (toHyperboloidFun p)) upperHalfSpace := by
  have hcont (k : Fin 3) : ContinuousOn (fun p : Fin 3 → ℝ => p k) upperHalfSpace :=
    (continuous_apply k).continuousOn
  have hsum : ContinuousOn (fun p : Fin 3 → ℝ => p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) upperHalfSpace :=
    (((hcont 0).pow 2).add ((hcont 1).pow 2)).add ((hcont 2).pow 2)
  have hz : ∀ p ∈ upperHalfSpace, p 2 ≠ 0 := fun _ hp => ne_of_gt hp
  have h2z : ∀ p ∈ upperHalfSpace, 2 * p 2 ≠ 0 := fun _ hp => mul_ne_zero two_ne_zero (ne_of_gt hp)
  have h0 : ContinuousOn (fun p => toHyperboloidFun p 0) upperHalfSpace :=
    (hsum.add continuousOn_const).div (continuousOn_const.mul (hcont 2)) h2z
  have h1 : ContinuousOn (fun p => toHyperboloidFun p 1) upperHalfSpace :=
    (hcont 0).div (hcont 2) hz
  have h2 : ContinuousOn (fun p => toHyperboloidFun p 2) upperHalfSpace :=
    (hcont 1).div (hcont 2) hz
  have h3 : ContinuousOn (fun p => toHyperboloidFun p 3) upperHalfSpace :=
    (hsum.sub continuousOn_const).div (continuousOn_const.mul (hcont 2)) h2z
  unfold minkowskiInner
  exact (((continuousOn_const.mul h0).add (continuousOn_const.mul h1)).add
    (continuousOn_const.mul h2)).add (continuousOn_const.mul h3)

private lemma normal_vertical_of_orth_z {n : Fin 4 → ℝ} (hnorm : minkowskiInner n n = 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (h0 : minkowskiInner n (toHyperboloidFun ![0, 0, 1]) = 0)
    (h1 : minkowskiInner n (toHyperboloidFun ![0, 0, q]) = 0) :
    n 0 = 0 ∧ n 3 = 0 ∧ n 1 ^ 2 + n 2 ^ 2 = 1 := by
  have hn0 : n 0 = 0 := by
    simp only [minkowskiInner, toHyperboloidFun_zero, toHyperboloidFun_one,
      toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0
    linarith
  have hn3 : n 3 = 0 := by
    simp only [minkowskiInner, hn0, toHyperboloidFun_zero, toHyperboloidFun_one,
      toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, neg_zero, zero_mul, zero_div, mul_zero, zero_add] at h1
    have hqne : (0 ^ 2 + 0 ^ 2 + q ^ 2 - 1) / (2 * q) ≠ 0 :=
      div_ne_zero (by nlinarith) (by positivity)
    exact (mul_eq_zero.mp h1).resolve_right hqne
  have hsq : n 1 ^ 2 + n 2 ^ 2 = 1 := by
    unfold minkowskiInner at hnorm; rw [hn0, hn3] at hnorm; nlinarith
  exact ⟨hn0, hn3, hsq⟩

private lemma minkowskiInner_vertical_circ {n : Fin 4 → ℝ}
    (hn0 : n 0 = 0) (hn3 : n 3 = 0) (r φ z : ℝ) :
    minkowskiInner n (toHyperboloidFun ![r * Real.cos φ, r * Real.sin φ, z]) =
      (r / z) * (n 1 * Real.cos φ + n 2 * Real.sin φ) := by
  simp only [minkowskiInner, hn0, hn3, toHyperboloidFun_zero, toHyperboloidFun_one,
    toHyperboloidFun_two, toHyperboloidFun_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma dist_circ_lt {r z δ : ℝ} (hr : 0 < r) (hrδ : r < δ) (φ : ℝ) :
    dist (![r * Real.cos φ, r * Real.sin φ, z] : Fin 3 → ℝ) ![0, 0, z] < δ := by
  rw [dist_pi_lt_iff (lt_trans hr hrδ)]
  intro i
  fin_cases i
  · change dist (r * Real.cos φ) 0 < δ
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hr]
    nlinarith [Real.abs_cos_le_one φ]
  · change dist (r * Real.sin φ) 0 < δ
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hr]
    nlinarith [Real.abs_sin_le_one φ]
  · change dist z z < δ; rw [dist_self]; exact lt_trans hr hrδ

private lemma otherVerts_props (a b : Fin 4) (hab : a ≠ b) :
    a ≠ (otherVerts a b).1 ∧ b ≠ (otherVerts a b).1 ∧
    a ≠ (otherVerts a b).2 ∧ b ≠ (otherVerts a b).2 ∧
    ∀ x : Fin 4, x = a ∨ x = b ∨ x = (otherVerts a b).1 ∨ x = (otherVerts a b).2 := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hab
    | (simp only [otherVerts]; refine ⟨by decide, by decide, by decide, by decide,
        fun x => by fin_cases x <;> decide⟩)

private lemma isom_mulVec_injective (g : IsomPos) {w₁ w₂ : Fin 4 → ℝ}
    (h : g.mat.mulVec w₁ = g.mat.mulVec w₂) : w₁ = w₂ := by
  have hinv : g.inv.mat * g.mat = 1 := congrArg IsomPos.mat g.inv_comp
  calc w₁ = (g.inv.mat * g.mat).mulVec w₁ := by rw [hinv, Matrix.one_mulVec]
    _ = g.inv.mat.mulVec (g.mat.mulVec w₁) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = g.inv.mat.mulVec (g.mat.mulVec w₂) := by rw [h]
    _ = (g.inv.mat * g.mat).mulVec w₂ := Matrix.mulVec_mulVec _ _ _
    _ = w₂ := by rw [hinv, Matrix.one_mulVec]

private lemma vertical_normals_distinct (g : IsomPos) {w₁ w₂ : Fin 4 → ℝ}
    (hne : w₁ ≠ w₂) (hne_neg : w₁ ≠ -w₂)
    (h10 : g.mat.mulVec w₁ 0 = 0) (h13 : g.mat.mulVec w₁ 3 = 0)
    (h20 : g.mat.mulVec w₂ 0 = 0) (h23 : g.mat.mulVec w₂ 3 = 0) :
    ¬ (g.mat.mulVec w₁ 1 = g.mat.mulVec w₂ 1 ∧ g.mat.mulVec w₁ 2 = g.mat.mulVec w₂ 2) ∧
    ¬ (g.mat.mulVec w₁ 1 = -g.mat.mulVec w₂ 1 ∧ g.mat.mulVec w₁ 2 = -g.mat.mulVec w₂ 2) := by
  constructor
  · rintro ⟨ha, hb⟩; apply hne; refine isom_mulVec_injective g ?_; ext i
    fin_cases i
    · exact h10.trans h20.symm
    · exact ha
    · exact hb
    · exact h13.trans h23.symm
  · rintro ⟨ha, hb⟩; apply hne_neg; refine isom_mulVec_injective g ?_; rw [Matrix.mulVec_neg]; ext i
    fin_cases i
    · exact h10.trans (neg_zero.symm.trans (congrArg Neg.neg h20.symm))
    · exact ha
    · exact hb
    · exact h13.trans (neg_zero.symm.trans (congrArg Neg.neg h23.symm))

private lemma dot_vertical_eq_minkowskiInner (g : IsomPos) {w₁ w₂ : Fin 4 → ℝ}
    (h10 : g.mat.mulVec w₁ 0 = 0) (h13 : g.mat.mulVec w₁ 3 = 0)
    (h20 : g.mat.mulVec w₂ 0 = 0) (h23 : g.mat.mulVec w₂ 3 = 0) :
    g.mat.mulVec w₁ 1 * g.mat.mulVec w₂ 1 + g.mat.mulVec w₁ 2 * g.mat.mulVec w₂ 2 =
      minkowskiInner w₁ w₂ := by
  rw [← g.minkowskiInner_mulVec w₁ w₂]
  unfold minkowskiInner
  rw [h10, h13, h20, h23]
  ring

private lemma normal_ne_of_lt_eq (n₁ n₂ : Fin 4 → ℝ) {v : Fin 4 → ℝ}
    (hlt : minkowskiInner n₁ v < 0) (heq : minkowskiInner n₂ v = 0) : n₁ ≠ n₂ := by
  intro h; subst h; linarith

private lemma normal_ne_neg_of_lt_eq (n₁ n₂ : Fin 4 → ℝ) {v : Fin 4 → ℝ}
    (hlt : minkowskiInner n₁ v < 0) (heq : minkowskiInner n₂ v = 0) : n₁ ≠ -n₂ := by
  intro h; subst h; rw [minkowskiInner_neg_left, heq, neg_zero] at hlt; exact lt_irrefl 0 hlt

private lemma quad_sector_iff (f : Fin 4 → ℝ → ℝ → ℝ) (a b c d : Fin 4) (nc nd : Fin 4 → ℝ)
    (hm_all : ∀ m : Fin 4, m = a ∨ m = b ∨ m = c ∨ m = d)
    {z δ₁ δ₂ : ℝ} (hz : 0 < z) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hneg₁ : ∀ r φ, 0 < r → r < δ₁ → f a r φ < 0)
    (hneg₂ : ∀ r φ, 0 < r → r < δ₂ → f b r φ < 0)
    (hic : ∀ r φ, f c r φ = (r / z) * (nc 1 * Real.cos φ + nc 2 * Real.sin φ))
    (hid : ∀ r φ, f d r φ = (r / z) * (nd 1 * Real.cos φ + nd 2 * Real.sin φ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r φ, 0 < r → r < δ →
      ((∀ m : Fin 4, f m r φ ≤ 0) ↔ φ ∈ halfCircleSet nc ∩ halfCircleSet nd) ∧
      (φ ∈ openHalfCircleSet nc ∩ openHalfCircleSet nd → ∀ m : Fin 4, f m r φ < 0) := by
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r φ hr hrδ => ?_⟩
  have hr1 : r < δ₁ := lt_of_lt_of_le hrδ (min_le_left _ _)
  have hr2 : r < δ₂ := lt_of_lt_of_le hrδ (min_le_right _ _)
  have hrz : 0 < r / z := div_pos hr hz
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hmem
    have hmc := hmem c; have hmd := hmem d
    rw [hic r φ] at hmc; rw [hid r φ] at hmd
    exact ⟨mem_halfCircleSet.mpr (nonpos_of_mul_nonpos_right hmc hrz),
      mem_halfCircleSet.mpr (nonpos_of_mul_nonpos_right hmd hrz)⟩
  · intro hφ m
    rcases hm_all m with rfl | rfl | rfl | rfl
    · exact le_of_lt (hneg₁ r φ hr hr1)
    · exact le_of_lt (hneg₂ r φ hr hr2)
    · rw [hic r φ]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hrz) (mem_halfCircleSet.mp hφ.1)
    · rw [hid r φ]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hrz) (mem_halfCircleSet.mp hφ.2)
  · intro hφ m
    rcases hm_all m with rfl | rfl | rfl | rfl
    · exact hneg₁ r φ hr hr1
    · exact hneg₂ r φ hr hr2
    · rw [hic r φ]
      exact mul_neg_of_pos_of_neg hrz (mem_openHalfCircleSet.mp hφ.1)
    · rw [hid r φ]
      exact mul_neg_of_pos_of_neg hrz (mem_openHalfCircleSet.mp hφ.2)

private lemma vertical_sector_measure (g : IsomPos) (w₁ w₂ : Fin 4 → ℝ)
    (hne : w₁ ≠ w₂) (hne_neg : w₁ ≠ -w₂)
    (h10 : g.mat.mulVec w₁ 0 = 0) (h13 : g.mat.mulVec w₁ 3 = 0)
    (h1sq : g.mat.mulVec w₁ 1 ^ 2 + g.mat.mulVec w₁ 2 ^ 2 = 1)
    (h20 : g.mat.mulVec w₂ 0 = 0) (h23 : g.mat.mulVec w₂ 3 = 0)
    (h2sq : g.mat.mulVec w₂ 1 ^ 2 + g.mat.mulVec w₂ 2 ^ 2 = 1) :
    volume ((halfCircleSet (g.mat.mulVec w₁) ∩ halfCircleSet (g.mat.mulVec w₂)) ∩
      Set.Ico 0 (2 * Real.pi)) = ENNReal.ofReal (Real.arccos (-minkowskiInner w₁ w₂)) ∧
    volume (((halfCircleSet (g.mat.mulVec w₁) ∩ halfCircleSet (g.mat.mulVec w₂)) \
      (openHalfCircleSet (g.mat.mulVec w₁) ∩ openHalfCircleSet (g.mat.mulVec w₂))) ∩
      Set.Ico 0 (2 * Real.pi)) = 0 := by
  have hdist := vertical_normals_distinct g hne hne_neg h10 h13 h20 h23
  have hsec := volume_sectorSet (g.mat.mulVec w₁) (g.mat.mulVec w₂) h1sq h2sq hdist.1 hdist.2
  have hdot := dot_vertical_eq_minkowskiInner g h10 h13 h20 h23
  rw [hdot] at hsec
  exact hsec

/-! ### Нормальный репер `EdgeNormalFrame` вдоль ребра `e = {u, v}` -/

/-- Lemma 3.3.2: normal cross-section frame `N_x(e)` around an edge `{u, v}` of the cone complex.

Лемма 3.3.2: нормальный репер `N_x(e)` вдоль ребра `{u, v}` конусной триангуляции. -/
structure EdgeNormalFrame (P : HyperbolicConvexPolyhedron) (v₀ u v : P.VertIdx) where
  g : IsomPos
  q : ℝ
  hq0 : 0 < q
  hq1 : q < 1
  hg_u : g.actFun (P.vert u) = ![0, 0, 1]
  hg_v : g.actFun (P.vert v) = ![0, 0, q]
  c₀ : ℝ
  c₁ : ℝ
  hc₀ : 0 < c₀
  hc₁ : 0 < c₁
  hhyp_mid : toHyperboloidFun (g.inv.actFun ![0, 0, (1 + q) / 2]) =
    c₀ • toHyperboloidFun (P.vert u) + c₁ • toHyperboloidFun (P.vert v)
  ca : ℝ
  cb : ℝ
  hca : 0 < ca
  hcb : 0 < cb
  hcab : ca + cb = 1
  hklein_mid : toKleinFun (g.inv.actFun ![0, 0, (1 + q) / 2]) =
    ca • toKleinFun (P.vert u) + cb • toKleinFun (P.vert v)
  k₀ : ConeIdx P v₀
  hu₀ : ∃ m : Fin 4, coneTetraVerts P v₀ k₀ m = u
  hv₀ : ∃ m : Fin 4, coneTetraVerts P v₀ k₀ m = v

namespace EdgeNormalFrame

variable {P : HyperbolicConvexPolyhedron} {v₀ u v : P.VertIdx} (F : EdgeNormalFrame P v₀ u v)

def zmid : ℝ := (1 + F.q) / 2

lemma zmid_pos : 0 < F.zmid := by unfold zmid; linarith [F.hq0]

def pMid : Fin 3 → ℝ := F.g.inv.actFun ![0, 0, F.zmid]

lemma pMid_uhs : F.pMid ∈ upperHalfSpace := F.g.inv.actFun_mem F.zmid_pos

def qpt (r φ : ℝ) : Fin 3 → ℝ := F.g.inv.actFun ![r * Real.cos φ, r * Real.sin φ, F.zmid]

lemma qpt_uhs (r φ : ℝ) : F.qpt r φ ∈ upperHalfSpace :=
  F.g.inv.actFun_mem
    (F.zmid_pos : (![r * Real.cos φ, r * Real.sin φ, F.zmid] : Fin 3 → ℝ) ∈ upperHalfSpace)

lemma actFun_qpt (r φ : ℝ) :
    F.g.actFun (F.qpt r φ) = ![r * Real.cos φ, r * Real.sin φ, F.zmid] := by
  let pt : Fin 3 → ℝ := ![r * Real.cos φ, r * Real.sin φ, F.zmid]
  change F.g.actFun (F.g.inv.actFun pt) = pt
  rw [← IsomPos.comp_actFun F.g F.g.inv (F.zmid_pos : pt ∈ upperHalfSpace),
    IsomPos.comp_inv, IsomPos.id_actFun (F.zmid_pos : pt ∈ upperHalfSpace)]

lemma exists_of_edge (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx)
    {u v : P.VertIdx}
    (h_ex : ∃ (k₀ : ConeIdx P v₀) (loc₀ : Fin 4 × Fin 4), loc₀ ∈ tetraEdges ∧
      ({coneTetraVerts P v₀ k₀ loc₀.1, coneTetraVerts P v₀ k₀ loc₀.2} : Finset P.VertIdx) =
        {u, v}) :
    Nonempty (EdgeNormalFrame P v₀ u v) := by
  rcases h_ex with ⟨k₀, loc₀, hloc₀, hpair₀⟩
  have hne₀ : loc₀.1 ≠ loc₀.2 := ne_of_lt (Finset.mem_filter.mp hloc₀).2
  have hab_ex : ∃ a₀ b₀ : Fin 4, a₀ ≠ b₀ ∧
      coneTetraVerts P v₀ k₀ a₀ = u ∧ coneTetraVerts P v₀ k₀ b₀ = v := by
    have hm1 : coneTetraVerts P v₀ k₀ loc₀.1 ∈ ({u, v} : Finset P.VertIdx) := by
      rw [← hpair₀]; exact Finset.mem_insert_self _ _
    have hm2 : coneTetraVerts P v₀ k₀ loc₀.2 ∈ ({u, v} : Finset P.VertIdx) := by
      rw [← hpair₀]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have hneq : coneTetraVerts P v₀ k₀ loc₀.1 ≠ coneTetraVerts P v₀ k₀ loc₀.2 :=
      fun h => hne₀ (coneTetraVerts_injective P v₀ k₀ h)
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hneq
    · exact ⟨loc₀.1, loc₀.2, hne₀, h1, h2⟩
    · exact ⟨loc₀.2, loc₀.1, hne₀.symm, h2, h1⟩
    · exact absurd (h1.trans h2.symm) hneq
  rcases hab_ex with ⟨a₀, b₀, hab₀, hu₀_eq, hv₀_eq⟩
  rcases exists_isom_to_standardPosition (coneTetra_mem_tetraSpace P v₀ k₀) hab₀ with
    ⟨g, σ, Pstd, hσ0, hσ1, hact⟩
  have hg_u : g.actFun (P.vert u) = ![0, 0, 1] := by
    have h := hact 0; rw [hσ0] at h; simpa [coneTetra, hu₀_eq, StdParams.toTetra] using h
  have hg_v : g.actFun (P.vert v) = ![0, 0, Pstd.q] := by
    have h := hact 1; rw [hσ1] at h; simpa [coneTetra, hv₀_eq, StdParams.toTetra] using h
  rcases toKleinFun_mid_convex_combo (P.vert_mem_uhs u) (P.vert_mem_uhs v)
    Pstd.hq0 Pstd.hq1 hg_u hg_v with
    ⟨_, ⟨c₀, c₁, hc₀, hc₁, hhyp_mid⟩, ⟨ca, cb, hca, hcb, hcab, hklein_mid⟩⟩
  exact ⟨⟨g, Pstd.q, Pstd.hq0, Pstd.hq1, hg_u, hg_v, c₀, c₁, hc₀, hc₁, hhyp_mid,
    ca, cb, hca, hcb, hcab, hklein_mid, k₀, ⟨a₀, hu₀_eq⟩, ⟨b₀, hv₀_eq⟩⟩⟩

lemma mid_inner_neg {n : Fin 4 → ℝ}
    (hle_u : minkowskiInner n (toHyperboloidFun (P.vert u)) ≤ 0)
    (hle_v : minkowskiInner n (toHyperboloidFun (P.vert v)) ≤ 0)
    (hstr : minkowskiInner n (toHyperboloidFun (P.vert u)) < 0 ∨
      minkowskiInner n (toHyperboloidFun (P.vert v)) < 0) :
    minkowskiInner n (toHyperboloidFun F.pMid) < 0 := by
  have hlin : minkowskiInner n (toHyperboloidFun F.pMid) =
      F.c₀ * minkowskiInner n (toHyperboloidFun (P.vert u)) +
      F.c₁ * minkowskiInner n (toHyperboloidFun (P.vert v)) := by
    change minkowskiInner n (toHyperboloidFun (F.g.inv.actFun ![0, 0, (1 + F.q) / 2])) = _
    rw [F.hhyp_mid]
    simp only [minkowskiInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hlin]
  rcases hstr with h | h
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg F.hc₀ h)
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt F.hc₁) hle_v)
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt F.hc₀) hle_u)
      (mul_neg_of_pos_of_neg F.hc₁ h)

lemma exists_r_plane_neg (n : Fin 4 → ℝ)
    (hneg : minkowskiInner n (toHyperboloidFun F.pMid) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r φ, 0 < r → r < δ →
      minkowskiInner n (toHyperboloidFun (F.qpt r φ)) < 0 := by
  let n' := F.g.mat.mulVec n
  have h0 : minkowskiInner n' (toHyperboloidFun ![0, 0, F.zmid]) < 0 := by
    have hg_mid : F.g.actFun F.pMid = ![0, 0, F.zmid] := by
      unfold pMid
      have hmem : (![0, 0, F.zmid] : Fin 3 → ℝ) ∈ upperHalfSpace := F.zmid_pos
      rw [← IsomPos.comp_actFun F.g F.g.inv hmem, IsomPos.comp_inv, IsomPos.id_actFun hmem]
    have h := F.g.minkowskiInner_mulVec n (toHyperboloidFun F.pMid)
    rw [← toHyperboloidFun_actFun F.g F.pMid_uhs, hg_mid] at h
    dsimp only [n']; rwa [h]
  have hopen : IsOpen (upperHalfSpace ∩
      (fun p => minkowskiInner n' (toHyperboloidFun p)) ⁻¹' Iio 0) :=
    (continuousOn_minkowskiInner_toHyperboloid n').isOpen_inter_preimage
      isOpen_upperHalfSpace isOpen_Iio
  rcases Metric.isOpen_iff.mp hopen ![0, 0, F.zmid] ⟨F.zmid_pos, h0⟩ with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun r φ hr hrδ => ?_⟩
  have hmem := (hball (dist_circ_lt hr hrδ φ)).2
  have h := F.g.minkowskiInner_mulVec n (toHyperboloidFun (F.qpt r φ))
  rw [← toHyperboloidFun_actFun F.g (F.qpt_uhs r φ), F.actFun_qpt r φ] at h
  rw [← h]; exact hmem

lemma plane_vertical (n : Fin 4 → ℝ) (hnorm : minkowskiInner n n = 1)
    (hu : minkowskiInner n (toHyperboloidFun (P.vert u)) = 0)
    (hv : minkowskiInner n (toHyperboloidFun (P.vert v)) = 0) :
    F.g.mat.mulVec n 0 = 0 ∧
    F.g.mat.mulVec n 3 = 0 ∧
    F.g.mat.mulVec n 1 ^ 2 + F.g.mat.mulVec n 2 ^ 2 = 1 ∧
    ∀ r φ, minkowskiInner n (toHyperboloidFun (F.qpt r φ)) =
      (r / F.zmid) * (F.g.mat.mulVec n 1 * Real.cos φ +
        F.g.mat.mulVec n 2 * Real.sin φ) := by
  have hnorm' : minkowskiInner (F.g.mat.mulVec n) (F.g.mat.mulVec n) = 1 := by
    rw [F.g.minkowskiInner_mulVec, hnorm]
  have h0 : minkowskiInner (F.g.mat.mulVec n) (toHyperboloidFun ![0, 0, 1]) = 0 := by
    rw [← F.hg_u, toHyperboloidFun_actFun F.g (P.vert_mem_uhs u), F.g.minkowskiInner_mulVec, hu]
  have h1 : minkowskiInner (F.g.mat.mulVec n) (toHyperboloidFun ![0, 0, F.q]) = 0 := by
    rw [← F.hg_v, toHyperboloidFun_actFun F.g (P.vert_mem_uhs v), F.g.minkowskiInner_mulVec, hv]
  rcases normal_vertical_of_orth_z hnorm' F.hq0 F.hq1 h0 h1 with ⟨hn0, hn3, hsq⟩
  refine ⟨hn0, hn3, hsq, fun r φ => ?_⟩
  have h := F.g.minkowskiInner_mulVec n (toHyperboloidFun (F.qpt r φ))
  rw [← toHyperboloidFun_actFun F.g (F.qpt_uhs r φ), F.actFun_qpt r φ] at h
  rw [← h]
  exact minkowskiInner_vertical_circ hn0 hn3 r φ F.zmid

lemma sector_open_disjoint {k₁ k₂ : ConeIdx P v₀} (hne : k₁ ≠ k₂)
    {r : ℝ} {S0₁ S0₂ : Set ℝ}
    (h1 : ∀ φ ∈ S0₁, ∀ m : Fin 4,
      minkowskiInner (oppFaceNormal (coneTetra P v₀ k₁) m)
        (toHyperboloidFun (F.qpt r φ)) < 0)
    (h2 : ∀ φ ∈ S0₂, ∀ m : Fin 4,
      minkowskiInner (oppFaceNormal (coneTetra P v₀ k₂) m)
        (toHyperboloidFun (F.qpt r φ)) < 0) :
    Disjoint S0₁ S0₂ := by
  rw [Set.disjoint_left]
  intro φ hφ₁ hφ₂
  let U : Set (Fin 3 → ℝ) :=
    (⋂ m : Fin 4, upperHalfSpace ∩
      (fun p => minkowskiInner (oppFaceNormal (coneTetra P v₀ k₁) m)
        (toHyperboloidFun p)) ⁻¹' Iio 0) ∩
    (⋂ m : Fin 4, upperHalfSpace ∩
      (fun p => minkowskiInner (oppFaceNormal (coneTetra P v₀ k₂) m)
        (toHyperboloidFun p)) ⁻¹' Iio 0)
  have hopen_f (k : ConeIdx P v₀) (m : Fin 4) :
      IsOpen (upperHalfSpace ∩
        (fun p => minkowskiInner (oppFaceNormal (coneTetra P v₀ k) m)
          (toHyperboloidFun p)) ⁻¹' Iio 0) :=
    (continuousOn_minkowskiInner_toHyperboloid _).isOpen_inter_preimage
      isOpen_upperHalfSpace isOpen_Iio
  have hU_open : IsOpen U :=
    (isOpen_iInter_of_finite (hopen_f k₁)).inter (isOpen_iInter_of_finite (hopen_f k₂))
  have hU_mem : F.qpt r φ ∈ U :=
    ⟨mem_iInter.mpr fun m => ⟨F.qpt_uhs r φ, h1 φ hφ₁ m⟩,
     mem_iInter.mpr fun m => ⟨F.qpt_uhs r φ, h2 φ hφ₂ m⟩⟩
  have hU_sub : U ⊆ tetraSet (coneTetra P v₀ k₁) ∩ tetraSet (coneTetra P v₀ k₂) := by
    intro p ⟨hp1, hp2⟩
    have h1' := mem_iInter.mp hp1
    have h2' := mem_iInter.mp hp2
    exact ⟨⟨(h1' 0).1, fun m => le_of_lt (h1' m).2⟩, ⟨(h2' 0).1, fun m => le_of_lt (h2' m).2⟩⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨F.qpt r φ, hU_mem⟩
  have hU_le0 : volume U ≤ 0 :=
    (coneTetra_pairwise_inter_null P v₀ hne) ▸ measure_mono hU_sub
  exact not_lt_of_ge hU_le0 hU_pos

private lemma quad_sector_props (N : Fin 4 → Fin 4 → ℝ) (a b c d : Fin 4)
    (hm_all : ∀ m : Fin 4, m = a ∨ m = b ∨ m = c ∨ m = d)
    (hc_norm : minkowskiInner (N c) (N c) = 1)
    (hd_norm : minkowskiInner (N d) (N d) = 1)
    (hcu : minkowskiInner (N c) (toHyperboloidFun (P.vert u)) = 0)
    (hcv : minkowskiInner (N c) (toHyperboloidFun (P.vert v)) = 0)
    (hdu : minkowskiInner (N d) (toHyperboloidFun (P.vert u)) = 0)
    (hdv : minkowskiInner (N d) (toHyperboloidFun (P.vert v)) = 0)
    (hcd_ne : N c ≠ N d)
    (hcd_ne_neg : N c ≠ -N d)
    (ha_mid : minkowskiInner (N a) (toHyperboloidFun F.pMid) < 0)
    (hb_mid : minkowskiInner (N b) (toHyperboloidFun F.pMid) < 0) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ r φ, 0 < r → r < δ →
        ((∀ m : Fin 4, minkowskiInner (N m) (toHyperboloidFun (F.qpt r φ)) ≤ 0) ↔
          φ ∈ halfCircleSet (F.g.mat.mulVec (N c)) ∩ halfCircleSet (F.g.mat.mulVec (N d))) ∧
        (φ ∈ openHalfCircleSet (F.g.mat.mulVec (N c)) ∩
            openHalfCircleSet (F.g.mat.mulVec (N d)) →
          ∀ m : Fin 4, minkowskiInner (N m) (toHyperboloidFun (F.qpt r φ)) < 0)) ∧
      volume ((halfCircleSet (F.g.mat.mulVec (N c)) ∩ halfCircleSet (F.g.mat.mulVec (N d))) ∩
        Set.Ico 0 (2 * Real.pi)) = ENNReal.ofReal (Real.arccos (-minkowskiInner (N c) (N d))) ∧
      volume (((halfCircleSet (F.g.mat.mulVec (N c)) ∩ halfCircleSet (F.g.mat.mulVec (N d))) \
        (openHalfCircleSet (F.g.mat.mulVec (N c)) ∩ openHalfCircleSet (F.g.mat.mulVec (N d)))) ∩
        Set.Ico 0 (2 * Real.pi)) = 0 := by
  rcases F.plane_vertical (N c) hc_norm hcu hcv with ⟨hc0, hc3, hcsq, hic⟩
  rcases F.plane_vertical (N d) hd_norm hdu hdv with ⟨hd0, hd3, hdsq, hid⟩
  rcases F.exists_r_plane_neg (N a) ha_mid with ⟨δ₁, hδ₁, hneg₁⟩
  rcases F.exists_r_plane_neg (N b) hb_mid with ⟨δ₂, hδ₂, hneg₂⟩
  rcases quad_sector_iff (fun m r φ => minkowskiInner (N m) (toHyperboloidFun (F.qpt r φ)))
    a b c d (F.g.mat.mulVec (N c)) (F.g.mat.mulVec (N d))
    hm_all F.zmid_pos hδ₁ hδ₂ hneg₁ hneg₂ hic hid with ⟨δ, hδ, hiff⟩
  have hmeas := vertical_sector_measure F.g (N c) (N d) hcd_ne hcd_ne_neg
    hc0 hc3 hcsq hd0 hd3 hdsq
  exact ⟨δ, hδ, hiff, hmeas.1, hmeas.2⟩

private lemma inner_uv_zero_of_pair (n : Fin 4 → ℝ) {p q : Fin 3 → ℝ}
    (hp : minkowskiInner n (toHyperboloidFun p) = 0)
    (hq : minkowskiInner n (toHyperboloidFun q) = 0)
    (hpair : (p = P.vert u ∧ q = P.vert v) ∨ (p = P.vert v ∧ q = P.vert u)) :
    minkowskiInner n (toHyperboloidFun (P.vert u)) = 0 ∧
    minkowskiInner n (toHyperboloidFun (P.vert v)) = 0 := by
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hp, hq⟩
  · exact ⟨hq, hp⟩

private lemma mid_inner_neg_of_self_other (n : Fin 4 → ℝ) {p q : Fin 3 → ℝ}
    (hself : minkowskiInner n (toHyperboloidFun p) < 0)
    (hother : minkowskiInner n (toHyperboloidFun q) = 0)
    (hpair : (p = P.vert u ∧ q = P.vert v) ∨ (p = P.vert v ∧ q = P.vert u)) :
    minkowskiInner n (toHyperboloidFun F.pMid) < 0 := by
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact F.mid_inner_neg (le_of_lt hself) (le_of_eq hother) (Or.inl hself)
  · exact F.mid_inner_neg (le_of_eq hother) (le_of_lt hself) (Or.inr hself)

private lemma tetra_vert_orth_and_mid_neg {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (a b : Fin 4) (hab : a ≠ b)
    (hends : (T a = P.vert u ∧ T b = P.vert v) ∨ (T a = P.vert v ∧ T b = P.vert u)) :
    minkowskiInner (oppFaceNormal T (otherVerts a b).1) (toHyperboloidFun (P.vert u)) = 0 ∧
    minkowskiInner (oppFaceNormal T (otherVerts a b).1) (toHyperboloidFun (P.vert v)) = 0 ∧
    minkowskiInner (oppFaceNormal T (otherVerts a b).2) (toHyperboloidFun (P.vert u)) = 0 ∧
    minkowskiInner (oppFaceNormal T (otherVerts a b).2) (toHyperboloidFun (P.vert v)) = 0 ∧
    oppFaceNormal T (otherVerts a b).1 ≠ oppFaceNormal T (otherVerts a b).2 ∧
    oppFaceNormal T (otherVerts a b).1 ≠ -oppFaceNormal T (otherVerts a b).2 ∧
    minkowskiInner (oppFaceNormal T a) (toHyperboloidFun F.pMid) < 0 ∧
    minkowskiInner (oppFaceNormal T b) (toHyperboloidFun F.pMid) < 0 :=
  let hov := otherVerts_props a b hab
  let hcd := otherVerts_ne hab
  let hcu := inner_uv_zero_of_pair (oppFaceNormal T (otherVerts a b).1)
    (oppFaceNormal_inner_vertex hT hov.1) (oppFaceNormal_inner_vertex hT hov.2.1) hends
  let hdu := inner_uv_zero_of_pair (oppFaceNormal T (otherVerts a b).2)
    (oppFaceNormal_inner_vertex hT hov.2.2.1) (oppFaceNormal_inner_vertex hT hov.2.2.2.1) hends
  ⟨hcu.1, hcu.2, hdu.1, hdu.2,
    normal_ne_of_lt_eq (oppFaceNormal T (otherVerts a b).1) (oppFaceNormal T (otherVerts a b).2)
      (oppFaceNormal_inner_self_neg hT (otherVerts a b).1)
      (oppFaceNormal_inner_vertex hT hcd),
    normal_ne_neg_of_lt_eq (oppFaceNormal T (otherVerts a b).1) (oppFaceNormal T (otherVerts a b).2)
      (oppFaceNormal_inner_self_neg hT (otherVerts a b).1)
      (oppFaceNormal_inner_vertex hT hcd),
    F.mid_inner_neg_of_self_other (oppFaceNormal T a)
      (oppFaceNormal_inner_self_neg hT a) (oppFaceNormal_inner_vertex hT hab.symm) hends,
    F.mid_inner_neg_of_self_other (oppFaceNormal T b)
      (oppFaceNormal_inner_self_neg hT b) (oppFaceNormal_inner_vertex hT hab)
      (hends.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩))⟩

private lemma edgeDihedralAngle_eq (a b : Fin 4) (T : Fin 4 → Fin 3 → ℝ) :
    edgeDihedralAngle a b T =
      Real.arccos (-minkowskiInner (oppFaceNormal T (otherVerts a b).1)
        (oppFaceNormal T (otherVerts a b).2)) := rfl

private lemma mem_tetraSet_iff {T : Fin 4 → Fin 3 → ℝ} {p : Fin 3 → ℝ} :
    p ∈ tetraSet T ↔
      p ∈ upperHalfSpace ∧
        ∀ m : Fin 4, minkowskiInner (oppFaceNormal T m) (toHyperboloidFun p) ≤ 0 := Iff.rfl

/-- Для любого невырожденного тетраэдра `T ∈ 𝒰`, содержащего ребро `{u, v}` как пару вершин
`(a, b)`, пересечение `tetraSet T` с малой окружностью `F.qpt r φ` совпадает с угловым сектором
меры `edgeDihedralAngle a b T`. -/
private lemma tetra_sector_props {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (a b : Fin 4) (hab : a ≠ b)
    (hends : (T a = P.vert u ∧ T b = P.vert v) ∨ (T a = P.vert v ∧ T b = P.vert u)) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ r φ, 0 < r → r < δ →
        (F.qpt r φ ∈ tetraSet T ↔
          φ ∈ halfCircleSet (F.g.mat.mulVec (oppFaceNormal T (otherVerts a b).1)) ∩
              halfCircleSet (F.g.mat.mulVec (oppFaceNormal T (otherVerts a b).2))) ∧
        (φ ∈ openHalfCircleSet (F.g.mat.mulVec (oppFaceNormal T (otherVerts a b).1)) ∩
             openHalfCircleSet (F.g.mat.mulVec (oppFaceNormal T (otherVerts a b).2)) →
          ∀ m : Fin 4,
            minkowskiInner (oppFaceNormal T m) (toHyperboloidFun (F.qpt r φ)) < 0)) ∧
      volume ((halfCircleSet (F.g.mat.mulVec (oppFaceNormal T (otherVerts a b).1)) ∩
               halfCircleSet (F.g.mat.mulVec (oppFaceNormal T (otherVerts a b).2))) ∩
               Set.Ico 0 (2 * Real.pi)) =
        ENNReal.ofReal (edgeDihedralAngle a b T) ∧
      volume (((halfCircleSet (F.g.mat.mulVec (oppFaceNormal T (otherVerts a b).1)) ∩
                halfCircleSet (F.g.mat.mulVec (oppFaceNormal T (otherVerts a b).2))) \
               (openHalfCircleSet (F.g.mat.mulVec (oppFaceNormal T (otherVerts a b).1)) ∩
                openHalfCircleSet (F.g.mat.mulVec (oppFaceNormal T (otherVerts a b).2)))) ∩
               Set.Ico 0 (2 * Real.pi)) = 0 := by
  have hov := otherVerts_props a b hab
  rcases F.tetra_vert_orth_and_mid_neg hT a b hab hends with
    ⟨hcu, hcv, hdu, hdv, hnc_ne, hnc_ne_neg, ha_mid, hb_mid⟩
  rcases F.quad_sector_props (oppFaceNormal T) a b (otherVerts a b).1 (otherVerts a b).2
    hov.2.2.2.2 (oppFaceNormal_norm_eq hT (otherVerts a b).1)
    (oppFaceNormal_norm_eq hT (otherVerts a b).2)
    hcu hcv hdu hdv hnc_ne hnc_ne_neg ha_mid hb_mid with ⟨δ, hδ, hiff, hvol, hbd⟩
  refine ⟨δ, hδ, fun r φ hr hrδ => ?_, ?_, hbd⟩
  · rw [mem_tetraSet_iff]
    have hq := (hiff r φ hr hrδ).1
    exact ⟨⟨fun hmem => hq.mp hmem.2, fun hφ => ⟨F.qpt_uhs r φ, hq.mpr hφ⟩⟩, (hiff r φ hr hrδ).2⟩
  · rw [edgeDihedralAngle_eq]; exact hvol

/-- Для тетраэдра `k`, содержащего ребро `{u, v}`, пересечение `tetraSet k` с малой окружностью
`F.qpt r φ` совпадает с угловым сектором `S` меры `edgeDihedralAngle`. -/
lemma inc_sector_props (k : ConeIdx P v₀) (loc : Fin 4 × Fin 4) (hloc_mem : loc ∈ tetraEdges)
    (hloc_pair : ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} :
      Finset P.VertIdx) = {u, v})
    (hloc_uniq : ∀ loc', loc' ∈ tetraEdges ∧
      ({coneTetraVerts P v₀ k loc'.1, coneTetraVerts P v₀ k loc'.2} :
        Finset P.VertIdx) = {u, v} → loc' = loc) :
    let nc := F.g.mat.mulVec (oppFaceNormal (coneTetra P v₀ k) (otherVerts loc.1 loc.2).1)
    let nd := F.g.mat.mulVec (oppFaceNormal (coneTetra P v₀ k) (otherVerts loc.1 loc.2).2)
    let S := halfCircleSet nc ∩ halfCircleSet nd
    let S0 := openHalfCircleSet nc ∩ openHalfCircleSet nd
    ∃ δ : ℝ, 0 < δ ∧
      (∀ r φ, 0 < r → r < δ →
        (F.qpt r φ ∈ tetraSet (coneTetra P v₀ k) ↔ φ ∈ S) ∧
        (φ ∈ S0 → ∀ m : Fin 4,
          minkowskiInner (oppFaceNormal (coneTetra P v₀ k) m)
            (toHyperboloidFun (F.qpt r φ)) < 0)) ∧
      volume (S ∩ Ico 0 (2 * Real.pi)) =
        ENNReal.ofReal (∑ loc' ∈ tetraEdges.filter (fun loc' =>
          ({coneTetraVerts P v₀ k loc'.1, coneTetraVerts P v₀ k loc'.2} : Finset P.VertIdx) =
            {u, v}), edgeDihedralAngle loc'.1 loc'.2 (coneTetra P v₀ k)) ∧
      volume ((S \ S0) ∩ Ico 0 (2 * Real.pi)) = 0 := by
  have hne_loc : loc.1 ≠ loc.2 := ne_of_lt (Finset.mem_filter.mp hloc_mem).2
  have hne_v : coneTetraVerts P v₀ k loc.1 ≠ coneTetraVerts P v₀ k loc.2 :=
    fun h => hne_loc (coneTetraVerts_injective P v₀ k h)
  have hm1 : coneTetraVerts P v₀ k loc.1 ∈ ({u, v} : Finset P.VertIdx) := by
    rw [← hloc_pair]; exact Finset.mem_insert_self _ _
  have hm2 : coneTetraVerts P v₀ k loc.2 ∈ ({u, v} : Finset P.VertIdx) := by
    rw [← hloc_pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  have hends : (coneTetra P v₀ k loc.1 = P.vert u ∧ coneTetra P v₀ k loc.2 = P.vert v) ∨
      (coneTetra P v₀ k loc.1 = P.vert v ∧ coneTetra P v₀ k loc.2 = P.vert u) := by
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne_v
    · exact Or.inl ⟨congrArg P.vert h1, congrArg P.vert h2⟩
    · exact Or.inr ⟨congrArg P.vert h1, congrArg P.vert h2⟩
    · exact absurd (h1.trans h2.symm) hne_v
  rcases F.tetra_sector_props (coneTetra_mem_tetraSpace P v₀ k) loc.1 loc.2 hne_loc hends with
    ⟨δ, hδ, hiff, hvol, hbd⟩
  have hfilt_eq : tetraEdges.filter (fun loc' =>
      ({coneTetraVerts P v₀ k loc'.1, coneTetraVerts P v₀ k loc'.2} : Finset P.VertIdx) =
        {u, v}) = {loc} := by
    ext loc'; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hloc_uniq loc' h, fun h => h ▸ ⟨hloc_mem, hloc_pair⟩⟩
  refine ⟨δ, hδ, hiff, ?_, hbd⟩
  rw [hfilt_eq, Finset.sum_singleton]
  exact hvol

/-- Покрытие малой окружности секторами инцидентных тетраэдров и равенство меры сумме углов. -/
lemma carrier_iff_and_volume (huv : u ≠ v) :
    ∃ (r_all : ℝ) (Inc : Finset (ConeIdx P v₀)) (Sk : ConeIdx P v₀ → Set ℝ),
      0 < r_all ∧
      volume (⋃ k ∈ Inc, Sk k ∩ Ico 0 (2 * Real.pi)) =
        ENNReal.ofReal (∑ k : ConeIdx P v₀,
          ∑ loc ∈ tetraEdges.filter (fun loc =>
            ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) =
              {u, v}), edgeDihedralAngle loc.1 loc.2 (coneTetra P v₀ k)) ∧
      ∀ r φ, 0 < r → r < r_all → (F.qpt r φ ∈ P.carrier ↔ ∃ k ∈ Inc, φ ∈ Sk k) := by
  let Inc : Finset (ConeIdx P v₀) :=
    Finset.univ.filter fun k =>
      (∃ m : Fin 4, coneTetraVerts P v₀ k m = u) ∧ (∃ m : Fin 4, coneTetraVerts P v₀ k m = v)
  have hloc_of_inc (k : ConeIdx P v₀) (hk : k ∈ Inc) :
      ∃! loc : Fin 4 × Fin 4, loc ∈ tetraEdges ∧
        ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) =
          {u, v} := by
    simp only [Inc, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rcases hk with ⟨⟨mu, hmu⟩, ⟨mv, hmv⟩⟩
    have hne : mu ≠ mv := fun h => huv (by rw [← hmu, ← hmv, h])
    have hex : ∃ loc ∈ tetraEdges,
        ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) =
          {u, v} := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(mu, mv), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by rw [hmu, hmv]⟩
      · exact ⟨(mv, mu), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          by rw [hmu, hmv, Finset.pair_comm]⟩
    rcases hex with ⟨loc, hloc, hpair⟩
    refine ⟨loc, ⟨hloc, hpair⟩, fun loc' ⟨hloc', hpair'⟩ => ?_⟩
    have hlt1 : loc.1 < loc.2 := (Finset.mem_filter.mp hloc).2
    have hlt2 : loc'.1 < loc'.2 := (Finset.mem_filter.mp hloc').2
    have hinj := coneTetraVerts_injective P v₀ k
    have heq := hpair'.trans hpair.symm
    have h1 : coneTetraVerts P v₀ k loc'.1 ∈
        ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have h2 : coneTetraVerts P v₀ k loc'.2 ∈
        ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have := hinj h1; have := hinj h2; omega
    · exact Prod.ext (hinj h1) (hinj h2)
    · have := hinj h1; have := hinj h2; omega
    · have := hinj h1; have := hinj h2; omega
  let Sk : ConeIdx P v₀ → Set ℝ := fun k =>
    if hk : k ∈ Inc then
      let loc := Classical.choose (hloc_of_inc k hk)
      halfCircleSet (F.g.mat.mulVec
        (oppFaceNormal (coneTetra P v₀ k) (otherVerts loc.1 loc.2).1)) ∩
      halfCircleSet (F.g.mat.mulVec
        (oppFaceNormal (coneTetra P v₀ k) (otherVerts loc.1 loc.2).2))
    else ∅
  let Sk0 : ConeIdx P v₀ → Set ℝ := fun k =>
    if hk : k ∈ Inc then
      let loc := Classical.choose (hloc_of_inc k hk)
      openHalfCircleSet (F.g.mat.mulVec
        (oppFaceNormal (coneTetra P v₀ k) (otherVerts loc.1 loc.2).1)) ∩
      openHalfCircleSet (F.g.mat.mulVec
        (oppFaceNormal (coneTetra P v₀ k) (otherVerts loc.1 loc.2).2))
    else ∅
  have hk_props (k : ConeIdx P v₀) :
      ∃ δ : ℝ, 0 < δ ∧
        (k ∉ Inc → ∀ r φ, 0 < r → r < δ → F.qpt r φ ∉ tetraSet (coneTetra P v₀ k)) ∧
        (∀ hk : k ∈ Inc,
          (∀ r φ, 0 < r → r < δ →
            (F.qpt r φ ∈ tetraSet (coneTetra P v₀ k) ↔ φ ∈ Sk k) ∧
            (φ ∈ Sk0 k → ∀ m : Fin 4,
              minkowskiInner (oppFaceNormal (coneTetra P v₀ k) m)
                (toHyperboloidFun (F.qpt r φ)) < 0)) ∧
          volume (Sk k ∩ Ico 0 (2 * Real.pi)) =
            ENNReal.ofReal (∑ loc ∈ tetraEdges.filter (fun loc =>
              ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) =
                {u, v}), edgeDihedralAngle loc.1 loc.2 (coneTetra P v₀ k)) ∧
          volume ((Sk k \ Sk0 k) ∩ Ico 0 (2 * Real.pi)) = 0) := by
    by_cases hk : k ∈ Inc
    · have hspec := Classical.choose_spec (hloc_of_inc k hk)
      rcases F.inc_sector_props k (Classical.choose (hloc_of_inc k hk))
        hspec.1.1 hspec.1.2 hspec.2 with ⟨δ, hδ, hiff, hvol, hbd⟩
      refine ⟨δ, hδ, fun hni => absurd hk hni, fun _ => ?_⟩
      simp only [Sk, Sk0, hk, ↓reduceDIte]
      exact ⟨hiff, hvol, hbd⟩
    · have hnot_mem : F.pMid ∉ tetraSet (coneTetra P v₀ k) := fun hmem =>
        hk (by
          simp only [Inc, Finset.mem_filter, Finset.mem_univ, true_and]
          exact coneTetra_has_edge_of_mem_mid P v₀ huv F.hu₀ F.hv₀ F.pMid_uhs
            F.hca F.hcb F.hcab F.hklein_mid hmem)
      have hopen : IsOpen (upperHalfSpace ∩ F.g.inv.actFun ⁻¹' (tetraSet (coneTetra P v₀ k))ᶜ) :=
        F.g.inv.actFun_contDiffOn.continuousOn.isOpen_inter_preimage isOpen_upperHalfSpace
          (isCompact_tetraSet (coneTetra_mem_tetraSpace P v₀ k)).isClosed.isOpen_compl
      rcases Metric.isOpen_iff.mp hopen ![0, 0, F.zmid] ⟨F.zmid_pos, hnot_mem⟩ with ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, fun _ r φ hr hrδ => (hball (dist_circ_lt hr hrδ φ)).2,
        fun hk' => absurd hk' hk⟩
  choose δk hδk_pos hδk_out hδk_in using hk_props
  rcases exists_pos_forall_lt δk hδk_pos with ⟨r_all, hr_all_pos, hr_all_lt⟩
  have hSk_meas (k : ConeIdx P v₀) : MeasurableSet (Sk k ∩ Ico 0 (2 * Real.pi)) := by
    refine MeasurableSet.inter ?_ measurableSet_Ico
    dsimp only [Sk]
    split_ifs
    · exact (measurableSet_halfCircleSet _).inter (measurableSet_halfCircleSet _)
    · exact MeasurableSet.empty
  have hSk_disj : ∀ k₁ ∈ Inc, ∀ k₂ ∈ Inc, k₁ ≠ k₂ →
      volume ((Sk k₁ ∩ Ico 0 (2 * Real.pi)) ∩ (Sk k₂ ∩ Ico 0 (2 * Real.pi))) = 0 := by
    intro k₁ hk₁ k₂ hk₂ hne
    have hdisj0 : Disjoint (Sk0 k₁) (Sk0 k₂) :=
      F.sector_open_disjoint hne (r := r_all / 2)
        (fun φ hφ => ((hδk_in k₁ hk₁).1 (r_all / 2) φ (half_pos hr_all_pos)
          (lt_trans (half_lt_self hr_all_pos) (hr_all_lt k₁))).2 hφ)
        (fun φ hφ => ((hδk_in k₂ hk₂).1 (r_all / 2) φ (half_pos hr_all_pos)
          (lt_trans (half_lt_self hr_all_pos) (hr_all_lt k₂))).2 hφ)
    have hsub : (Sk k₁ ∩ Ico 0 (2 * Real.pi)) ∩ (Sk k₂ ∩ Ico 0 (2 * Real.pi)) ⊆
        ((Sk k₁ \ Sk0 k₁) ∩ Ico 0 (2 * Real.pi)) ∪ ((Sk k₂ \ Sk0 k₂) ∩ Ico 0 (2 * Real.pi)) := by
      rintro φ ⟨⟨h1, hI⟩, ⟨h2, _⟩⟩
      by_cases h10 : φ ∈ Sk0 k₁
      · exact Or.inr ⟨⟨h2, fun h20 => Set.disjoint_left.mp hdisj0 h10 h20⟩, hI⟩
      · exact Or.inl ⟨⟨h1, h10⟩, hI⟩
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff]
    exact ⟨(hδk_in k₁ hk₁).2.2, (hδk_in k₂ hk₂).2.2⟩
  have hvol_union :
      volume (⋃ k ∈ Inc, Sk k ∩ Ico 0 (2 * Real.pi)) =
        ENNReal.ofReal (∑ k : ConeIdx P v₀,
          ∑ loc ∈ tetraEdges.filter (fun loc =>
            ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) =
              {u, v}), edgeDihedralAngle loc.1 loc.2 (coneTetra P v₀ k)) := by
    rw [volume_biUnion_finset_of_inter_null Inc _ (fun k _ => hSk_meas k) hSk_disj]
    have hsum_eq : ∑ k ∈ Inc, volume (Sk k ∩ Ico 0 (2 * Real.pi)) =
        ∑ k ∈ Inc, ENNReal.ofReal (∑ loc ∈ tetraEdges.filter (fun loc =>
          ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) =
            {u, v}), edgeDihedralAngle loc.1 loc.2 (coneTetra P v₀ k)) :=
      Finset.sum_congr rfl fun k hk => (hδk_in k hk).2.1
    rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg (fun k _ =>
      Finset.sum_nonneg fun _ _ => edgeDihedralAngle_nonneg _ _ _)]
    congr 1
    refine Finset.sum_subset (Finset.subset_univ Inc) fun k _ hk_not => ?_
    refine Finset.sum_eq_zero fun loc hloc => ?_
    exfalso; apply hk_not
    have hpair : ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) =
        {u, v} := (Finset.mem_filter.mp hloc).2
    have hu_in : u ∈ ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} :
        Finset P.VertIdx) := by rw [hpair]; exact Finset.mem_insert_self _ _
    have hv_in : v ∈ ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} :
        Finset P.VertIdx) := by
      rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
    simp only [Inc, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rcases hu_in with h | h
      · exact ⟨loc.1, h.symm⟩
      · exact ⟨loc.2, h.symm⟩
    · rcases hv_in with h | h
      · exact ⟨loc.1, h.symm⟩
      · exact ⟨loc.2, h.symm⟩
  refine ⟨r_all, Inc, Sk, hr_all_pos, hvol_union, fun r φ hr hr_all => ?_⟩
  rw [coneTetra_cover P v₀, mem_iUnion]
  constructor
  · rintro ⟨k, hk_mem⟩
    by_cases hk : k ∈ Inc
    · exact ⟨k, hk, ((hδk_in k hk).1 r φ hr (lt_trans hr_all (hr_all_lt k))).1.mp hk_mem⟩
    · exact absurd hk_mem (hδk_out k hk r φ hr (lt_trans hr_all (hr_all_lt k)))
  · rintro ⟨k, hk, hφ⟩
    exact ⟨k, ((hδk_in k hk).1 r φ hr (lt_trans hr_all (hr_all_lt k))).1.mpr hφ⟩

/-- Единая теорема нормального сечения для любого множества граней `F_inc`, содержащих ребро
`{u, v}` (и строго отделяющих его от всех остальных граней `f ∉ F_inc`). -/
lemma angSum_eq_of_faceSet (huv : u ≠ v) (F_inc : Finset P.FaceIdx)
    (hon : ∀ f ∈ F_inc,
      minkowskiInner (P.plane f).normal (toHyperboloidFun (P.vert u)) = 0 ∧
      minkowskiInner (P.plane f).normal (toHyperboloidFun (P.vert v)) = 0)
    (hstr : ∀ f : P.FaceIdx, f ∉ F_inc →
      minkowskiInner (P.plane f).normal (toHyperboloidFun (P.vert u)) < 0 ∨
      minkowskiInner (P.plane f).normal (toHyperboloidFun (P.vert v)) < 0) :
    ENNReal.ofReal (∑ k : ConeIdx P v₀,
      ∑ loc ∈ tetraEdges.filter (fun loc =>
        ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) =
          {u, v}), edgeDihedralAngle loc.1 loc.2 (coneTetra P v₀ k)) =
    volume ((⋂ f ∈ F_inc, halfCircleSet (F.g.mat.mulVec (P.plane f).normal)) ∩
      Ico 0 (2 * Real.pi)) := by
  rcases F.carrier_iff_and_volume huv with ⟨r_all, Inc, Sk, hr_all_pos, hvol_union, hcarrier_iff⟩
  have hle_uv (f : P.FaceIdx) :
      minkowskiInner (P.plane f).normal (toHyperboloidFun (P.vert u)) ≤ 0 ∧
      minkowskiInner (P.plane f).normal (toHyperboloidFun (P.vert v)) ≤ 0 :=
    ⟨(mem_iInter.mp (P.vert_mem_carrier u) f).2, (mem_iInter.mp (P.vert_mem_carrier v) f).2⟩
  have hδf : ∀ f : P.FaceIdx, ∃ δ : ℝ, 0 < δ ∧
      (f ∉ F_inc → ∀ r φ, 0 < r → r < δ →
        minkowskiInner (P.plane f).normal (toHyperboloidFun (F.qpt r φ)) < 0) := by
    intro f
    by_cases hf : f ∈ F_inc
    · exact ⟨1, zero_lt_one, fun h => absurd hf h⟩
    · rcases F.exists_r_plane_neg (P.plane f).normal
        (F.mid_inner_neg (hle_uv f).1 (hle_uv f).2 (hstr f hf)) with ⟨δ, hδ, hneg⟩
      exact ⟨δ, hδ, fun _ => hneg⟩
  choose δf hδf_pos hδf_neg using hδf
  rcases exists_pos_forall_lt δf hδf_pos with ⟨r_f, hr_f_pos, hr_f_lt⟩
  let r_use := min (r_all / 2) (r_f / 2)
  have hr_use_pos : 0 < r_use := lt_min (half_pos hr_all_pos) (half_pos hr_f_pos)
  have hr_use_all : r_use < r_all := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_all_pos)
  have hr_use_f (f : P.FaceIdx) : r_use < δf f :=
    lt_trans (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_f_pos)) (hr_f_lt f)
  have hr_z_pos : 0 < r_use / F.zmid := div_pos hr_use_pos F.zmid_pos
  have hcirc (f : P.FaceIdx) (hf : f ∈ F_inc) (φ : ℝ) :
      minkowskiInner (P.plane f).normal (toHyperboloidFun (F.qpt r_use φ)) =
        (r_use / F.zmid) * (F.g.mat.mulVec (P.plane f).normal 1 * Real.cos φ +
          F.g.mat.mulVec (P.plane f).normal 2 * Real.sin φ) :=
    (F.plane_vertical (P.plane f).normal (P.plane f).norm_eq
      (hon f hf).1 (hon f hf).2).2.2.2 r_use φ
  have hunion_eq :
      (⋃ k ∈ Inc, Sk k ∩ Ico 0 (2 * Real.pi)) =
      (⋂ f ∈ F_inc, halfCircleSet (F.g.mat.mulVec (P.plane f).normal)) ∩ Ico 0 (2 * Real.pi) := by
    ext φ
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨k, hk, hφk, hI⟩
      have hcar : F.qpt r_use φ ∈ P.carrier :=
        (hcarrier_iff r_use φ hr_use_pos hr_use_all).mpr ⟨k, hk, hφk⟩
      refine ⟨mem_iInter₂.mpr fun f hf => ?_, hI⟩
      have hm := (mem_iInter.mp hcar f).2
      rw [hcirc f hf φ] at hm
      exact nonpos_of_mul_nonpos_right hm hr_z_pos
    · rintro ⟨hall, hI⟩
      have hcar : F.qpt r_use φ ∈ P.carrier := by
        refine mem_iInter.mpr fun f => ⟨F.qpt_uhs r_use φ, ?_⟩
        by_cases hf : f ∈ F_inc
        · rw [hcirc f hf φ]
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr_z_pos) (mem_iInter₂.mp hall f hf)
        · exact le_of_lt (hδf_neg f hf r_use φ hr_use_pos (hr_use_f f))
      rcases (hcarrier_iff r_use φ hr_use_pos hr_use_all).mp hcar with ⟨k, hk, hφk⟩
      exact ⟨k, hk, hφk, hI⟩
  rw [← hvol_union, hunion_eq]

end EdgeNormalFrame

/-! ### Лемма 3.3.2: суммы двугранных углов вокруг ребер трех классов -/

/-- Lemma 3.3.2, Eq. (3.5): dihedral angle sums around edges of the cone triangulation equal `2π`,
`π`, or `θ_e(P)`.

Лемма 3.3.2, формула (3.5): суммы двугранных углов при ребрах комплекса равны `2π`, `π`,
`θ_e(P)`. -/
lemma cone_angleSum_eq (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx)
    {u v : P.VertIdx} (huv : u ≠ v)
    (h_ex : ∃ (k₀ : ConeIdx P v₀) (loc₀ : Fin 4 × Fin 4), loc₀ ∈ tetraEdges ∧
      ({coneTetraVerts P v₀ k₀ loc₀.1, coneTetraVerts P v₀ k₀ loc₀.2} : Finset P.VertIdx) =
        {u, v}) :
    let eSet : Finset P.VertIdx := {u, v}
    let angSum : ℝ :=
      ∑ k : ConeIdx P v₀,
        ∑ loc ∈ tetraEdges.filter (fun loc =>
            ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) =
              eSet),
          edgeDihedralAngle loc.1 loc.2 (coneTetra P v₀ k)
    (∀ ep : P.EdgeIdx, ({(P.edgeEnds ep).1, (P.edgeEnds ep).2} : Finset P.VertIdx) = eSet →
      angSum = P.polyDihedralAngle ep) ∧
    (∀ f : P.FaceIdx,
      (∀ f' : P.FaceIdx, f' ≠ f →
        minkowskiInner (P.plane f').normal (toHyperboloidFun (P.vert u)) < 0 ∨
        minkowskiInner (P.plane f').normal (toHyperboloidFun (P.vert v)) < 0) →
      minkowskiInner (P.plane f).normal (toHyperboloidFun (P.vert u)) = 0 →
      minkowskiInner (P.plane f).normal (toHyperboloidFun (P.vert v)) = 0 →
      angSum = Real.pi) ∧
    ((∀ f : P.FaceIdx,
      minkowskiInner (P.plane f).normal (toHyperboloidFun (P.vert u)) < 0 ∨
      minkowskiInner (P.plane f).normal (toHyperboloidFun (P.vert v)) < 0) →
      angSum = 2 * Real.pi) := by
  intro eSet angSum
  rcases EdgeNormalFrame.exists_of_edge P v₀ h_ex with ⟨F⟩
  have hangSum_nn : 0 ≤ angSum :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => edgeDihedralAngle_nonneg _ _ _
  refine ⟨?_, ?_, ?_⟩
  · -- Случай 1: внешнее ребро `ep ∈ ℰ(P)` (`F_inc = {f₁, f₂}`)
    intro ep hep
    let f₁ := (P.edgeFaces ep).1
    let f₂ := (P.edgeFaces ep).2
    have hfne : f₁ ≠ f₂ := P.edgeFaces_ne ep
    have hon_uv (fi : P.FaceIdx) (hfi : fi = f₁ ∨ fi = f₂) :
        minkowskiInner (P.plane fi).normal (toHyperboloidFun (P.vert u)) = 0 ∧
        minkowskiInner (P.plane fi).normal (toHyperboloidFun (P.vert v)) = 0 := by
      have hon := P.edge_on_faces ep
      have h1 : ∀ w ∈ ({(P.edgeEnds ep).1, (P.edgeEnds ep).2} : Finset P.VertIdx),
          minkowskiInner (P.plane fi).normal (toHyperboloidFun (P.vert w)) = 0 := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hfi with rfl | rfl <;> rcases hw with rfl | rfl
        · exact hon.1
        · exact hon.2.1
        · exact hon.2.2.1
        · exact hon.2.2.2
      rw [hep] at h1
      exact ⟨h1 u (Finset.mem_insert_self _ _),
        h1 v (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have hvol := F.angSum_eq_of_faceSet huv {f₁, f₂}
      (fun fi hfi => hon_uv fi (by simpa [Finset.mem_insert, Finset.mem_singleton] using hfi))
      (fun f hf => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf
        rcases P.edge_strict_other_faces ep f hf.1 hf.2 with h | h
        · have hm : (P.edgeEnds ep).1 ∈ eSet := by rw [← hep]; exact Finset.mem_insert_self _ _
          simp only [eSet, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hm | hm <;> [exact Or.inl (hm ▸ h); exact Or.inr (hm ▸ h)]
        · have hm : (P.edgeEnds ep).2 ∈ eSet := by
            rw [← hep]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [eSet, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hm | hm <;> [exact Or.inl (hm ▸ h); exact Or.inr (hm ▸ h)])
    have hinter : (⋂ f ∈ ({f₁, f₂} : Finset P.FaceIdx),
        halfCircleSet (F.g.mat.mulVec (P.plane f).normal)) =
        halfCircleSet (F.g.mat.mulVec (P.plane f₁).normal) ∩
        halfCircleSet (F.g.mat.mulVec (P.plane f₂).normal) := by
      ext φ; simp only [mem_iInter, Finset.mem_insert, Finset.mem_singleton, mem_inter_iff]
      exact ⟨fun h => ⟨h f₁ (Or.inl rfl), h f₂ (Or.inr rfl)⟩,
        fun ⟨h1, h2⟩ f hf => by rcases hf with rfl | rfl <;> assumption⟩
    rcases F.plane_vertical (P.plane f₁).normal (P.plane f₁).norm_eq
      (hon_uv f₁ (Or.inl rfl)).1 (hon_uv f₁ (Or.inl rfl)).2 with ⟨h10, h13, h1sq, _⟩
    rcases F.plane_vertical (P.plane f₂).normal (P.plane f₂).norm_eq
      (hon_uv f₂ (Or.inr rfl)).1 (hon_uv f₂ (Or.inr rfl)).2 with ⟨h20, h23, h2sq, _⟩
    have h12_ne : (P.plane f₁).normal ≠ (P.plane f₂).normal := by
      intro heq; rcases P.face_strict_other_faces f₁ f₂ hfne with ⟨rx, hrx⟩
      have hrx0 : minkowskiInner (P.plane f₁).normal
          (toHyperboloidFun (P.vert (P.faceVert f₁ rx))) = 0 :=
        (P.vert_on_face_iff f₁ _).mpr ⟨rx, rfl⟩
      rw [heq] at hrx0; linarith
    have h12_ne_neg : (P.plane f₁).normal ≠ -(P.plane f₂).normal := by
      intro heq; rcases P.face_strict_other_faces f₁ f₂ hfne with ⟨rx, hrx⟩
      have hrx0 : minkowskiInner (P.plane f₁).normal
          (toHyperboloidFun (P.vert (P.faceVert f₁ rx))) = 0 :=
        (P.vert_on_face_iff f₁ _).mpr ⟨rx, rfl⟩
      rw [heq, minkowskiInner_neg_left] at hrx0; linarith
    have hmeas := vertical_sector_measure F.g (P.plane f₁).normal (P.plane f₂).normal
      h12_ne h12_ne_neg h10 h13 h1sq h20 h23 h2sq
    rw [hinter, hmeas.1] at hvol
    exact (ENNReal.ofReal_eq_ofReal_iff hangSum_nn (Real.arccos_nonneg _)).mp hvol
  · -- Случай 2: диагональ грани `f ∈ ℱ(P)` (`F_inc = {f}`)
    intro f hother hu_f hv_f
    have hvol := F.angSum_eq_of_faceSet huv {f}
      (fun f' hf' => by rw [Finset.mem_singleton.mp hf']; exact ⟨hu_f, hv_f⟩)
      (fun f' hf' => hother f' (by simpa [Finset.mem_singleton] using hf'))
    have hinter : (⋂ f' ∈ ({f} : Finset P.FaceIdx),
        halfCircleSet (F.g.mat.mulVec (P.plane f').normal)) =
        halfCircleSet (F.g.mat.mulVec (P.plane f).normal) := by
      ext φ; simp
    have hfsq := (F.plane_vertical (P.plane f).normal (P.plane f).norm_eq hu_f hv_f).2.2.1
    rw [hinter, volume_halfCircleSet (F.g.mat.mulVec (P.plane f).normal) hfsq] at hvol
    exact (ENNReal.ofReal_eq_ofReal_iff hangSum_nn (le_of_lt Real.pi_pos)).mp hvol
  · -- Случай 3: строго внутреннее ребро `ℰ⁽³⁾` (`F_inc = ∅`)
    intro hall
    have hvol := F.angSum_eq_of_faceSet huv ∅
      (fun _ hf => by simp at hf) (fun f _ => hall f)
    have hinter : (⋂ f ∈ (∅ : Finset P.FaceIdx),
        halfCircleSet (F.g.mat.mulVec (P.plane f).normal)) ∩ Ico 0 (2 * Real.pi) =
        Ico 0 (2 * Real.pi) := by
      ext φ; simp
    rw [hinter, Real.volume_Ico, sub_zero] at hvol
    exact (ENNReal.ofReal_eq_ofReal_iff hangSum_nn (by positivity)).mp hvol

end HyperbolicSchlafli

end
