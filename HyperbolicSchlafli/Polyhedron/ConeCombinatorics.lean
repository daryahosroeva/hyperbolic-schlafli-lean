/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Polyhedron.ConeTriangulation
public import HyperbolicSchlafli.Model.HyperboloidModel
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.Model.Isometries
public import HyperbolicSchlafli.Polyhedron.ConvexPolyhedron
public import HyperbolicSchlafli.Tetrahedron.PartialQ
public import HyperbolicSchlafli.Model.KleinModel
public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.Model.Hyperplanes

/-!
# ConeCombinatorics

Combinatorial localization of edges in the cone triangulation:
- adjacency of vertices shared by two distinct faces;
- every polyhedron edge appears in the cone triangulation (`edge_in_coneTriangulation`);
- midpoint incidence criterion (`coneTetra_has_edge_of_mem_mid`).
-/

@[expose] public section

noncomputable section

open Finset Set MeasureTheory
open scoped Topology

namespace HyperbolicSchlafli

/-- Две различные грани `f₁ ≠ f₂` не могут содержать несмежную пару вершин грани `f₁`. -/
lemma adjacent_on_face_of_mem_other_face (P : HyperbolicConvexPolyhedron)
    {f₁ f₂ : P.FaceIdx} (hfne : f₁ ≠ f₂) {i j : Fin (P.faceCard f₁)} (hij : i < j)
    (hi2 : minkowskiInner (P.plane f₂).normal (toHyperboloidFun (P.vert (P.faceVert f₁ i))) = 0)
    (hj2 : minkowskiInner (P.plane f₂).normal (toHyperboloidFun (P.vert (P.faceVert f₁ j))) = 0) :
    j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 + 1 = P.faceCard f₁) := by
  have hm3 : 3 ≤ P.faceCard f₁ := P.faceCard_ge_three f₁
  have hij_lt : i.1 < j.1 := hij
  by_contra hnot
  have hgap1 : i.1 + 1 < j.1 := by omega
  have hgap2 : ¬ (i.1 = 0 ∧ j.1 + 1 = P.faceCard f₁) := fun h => hnot (Or.inr h)
  let H₁ := P.plane f₁
  let H₂ := P.plane f₂
  let ν := kleinPlaneNormal H₁
  have hν_pos : 0 < ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 := kleinPlaneNormal_sq_pos H₁
  let w (r : Fin (P.faceCard f₁)) : Fin 3 → ℝ := toKleinFun (P.vert (P.faceVert f₁ r))
  have ha1 (r : Fin (P.faceCard f₁)) : kleinAff H₁ (w r) = 0 :=
    (minkowskiInner_eq_zero_iff_klein H₁ (P.vert_mem_uhs _)).mp
      ((P.vert_on_face_iff f₁ _).mpr ⟨r, rfl⟩)
  have ha2_le (r : Fin (P.faceCard f₁)) : kleinAff H₂ (w r) ≤ 0 :=
    (P.mem_kleinCarrier_iff _).mp ⟨_, P.vert_mem_carrier _, rfl⟩ |>.2 f₂
  have ha2_i : kleinAff H₂ (w i) = 0 :=
    (minkowskiInner_eq_zero_iff_klein H₂ (P.vert_mem_uhs _)).mp hi2
  have ha2_j : kleinAff H₂ (w j) = 0 :=
    (minkowskiInner_eq_zero_iff_klein H₂ (P.vert_mem_uhs _)).mp hj2
  have horth (r : Fin (P.faceCard f₁)) :
      ν 0 * (w r - w i) 0 + ν 1 * (w r - w i) 1 + ν 2 * (w r - w i) 2 = 0 := by
    have h := kleinAff_sub H₁ (w r) (w i); rw [ha1 r, ha1 i, sub_self] at h
    simpa [ν, kleinPlaneNormal, kleinLin] using h.symm
  let k₁ : Fin (P.faceCard f₁) := ⟨i.1 + 1, by omega⟩
  have hlin_cramer (r : Fin (P.faceCard f₁)) :
      det3 ν (w j - w i) (w k₁ - w i) * kleinAff H₂ (w r) =
      det3 ν (w j - w i) (w r - w i) * kleinAff H₂ (w k₁) := by
    have hcram := cramer_in_plane hν_pos (horth r) (horth j) (horth k₁)
    have hlin_eq :
        kleinLin H₂ (det3 ν (w j - w i) (w k₁ - w i) • (w r - w i)) =
        kleinLin H₂ (det3 ν (w r - w i) (w k₁ - w i) • (w j - w i) +
          det3 ν (w j - w i) (w r - w i) • (w k₁ - w i)) := congrArg (kleinLin H₂) hcram
    have hkl_smul (c : ℝ) (v : Fin 3 → ℝ) : kleinLin H₂ (c • v) = c * kleinLin H₂ v := by
      simp only [kleinLin, Pi.smul_apply, smul_eq_mul]; ring
    have hkl_add (v₁ v₂ : Fin 3 → ℝ) :
        kleinLin H₂ (v₁ + v₂) = kleinLin H₂ v₁ + kleinLin H₂ v₂ := by
      simp only [kleinLin, Pi.add_apply]; ring
    have hkl_sub (s : Fin (P.faceCard f₁)) : kleinLin H₂ (w s - w i) = kleinAff H₂ (w s) := by
      rw [← kleinAff_sub, ha2_i, sub_zero]
    rw [hkl_smul, hkl_add, hkl_smul, hkl_smul, hkl_sub r, hkl_sub j, hkl_sub k₁,
      ha2_j, mul_zero, zero_add] at hlin_eq
    exact hlin_eq
  have hk₁_det_neg : det3 ν (w j - w i) (w k₁ - w i) < 0 := by
    have hpos := P.face_strictly_convex f₁ i k₁ j (by change i.1 < i.1 + 1; omega)
      (by change i.1 + 1 < j.1; omega)
    have hswap : det3 ν (w j - w i) (w k₁ - w i) = -det3 ν (w k₁ - w i) (w j - w i) := by
      simp only [det3_eq]; ring
    linarith
  have hk₂_ex : ∃ k₂ : Fin (P.faceCard f₁), 0 < det3 ν (w j - w i) (w k₂ - w i) := by
    by_cases hi0 : 0 < i.1
    · refine ⟨⟨0, by omega⟩, ?_⟩
      have hpos := P.face_strictly_convex f₁ ⟨0, by omega⟩ i j (by change 0 < i.1; omega) hij
      have heq : det3 ν (w j - w i) (w ⟨0, by omega⟩ - w i) =
          det3 ν (w i - w ⟨0, by omega⟩) (w j - w ⟨0, by omega⟩) := by
        simp only [det3_eq, Pi.sub_apply]; ring
      linarith
    · have hj_lt : j.1 + 1 < P.faceCard f₁ := by omega
      exact ⟨⟨j.1 + 1, hj_lt⟩,
        P.face_strictly_convex f₁ i j ⟨j.1 + 1, hj_lt⟩ hij (by change j.1 < j.1 + 1; omega)⟩
  rcases hk₂_ex with ⟨k₂, hk₂_pos⟩
  have hk₁_zero : kleinAff H₂ (w k₁) = 0 := by
    have h := hlin_cramer k₂
    have hlhs : 0 ≤ det3 ν (w j - w i) (w k₁ - w i) * kleinAff H₂ (w k₂) :=
      mul_nonneg_of_nonpos_of_nonpos (le_of_lt hk₁_det_neg) (ha2_le k₂)
    have hrhs : det3 ν (w j - w i) (w k₂ - w i) * kleinAff H₂ (w k₁) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hk₂_pos) (ha2_le k₁)
    have h0 : det3 ν (w j - w i) (w k₂ - w i) * kleinAff H₂ (w k₁) = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hk₂_pos)
  rcases P.face_strict_other_faces f₁ f₂ hfne with ⟨r, hr⟩
  have hr_neg : kleinAff H₂ (w r) < 0 :=
    (mem_hypOpenHalfSpace_iff_klein H₂ (P.vert_mem_uhs _)).mp ⟨P.vert_mem_uhs _, hr⟩
  have hr_eq := hlin_cramer r
  rw [hk₁_zero, mul_zero] at hr_eq
  have hr_zero : kleinAff H₂ (w r) = 0 :=
    (mul_eq_zero.mp hr_eq).resolve_left (ne_of_lt hk₁_det_neg)
  linarith

/-- Две различные грани `f₁ ≠ f₂` не могут содержать три различные вершины грани `f₁`. -/
private lemma not_three_verts_on_other_face (P : HyperbolicConvexPolyhedron)
    {f₁ f₂ : P.FaceIdx} (hfne : f₁ ≠ f₂) {a b c : Fin (P.faceCard f₁)}
    (hab : a < b) (hbc : b < c)
    (ha : minkowskiInner (P.plane f₂).normal (toHyperboloidFun (P.vert (P.faceVert f₁ a))) = 0)
    (hb : minkowskiInner (P.plane f₂).normal (toHyperboloidFun (P.vert (P.faceVert f₁ b))) = 0)
    (hc : minkowskiInner (P.plane f₂).normal (toHyperboloidFun (P.vert (P.faceVert f₁ c))) = 0) :
    False := by
  have hac := adjacent_on_face_of_mem_other_face P hfne (lt_trans hab hbc) ha hc
  have ha0c : a.1 = 0 ∧ c.1 + 1 = P.faceCard f₁ := by
    rcases hac with h | h
    · omega
    · exact h
  have hab' := adjacent_on_face_of_mem_other_face P hfne hab ha hb
  have hbc' := adjacent_on_face_of_mem_other_face P hfne hbc hb hc
  have hm3 : P.faceCard f₁ = 3 ∧ a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 := by omega
  rcases P.face_strict_other_faces f₁ f₂ hfne with ⟨r, hr⟩
  have hr_cases : r = a ∨ r = b ∨ r = c := by
    rcases (by omega : r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2) with h0 | h1 | h2
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Or.inl (Fin.ext (by omega)))
    · exact Or.inr (Or.inr (Fin.ext (by omega)))
  rcases hr_cases with rfl | rfl | rfl <;> linarith

/-- Всякое ребро `ep : P.EdgeIdx` исходного многогранника `P` является ребром некоторого
тетраэдра конусной триангуляции из `v₀`. -/
lemma edge_in_coneTriangulation (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx)
    (ep : P.EdgeIdx) :
    ∃ (k : ConeIdx P v₀) (loc : Fin 4 × Fin 4), loc ∈ tetraEdges ∧
      ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) =
        {(P.edgeEnds ep).1, (P.edgeEnds ep).2} := by
  set u := (P.edgeEnds ep).1
  set v := (P.edgeEnds ep).2
  have huv : u ≠ v := P.edgeEnds_ne ep
  have hmem_v0 (w : P.VertIdx) (hw : w ≠ v₀) :
      ∃ (k : ConeIdx P v₀) (loc : Fin 4 × Fin 4), loc ∈ tetraEdges ∧
        ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) =
          {v₀, w} := by
    rcases P.vert_sep_by_face v₀ w hw.symm with ⟨f, ⟨s, hs⟩, hf_no⟩
    let f' : oppFaces P v₀ := ⟨f, hf_no⟩
    have hm3 : 3 ≤ P.faceCard f'.1 := P.faceCard_ge_three f
    have hs_lt : s.1 < P.faceCard f'.1 := s.2
    by_cases hs0 : s.1 = 0
    · refine ⟨⟨f', ⟨0, by omega⟩⟩, (0, 1), by decide, ?_⟩
      have h1 : P.faceVert f'.1 ⟨0, by omega⟩ = w := by rw [← hs]; congr 1; exact Fin.ext hs0.symm
      change ({v₀, P.faceVert f'.1 ⟨0, by omega⟩} : Finset P.VertIdx) = {v₀, w}
      rw [h1]
    · by_cases hs1 : s.1 = 1
      · refine ⟨⟨f', ⟨0, by omega⟩⟩, (0, 2), by decide, ?_⟩
        have h2 : P.faceVert f'.1 ⟨0 + 1, by omega⟩ = w := by
          rw [← hs]; congr 1; exact Fin.ext hs1.symm
        change ({v₀, P.faceVert f'.1 ⟨0 + 1, by omega⟩} : Finset P.VertIdx) = {v₀, w}
        rw [h2]
      · refine ⟨⟨f', ⟨s.1 - 2, by omega⟩⟩, (0, 3), by decide, ?_⟩
        have h3 : P.faceVert f'.1 ⟨s.1 - 2 + 2, by omega⟩ = w := by
          rw [← hs]; congr 1; exact Fin.ext (by change s.1 - 2 + 2 = s.1; omega)
        change ({v₀, P.faceVert f'.1 ⟨s.1 - 2 + 2, by omega⟩} : Finset P.VertIdx) = {v₀, w}
        rw [h3]
  by_cases hu0 : u = v₀
  · rcases hmem_v0 v (hu0 ▸ huv.symm) with ⟨k, loc, hloc, heq⟩
    exact ⟨k, loc, hloc, by rwa [hu0]⟩
  · by_cases hv0 : v = v₀
    · rcases hmem_v0 u hu0 with ⟨k, loc, hloc, heq⟩
      exact ⟨k, loc, hloc, by rw [heq, hv0, Finset.pair_comm]⟩
    · let f₁ := (P.edgeFaces ep).1
      let f₂ := (P.edgeFaces ep).2
      have hfne : f₁ ≠ f₂ := P.edgeFaces_ne ep
      have hon := P.edge_on_faces ep
      have h_one_opp : (¬ ∃ r, P.faceVert f₁ r = v₀) ∨ (¬ ∃ r, P.faceVert f₂ r = v₀) := by
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨⟨r0, hr0⟩, hv0_f2⟩
        have hv0_in2 : minkowskiInner (P.plane f₂).normal (toHyperboloidFun (P.vert v₀)) = 0 :=
          (P.vert_on_face_iff f₂ v₀).mpr hv0_f2
        rcases (P.vert_on_face_iff f₁ u).mp hon.1 with ⟨ru, hru⟩
        rcases (P.vert_on_face_iff f₁ v).mp hon.2.1 with ⟨rv, hrv⟩
        have h0u : r0 ≠ ru := fun h => hu0 (by rw [← hru, ← h, hr0])
        have h0v : r0 ≠ rv := fun h => hv0 (by rw [← hrv, ← h, hr0])
        have huv' : ru ≠ rv := fun h => huv (by rw [← hru, ← hrv, h])
        have h3 {a b c : Fin (P.faceCard f₁)} (hab : a < b) (hbc : b < c)
            (ha : P.faceVert f₁ a = v₀ ∨ P.faceVert f₁ a = u ∨ P.faceVert f₁ a = v)
            (hb : P.faceVert f₁ b = v₀ ∨ P.faceVert f₁ b = u ∨ P.faceVert f₁ b = v)
            (hc : P.faceVert f₁ c = v₀ ∨ P.faceVert f₁ c = u ∨ P.faceVert f₁ c = v) : False := by
          have hm (x : Fin (P.faceCard f₁))
              (hx : P.faceVert f₁ x = v₀ ∨ P.faceVert f₁ x = u ∨ P.faceVert f₁ x = v) :
              minkowskiInner (P.plane f₂).normal (toHyperboloidFun (P.vert (P.faceVert f₁ x)))
                = 0 := by
            rcases hx with hx | hx | hx <;> rw [hx]
            · exact hv0_in2
            · exact hon.2.2.1
            · exact hon.2.2.2
          exact not_three_verts_on_other_face P hfne hab hbc (hm a ha) (hm b hb) (hm c hc)
        rcases lt_trichotomy r0 ru with h1 | h1 | h1
        · rcases lt_trichotomy ru rv with h2 | h2 | h2
          · exact h3 h1 h2 (Or.inl hr0) (Or.inr (Or.inl hru)) (Or.inr (Or.inr hrv))
          · exact huv' h2
          · rcases lt_trichotomy r0 rv with h3' | h3' | h3'
            · exact h3 h3' h2 (Or.inl hr0) (Or.inr (Or.inr hrv)) (Or.inr (Or.inl hru))
            · exact h0v h3'
            · exact h3 h3' h1 (Or.inr (Or.inr hrv)) (Or.inl hr0) (Or.inr (Or.inl hru))
        · exact h0u h1
        · rcases lt_trichotomy r0 rv with h2 | h2 | h2
          · exact h3 h1 h2 (Or.inr (Or.inl hru)) (Or.inl hr0) (Or.inr (Or.inr hrv))
          · exact h0v h2
          · rcases lt_trichotomy ru rv with h3' | h3' | h3'
            · exact h3 h3' h2 (Or.inr (Or.inl hru)) (Or.inr (Or.inr hrv)) (Or.inl hr0)
            · exact huv' h3'
            · exact h3 h3' h1 (Or.inr (Or.inr hrv)) (Or.inr (Or.inl hru)) (Or.inl hr0)
      have h_from_face (f f' : P.FaceIdx) (hff' : f ≠ f')
          (hf_opp : ¬ ∃ r, P.faceVert f r = v₀)
          (hu_f : minkowskiInner (P.plane f).normal (toHyperboloidFun (P.vert u)) = 0)
          (hv_f : minkowskiInner (P.plane f).normal (toHyperboloidFun (P.vert v)) = 0)
          (hu_f' : minkowskiInner (P.plane f').normal (toHyperboloidFun (P.vert u)) = 0)
          (hv_f' : minkowskiInner (P.plane f').normal (toHyperboloidFun (P.vert v)) = 0) :
          ∃ (k : ConeIdx P v₀) (loc : Fin 4 × Fin 4), loc ∈ tetraEdges ∧
            ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) =
              {u, v} := by
        rcases (P.vert_on_face_iff f u).mp hu_f with ⟨iu, hiu⟩
        rcases (P.vert_on_face_iff f v).mp hv_f with ⟨iv, hiv⟩
        have hm3 : 3 ≤ P.faceCard f := P.faceCard_ge_three f
        let fa : oppFaces P v₀ := ⟨f, hf_opp⟩
        have hfa_card : P.faceCard fa.1 = P.faceCard f := rfl
        have hstep (i j : Fin (P.faceCard f)) (hij : i < j)
            (hpair : ({P.faceVert f i, P.faceVert f j} : Finset P.VertIdx) = {u, v})
            (hi' : minkowskiInner (P.plane f').normal
              (toHyperboloidFun (P.vert (P.faceVert f i))) = 0)
            (hj' : minkowskiInner (P.plane f').normal
              (toHyperboloidFun (P.vert (P.faceVert f j))) = 0) :
            ∃ (k : ConeIdx P v₀) (loc : Fin 4 × Fin 4), loc ∈ tetraEdges ∧
              ({coneTetraVerts P v₀ k loc.1, coneTetraVerts P v₀ k loc.2} : Finset P.VertIdx) =
                {u, v} := by
          have hi_lt : i.1 < P.faceCard f := i.2
          have hj_lt : j.1 < P.faceCard f := j.2
          rcases adjacent_on_face_of_mem_other_face P hff' hij hi' hj' with hadj | ⟨hi0, hjlast⟩
          · by_cases hi0' : i.1 = 0
            · refine ⟨⟨fa, ⟨0, by omega⟩⟩, (1, 2), by decide, ?_⟩
              have h1 : P.faceVert fa.1 ⟨0, by omega⟩ = P.faceVert f i := by
                change P.faceVert f ⟨0, by omega⟩ = _; congr 1; exact Fin.ext hi0'.symm
              have h2 : P.faceVert fa.1 ⟨0 + 1, by omega⟩ = P.faceVert f j := by
                change P.faceVert f ⟨0 + 1, by omega⟩ = _; congr 1
                exact Fin.ext (by change 0 + 1 = j.1; omega)
              change ({P.faceVert fa.1 ⟨0, by omega⟩, P.faceVert fa.1 ⟨0 + 1, by omega⟩} :
                Finset P.VertIdx) = {u, v}
              rw [h1, h2]; exact hpair
            · refine ⟨⟨fa, ⟨i.1 - 1, by omega⟩⟩, (2, 3), by decide, ?_⟩
              have h2 : P.faceVert fa.1 ⟨i.1 - 1 + 1, by omega⟩ = P.faceVert f i := by
                change P.faceVert f ⟨i.1 - 1 + 1, by omega⟩ = _; congr 1
                exact Fin.ext (by change i.1 - 1 + 1 = i.1; omega)
              have h3 : P.faceVert fa.1 ⟨i.1 - 1 + 2, by omega⟩ = P.faceVert f j := by
                change P.faceVert f ⟨i.1 - 1 + 2, by omega⟩ = _; congr 1
                exact Fin.ext (by change i.1 - 1 + 2 = j.1; omega)
              change ({P.faceVert fa.1 ⟨i.1 - 1 + 1, by omega⟩,
                P.faceVert fa.1 ⟨i.1 - 1 + 2, by omega⟩} : Finset P.VertIdx) = {u, v}
              rw [h2, h3]; exact hpair
          · refine ⟨⟨fa, ⟨P.faceCard f - 3, by omega⟩⟩, (1, 3), by decide, ?_⟩
            have h1 : P.faceVert fa.1 ⟨0, by omega⟩ = P.faceVert f i := by
              change P.faceVert f ⟨0, by omega⟩ = _; congr 1; exact Fin.ext hi0.symm
            have h3 : P.faceVert fa.1 ⟨P.faceCard f - 3 + 2, by omega⟩ = P.faceVert f j := by
              change P.faceVert f ⟨P.faceCard f - 3 + 2, by omega⟩ = _; congr 1
              exact Fin.ext (by change P.faceCard f - 3 + 2 = j.1; omega)
            change ({P.faceVert fa.1 ⟨0, by omega⟩,
              P.faceVert fa.1 ⟨P.faceCard f - 3 + 2, by omega⟩} : Finset P.VertIdx) = {u, v}
            rw [h1, h3]; exact hpair
        rcases lt_trichotomy iu iv with hlt | heq | hgt
        · exact hstep iu iv hlt (by rw [hiu, hiv]) (hiu.symm ▸ hu_f') (hiv.symm ▸ hv_f')
        · exact absurd (hiu.symm.trans (by rw [heq, hiv])) huv
        · exact hstep iv iu hgt (by rw [hiu, hiv, Finset.pair_comm])
            (hiv.symm ▸ hv_f') (hiu.symm ▸ hu_f')
      rcases h_one_opp with hf1 | hf2
      · exact h_from_face f₁ f₂ hfne hf1 hon.1 hon.2.1 hon.2.2.1 hon.2.2.2
      · exact h_from_face f₂ f₁ hfne.symm hf2 hon.2.2.1 hon.2.2.2 hon.1 hon.2.1

/-! ### Позитивная линейная комбинация для середины вертикального ребра и тест инцидентности -/

private lemma toHyperboloidFun_zmid_pos_combo {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let z := (1 + q) / 2
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      toHyperboloidFun ![0, 0, z] =
        c₀ • toHyperboloidFun ![0, 0, 1] + c₁ • toHyperboloidFun ![0, 0, q] := by
  intro z
  have hz_gt : q < z := by dsimp only [z]; linarith
  have hz_lt : z < 1 := by dsimp only [z]; linarith
  have hz_pos : 0 < z := lt_trans hq0 hz_gt
  let c₀ : ℝ := (z ^ 2 - q ^ 2) / (z * (1 - q ^ 2))
  let c₁ : ℝ := q * (1 - z ^ 2) / (z * (1 - q ^ 2))
  have h1q : 0 < 1 - q ^ 2 := by nlinarith
  have hc0 : 0 < c₀ := div_pos (by nlinarith) (mul_pos hz_pos h1q)
  have hc1 : 0 < c₁ := div_pos (mul_pos hq0 (by nlinarith)) (mul_pos hz_pos h1q)
  refine ⟨c₀, c₁, hc0, hc1, ?_⟩
  ext i
  fin_cases i
  · change (0 ^ 2 + 0 ^ 2 + z ^ 2 + 1) / (2 * z) =
      c₀ * ((0 ^ 2 + 0 ^ 2 + 1 ^ 2 + 1) / (2 * 1)) +
      c₁ * ((0 ^ 2 + 0 ^ 2 + q ^ 2 + 1) / (2 * q))
    dsimp only [c₀, c₁]
    field_simp [ne_of_gt hz_pos, ne_of_gt hq0, ne_of_gt h1q]; ring
  · change 0 / z = c₀ * (0 / 1) + c₁ * (0 / q); ring
  · change 0 / z = c₀ * (0 / 1) + c₁ * (0 / q); ring
  · change (0 ^ 2 + 0 ^ 2 + z ^ 2 - 1) / (2 * z) =
      c₀ * ((0 ^ 2 + 0 ^ 2 + 1 ^ 2 - 1) / (2 * 1)) +
      c₁ * ((0 ^ 2 + 0 ^ 2 + q ^ 2 - 1) / (2 * q))
    dsimp only [c₀, c₁]
    field_simp [ne_of_gt hz_pos, ne_of_gt hq0, ne_of_gt h1q]; ring

lemma toKleinFun_mid_convex_combo {g : IsomPos} {p₀ p₁ : Fin 3 → ℝ}
    (hp₀ : p₀ ∈ upperHalfSpace) (hp₁ : p₁ ∈ upperHalfSpace)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hg₀ : g.actFun p₀ = ![0, 0, 1]) (hg₁ : g.actFun p₁ = ![0, 0, q]) :
    let p_mid := g.inv.actFun ![0, 0, (1 + q) / 2]
    p_mid ∈ upperHalfSpace ∧
    (∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      toHyperboloidFun p_mid = c₀ • toHyperboloidFun p₀ + c₁ • toHyperboloidFun p₁) ∧
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      toKleinFun p_mid = a • toKleinFun p₀ + b • toKleinFun p₁) := by
  intro p_mid
  have hz_pos : 0 < (1 + q) / 2 := by linarith
  have hmid_uhs : p_mid ∈ upperHalfSpace := g.inv.actFun_mem hz_pos
  rcases toHyperboloidFun_zmid_pos_combo hq0 hq1 with ⟨c₀, c₁, hc₀, hc₁, hhyp⟩
  have hgi0 : g.inv.actFun ![0, 0, 1] = p₀ := by rw [← hg₀, g.inv_actFun_actFun hp₀]
  have hgi1 : g.inv.actFun ![0, 0, q] = p₁ := by rw [← hg₁, g.inv_actFun_actFun hp₁]
  have hhyp_mid : toHyperboloidFun p_mid = c₀ • toHyperboloidFun p₀ + c₁ • toHyperboloidFun p₁ := by
    rw [toHyperboloidFun_actFun g.inv (hz_pos : (![0, 0, (1 + q) / 2] : Fin 3 → ℝ)
      ∈ upperHalfSpace),
      hhyp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [← toHyperboloidFun_actFun g.inv (by change (0 : ℝ) < 1; norm_num :
          (![0, 0, 1] : Fin 3 → ℝ) ∈ upperHalfSpace), hgi0,
      ← toHyperboloidFun_actFun g.inv (hq0 : (![0, 0, q] : Fin 3 → ℝ) ∈ upperHalfSpace), hgi1]
  have hv0 : 0 < toHyperboloidFun p₀ 0 := (toHyperboloidFun_mem hp₀).2
  have hv1 : 0 < toHyperboloidFun p₁ 0 := (toHyperboloidFun_mem hp₁).2
  have hvm : 0 < toHyperboloidFun p_mid 0 := (toHyperboloidFun_mem hmid_uhs).2
  let a : ℝ := c₀ * toHyperboloidFun p₀ 0 / toHyperboloidFun p_mid 0
  let b : ℝ := c₁ * toHyperboloidFun p₁ 0 / toHyperboloidFun p_mid 0
  have ha : 0 < a := div_pos (mul_pos hc₀ hv0) hvm
  have hb : 0 < b := div_pos (mul_pos hc₁ hv1) hvm
  have hab : a + b = 1 := by
    have hm0 := congrFun hhyp_mid 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm0
    dsimp only [a, b]
    rw [← add_div, ← hm0, div_self (ne_of_gt hvm)]
  have hklein : toKleinFun p_mid = a • toKleinFun p₀ + b • toKleinFun p₁ := by
    ext m
    rw [toKleinFun_eq_div_toHyperboloidFun hmid_uhs m]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b,
      toKleinFun_eq_div_toHyperboloidFun hp₀ m, toKleinFun_eq_div_toHyperboloidFun hp₁ m]
    have hmm := congrFun hhyp_mid m.succ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmm
    rw [hmm]
    field_simp [ne_of_gt hv0, ne_of_gt hv1, ne_of_gt hvm]
  exact ⟨hmid_uhs, ⟨c₀, c₁, hc₀, hc₁, hhyp_mid⟩, ⟨a, b, ha, hb, hab, hklein⟩⟩

private lemma convex_det3_ge (ν dir w₀ : Fin 3 → ℝ) :
    Convex ℝ {x : Fin 3 → ℝ | 0 ≤ det3 ν dir (x - w₀)} := fun x hx y hy t₁ t₂ ht₁ ht₂ ht12 => by
  have hx' : 0 ≤ det3 ν dir (x - w₀) := hx
  have hy' : 0 ≤ det3 ν dir (y - w₀) := hy
  change 0 ≤ det3 ν dir (t₁ • x + t₂ • y - w₀)
  have heq : t₁ • x + t₂ • y - w₀ = t₁ • (x - w₀) + t₂ • (y - w₀) := by
    ext d; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination w₀ d * ht12
  rw [heq]
  have hlin : det3 ν dir (t₁ • (x - w₀) + t₂ • (y - w₀)) =
      t₁ * det3 ν dir (x - w₀) + t₂ * det3 ν dir (y - w₀) := by
    simp only [det3_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hlin]
  exact add_nonneg (mul_nonneg ht₁ hx') (mul_nonneg ht₂ hy')

private lemma convex_det3_le (ν dir w₀ : Fin 3 → ℝ) :
    Convex ℝ {x : Fin 3 → ℝ | det3 ν dir (x - w₀) ≤ 0} := fun x hx y hy t₁ t₂ ht₁ ht₂ ht12 => by
  have hx' : det3 ν dir (x - w₀) ≤ 0 := hx
  have hy' : det3 ν dir (y - w₀) ≤ 0 := hy
  change det3 ν dir (t₁ • x + t₂ • y - w₀) ≤ 0
  have heq : t₁ • x + t₂ • y - w₀ = t₁ • (x - w₀) + t₂ • (y - w₀) := by
    ext d; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination w₀ d * ht12
  rw [heq]
  have hlin : det3 ν dir (t₁ • (x - w₀) + t₂ • (y - w₀)) =
      t₁ * det3 ν dir (x - w₀) + t₂ * det3 ν dir (y - w₀) := by
    simp only [det3_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hlin]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht₁ hx') (mul_nonpos_of_nonneg_of_nonpos ht₂ hy')

private lemma kleinAff_finset_sum_fin4 (H : HyperbolicPlane) (c : Fin 4 → ℝ)
    (hc_sum : ∑ m : Fin 4, c m = 1) (u : Fin 4 → Fin 3 → ℝ) :
    kleinAff H (∑ m : Fin 4, c m • u m) = ∑ m : Fin 4, c m * kleinAff H (u m) := by
  simp only [Fin.sum_univ_four] at hc_sum ⊢
  simp only [kleinAff, kleinLin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination H.normal 0 * hc_sum

private lemma faceVert_injective (P : HyperbolicConvexPolyhedron) (f : P.FaceIdx) :
    Function.Injective (P.faceVert f) := by
  have hm3 := P.faceCard_ge_three f
  have hne_lt (x y : Fin (P.faceCard f)) (hxy : x < y) : P.faceVert f x ≠ P.faceVert f y := by
    intro heq
    by_cases hy : y.1 + 1 < P.faceCard f
    · have h := P.face_strictly_convex f x y ⟨y.1 + 1, hy⟩ hxy (by change y.1 < y.1 + 1; omega)
      rw [heq, sub_self] at h; simp [det3_eq] at h
    · by_cases hx0 : 0 < x.1
      · have h := P.face_strictly_convex f ⟨0, by omega⟩ x y (by change 0 < x.1; omega) hxy
        rw [heq, det3_self_right] at h; exact lt_irrefl 0 h
      · have h := P.face_strictly_convex f x ⟨1, by omega⟩ y (by change x.1 < 1; omega)
          (by change 1 < y.1; omega)
        rw [heq, sub_self] at h; simp [det3_eq] at h
  intro x y hxy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (hne_lt x y h)
  · exact h
  · exact absurd hxy.symm (hne_lt y x h)

/-- Если середина `p_mid` ребра `e = {u, v}` тетраэдра `k₀` лежит в тетраэдре `k` конусной
триангуляции, то обе вершины `u, v` являются вершинами тетраэдра `k`. -/
lemma coneTetra_has_edge_of_mem_mid (P : HyperbolicConvexPolyhedron) (v₀ : P.VertIdx)
    {k₀ k : ConeIdx P v₀} {u v : P.VertIdx} (huv : u ≠ v)
    (hu₀ : ∃ m : Fin 4, coneTetraVerts P v₀ k₀ m = u)
    (hv₀ : ∃ m : Fin 4, coneTetraVerts P v₀ k₀ m = v)
    {p_mid : Fin 3 → ℝ} (_hmid_uhs : p_mid ∈ upperHalfSpace)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hmid_klein : toKleinFun p_mid = a • toKleinFun (P.vert u) + b • toKleinFun (P.vert v))
    (hmem : p_mid ∈ tetraSet (coneTetra P v₀ k)) :
    (∃ m : Fin 4, coneTetraVerts P v₀ k m = u) ∧ (∃ m : Fin 4, coneTetraVerts P v₀ k m = v) := by
  have hTk := coneTetra_mem_tetraSpace P v₀ k
  have hmid_hull : toKleinFun p_mid ∈
      convexHull ℝ (Set.range (fun m : Fin 4 => toKleinFun (coneTetra P v₀ k m))) := by
    rw [← toKleinFun_image_tetraSet hTk]
    exact ⟨p_mid, hmem, rfl⟩
  rcases mem_convexHull_range_iff_exists_weights _ _ hmid_hull with ⟨c, hc_nn, hc_sum, hc_eq⟩
  have htri_vert_mem (f : oppFaces P v₀) (r : Fin (P.faceCard f.1 - 2))
      (s : Fin (P.faceCard f.1))
      (hs : toKleinFun (P.vert (P.faceVert f.1 s)) ∈ convexHull ℝ
        ({toKleinFun (P.vert (P.faceVert f.1 ⟨0, by have := P.faceCard_ge_three f.1; omega⟩)),
          toKleinFun (P.vert (P.faceVert f.1
            ⟨r.1 + 1, by have := P.faceCard_ge_three f.1; omega⟩)),
          toKleinFun (P.vert (P.faceVert f.1
            ⟨r.1 + 2, by have := P.faceCard_ge_three f.1; omega⟩))} : Set (Fin 3 → ℝ))) :
      s.1 = 0 ∨ s.1 = r.1 + 1 ∨ s.1 = r.1 + 2 := by
    have hm3 : 3 ≤ P.faceCard f.1 := P.faceCard_ge_three f.1
    have hr_lt : r.1 < P.faceCard f.1 - 2 := r.2
    have hs_lt : s.1 < P.faceCard f.1 := s.2
    let ν := kleinPlaneNormal (P.plane f.1)
    let w (j : Fin (P.faceCard f.1)) := toKleinFun (P.vert (P.faceVert f.1 j))
    let w₀ := w ⟨0, by omega⟩
    let w₁ := w ⟨r.1 + 1, by omega⟩
    let w₂ := w ⟨r.1 + 2, by omega⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hs0, hs1, hs2⟩
    by_cases hlt : s.1 < r.1 + 1
    · have hD_neg : det3 ν (w₁ - w₀) (w s - w₀) < 0 := by
        have hpos := P.face_strictly_convex f.1 ⟨0, by omega⟩ s ⟨r.1 + 1, by omega⟩
          (by change 0 < s.1; omega) (by change s.1 < r.1 + 1; omega)
        have hswap : det3 ν (w₁ - w₀) (w s - w₀) = -det3 ν (w s - w₀) (w₁ - w₀) := by
          simp only [det3_eq]; ring
        linarith
      have hge : 0 ≤ det3 ν (w₁ - w₀) (w s - w₀) :=
        convexHull_min (by
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          · change 0 ≤ det3 ν (w₁ - w₀) (w₀ - w₀); rw [sub_self]; simp [det3_eq]
          · change 0 ≤ det3 ν (w₁ - w₀) (w₁ - w₀); rw [det3_self_right]
          · exact le_of_lt (P.face_strictly_convex f.1 ⟨0, by omega⟩ ⟨r.1 + 1, by omega⟩
              ⟨r.1 + 2, by omega⟩ (by change 0 < r.1 + 1; omega)
              (by change r.1 + 1 < r.1 + 2; omega)))
          (convex_det3_ge ν (w₁ - w₀) w₀) hs
      linarith
    · have hgt : r.1 + 2 < s.1 := by omega
      have hD_pos : 0 < det3 ν (w₂ - w₀) (w s - w₀) :=
        P.face_strictly_convex f.1 ⟨0, by omega⟩ ⟨r.1 + 2, by omega⟩ s
          (by change 0 < r.1 + 2; omega) (by change r.1 + 2 < s.1; omega)
      have hle : det3 ν (w₂ - w₀) (w s - w₀) ≤ 0 :=
        convexHull_min (by
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          · change det3 ν (w₂ - w₀) (w₀ - w₀) ≤ 0; rw [sub_self]; simp [det3_eq]
          · have hpos := P.face_strictly_convex f.1 ⟨0, by omega⟩ ⟨r.1 + 1, by omega⟩
              ⟨r.1 + 2, by omega⟩ (by change 0 < r.1 + 1; omega)
              (by change r.1 + 1 < r.1 + 2; omega)
            have hswap : det3 ν (w₂ - w₀) (w₁ - w₀) = -det3 ν (w₁ - w₀) (w₂ - w₀) := by
              simp only [det3_eq]; ring
            change det3 ν (w₂ - w₀) (w₁ - w₀) ≤ 0; linarith
          · change det3 ν (w₂ - w₀) (w₂ - w₀) ≤ 0; rw [det3_self_right])
          (convex_det3_le ν (w₂ - w₀) w₀) hs
      linarith
  have hcase_v0 (w_v : P.VertIdx) (hw_ne : w_v ≠ v₀)
      (hw_k0 : ∃ m : Fin 4, coneTetraVerts P v₀ k₀ m = w_v)
      {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht12 : t₁ + t₂ = 1)
      (hmid_eq : toKleinFun p_mid = t₁ • toKleinFun (P.vert v₀) + t₂ • toKleinFun (P.vert w_v)) :
      ∃ m : Fin 4, coneTetraVerts P v₀ k m = w_v := by
    have hw_on_f0 : kleinAff (P.plane k₀.1.1) (toKleinFun (P.vert w_v)) = 0 := by
      rcases hw_k0 with ⟨m, hm⟩
      fin_cases m
      · exact absurd hm.symm hw_ne
      · rw [← hm]; exact (minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs _)).mp
          ((P.vert_on_face_iff k₀.1.1 _).mpr ⟨⟨0, by have := P.faceCard_ge_three k₀.1.1; omega⟩,
            rfl⟩)
      · rw [← hm]; exact (minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs _)).mp
          ((P.vert_on_face_iff k₀.1.1 _).mpr
            ⟨⟨k₀.2.1 + 1, by have := P.faceCard_ge_three k₀.1.1; omega⟩, rfl⟩)
      · rw [← hm]; exact (minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs _)).mp
          ((P.vert_on_face_iff k₀.1.1 _).mpr
            ⟨⟨k₀.2.1 + 2, by have := P.faceCard_ge_three k₀.1.1; omega⟩, rfl⟩)
    have hc0_lt1 : c 0 < 1 := by
      by_contra hge
      have hc0_eq : c 0 = 1 := by
        have hsum4 : c 0 + c 1 + c 2 + c 3 = 1 := by
          rw [← Fin.sum_univ_four]; exact hc_sum
        linarith [hc_nn 1, hc_nn 2, hc_nn 3]
      have hsum4 : c 0 + c 1 + c 2 + c 3 = 1 := by rw [← Fin.sum_univ_four]; exact hc_sum
      have hc1 : c 1 = 0 := by linarith [hc_nn 1, hc_nn 2, hc_nn 3]
      have hc2 : c 2 = 0 := by linarith [hc_nn 1, hc_nn 2, hc_nn 3]
      have hc3 : c 3 = 0 := by linarith [hc_nn 1, hc_nn 2, hc_nn 3]
      rw [Fin.sum_univ_four, hc0_eq, hc1, hc2, hc3] at hc_eq
      simp only [one_smul, zero_smul, add_zero] at hc_eq
      have hEq : toKleinFun (P.vert v₀) = t₁ • toKleinFun (P.vert v₀)
        + t₂ • toKleinFun (P.vert w_v) := by
        simpa [coneTetra, coneTetraVerts, hmid_eq] using hc_eq
      have hvw : toKleinFun (P.vert w_v) = toKleinFun (P.vert v₀) := by
        ext i; have hi := congrFun hEq i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
        have : t₂ * (toKleinFun (P.vert w_v) i - toKleinFun (P.vert v₀) i) = 0 := by
          linear_combination -hi - toKleinFun (P.vert v₀) i * ht12
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (ne_of_gt ht₂))
      have hvw' : P.vert w_v = P.vert v₀ := by
        have h1 := congrArg Subtype.val (ofKlein_toKlein ⟨P.vert w_v, P.vert_mem_uhs w_v⟩)
        have h2 := congrArg Subtype.val (ofKlein_toKlein ⟨P.vert v₀, P.vert_mem_uhs v₀⟩)
        change ofKleinFun (toKleinFun (P.vert w_v)) = P.vert w_v at h1
        change ofKleinFun (toKleinFun (P.vert v₀)) = P.vert v₀ at h2
        rw [← h1, hvw, h2]
      exact hw_ne (P.vert_injective hvw')
    have h1mc0 : 0 < 1 - c 0 := sub_pos.mpr hc0_lt1
    let y : Fin 3 → ℝ := (1 - c 0)⁻¹ •
      (c 1 • toKleinFun (coneTetra P v₀ k 1) + c 2 • toKleinFun (coneTetra P v₀ k 2) +
        c 3 • toKleinFun (coneTetra P v₀ k 3))
    have hsum123 : c 1 + c 2 + c 3 = 1 - c 0 := by
      have h4 : c 0 + c 1 + c 2 + c 3 = 1 := by rw [← Fin.sum_univ_four]; exact hc_sum
      linarith
    have hy_tri : y ∈ convexHull ℝ
        ({toKleinFun (coneTetra P v₀ k 1), toKleinFun (coneTetra P v₀ k 2),
          toKleinFun (coneTetra P v₀ k 3)} : Set (Fin 3 → ℝ)) := by
      let S3 : Set (Fin 3 → ℝ) := {toKleinFun (coneTetra P v₀ k 1),
        toKleinFun (coneTetra P v₀ k 2), toKleinFun (coneTetra P v₀ k 3)}
      have hval : (∑ i : Fin 3,
          (![(1 - c 0)⁻¹ * c 1, (1 - c 0)⁻¹ * c 2, (1 - c 0)⁻¹ * c 3] : Fin 3 → ℝ) i •
          ![toKleinFun (coneTetra P v₀ k 1), toKleinFun (coneTetra P v₀ k 2),
            toKleinFun (coneTetra P v₀ k 3)] i) = y := by
        rw [Fin.sum_univ_three]; ext d
        simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [← hval]
      refine (convex_convexHull ℝ S3).sum_mem (fun i _ => ?_) ?_ (fun i _ => ?_)
      · fin_cases i
        · exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1mc0)) (hc_nn 1)
        · exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1mc0)) (hc_nn 2)
        · exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1mc0)) (hc_nn 3)
      · rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [ne_of_gt h1mc0]; linarith
      · fin_cases i <;> exact subset_convexHull ℝ S3 (by simp [S3])
    have hy_car : y ∈ P.kleinCarrier := by
      refine convexHull_min ?_ P.convex_kleinCarrier hy_tri
      intro x hx; rcases hx with rfl | rfl | rfl <;> exact ⟨_, P.vert_mem_carrier _, rfl⟩
    have hy_on_fk : kleinAff (P.plane k.1.1) y = 0 := by
      have hconv : Convex ℝ {x : Fin 3 → ℝ | kleinAff (P.plane k.1.1) x = 0} :=
        fun x hx y' hy' s t _ _ hst => by
          change kleinAff (P.plane k.1.1) (s • x + t • y') = 0
          rw [kleinAff_convexCombo _ hst, hx, hy']; ring
      refine convexHull_min ?_ hconv hy_tri
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact (minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs _)).mp
          ((P.vert_on_face_iff k.1.1 _).mpr ⟨⟨0, by have := P.faceCard_ge_three k.1.1; omega⟩, rfl⟩)
      · exact (minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs _)).mp
          ((P.vert_on_face_iff k.1.1 _).mpr
            ⟨⟨k.2.1 + 1, by have := P.faceCard_ge_three k.1.1; omega⟩, rfl⟩)
      · exact (minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs _)).mp
          ((P.vert_on_face_iff k.1.1 _).mpr
            ⟨⟨k.2.1 + 2, by have := P.faceCard_ge_three k.1.1; omega⟩, rfl⟩)
    have hmid_y : toKleinFun p_mid = c 0 • toKleinFun (P.vert v₀) + (1 - c 0) • y := by
      rw [← hc_eq, Fin.sum_univ_four]
      ext d
      simp only [y, coneTetra, coneTetraVerts, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]
      field_simp [ne_of_gt h1mc0]; ring
    have hc0_le : c 0 ≤ t₁ := by
      have h1 := congrArg (kleinAff (P.plane k₀.1.1)) hmid_eq
      have h2 := congrArg (kleinAff (P.plane k₀.1.1)) hmid_y
      rw [kleinAff_convexCombo _ ht12, hw_on_f0, mul_zero, add_zero] at h1
      rw [kleinAff_convexCombo _ (by ring)] at h2
      have hy_le : kleinAff (P.plane k₀.1.1) y ≤ 0 :=
        ((P.mem_kleinCarrier_iff y).mp hy_car).2 k₀.1.1
      have ha0 : kleinAff (P.plane k₀.1.1) (toKleinFun (P.vert v₀)) < 0 :=
        kleinAff_oppFace_v0_neg P v₀ k₀.1
      nlinarith
    have hc0_ge : t₁ ≤ c 0 := by
      have h1 := congrArg (kleinAff (P.plane k.1.1)) hmid_eq
      have h2 := congrArg (kleinAff (P.plane k.1.1)) hmid_y
      rw [kleinAff_convexCombo _ ht12] at h1
      rw [kleinAff_convexCombo _ (by ring), hy_on_fk, mul_zero, add_zero] at h2
      have hw_le : kleinAff (P.plane k.1.1) (toKleinFun (P.vert w_v)) ≤ 0 :=
        ((P.mem_kleinCarrier_iff _).mp ⟨_, P.vert_mem_carrier _, rfl⟩).2 k.1.1
      have haf : kleinAff (P.plane k.1.1) (toKleinFun (P.vert v₀)) < 0 :=
        kleinAff_oppFace_v0_neg P v₀ k.1
      nlinarith
    have hc0_eq : c 0 = t₁ := le_antisymm hc0_le hc0_ge
    have hy_eq_w : y = toKleinFun (P.vert w_v) := by
      have h12 : c 0 • toKleinFun (P.vert v₀) + (1 - c 0) • y =
          t₁ • toKleinFun (P.vert v₀) + t₂ • toKleinFun (P.vert w_v) := hmid_y.symm.trans hmid_eq
      have h1mt1 : 1 - t₁ = t₂ := by linarith
      rw [hc0_eq, h1mt1] at h12
      ext d; have hd := congrFun h12 d
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd
      have hmul : t₂ * (y d - toKleinFun (P.vert w_v) d) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt ht₂))
    rw [hy_eq_w] at hy_on_fk hy_tri
    rcases (P.vert_on_face_iff k.1.1 w_v).mp
      ((minkowskiInner_eq_zero_iff_klein (P.plane k.1.1) (P.vert_mem_uhs w_v)).mpr hy_on_fk) with
      ⟨s, hs⟩
    have htri' := htri_vert_mem k.1 k.2 s (by rwa [hs])
    rcases htri' with h0 | h1 | h2
    · refine ⟨1, ?_⟩
      change P.faceVert k.1.1 ⟨0, _⟩ = w_v
      rw [← hs]; congr 1; exact Fin.ext h0.symm
    · refine ⟨2, ?_⟩
      change P.faceVert k.1.1 ⟨k.2.1 + 1, _⟩ = w_v
      rw [← hs]; congr 1; exact Fin.ext h1.symm
    · refine ⟨3, ?_⟩
      change P.faceVert k.1.1 ⟨k.2.1 + 2, _⟩ = w_v
      rw [← hs]; congr 1; exact Fin.ext h2.symm
  by_cases hu_v0 : u = v₀
  · subst hu_v0
    exact ⟨⟨0, rfl⟩, hcase_v0 v huv.symm hv₀ ha hb hab hmid_klein⟩
  · by_cases hv_v0 : v = v₀
    · subst hv_v0
      exact ⟨hcase_v0 u huv hu₀ hb ha (by linarith) (by rw [hmid_klein, add_comm]), ⟨0, rfl⟩⟩
    · have hon0 (w_v : P.VertIdx) (hw_ne : w_v ≠ v₀)
          (hw_k0 : ∃ m : Fin 4, coneTetraVerts P v₀ k₀ m = w_v) :
          kleinAff (P.plane k₀.1.1) (toKleinFun (P.vert w_v)) = 0 := by
        rcases hw_k0 with ⟨m, hm⟩
        fin_cases m
        · exact absurd hm.symm hw_ne
        · rw [← hm]; exact (minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs _)).mp
            ((P.vert_on_face_iff k₀.1.1 _).mpr ⟨⟨0, by have := P.faceCard_ge_three k₀.1.1; omega⟩,
              rfl⟩)
        · rw [← hm]; exact (minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs _)).mp
            ((P.vert_on_face_iff k₀.1.1 _).mpr
              ⟨⟨k₀.2.1 + 1, by have := P.faceCard_ge_three k₀.1.1; omega⟩, rfl⟩)
        · rw [← hm]; exact (minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs _)).mp
            ((P.vert_on_face_iff k₀.1.1 _).mpr
              ⟨⟨k₀.2.1 + 2, by have := P.faceCard_ge_three k₀.1.1; omega⟩, rfl⟩)
      have hu_f0 : kleinAff (P.plane k₀.1.1) (toKleinFun (P.vert u)) = 0 := hon0 u hu_v0 hu₀
      have hv_f0 : kleinAff (P.plane k₀.1.1) (toKleinFun (P.vert v)) = 0 := hon0 v hv_v0 hv₀
      have hmid_f0 : kleinAff (P.plane k₀.1.1) (toKleinFun p_mid) = 0 := by
        rw [hmid_klein, kleinAff_convexCombo _ hab, hu_f0, hv_f0]; ring
      have hc0_zero : c 0 = 0 := by
        have hka : kleinAff (P.plane k₀.1.1) (toKleinFun p_mid) =
            ∑ m : Fin 4, c m * kleinAff (P.plane k₀.1.1) (toKleinFun (coneTetra P v₀ k m)) := by
          rw [← hc_eq]
          exact kleinAff_finset_sum_fin4 (P.plane k₀.1.1) c hc_sum _
        rw [hmid_f0, Fin.sum_univ_four] at hka
        have h0_neg : kleinAff (P.plane k₀.1.1) (toKleinFun (coneTetra P v₀ k 0)) < 0 :=
          kleinAff_oppFace_v0_neg P v₀ k₀.1
        have hle (m : Fin 4) : kleinAff (P.plane k₀.1.1) (toKleinFun (coneTetra P v₀ k m)) ≤ 0 :=
          ((P.mem_kleinCarrier_iff _).mp ⟨_, P.vert_mem_carrier _, rfl⟩).2 k₀.1.1
        nlinarith [hc_nn 0, hc_nn 1, hc_nn 2, hc_nn 3, hle 1, hle 2, hle 3]
      have hmid_tri : toKleinFun p_mid ∈ convexHull ℝ
          ({toKleinFun (coneTetra P v₀ k 1), toKleinFun (coneTetra P v₀ k 2),
            toKleinFun (coneTetra P v₀ k 3)} : Set (Fin 3 → ℝ)) := by
        let S3 : Set (Fin 3 → ℝ) := {toKleinFun (coneTetra P v₀ k 1),
          toKleinFun (coneTetra P v₀ k 2), toKleinFun (coneTetra P v₀ k 3)}
        have hval : (∑ i : Fin 3, (![c 1, c 2, c 3] : Fin 3 → ℝ) i •
            ![toKleinFun (coneTetra P v₀ k 1), toKleinFun (coneTetra P v₀ k 2),
              toKleinFun (coneTetra P v₀ k 3)] i) = toKleinFun p_mid := by
          rw [← hc_eq, Fin.sum_univ_four, Fin.sum_univ_three, hc0_zero, zero_smul, zero_add]
          simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_assoc]
        rw [← hval]
        refine (convex_convexHull ℝ S3).sum_mem (fun i _ => ?_) ?_ (fun i _ => ?_)
        · fin_cases i <;> [exact hc_nn 1; exact hc_nn 2; exact hc_nn 3]
        · rw [Fin.sum_univ_three]
          have h4 : c 0 + c 1 + c 2 + c 3 = 1 := by rw [← Fin.sum_univ_four]; exact hc_sum
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
        · fin_cases i <;> exact subset_convexHull ℝ S3 (by simp [S3])
      have hmid_fk : kleinAff (P.plane k.1.1) (toKleinFun p_mid) = 0 := by
        have hconv : Convex ℝ {x : Fin 3 → ℝ | kleinAff (P.plane k.1.1) x = 0} :=
          fun x hx y' hy' s t _ _ hst => by
            change kleinAff (P.plane k.1.1) (s • x + t • y') = 0
            rw [kleinAff_convexCombo _ hst, hx, hy']; ring
        refine convexHull_min ?_ hconv hmid_tri
        intro x hx; rcases hx with rfl | rfl | rfl
        · exact (minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs _)).mp
            ((P.vert_on_face_iff k.1.1 _).mpr ⟨⟨0, by have := P.faceCard_ge_three k.1.1; omega⟩,
              rfl⟩)
        · exact (minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs _)).mp
            ((P.vert_on_face_iff k.1.1 _).mpr
              ⟨⟨k.2.1 + 1, by have := P.faceCard_ge_three k.1.1; omega⟩, rfl⟩)
        · exact (minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs _)).mp
            ((P.vert_on_face_iff k.1.1 _).mpr
              ⟨⟨k.2.1 + 2, by have := P.faceCard_ge_three k.1.1; omega⟩, rfl⟩)
      have huv_fk : kleinAff (P.plane k.1.1) (toKleinFun (P.vert u)) = 0 ∧
          kleinAff (P.plane k.1.1) (toKleinFun (P.vert v)) = 0 := by
        rw [hmid_klein, kleinAff_convexCombo _ hab] at hmid_fk
        have hu_le : kleinAff (P.plane k.1.1) (toKleinFun (P.vert u)) ≤ 0 :=
          ((P.mem_kleinCarrier_iff _).mp ⟨_, P.vert_mem_carrier _, rfl⟩).2 k.1.1
        have hv_le : kleinAff (P.plane k.1.1) (toKleinFun (P.vert v)) ≤ 0 :=
          ((P.mem_kleinCarrier_iff _).mp ⟨_, P.vert_mem_carrier _, rfl⟩).2 k.1.1
        exact ⟨by nlinarith, by nlinarith⟩
      rcases (P.vert_on_face_iff k.1.1 u).mp
        ((minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs u)).mpr huv_fk.1) with ⟨iu, hiu⟩
      rcases (P.vert_on_face_iff k.1.1 v).mp
        ((minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs v)).mpr huv_fk.2) with ⟨iv, hiv⟩
      have hiuv : iu ≠ iv := fun h => huv (by rw [← hiu, ← hiv, h])
      have hm3 : 3 ≤ P.faceCard k.1.1 := P.faceCard_ge_three k.1.1
      have hk2_lt : k.2.1 < P.faceCard k.1.1 - 2 := k.2.2
      let ν := kleinPlaneNormal (P.plane k.1.1)
      let w (j : Fin (P.faceCard k.1.1)) := toKleinFun (P.vert (P.faceVert k.1.1 j))
      let w₀ := w ⟨0, by omega⟩
      let w₁ := w ⟨k.2.1 + 1, by omega⟩
      let w₂ := w ⟨k.2.1 + 2, by omega⟩
      have hD_mid_ge : 0 ≤ det3 ν (w₁ - w₀) (toKleinFun p_mid - w₀) :=
        convexHull_min (by
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          · change 0 ≤ det3 ν (w₁ - w₀) (w₀ - w₀); rw [sub_self]; simp [det3_eq]
          · change 0 ≤ det3 ν (w₁ - w₀) (w₁ - w₀); rw [det3_self_right]
          · exact le_of_lt (P.face_strictly_convex k.1.1 ⟨0, by omega⟩ ⟨k.2.1 + 1, by omega⟩
              ⟨k.2.1 + 2, by omega⟩ (by change 0 < k.2.1 + 1; omega)
              (by change k.2.1 + 1 < k.2.1 + 2; omega)))
          (convex_det3_ge ν (w₁ - w₀) w₀) hmid_tri
      have hD_mid_le : det3 ν (w₂ - w₀) (toKleinFun p_mid - w₀) ≤ 0 :=
        convexHull_min (by
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          · change det3 ν (w₂ - w₀) (w₀ - w₀) ≤ 0; rw [sub_self]; simp [det3_eq]
          · have hpos := P.face_strictly_convex k.1.1 ⟨0, by omega⟩ ⟨k.2.1 + 1, by omega⟩
              ⟨k.2.1 + 2, by omega⟩ (by change 0 < k.2.1 + 1; omega)
              (by change k.2.1 + 1 < k.2.1 + 2; omega)
            have hswap : det3 ν (w₂ - w₀) (w₁ - w₀) = -det3 ν (w₁ - w₀) (w₂ - w₀) := by
              simp only [det3_eq]; ring
            change det3 ν (w₂ - w₀) (w₁ - w₀) ≤ 0; linarith
          · change det3 ν (w₂ - w₀) (w₂ - w₀) ≤ 0; rw [det3_self_right])
          (convex_det3_le ν (w₂ - w₀) w₀) hmid_tri
      have hD_lin (dir : Fin 3 → ℝ) :
          det3 ν dir (toKleinFun p_mid - w₀) =
            a * det3 ν dir (w iu - w₀) + b * det3 ν dir (w iv - w₀) := by
        have hwu : w iu = toKleinFun (P.vert u) := by simp [w, hiu]
        have hwv : w iv = toKleinFun (P.vert v) := by simp [w, hiv]
        have hsub : toKleinFun p_mid - w₀ = a • (w iu - w₀) + b • (w iv - w₀) := by
          rw [hmid_klein, hwu, hwv]
          ext d; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination w₀ d * hab
        rw [hsub]; simp only [det3_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have h_ind_mem (i : Fin (P.faceCard k.1.1))
          (hi : i.1 = 0 ∨ i.1 = k.2.1 + 1 ∨ i.1 = k.2.1 + 2) :
          ∃ idx : Fin 4, coneTetraVerts P v₀ k idx = P.faceVert k.1.1 i := by
        rcases hi with h0 | h1 | h2
        · exact ⟨1, by change P.faceVert k.1.1 ⟨0, _⟩ = _; congr 1; exact Fin.ext h0.symm⟩
        · exact ⟨2, by change P.faceVert k.1.1 ⟨k.2.1 + 1, _⟩ = _; congr 1; exact Fin.ext h1.symm⟩
        · exact ⟨3, by change P.faceVert k.1.1 ⟨k.2.1 + 2, _⟩ = _; congr 1; exact Fin.ext h2.symm⟩
      have hcheck_pair (i j : Fin (P.faceCard k.1.1)) (hij : i < j)
          (hadj : j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 + 1 = P.faceCard k.1.1) ∨ i.1 = 0)
          (hD1_comb : 0 ≤ a * det3 ν (w₁ - w₀) (w iu - w₀) + b * det3 ν (w₁ - w₀) (w iv - w₀))
          (hD2_comb : a * det3 ν (w₂ - w₀) (w iu - w₀) + b * det3 ν (w₂ - w₀) (w iv - w₀) ≤ 0)
          (hpair_eq : (iu = i ∧ iv = j) ∨ (iu = j ∧ iv = i)) :
          (i.1 = 0 ∨ i.1 = k.2.1 + 1 ∨ i.1 = k.2.1 + 2) ∧
          (j.1 = 0 ∨ j.1 = k.2.1 + 1 ∨ j.1 = k.2.1 + 2) := by
        have hlt1_neg (s : Fin (P.faceCard k.1.1)) (hs0 : 0 < s.1) (hs1 : s.1 < k.2.1 + 1) :
            det3 ν (w₁ - w₀) (w s - w₀) < 0 := by
          have hpos := P.face_strictly_convex k.1.1 ⟨0, by omega⟩ s ⟨k.2.1 + 1, by omega⟩
            (by change 0 < s.1; omega) (by change s.1 < k.2.1 + 1; omega)
          have hswap : det3 ν (w₁ - w₀) (w s - w₀) = -det3 ν (w s - w₀) (w₁ - w₀) := by
            simp only [det3_eq]; ring
          linarith
        have hgt2_pos (s : Fin (P.faceCard k.1.1)) (hs2 : k.2.1 + 2 < s.1) :
            0 < det3 ν (w₂ - w₀) (w s - w₀) :=
          P.face_strictly_convex k.1.1 ⟨0, by omega⟩ ⟨k.2.1 + 2, by omega⟩ s
            (by change 0 < k.2.1 + 2; omega) (by change k.2.1 + 2 < s.1; omega)
        have hD1_ij : ¬ (det3 ν (w₁ - w₀) (w i - w₀) < 0 ∧ det3 ν (w₁ - w₀) (w j - w₀) ≤ 0) := by
          rintro ⟨hi_n, hj_n⟩
          rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h1 := mul_neg_of_pos_of_neg ha hi_n
            have h2 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb) hj_n
            linarith
          · have h1 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha) hj_n
            have h2 := mul_neg_of_pos_of_neg hb hi_n
            linarith
        have hD1_ji : ¬ (det3 ν (w₁ - w₀) (w i - w₀) ≤ 0 ∧ det3 ν (w₁ - w₀) (w j - w₀) < 0) := by
          rintro ⟨hi_n, hj_n⟩
          rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h1 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha) hi_n
            have h2 := mul_neg_of_pos_of_neg hb hj_n
            linarith
          · have h1 := mul_neg_of_pos_of_neg ha hj_n
            have h2 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb) hi_n
            linarith
        have hD2_ij : ¬ (0 ≤ det3 ν (w₂ - w₀) (w i - w₀) ∧ 0 < det3 ν (w₂ - w₀) (w j - w₀)) := by
          rintro ⟨hi_p, hj_p⟩
          rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h1 := mul_nonneg (le_of_lt ha) hi_p
            have h2 := mul_pos hb hj_p
            linarith
          · have h1 := mul_pos ha hj_p
            have h2 := mul_nonneg (le_of_lt hb) hi_p
            linarith
        have hD1_0 : det3 ν (w₁ - w₀) (w ⟨0, by omega⟩ - w₀) = 0 := by
          change det3 ν (w₁ - w₀) (w₀ - w₀) = 0; rw [sub_self]; simp [det3_eq]
        have hD2_0 : det3 ν (w₂ - w₀) (w ⟨0, by omega⟩ - w₀) = 0 := by
          change det3 ν (w₂ - w₀) (w₀ - w₀) = 0; rw [sub_self]; simp [det3_eq]
        have hD1_1 : det3 ν (w₁ - w₀) (w ⟨k.2.1 + 1, by omega⟩ - w₀) = 0 :=
          det3_self_right _ _
        have hD2_2 : det3 ν (w₂ - w₀) (w ⟨k.2.1 + 2, by omega⟩ - w₀) = 0 :=
          det3_self_right _ _
        have hij_lt : i.1 < j.1 := hij
        rcases hadj with hj_succ | ⟨hi0, hjlast⟩ | hi0
        · by_cases hi0' : i.1 = 0
          · have hj1 : j.1 = 1 := by omega
            refine ⟨Or.inl hi0', ?_⟩
            by_cases hk0' : k.2.1 = 0
            · exact Or.inr (Or.inl (by omega))
            · exfalso
              apply hD1_ji
              refine ⟨by have : i = ⟨0, by omega⟩ := Fin.ext hi0'; rw [this, hD1_0],
                hlt1_neg j (by omega) (by omega)⟩
          · by_cases hi_lt : i.1 < k.2.1 + 1
            · exfalso
              apply hD1_ij
              refine ⟨hlt1_neg i (by omega) hi_lt, ?_⟩
              by_cases hj_eq : j.1 = k.2.1 + 1
              · have : j = ⟨k.2.1 + 1, by omega⟩ := Fin.ext hj_eq; rw [this, hD1_1]
              · exact le_of_lt (hlt1_neg j (by omega) (by omega))
            · by_cases hi_eq : i.1 = k.2.1 + 1
              · exact ⟨Or.inr (Or.inl hi_eq), Or.inr (Or.inr (by omega))⟩
              · exfalso
                apply hD2_ij
                refine ⟨?_, hgt2_pos j (by omega)⟩
                by_cases hi_eq2 : i.1 = k.2.1 + 2
                · have : i = ⟨k.2.1 + 2, by omega⟩ := Fin.ext hi_eq2; rw [this, hD2_2]
                · exact le_of_lt (hgt2_pos i (by omega))
        · refine ⟨Or.inl hi0, ?_⟩
          by_cases hk_last : k.2.1 + 2 = j.1
          · exact Or.inr (Or.inr hk_last.symm)
          · exfalso
            apply hD2_ij
            refine ⟨by have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hD2_0],
              hgt2_pos j (by omega)⟩
        · refine ⟨Or.inl hi0, ?_⟩
          by_cases hj_lt : j.1 < k.2.1 + 1
          · exfalso
            apply hD1_ji
            refine ⟨by have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hD1_0],
              hlt1_neg j (by omega) hj_lt⟩
          · by_cases hj_gt : k.2.1 + 2 < j.1
            · exfalso
              apply hD2_ij
              refine ⟨by have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hD2_0],
                hgt2_pos j hj_gt⟩
            · omega
      have hD1_c : 0 ≤ a * det3 ν (w₁ - w₀) (w iu - w₀) + b * det3 ν (w₁ - w₀) (w iv - w₀) := by
        rwa [← hD_lin]
      have hD2_c : a * det3 ν (w₂ - w₀) (w iu - w₀) + b * det3 ν (w₂ - w₀) (w iv - w₀) ≤ 0 := by
        rwa [← hD_lin]
      have h_pair_ok :
          (iu.1 = 0 ∨ iu.1 = k.2.1 + 1 ∨ iu.1 = k.2.1 + 2) ∧
          (iv.1 = 0 ∨ iv.1 = k.2.1 + 1 ∨ iv.1 = k.2.1 + 2) := by
        by_cases hff : k.1 = k₀.1
        · have hfk : k₀.1 = k.1 := hff.symm
          have h_in_k0 (s : Fin (P.faceCard k.1.1))
              (hs : ∃ idx : Fin 4, coneTetraVerts P v₀ k₀ idx = P.faceVert k.1.1 s) :
              s.1 = 0 ∨ s.1 = k₀.2.1 + 1 ∨ s.1 = k₀.2.1 + 2 := by
            rcases hs with ⟨idx, hidx⟩
            have hidx' : coneTetraVerts P v₀ ⟨k.1, k₀.2.cast (by rw [hfk])⟩ idx =
                P.faceVert k.1.1 s := by
              rcases k₀ with ⟨f₀, r₀⟩
              dsimp only at hfk; subst hfk; exact hidx
            have hr0_lt : k₀.2.1 < P.faceCard k.1.1 - 2 := by rw [← hfk]; exact k₀.2.2
            have hm4 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by fin_cases idx <;> simp
            rcases hm4 with rfl | rfl | rfl | rfl
            · exact False.elim (k.1.2 ⟨s, hidx'.symm⟩)
            · left
              exact (congrArg Fin.val (faceVert_injective P k.1.1 hidx')).symm
            · right; left
              have hval : P.faceVert k.1.1 ⟨k₀.2.1 + 1, by omega⟩ = P.faceVert k.1.1 s := hidx'
              exact (congrArg Fin.val (faceVert_injective P k.1.1 hval)).symm
            · right; right
              have hval : P.faceVert k.1.1 ⟨k₀.2.1 + 2, by omega⟩ = P.faceVert k.1.1 s := hidx'
              exact (congrArg Fin.val (faceVert_injective P k.1.1 hval)).symm
          have hiu0 := h_in_k0 iu (hiu.symm ▸ hu₀)
          have hiv0 := h_in_k0 iv (hiv.symm ▸ hv₀)
          rcases lt_trichotomy iu iv with hlt | heq | hgt
          · have hlt' : iu.1 < iv.1 := hlt
            have hadj : iv.1 = iu.1 + 1 ∨ (iu.1 = 0 ∧ iv.1 + 1 = P.faceCard k.1.1) ∨ iu.1 = 0 := by
              omega
            exact hcheck_pair iu iv hlt hadj hD1_c hD2_c (Or.inl ⟨rfl, rfl⟩)
          · exact absurd heq hiuv
          · have hgt' : iv.1 < iu.1 := hgt
            have hadj : iu.1 = iv.1 + 1 ∨ (iv.1 = 0 ∧ iu.1 + 1 = P.faceCard k.1.1) ∨ iv.1 = 0 := by
              omega
            have h := hcheck_pair iv iu hgt hadj hD1_c hD2_c (Or.inr ⟨rfl, rfl⟩)
            exact ⟨h.2, h.1⟩
        · have hfne : k.1.1 ≠ k₀.1.1 := fun h => hff (Subtype.ext h)
          have hiu0 : minkowskiInner (P.plane k₀.1.1).normal
              (toHyperboloidFun (P.vert (P.faceVert k.1.1 iu))) = 0 := by
            rw [hiu]; exact (minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs u)).mpr hu_f0
          have hiv0 : minkowskiInner (P.plane k₀.1.1).normal
              (toHyperboloidFun (P.vert (P.faceVert k.1.1 iv))) = 0 := by
            rw [hiv]; exact (minkowskiInner_eq_zero_iff_klein _ (P.vert_mem_uhs v)).mpr hv_f0
          rcases lt_trichotomy iu iv with hlt | heq | hgt
          · have hadj0 := adjacent_on_face_of_mem_other_face P hfne hlt hiu0 hiv0
            have hadj : iv.1 = iu.1 + 1 ∨ (iu.1 = 0 ∧ iv.1 + 1 = P.faceCard k.1.1) ∨ iu.1 = 0 := by
              rcases hadj0 with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
            exact hcheck_pair iu iv hlt hadj hD1_c hD2_c (Or.inl ⟨rfl, rfl⟩)
          · exact absurd heq hiuv
          · have hadj0 := adjacent_on_face_of_mem_other_face P hfne hgt hiv0 hiu0
            have hadj : iu.1 = iv.1 + 1 ∨ (iv.1 = 0 ∧ iu.1 + 1 = P.faceCard k.1.1) ∨ iv.1 = 0 := by
              rcases hadj0 with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
            have h := hcheck_pair iv iu hgt hadj hD1_c hD2_c (Or.inr ⟨rfl, rfl⟩)
            exact ⟨h.2, h.1⟩
      exact ⟨hiu ▸ h_ind_mem iu h_pair_ok.1, hiv ▸ h_ind_mem iv h_pair_ok.2⟩

end HyperbolicSchlafli

end
