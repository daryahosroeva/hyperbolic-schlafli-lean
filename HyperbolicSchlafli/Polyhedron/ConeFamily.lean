/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Polyhedron.EdgeCancellation
public import HyperbolicSchlafli.Polyhedron.ConeAngleSums
public import HyperbolicSchlafli.Polyhedron.ConvexPolyhedron
public import HyperbolicSchlafli.Polyhedron.AbstractComplex
public import HyperbolicSchlafli.Model.HyperboloidModel
public import HyperbolicSchlafli.Polyhedron.ConeCombinatorics
public import HyperbolicSchlafli.Polyhedron.ConeTriangulation
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.Tetrahedron.PartialQ
public import HyperbolicSchlafli.MathlibAux

/-!
# ConeFamily

Smooth combinatorially-constant cone triangulation family `𝒯(t)` along a smooth deformation
of a compact convex hyperbolic polyhedron `P(t)` (Lemmas 3.2.1 and 3.3.2).
-/

@[expose] public section

noncomputable section

open Finset Set MeasureTheory
open scoped Topology

namespace HyperbolicSchlafli

/-! ### Лемма 3.2.1 и Лемма 3.3.2 для гладкого семейства многогранников `P(t)` -/

open Classical in
/-- Lemma 3.2.1 & Lemma 3.3.2: smooth combinatorially-constant cone triangulation family along
`P(t)`.

Леммы 3.2.1 и 3.3.2: сохранение канонической конусной триангуляции вдоль деформации `P(t)`. -/
theorem exists_smooth_cone_triangulation_family (Φ : SmoothPolyhedronFamily)
    (v₀ : Φ.VertIdx) :
    ∃ (F : TriangulatedFamily (fun t =>
        if ht : t ∈ Φ.domain then (Φ.poly t ht).carrier else ∅))
      (eEquiv : {e : F.E // e ∈ F.boundary1Edges} ≃ Φ.EdgeIdx),
      F.domain = Φ.domain ∧
      (∀ e ∈ F.interior3Edges, ∀ s ∈ F.domain, F.angleSum e s = 2 * Real.pi) ∧
      (∀ e ∈ F.face2Edges, ∀ s ∈ F.domain, F.angleSum e s = Real.pi) ∧
      (∀ (e : {e : F.E // e ∈ F.boundary1Edges}), ∀ s ∈ F.domain,
        F.angleSum e.1 s = Φ.angleFun (eEquiv e) s) ∧
      (∀ (K : ℝ), K < 0 → ∀ (e : {e : F.E // e ∈ F.boundary1Edges}), ∀ s ∈ F.domain,
        F.edgeLen K e.1 s = Φ.edgeLenFun K (eEquiv e) s) := by
  classical
  by_cases hdom_ne : Φ.domain.Nonempty
  · rcases hdom_ne with ⟨t₀, ht₀⟩
    have hcard3 (f : Φ.FaceIdx) : 3 ≤ Φ.faceCard f := by
      rw [← Φ.faceCard_eq t₀ ht₀ f]
      exact (Φ.poly t₀ ht₀).faceCard_ge_three _
    let oppFacesΦ : Type :=
      {f : Φ.FaceIdx // ¬ ∃ r : Fin (Φ.faceCard f), Φ.faceVert f r = v₀}
    let ιΦ : Type := Σ f : oppFacesΦ, Fin (Φ.faceCard f.1 - 2)
    let tetraVertsΦ : ιΦ → Fin 4 → Φ.VertIdx := fun k =>
      let f := k.1.1
      let r := k.2
      have hm : 3 ≤ Φ.faceCard f := hcard3 f
      have hr : r.1 < Φ.faceCard f - 2 := k.2.2
      ![v₀, Φ.faceVert f ⟨0, by omega⟩, Φ.faceVert f ⟨r.1 + 1, by omega⟩,
        Φ.faceVert f ⟨r.1 + 2, by omega⟩]
    let isConeEdge (e : Finset Φ.VertIdx) : Prop :=
      ∃ (k : ιΦ) (loc : Fin 4 × Fin 4), loc ∈ tetraEdges ∧
        ({tetraVertsΦ k loc.1, tetraVertsΦ k loc.2} : Finset Φ.VertIdx) = e
    let EΦ : Type := {e : Finset Φ.VertIdx // isConeEdge e}
    -- Комбинаторное отождествление индексации `ιΦ` с `ConeIdx (Φ.poly s hs) v₀s` для любого `s`
    let idxEquiv (s : ℝ) (hs : s ∈ Φ.domain) :
        ιΦ ≃ ConeIdx (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀) :=
      let Ps := Φ.poly s hs
      let v₀s := (Φ.vertEquiv s hs).symm v₀
      let oppEquiv : oppFacesΦ ≃ oppFaces Ps v₀s :=
        { toFun := fun f =>
            ⟨(Φ.faceEquiv s hs).symm f.1, by
              rintro ⟨r, hr⟩
              apply f.2
              refine ⟨r.cast (Φ.faceCard_eq s hs f.1), ?_⟩
              rw [← Φ.faceVert_eq s hs f.1 (r.cast (Φ.faceCard_eq s hs f.1))]
              have hcast : (r.cast (Φ.faceCard_eq s hs f.1)).cast (Φ.faceCard_eq s hs f.1).symm =
                  r := Fin.ext rfl
              rw [hcast, hr, Equiv.apply_symm_apply]⟩
          invFun := fun f' =>
            ⟨Φ.faceEquiv s hs f'.1, by
              rintro ⟨r, hr⟩
              apply f'.2
              have hceq : Ps.faceCard f'.1 = Φ.faceCard (Φ.faceEquiv s hs f'.1) := by
                have h := Φ.faceCard_eq s hs (Φ.faceEquiv s hs f'.1)
                rwa [Equiv.symm_apply_apply] at h
              refine ⟨r.cast hceq.symm, ?_⟩
              have hfv := Φ.faceVert_eq s hs (Φ.faceEquiv s hs f'.1) r
              have hsym := Equiv.symm_apply_apply (Φ.faceEquiv s hs) f'.1
              have hcast_eq : ∀ {a b : Ps.FaceIdx} (_ : a = b)
                  (h1 : Φ.faceCard (Φ.faceEquiv s hs f'.1) = Ps.faceCard a)
                  (h2 : Φ.faceCard (Φ.faceEquiv s hs f'.1) = Ps.faceCard b),
                  Ps.faceVert a (r.cast h1) = Ps.faceVert b (r.cast h2) := by
                rintro a _ rfl _ _; rfl
              have hpt := hcast_eq hsym.symm hceq.symm
                (Φ.faceCard_eq s hs (Φ.faceEquiv s hs f'.1)).symm
              rw [hpt]
              exact (Φ.vertEquiv s hs).injective (by rw [hfv, hr, Equiv.apply_symm_apply])⟩
          left_inv := fun f => Subtype.ext (Equiv.apply_symm_apply _ _)
          right_inv := fun f' => Subtype.ext (Equiv.apply_symm_apply _ _) }
      { toFun := fun k =>
          ⟨oppEquiv k.1, k.2.cast (congrArg (· - 2) (Φ.faceCard_eq s hs k.1.1).symm)⟩
        invFun := fun k' =>
          ⟨oppEquiv.symm k'.1, k'.2.cast (congrArg (· - 2) (by
            have h := Φ.faceCard_eq s hs (Φ.faceEquiv s hs k'.1.1)
            rwa [Equiv.symm_apply_apply] at h))⟩
        left_inv := fun ⟨f, r⟩ => Sigma.ext (oppEquiv.symm_apply_apply f)
          ((Fin.heq_ext_iff (congrArg (fun x : oppFacesΦ => Φ.faceCard x.1 - 2)
            (oppEquiv.symm_apply_apply f))).mpr rfl)
        right_inv := fun ⟨f', r'⟩ => Sigma.ext (oppEquiv.apply_symm_apply f')
          ((Fin.heq_ext_iff (congrArg (fun x : oppFaces Ps v₀s => Ps.faceCard x.1 - 2)
            (oppEquiv.apply_symm_apply f'))).mpr rfl) }
    have hverts_eq (s : ℝ) (hs : s ∈ Φ.domain) (k : ιΦ) (m : Fin 4) :
        Φ.vertEquiv s hs (coneTetraVerts (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀)
          (idxEquiv s hs k) m) = tetraVertsΦ k m := by
      have hm3 := hcard3 k.1.1
      have hr : k.2.1 < Φ.faceCard k.1.1 - 2 := k.2.2
      have hceq := Φ.faceCard_eq s hs k.1.1
      fin_cases m
      · exact Equiv.apply_symm_apply _ _
      · exact Φ.faceVert_eq s hs k.1.1 ⟨0, by omega⟩
      · exact Φ.faceVert_eq s hs k.1.1 ⟨k.2.1 + 1, by omega⟩
      · exact Φ.faceVert_eq s hs k.1.1 ⟨k.2.1 + 2, by omega⟩
    have htetra_eq (s : ℝ) (hs : s ∈ Φ.domain) (k : ιΦ) :
        (fun m : Fin 4 => Φ.vertPos (tetraVertsΦ k m) s) =
          coneTetra (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀) (idxEquiv s hs k) := by
      funext m
      rw [Φ.vertPos_eq s hs (tetraVertsΦ k m), ← hverts_eq s hs k m, Equiv.symm_apply_apply]
      rfl
    let edgeClassΦ : EΦ → EdgeClass := fun e =>
      if ∃ ep : Φ.EdgeIdx, ({(Φ.edgeEnds ep).1, (Φ.edgeEnds ep).2} : Finset Φ.VertIdx) = e.1 then
        EdgeClass.boundary1
      else if ∃ f : Φ.FaceIdx, ∀ w ∈ e.1, ∃ r : Fin (Φ.faceCard f), Φ.faceVert f r = w then
        EdgeClass.face2
      else EdgeClass.interior3
    let edgeLenΦ : ℝ → EΦ → ℝ → ℝ := fun K e t =>
      if h : ∃ u v : Φ.VertIdx, e.1 = {u, v} then
        let u := Classical.choose h
        let v := Classical.choose (Classical.choose_spec h)
        arcosh (-minkowskiInner (toHyperboloidFun (Φ.vertPos u t))
          (toHyperboloidFun (Φ.vertPos v t))) / Real.sqrt (-K)
      else 0
    have hverts_inj (k : ιΦ) : Function.Injective (tetraVertsΦ k) := by
      intro a b hab
      have h1 : coneTetraVerts (Φ.poly t₀ ht₀) ((Φ.vertEquiv t₀ ht₀).symm v₀)
          (idxEquiv t₀ ht₀ k) a =
          coneTetraVerts (Φ.poly t₀ ht₀) ((Φ.vertEquiv t₀ ht₀).symm v₀)
          (idxEquiv t₀ ht₀ k) b :=
        (Φ.vertEquiv t₀ ht₀).injective (by rw [hverts_eq t₀ ht₀ k a, hverts_eq t₀ ht₀ k b, hab])
      exact coneTetraVerts_injective _ _ _ h1
    let F : TriangulatedFamily (fun t =>
        if ht : t ∈ Φ.domain then (Φ.poly t ht).carrier else ∅) :=
      { ι := ιΦ
        E := EΦ
        tetra := fun k t m => Φ.vertPos (tetraVertsΦ k m) t
        edgeOf := fun k loc =>
          if hloc : loc ∈ tetraEdges then
            ⟨{tetraVertsΦ k loc.1, tetraVertsΦ k loc.2}, ⟨k, loc, hloc, rfl⟩⟩
          else
            ⟨{tetraVertsΦ k 0, tetraVertsΦ k 1}, ⟨k, (0, 1), by decide, rfl⟩⟩
        edgeOf_injOn := by
          intro k e₁ he₁ e₂ he₂ heq
          have heq_val : ({tetraVertsΦ k e₁.1, tetraVertsΦ k e₁.2} : Finset Φ.VertIdx) =
              {tetraVertsΦ k e₂.1, tetraVertsΦ k e₂.2} := by
            have he₁' : e₁ ∈ tetraEdges := he₁
            have he₂' : e₂ ∈ tetraEdges := he₂
            have h := congrArg Subtype.val heq
            simpa [he₁', he₂'] using h
          have hlt₁ : e₁.1 < e₁.2 := (Finset.mem_filter.mp he₁).2
          have hlt₂ : e₂.1 < e₂.2 := (Finset.mem_filter.mp he₂).2
          have hm1 : tetraVertsΦ k e₁.1 ∈ ({tetraVertsΦ k e₂.1, tetraVertsΦ k e₂.2} :
              Finset Φ.VertIdx) := by rw [← heq_val]; simp
          have hm2 : tetraVertsΦ k e₁.2 ∈ ({tetraVertsΦ k e₂.1, tetraVertsΦ k e₂.2} :
              Finset Φ.VertIdx) := by rw [← heq_val]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
          · have := hverts_inj k h1; have := hverts_inj k h2; omega
          · exact Prod.ext (hverts_inj k h1) (hverts_inj k h2)
          · have := hverts_inj k h1; have := hverts_inj k h2; omega
          · have := hverts_inj k h1; have := hverts_inj k h2; omega
        edgeClass := edgeClassΦ
        edgeLen := edgeLenΦ
        domain := Φ.domain
        mem_space := fun t ht k => by
          rw [htetra_eq t ht k]; exact coneTetra_mem_tetraSpace _ _ _
        cover := fun t ht => by
          simp only [ht, ↓reduceDIte]
          rw [coneTetra_cover (Φ.poly t ht) ((Φ.vertEquiv t ht).symm v₀)]
          ext p
          simp only [mem_iUnion]
          constructor
          · rintro ⟨k', hk'⟩
            refine ⟨(idxEquiv t ht).symm k', ?_⟩
            rw [htetra_eq t ht, Equiv.apply_symm_apply]; exact hk'
          · rintro ⟨k, hk⟩
            rw [htetra_eq t ht k] at hk
            exact ⟨idxEquiv t ht k, hk⟩
        pairwise_inter_null := fun t ht k₁ k₂ hne => by
          rw [htetra_eq t ht k₁, htetra_eq t ht k₂]
          exact coneTetra_pairwise_inter_null _ _ fun h => hne ((idxEquiv t ht).injective h)
        edgeLen_eq := fun K _ t _ k loc hloc => by
          dsimp only [edgeLenΦ]
          simp only [hloc, ↓reduceDIte]
          have hex : ∃ u v : Φ.VertIdx,
              ({tetraVertsΦ k loc.1, tetraVertsΦ k loc.2} : Finset Φ.VertIdx) = {u, v} :=
            ⟨tetraVertsΦ k loc.1, tetraVertsΦ k loc.2, rfl⟩
          simp only [hex, ↓reduceDIte]
          unfold edgeLength
          exact pair_symm_fun_eq
            (fun a b => arcosh (-minkowskiInner (toHyperboloidFun (Φ.vertPos a t))
              (toHyperboloidFun (Φ.vertPos b t))) / Real.sqrt (-K))
            (fun a b => by rw [minkowskiInner_comm])
            (Classical.choose_spec (Classical.choose_spec hex))
        diff_tetra := fun t ht k => differentiableAt_pi.mpr fun m =>
          Φ.vertPos_diff t ht (tetraVertsΦ k m) }
    -- Вспомогательное равенство: для любого e : EΦ и s ∈ Φ.domain переводим `F.angleSum e s`
    -- в сумму из `cone_angleSum_eq (Φ.poly s hs)`
    have h_angleSum_eq (e : EΦ) (s : ℝ) (hs : s ∈ Φ.domain) :
        ∃ u v : (Φ.poly s hs).VertIdx, u ≠ v ∧
          (∃ (k₀ : ConeIdx (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀)) (loc₀ : Fin 4 × Fin 4),
            loc₀ ∈ tetraEdges ∧
            ({coneTetraVerts (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀) k₀ loc₀.1,
              coneTetraVerts (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀) k₀ loc₀.2} :
                Finset (Φ.poly s hs).VertIdx) = {u, v}) ∧
          ({Φ.vertEquiv s hs u, Φ.vertEquiv s hs v} : Finset Φ.VertIdx) = e.1 ∧
          F.angleSum e s =
            ∑ k : ConeIdx (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀),
              ∑ loc ∈ tetraEdges.filter (fun loc =>
                  ({coneTetraVerts (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀) k loc.1,
                    coneTetraVerts (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀) k loc.2} :
                      Finset (Φ.poly s hs).VertIdx) = {u, v}),
                edgeDihedralAngle loc.1 loc.2
                  (coneTetra (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀) k) := by
      rcases e.2 with ⟨k₀, loc₀, hloc₀, he₀⟩
      have hne₀ : loc₀.1 ≠ loc₀.2 := ne_of_lt (Finset.mem_filter.mp hloc₀).2
      let u := coneTetraVerts (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀) (idxEquiv s hs k₀) loc₀.1
      let v := coneTetraVerts (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀) (idxEquiv s hs k₀) loc₀.2
      have huv : u ≠ v := fun h => hne₀ (coneTetraVerts_injective _ _ _ h)
      have huv_eq : ({Φ.vertEquiv s hs u, Φ.vertEquiv s hs v} : Finset Φ.VertIdx) = e.1 := by
        rw [hverts_eq s hs k₀ loc₀.1, hverts_eq s hs k₀ loc₀.2, he₀]
      refine ⟨u, v, huv, ⟨idxEquiv s hs k₀, loc₀, hloc₀, rfl⟩, huv_eq, ?_⟩
      unfold TriangulatedFamily.angleSum
      refine Fintype.sum_equiv (idxEquiv s hs) _ _ fun k => ?_
      have hfilt :
          tetraEdges.filter (fun loc => F.edgeOf k loc = e) =
          tetraEdges.filter (fun loc =>
            ({coneTetraVerts (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀)
                (idxEquiv s hs k) loc.1,
              coneTetraVerts (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀)
                (idxEquiv s hs k) loc.2} : Finset (Φ.poly s hs).VertIdx) = {u, v}) := by
        ext loc
        simp only [Finset.mem_filter]
        refine and_congr_right fun hloc => ?_
        have h1 : F.edgeOf k loc = e ↔
            ({tetraVertsΦ k loc.1, tetraVertsΦ k loc.2} : Finset Φ.VertIdx) = e.1 := by
          rw [Subtype.ext_iff]
          simp [F, hloc]
        rw [h1, ← huv_eq, ← hverts_eq s hs k loc.1, ← hverts_eq s hs k loc.2]
        constructor
        · intro heq
          ext w
          have hw := Finset.ext_iff.mp heq (Φ.vertEquiv s hs w)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          constructor
          · rintro (rfl | rfl)
            · rcases hw.mp (Or.inl rfl) with h | h
              · exact Or.inl ((Φ.vertEquiv s hs).injective h)
              · exact Or.inr ((Φ.vertEquiv s hs).injective h)
            · rcases hw.mp (Or.inr rfl) with h | h
              · exact Or.inl ((Φ.vertEquiv s hs).injective h)
              · exact Or.inr ((Φ.vertEquiv s hs).injective h)
          · rintro (rfl | rfl)
            · rcases hw.mpr (Or.inl rfl) with h | h
              · exact Or.inl ((Φ.vertEquiv s hs).injective h)
              · exact Or.inr ((Φ.vertEquiv s hs).injective h)
            · rcases hw.mpr (Or.inr rfl) with h | h
              · exact Or.inl ((Φ.vertEquiv s hs).injective h)
              · exact Or.inr ((Φ.vertEquiv s hs).injective h)
        · intro heq
          have hm := congrArg (Finset.image (Φ.vertEquiv s hs)) heq
          simpa only [Finset.image_insert, Finset.image_singleton] using hm
      rw [hfilt]
      refine Finset.sum_congr rfl fun loc _ => ?_
      change edgeDihedralAngle loc.1 loc.2 (fun m => Φ.vertPos (tetraVertsΦ k m) s) = _
      rw [htetra_eq s hs k]
    -- Построение биекции `eEquiv : {e : EΦ // e ∈ F.boundary1Edges} ≃ Φ.EdgeIdx`
    have hedge_in_cone (ep : Φ.EdgeIdx) :
        isConeEdge {(Φ.edgeEnds ep).1, (Φ.edgeEnds ep).2} := by
      let ep0 := (Φ.edgeEquiv t₀ ht₀).symm ep
      rcases edge_in_coneTriangulation (Φ.poly t₀ ht₀) ((Φ.vertEquiv t₀ ht₀).symm v₀) ep0 with
        ⟨k0, loc, hloc, hpair⟩
      refine ⟨(idxEquiv t₀ ht₀).symm k0, loc, hloc, ?_⟩
      have hm := congrArg (Finset.image (Φ.vertEquiv t₀ ht₀)) hpair
      simp only [Finset.image_insert, Finset.image_singleton] at hm
      have hv1 := hverts_eq t₀ ht₀ ((idxEquiv t₀ ht₀).symm k0) loc.1
      have hv2 := hverts_eq t₀ ht₀ ((idxEquiv t₀ ht₀).symm k0) loc.2
      rw [Equiv.apply_symm_apply] at hv1 hv2
      have hee := Φ.edgeEnds_eq t₀ ht₀ ep
      rw [hv1, hv2, show Φ.vertEquiv t₀ ht₀ ((Φ.poly t₀ ht₀).edgeEnds ep0).1 = (Φ.edgeEnds ep).1
          from congrArg Prod.fst hee,
        show Φ.vertEquiv t₀ ht₀ ((Φ.poly t₀ ht₀).edgeEnds ep0).2 = (Φ.edgeEnds ep).2
          from congrArg Prod.snd hee] at hm
      exact hm
    have hedge_unique (ep₁ ep₂ : Φ.EdgeIdx)
        (heq : ({(Φ.edgeEnds ep₁).1, (Φ.edgeEnds ep₁).2} : Finset Φ.VertIdx) =
          {(Φ.edgeEnds ep₂).1, (Φ.edgeEnds ep₂).2}) : ep₁ = ep₂ := by
      have h1 := Φ.edgeEnds_eq t₀ ht₀ ep₁
      have h2 := Φ.edgeEnds_eq t₀ ht₀ ep₂
      have hpair0 :
          ({((Φ.poly t₀ ht₀).edgeEnds ((Φ.edgeEquiv t₀ ht₀).symm ep₁)).1,
            ((Φ.poly t₀ ht₀).edgeEnds ((Φ.edgeEquiv t₀ ht₀).symm ep₁)).2} :
              Finset (Φ.poly t₀ ht₀).VertIdx) =
          {((Φ.poly t₀ ht₀).edgeEnds ((Φ.edgeEquiv t₀ ht₀).symm ep₂)).1,
            ((Φ.poly t₀ ht₀).edgeEnds ((Φ.edgeEquiv t₀ ht₀).symm ep₂)).2} := by
        have hm := congrArg (Finset.image (Φ.vertEquiv t₀ ht₀).symm) heq
        simp only [Finset.image_insert, Finset.image_singleton] at hm
        rw [← congrArg Prod.fst h1, ← congrArg Prod.snd h1,
          ← congrArg Prod.fst h2, ← congrArg Prod.snd h2] at hm
        simpa only [Equiv.symm_apply_apply] using hm
      exact (Φ.edgeEquiv t₀ ht₀).symm.injective ((Φ.poly t₀ ht₀).edge_unique_pair _ _ hpair0)
    have hbdry_iff (e : EΦ) :
        e ∈ F.boundary1Edges ↔
          ∃ ep : Φ.EdgeIdx, ({(Φ.edgeEnds ep).1, (Φ.edgeEnds ep).2} : Finset Φ.VertIdx) = e.1 := by
      simp only [TriangulatedFamily.boundary1Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      change edgeClassΦ e = EdgeClass.boundary1 ↔ _
      dsimp only [edgeClassΦ]
      split_ifs with h1 h2
      · exact ⟨fun _ => h1, fun _ => rfl⟩
      · exact ⟨False.elim, fun h => absurd h h1⟩
      · exact ⟨False.elim, fun h => absurd h h1⟩
    let eEquiv : {e : F.E // e ∈ F.boundary1Edges} ≃ Φ.EdgeIdx :=
      { toFun := fun e => Classical.choose ((hbdry_iff e.1).mp e.2)
        invFun := fun ep =>
          ⟨⟨{(Φ.edgeEnds ep).1, (Φ.edgeEnds ep).2}, hedge_in_cone ep⟩,
            (hbdry_iff _).mpr ⟨ep, rfl⟩⟩
        left_inv := fun e => by
          apply Subtype.ext; apply Subtype.ext
          exact Classical.choose_spec ((hbdry_iff e.1).mp e.2)
        right_inv := fun ep => by
          dsimp only
          exact hedge_unique _ ep
            (Classical.choose_spec
              ((hbdry_iff ⟨{(Φ.edgeEnds ep).1, (Φ.edgeEnds ep).2}, hedge_in_cone ep⟩).mp
                ((hbdry_iff _).mpr ⟨ep, rfl⟩))) }
    have heEquiv_spec (e : {e : F.E // e ∈ F.boundary1Edges}) :
        ({(Φ.edgeEnds (eEquiv e)).1, (Φ.edgeEnds (eEquiv e)).2} : Finset Φ.VertIdx) = e.1.1 :=
      Classical.choose_spec ((hbdry_iff e.1).mp e.2)
    refine ⟨F, eEquiv, rfl, ?_, ?_, ?_, ?_⟩
    · -- Класс ℰ⁽³⁾: сумма углов = 2π
      intro e he s hs
      have he' : edgeClassΦ e = EdgeClass.interior3 := by
        simpa [TriangulatedFamily.interior3Edges] using he
      have hnot_bdry : ¬ ∃ ep : Φ.EdgeIdx,
          ({(Φ.edgeEnds ep).1, (Φ.edgeEnds ep).2} : Finset Φ.VertIdx) = e.1 := by
        intro h1; simp [edgeClassΦ, h1] at he'
      have hnot_face : ¬ ∃ f : Φ.FaceIdx,
          ∀ w ∈ e.1, ∃ r : Fin (Φ.faceCard f), Φ.faceVert f r = w := by
        intro h2; simp [edgeClassΦ, hnot_bdry, h2] at he'
      rcases h_angleSum_eq e s hs with ⟨u, v, huv, hex, huv_eq, hsum_eq⟩
      rw [hsum_eq]
      refine (cone_angleSum_eq (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀) huv hex).2.2 fun fs => ?_
      have hle_u := (mem_iInter.mp ((Φ.poly s hs).vert_mem_carrier u) fs).2
      have hle_v := (mem_iInter.mp ((Φ.poly s hs).vert_mem_carrier v) fs).2
      by_contra hnot
      push Not at hnot
      have hu0 : minkowskiInner ((Φ.poly s hs).plane fs).normal
          (toHyperboloidFun ((Φ.poly s hs).vert u)) = 0 :=
        le_antisymm hle_u hnot.1
      have hv0 : minkowskiInner ((Φ.poly s hs).plane fs).normal
          (toHyperboloidFun ((Φ.poly s hs).vert v)) = 0 :=
        le_antisymm hle_v hnot.2
      apply hnot_face
      refine ⟨Φ.faceEquiv s hs fs, fun w hw => ?_⟩
      rw [← huv_eq, Finset.mem_insert, Finset.mem_singleton] at hw
      have hfrom (x : (Φ.poly s hs).VertIdx)
          (hx : minkowskiInner ((Φ.poly s hs).plane fs).normal
            (toHyperboloidFun ((Φ.poly s hs).vert x)) = 0) :
          ∃ r : Fin (Φ.faceCard (Φ.faceEquiv s hs fs)),
            Φ.faceVert (Φ.faceEquiv s hs fs) r = Φ.vertEquiv s hs x := by
        rcases ((Φ.poly s hs).vert_on_face_iff fs x).mp hx with ⟨rx, hrx⟩
        have hceq : (Φ.poly s hs).faceCard fs = Φ.faceCard (Φ.faceEquiv s hs fs) := by
          have h := Φ.faceCard_eq s hs (Φ.faceEquiv s hs fs)
          rwa [Equiv.symm_apply_apply] at h
        refine ⟨rx.cast hceq, ?_⟩
        rw [← Φ.faceVert_eq s hs (Φ.faceEquiv s hs fs) (rx.cast hceq)]
        have hcast_eq : ∀ {a b : (Φ.poly s hs).FaceIdx} (_ : a = b)
            (i : Fin ((Φ.poly s hs).faceCard a)) (j : Fin ((Φ.poly s hs).faceCard b)),
            i.1 = j.1 → (Φ.poly s hs).faceVert a i = (Φ.poly s hs).faceVert b j := by
          rintro a _ rfl i j hij; congr 1; exact Fin.ext hij
        have hpt : (Φ.poly s hs).faceVert ((Φ.faceEquiv s hs).symm (Φ.faceEquiv s hs fs))
            ((rx.cast hceq).cast (Φ.faceCard_eq s hs (Φ.faceEquiv s hs fs)).symm) =
            (Φ.poly s hs).faceVert fs rx :=
          hcast_eq (Equiv.symm_apply_apply (Φ.faceEquiv s hs) fs) _ _ rfl
        rw [hpt, hrx]
      rcases hw with rfl | rfl
      · exact hfrom u hu0
      · exact hfrom v hv0
    · -- Класс ℰ⁽²⁾: сумма углов = π
      intro e he s hs
      have he' : edgeClassΦ e = EdgeClass.face2 := by
        simpa [TriangulatedFamily.face2Edges] using he
      have hnot_bdry : ¬ ∃ ep : Φ.EdgeIdx,
          ({(Φ.edgeEnds ep).1, (Φ.edgeEnds ep).2} : Finset Φ.VertIdx) = e.1 := by
        intro h1; simp [edgeClassΦ, h1] at he'
      have hf_ex : ∃ f : Φ.FaceIdx,
          ∀ w ∈ e.1, ∃ r : Fin (Φ.faceCard f), Φ.faceVert f r = w := by
        by_contra h2; simp [edgeClassΦ, hnot_bdry, h2] at he'
      rcases hf_ex with ⟨f, hf_all⟩
      rcases h_angleSum_eq e s hs with ⟨u, v, huv, hex, huv_eq, hsum_eq⟩
      rw [hsum_eq]
      let fs := (Φ.faceEquiv s hs).symm f
      have h_on_fs (x : (Φ.poly s hs).VertIdx) (hx : Φ.vertEquiv s hs x ∈ e.1) :
          ∃ r : Fin ((Φ.poly s hs).faceCard fs), (Φ.poly s hs).faceVert fs r = x := by
        rcases hf_all _ hx with ⟨r, hr⟩
        refine ⟨r.cast (Φ.faceCard_eq s hs f).symm, ?_⟩
        exact (Φ.vertEquiv s hs).injective (by rw [Φ.faceVert_eq s hs f r, hr])
      rcases h_on_fs u (by rw [← huv_eq]; simp) with ⟨iu, hiu⟩
      rcases h_on_fs v (by rw [← huv_eq]; simp) with ⟨iv, hiv⟩
      have hu_fs : minkowskiInner ((Φ.poly s hs).plane fs).normal
          (toHyperboloidFun ((Φ.poly s hs).vert u)) = 0 :=
        ((Φ.poly s hs).vert_on_face_iff fs u).mpr ⟨iu, hiu⟩
      have hv_fs : minkowskiInner ((Φ.poly s hs).plane fs).normal
          (toHyperboloidFun ((Φ.poly s hs).vert v)) = 0 :=
        ((Φ.poly s hs).vert_on_face_iff fs v).mpr ⟨iv, hiv⟩
      refine (cone_angleSum_eq (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀) huv hex).2.1 fs
        ?_ hu_fs hv_fs
      intro f' hf'ne
      have hle_u := (mem_iInter.mp ((Φ.poly s hs).vert_mem_carrier u) f').2
      have hle_v := (mem_iInter.mp ((Φ.poly s hs).vert_mem_carrier v) f').2
      by_contra hnot
      push Not at hnot
      have hu0 : minkowskiInner ((Φ.poly s hs).plane f').normal
          (toHyperboloidFun ((Φ.poly s hs).vert u)) = 0 := le_antisymm hle_u hnot.1
      have hv0 : minkowskiInner ((Φ.poly s hs).plane f').normal
          (toHyperboloidFun ((Φ.poly s hs).vert v)) = 0 := le_antisymm hle_v hnot.2
      have hiuv : iu ≠ iv := fun h => huv (by rw [← hiu, ← hiv, h])
      have hside_ep (i j : Fin ((Φ.poly s hs).faceCard fs)) (hij : i < j)
          (hpair_ij : ({(Φ.poly s hs).faceVert fs i, (Φ.poly s hs).faceVert fs j} :
            Finset (Φ.poly s hs).VertIdx) = {u, v})
          (hi' : minkowskiInner ((Φ.poly s hs).plane f').normal
            (toHyperboloidFun ((Φ.poly s hs).vert ((Φ.poly s hs).faceVert fs i))) = 0)
          (hj' : minkowskiInner ((Φ.poly s hs).plane f').normal
            (toHyperboloidFun ((Φ.poly s hs).vert ((Φ.poly s hs).faceVert fs j))) = 0) : False := by
        have hm3 := (Φ.poly s hs).faceCard_ge_three fs
        have hadj := adjacent_on_face_of_mem_other_face (Φ.poly s hs) hf'ne.symm hij hi' hj'
        have hex_ep : ∃ eps : (Φ.poly s hs).EdgeIdx,
            ({((Φ.poly s hs).edgeEnds eps).1, ((Φ.poly s hs).edgeEnds eps).2} :
              Finset (Φ.poly s hs).VertIdx) = {u, v} := by
          rcases hadj with hsucc | ⟨hi0, hjlast⟩
          · rcases (Φ.poly s hs).face_side_is_edge fs i with ⟨eps, heps, _⟩
            have hmod : (⟨(i.1 + 1) % (Φ.poly s hs).faceCard fs,
                Nat.mod_lt _ (by omega)⟩ : Fin ((Φ.poly s hs).faceCard fs)) = j :=
              Fin.ext (by change (i.1 + 1) % _ = j.1; rw [Nat.mod_eq_of_lt (by omega)]; omega)
            rw [hmod] at heps
            exact ⟨eps, heps.symm.trans hpair_ij⟩
          · rcases (Φ.poly s hs).face_side_is_edge fs j with ⟨eps, heps, _⟩
            have hmod : (⟨(j.1 + 1) % (Φ.poly s hs).faceCard fs,
                Nat.mod_lt _ (by omega)⟩ : Fin ((Φ.poly s hs).faceCard fs)) = i :=
              Fin.ext (by change (j.1 + 1) % _ = i.1; rw [hjlast, Nat.mod_self]; omega)
            rw [hmod, Finset.pair_comm] at heps
            exact ⟨eps, heps.symm.trans hpair_ij⟩
        rcases hex_ep with ⟨eps, heps⟩
        apply hnot_bdry
        refine ⟨Φ.edgeEquiv s hs eps, ?_⟩
        have hee := Φ.edgeEnds_eq s hs (Φ.edgeEquiv s hs eps)
        rw [Equiv.symm_apply_apply] at hee
        rw [← congrArg Prod.fst hee, ← congrArg Prod.snd hee]
        have hm := congrArg (Finset.image (Φ.vertEquiv s hs)) heps
        simp only [Finset.image_insert, Finset.image_singleton] at hm
        exact hm.trans huv_eq
      rcases lt_trichotomy iu iv with hlt | heq | hgt
      · exact hside_ep iu iv hlt (by rw [hiu, hiv]) (hiu.symm ▸ hu0) (hiv.symm ▸ hv0)
      · exact absurd heq hiuv
      · exact hside_ep iv iu hgt (by rw [hiu, hiv, Finset.pair_comm])
          (hiv.symm ▸ hv0) (hiu.symm ▸ hu0)
    · -- Класс ℰ⁽¹⁾: сумма углов = θ_e(P(s))
      intro e s hs
      rcases h_angleSum_eq e.1 s hs with ⟨u, v, huv, hex, huv_eq, hsum_eq⟩
      rw [hsum_eq, Φ.angleFun_eq s hs (eEquiv e)]
      refine (cone_angleSum_eq (Φ.poly s hs) ((Φ.vertEquiv s hs).symm v₀) huv hex).1
        ((Φ.edgeEquiv s hs).symm (eEquiv e)) ?_
      let pe := (Φ.poly s hs).edgeEnds ((Φ.edgeEquiv s hs).symm (eEquiv e))
      have hee := Φ.edgeEnds_eq s hs (eEquiv e)
      have hee1 : Φ.vertEquiv s hs pe.1 = (Φ.edgeEnds (eEquiv e)).1 := congrArg Prod.fst hee
      have hee2 : Φ.vertEquiv s hs pe.2 = (Φ.edgeEnds (eEquiv e)).2 := congrArg Prod.snd hee
      have hpair : ({Φ.vertEquiv s hs pe.1, Φ.vertEquiv s hs pe.2} : Finset Φ.VertIdx) =
          {Φ.vertEquiv s hs u, Φ.vertEquiv s hs v} := by
        rw [hee1, hee2, heEquiv_spec e, huv_eq]
      have hm := congrArg (Finset.image (Φ.vertEquiv s hs).symm) hpair
      simpa only [Finset.image_insert, Finset.image_singleton, Equiv.symm_apply_apply] using hm
    · -- Согласованность длин внешних ребер
      intro K _ e s hs
      rw [Φ.edgeLenFun_eq K s hs (eEquiv e)]
      change edgeLenΦ K e.1 s = _
      dsimp only [edgeLenΦ]
      have hex : ∃ u v : Φ.VertIdx, e.1.1 = {u, v} :=
        ⟨(Φ.edgeEnds (eEquiv e)).1, (Φ.edgeEnds (eEquiv e)).2, (heEquiv_spec e).symm⟩
      simp only [hex, ↓reduceDIte]
      have hpair : ({Classical.choose hex, Classical.choose (Classical.choose_spec hex)} :
          Finset Φ.VertIdx) = {(Φ.edgeEnds (eEquiv e)).1, (Φ.edgeEnds (eEquiv e)).2} :=
        (Classical.choose_spec (Classical.choose_spec hex)).symm.trans (heEquiv_spec e).symm
      have hee := Φ.edgeEnds_eq s hs (eEquiv e)
      have hv1 : (Φ.poly s hs).vert
          ((Φ.poly s hs).edgeEnds ((Φ.edgeEquiv s hs).symm (eEquiv e))).1 =
          Φ.vertPos (Φ.edgeEnds (eEquiv e)).1 s := by
        rw [Φ.vertPos_eq s hs, ← congrArg Prod.fst hee, Equiv.symm_apply_apply]
      have hv2 : (Φ.poly s hs).vert
          ((Φ.poly s hs).edgeEnds ((Φ.edgeEquiv s hs).symm (eEquiv e))).2 =
          Φ.vertPos (Φ.edgeEnds (eEquiv e)).2 s := by
        rw [Φ.vertPos_eq s hs, ← congrArg Prod.snd hee, Equiv.symm_apply_apply]
      unfold HyperbolicConvexPolyhedron.polyEdgeLength
      rcases hpe : (Φ.poly s hs).edgeEnds ((Φ.edgeEquiv s hs).symm (eEquiv e)) with ⟨u₁, v₁⟩
      rw [hpe] at hv1 hv2
      dsimp only at hv1 hv2 ⊢
      rw [hv1, hv2]
      exact pair_symm_fun_eq
        (fun a b => arcosh (-minkowskiInner (toHyperboloidFun (Φ.vertPos a s))
          (toHyperboloidFun (Φ.vertPos b s))) / Real.sqrt (-K))
        (fun a b => by rw [minkowskiInner_comm])
        hpair
  · -- Вырожденный случай `Φ.domain = ∅`
    let F : TriangulatedFamily (fun t =>
        if ht : t ∈ Φ.domain then (Φ.poly t ht).carrier else ∅) :=
      { ι := PEmpty
        E := Φ.EdgeIdx
        tetra := PEmpty.elim
        edgeOf := PEmpty.elim
        edgeOf_injOn := fun k => PEmpty.elim k
        edgeClass := fun _ => EdgeClass.boundary1
        edgeLen := fun _ _ _ => 0
        domain := Φ.domain
        mem_space := fun t ht => False.elim (hdom_ne ⟨t, ht⟩)
        cover := fun t ht => False.elim (hdom_ne ⟨t, ht⟩)
        pairwise_inter_null := fun t ht => False.elim (hdom_ne ⟨t, ht⟩)
        edgeLen_eq := fun _ _ t ht => False.elim (hdom_ne ⟨t, ht⟩)
        diff_tetra := fun t ht => False.elim (hdom_ne ⟨t, ht⟩) }
    let eEquiv : {e : F.E // e ∈ F.boundary1Edges} ≃ Φ.EdgeIdx :=
      { toFun := Subtype.val
        invFun := fun e => ⟨e, by simp [TriangulatedFamily.boundary1Edges, F]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨F, eEquiv, rfl, fun _ _ s hs => False.elim (hdom_ne ⟨s, hs⟩),
      fun _ _ s hs => False.elim (hdom_ne ⟨s, hs⟩),
      fun _ s hs => False.elim (hdom_ne ⟨s, hs⟩),
      fun _ _ _ s hs => False.elim (hdom_ne ⟨s, hs⟩)⟩

end HyperbolicSchlafli

end
