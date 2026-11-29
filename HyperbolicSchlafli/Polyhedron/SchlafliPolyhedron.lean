/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Polyhedron.EdgeCancellation
public import HyperbolicSchlafli.Polyhedron.ConeFamily
public import HyperbolicSchlafli.Polyhedron.ConvexPolyhedron
public import HyperbolicSchlafli.Model.UpperHalfSpace

/-!
# SchlafliPolyhedron

Main results of Chapter 3:
- Theorem 3.5.1: differential Schläfli formula `K · dV(P(t))/dt = (1/2) ∑_{e ∈ ℰ(P)} l_e · dθ_e/dt`
  for any smooth combinatorially-constant 1-parameter family of compact convex hyperbolic
  polyhedra `P(t) ⊂ ℝ³₊`, assembled from Layer 1 (`EdgeCancellation`) and Layer 2
  (`ConeTriangulation`).
-/

@[expose] public section

noncomputable section

open Finset Set
open scoped Topology

namespace HyperbolicSchlafli

/-- Theorem 3.5.1, Eq. (3.8): differential Schläfli formula for compact convex polyhedra
`P(t) ⊂ ℍ³`.

Теорема 3.5.1, формула (3.8): дифференциальная формула Шлефли для выпуклого многогранника
`P(t)`. -/
theorem schlafli_convex_polyhedron (Φ : SmoothPolyhedronFamily)
    (v₀ : Φ.VertIdx) {K : ℝ} (hK : K < 0)
    {t : ℝ} (ht : Φ.domain ∈ 𝓝 t) :
    K * deriv (Φ.volFun K) t =
      (1 / 2) * ∑ e : Φ.EdgeIdx, Φ.edgeLenFun K e t * deriv (Φ.angleFun e) t := by
  classical
  rcases exists_smooth_cone_triangulation_family Φ v₀ with
    ⟨F, eEquiv, hdom, h3, h2, hangle, hlen⟩
  have ht_mem : t ∈ Φ.domain := mem_of_mem_nhds ht
  have htF : F.domain ∈ 𝓝 t := hdom.symm ▸ ht
  have htF_mem : t ∈ F.domain := hdom.symm ▸ ht_mem
  have hvol_ev : Φ.volFun K =ᶠ[𝓝 t]
      (fun s => hypVolume K (if hs : s ∈ Φ.domain then (Φ.poly s hs).carrier else ∅)) := by
    filter_upwards [ht] with s hs
    simp only [hs, ↓reduceDIte, Φ.volFun_eq K s hs, HyperbolicConvexPolyhedron.volume]
  rw [hvol_ev.deriv_eq, F.schlafli_triangulated_family hK htF h3 h2]
  congr 1
  refine Finset.sum_bij (fun e he => eEquiv ⟨e, he⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro e₁ he₁ e₂ he₂ heq
    exact congrArg Subtype.val (eEquiv.injective heq)
  · intro ep _
    exact ⟨(eEquiv.symm ep).1, (eEquiv.symm ep).2, eEquiv.apply_symm_apply ep⟩
  · intro e he
    have hev : F.angleSum e =ᶠ[𝓝 t] Φ.angleFun (eEquiv ⟨e, he⟩) := by
      filter_upwards [htF] with s hs
      exact hangle ⟨e, he⟩ s hs
    rw [hlen K hK ⟨e, he⟩ t htF_mem, hev.deriv_eq]

end HyperbolicSchlafli

end
