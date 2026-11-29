/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Polyhedron.AbstractComplex
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.Tetrahedron.PartialQ
public import HyperbolicSchlafli.Model.Isometries
public import HyperbolicSchlafli.Tetrahedron.AngleDiff

/-!
# EdgeCancellation

Layer 1 (combinatorial & analytical core) for Chapter 3:
- partition of complex edges `ℰ(𝒯) = ℰ⁽³⁾ ⊔ ℰ⁽²⁾ ⊔ ℰ⁽¹⁾` (Lemma 3.3.1);
- dihedral angle sum `Σ(e, t) = ∑_{T_k ∋ e} θ_e(T_k(t))` and its derivative;
- double-sum regrouping and cancellation of internal edges `ℰ⁽³⁾` (`2π`) and `ℰ⁽²⁾` (`π`)
  (Lemma 3.4.1);
- edge subdivision invariance (Remark 3.5.1) and general Schläfli formula for arbitrary
  (including non-convex) compact polyhedra with fixed-type triangulations (Remark 3.5.2).
-/

@[expose] public section

noncomputable section

open Finset Set
open scoped Topology

namespace HyperbolicSchlafli

namespace TriangulatedFamily

variable {P : ℝ → Set (Fin 3 → ℝ)} (F : TriangulatedFamily P)

/-- Eq. (3.4): sum of dihedral angles `Σ(e, t) = ∑_{T_k ∋ e} θ_e(T_k(t))` around a complex edge
`e`.

Формула (3.4): сумма двугранных углов `Σ(e, t) = ∑_{T_k ∋ e} θ_e(T_k(t))` вокруг ребра `e`. -/
def angleSum (e : F.E) (t : ℝ) : ℝ :=
  ∑ k : F.ι, ∑ loc ∈ tetraEdges.filter (fun loc => F.edgeOf k loc = e),
    edgeDihedralAngle loc.1 loc.2 (F.tetra k t)

/-- Множества трех классов ребер комплекса: `ℰ⁽³⁾`, `ℰ⁽²⁾`, `ℰ⁽¹⁾`. -/
def interior3Edges : Finset F.E :=
  Finset.univ.filter fun e => F.edgeClass e = EdgeClass.interior3

def face2Edges : Finset F.E :=
  Finset.univ.filter fun e => F.edgeClass e = EdgeClass.face2

def boundary1Edges : Finset F.E :=
  Finset.univ.filter fun e => F.edgeClass e = EdgeClass.boundary1

/-- Lemma 3.3.1, Eq. (3.3): disjoint partition of complex edges `ℰ(𝒯) = ℰ⁽³⁾ ⊔ ℰ⁽²⁾ ⊔ ℰ⁽¹⁾`.

Лемма 3.3.1, формула (3.3): дизъюнктное разбиение ребер `ℰ(𝒯) = ℰ⁽³⁾ ⊔ ℰ⁽²⁾ ⊔ ℰ⁽¹⁾`. -/
theorem sum_edges_partition (g : F.E → ℝ) :
    ∑ e : F.E, g e =
      (∑ e ∈ F.interior3Edges, g e) +
      (∑ e ∈ F.face2Edges, g e) +
      (∑ e ∈ F.boundary1Edges, g e) := by
  have hdisj12 : Disjoint F.interior3Edges F.face2Edges := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [interior3Edges, face2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases h2
  have hdisj12_3 : Disjoint (F.interior3Edges ∪ F.face2Edges) F.boundary1Edges := by
    rw [Finset.disjoint_left]
    intro e h12 h3
    simp only [interior3Edges, face2Edges, boundary1Edges, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and] at h12 h3
    rcases h12 with h1 | h2
    · rw [h1] at h3; cases h3
    · rw [h2] at h3; cases h3
  have huniv : (Finset.univ : Finset F.E) =
      (F.interior3Edges ∪ F.face2Edges) ∪ F.boundary1Edges := by
    ext e
    simp only [interior3Edges, face2Edges, boundary1Edges, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    cases F.edgeClass e <;> simp
  conv_lhs => rw [huniv]
  rw [Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]

/-- Дифференцируемость суммы углов `Σ(e, ·)` в точке `t` и формула ее производной. -/
theorem hasDerivAt_angleSum {t : ℝ} (ht : t ∈ F.domain) (e : F.E) :
    HasDerivAt (F.angleSum e)
      (∑ k : F.ι, ∑ loc ∈ tetraEdges.filter (fun loc => F.edgeOf k loc = e),
        deriv (fun s => edgeDihedralAngle loc.1 loc.2 (F.tetra k s)) t) t := by
  unfold angleSum
  refine hasDerivAt_finset_sum Finset.univ fun k _ => ?_
  refine hasDerivAt_finset_sum _ fun loc hloc => ?_
  have hloc_mem : loc ∈ tetraEdges := (Finset.mem_filter.mp hloc).1
  have hne : loc.1 ≠ loc.2 := ne_of_lt (Finset.mem_filter.mp hloc_mem).2
  have hdiff : DifferentiableAt ℝ (fun s => edgeDihedralAngle loc.1 loc.2 (F.tetra k s)) t :=
    (differentiableAt_edgeDihedralAngle (F.mem_space t ht k) hne).comp t (F.diff_tetra t ht k)
  exact hdiff.hasDerivAt

/-- Перегруппировка двойной суммы по тетраэдрам и их ребрам в сумму по глобальным ребрам `E`. -/
theorem regroup_double_sum {K : ℝ} (hK : K < 0) {t : ℝ} (ht : t ∈ F.domain) :
    ∑ k : F.ι, ∑ loc ∈ tetraEdges,
      edgeLength K loc.1 loc.2 (F.tetra k t) *
        deriv (fun s => edgeDihedralAngle loc.1 loc.2 (F.tetra k s)) t =
    ∑ e : F.E, F.edgeLen K e t * deriv (F.angleSum e) t := by
  have hfiber (k : F.ι) :
      ∑ loc ∈ tetraEdges,
        edgeLength K loc.1 loc.2 (F.tetra k t) *
          deriv (fun s => edgeDihedralAngle loc.1 loc.2 (F.tetra k s)) t =
      ∑ e : F.E, ∑ loc ∈ tetraEdges.filter (fun loc => F.edgeOf k loc = e),
        F.edgeLen K e t *
          deriv (fun s => edgeDihedralAngle loc.1 loc.2 (F.tetra k s)) t := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := tetraEdges) (t := (Finset.univ : Finset F.E))
      (g := F.edgeOf k) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun loc hloc => ?_
    rcases Finset.mem_filter.mp hloc with ⟨hloc_mem, heq⟩
    rw [F.edgeLen_eq K hK t ht k loc hloc_mem, heq]
  simp_rw [hfiber]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [(F.hasDerivAt_angleSum ht e).deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]

/-- Lemma 3.4.1, Eq. (3.6): cancellation of internal edge contributions (`Σ ≡ 2π` and `Σ ≡ π`).

Лемма 3.4.1, формула (3.6): сокращение вкладов внутренних ребер `ℰ⁽³⁾` (`2π`) и `ℰ⁽²⁾` (`π`). -/
theorem cancel_internal_edges {K : ℝ} (hK : K < 0) {t : ℝ} (ht : F.domain ∈ 𝓝 t)
    (h3 : ∀ e ∈ F.interior3Edges, ∀ s ∈ F.domain, F.angleSum e s = 2 * Real.pi)
    (h2 : ∀ e ∈ F.face2Edges, ∀ s ∈ F.domain, F.angleSum e s = Real.pi) :
    (1 / 2) * ∑ k : F.ι, ∑ loc ∈ tetraEdges,
      edgeLength K loc.1 loc.2 (F.tetra k t) *
        deriv (fun s => edgeDihedralAngle loc.1 loc.2 (F.tetra k s)) t =
    (1 / 2) * ∑ e ∈ F.boundary1Edges, F.edgeLen K e t * deriv (F.angleSum e) t := by
  have ht_mem : t ∈ F.domain := mem_of_mem_nhds ht
  rw [F.regroup_double_sum hK ht_mem, F.sum_edges_partition]
  have hz3 : ∑ e ∈ F.interior3Edges, F.edgeLen K e t * deriv (F.angleSum e) t = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have hev : F.angleSum e =ᶠ[𝓝 t] fun _ => 2 * Real.pi :=
      Filter.eventually_of_mem ht (h3 e he)
    rw [hev.deriv_eq, deriv_const, mul_zero]
  have hz2 : ∑ e ∈ F.face2Edges, F.edgeLen K e t * deriv (F.angleSum e) t = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have hev : F.angleSum e =ᶠ[𝓝 t] fun _ => Real.pi :=
      Filter.eventually_of_mem ht (h2 e he)
    rw [hev.deriv_eq, deriv_const, mul_zero]
  rw [hz3, hz2, zero_add, zero_add]

/-- Remark 3.5.2: general Schläfli formula for arbitrary (possibly non-convex) triangulated
families.

Замечание 3.5.2: общая формула Шлефли для любого (в том числе невыпуклого) семейства с
триангуляцией. -/
theorem schlafli_triangulated_family {K : ℝ} (hK : K < 0) {t : ℝ} (ht : F.domain ∈ 𝓝 t)
    (h3 : ∀ e ∈ F.interior3Edges, ∀ s ∈ F.domain, F.angleSum e s = 2 * Real.pi)
    (h2 : ∀ e ∈ F.face2Edges, ∀ s ∈ F.domain, F.angleSum e s = Real.pi) :
    K * deriv (fun s => hypVolume K (P s)) t =
      (1 / 2) * ∑ e ∈ F.boundary1Edges, F.edgeLen K e t * deriv (F.angleSum e) t := by
  rw [(deriv_polyhedronVolume_eq_double_sum F hK ht).2, F.cancel_internal_edges hK ht h3 h2]

/-- Remark 3.5.1: invariance of the Schläfli formula under subdivision of boundary edges.

Замечание 3.5.1: сохранение формулы Шлефли при дроблении внешних ребер многогранника. -/
theorem schlafli_subdivided_edges {K : ℝ} (hK : K < 0) {t : ℝ} (ht : F.domain ∈ 𝓝 t)
    {EP : Type} [Fintype EP] [DecidableEq EP]
    (parent : F.E → EP)
    (polyLen polyAngle : EP → ℝ → ℝ)
    (h3 : ∀ e ∈ F.interior3Edges, ∀ s ∈ F.domain, F.angleSum e s = 2 * Real.pi)
    (h2 : ∀ e ∈ F.face2Edges, ∀ s ∈ F.domain, F.angleSum e s = Real.pi)
    (h1_angle : ∀ e ∈ F.boundary1Edges, ∀ s ∈ F.domain, F.angleSum e s = polyAngle (parent e) s)
    (h1_len : ∀ ep : EP,
      ∑ e ∈ F.boundary1Edges.filter (fun e => parent e = ep), F.edgeLen K e t = polyLen ep t) :
    K * deriv (fun s => hypVolume K (P s)) t =
      (1 / 2) * ∑ ep : EP, polyLen ep t * deriv (polyAngle ep) t := by
  rw [F.schlafli_triangulated_family hK ht h3 h2]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := F.boundary1Edges) (t := (Finset.univ : Finset EP))
    (g := parent) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ep _ => ?_
  have hcongr :
      ∑ e ∈ F.boundary1Edges.filter (fun e => parent e = ep),
        F.edgeLen K e t * deriv (F.angleSum e) t =
      ∑ e ∈ F.boundary1Edges.filter (fun e => parent e = ep),
        F.edgeLen K e t * deriv (polyAngle ep) t := by
    refine Finset.sum_congr rfl fun e he => ?_
    rcases Finset.mem_filter.mp he with ⟨he_bdry, hpar⟩
    have hev : F.angleSum e =ᶠ[𝓝 t] polyAngle ep := by
      filter_upwards [ht] with s hs
      rw [h1_angle e he_bdry s hs, hpar]
    rw [hev.deriv_eq]
  rw [hcongr, ← Finset.sum_mul, h1_len ep]

end TriangulatedFamily

end HyperbolicSchlafli

end
