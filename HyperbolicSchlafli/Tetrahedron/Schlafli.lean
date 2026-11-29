/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Tetrahedron.TangentBasis
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.Tetrahedron.PartialQ
public import HyperbolicSchlafli.Model.KleinModel
public import HyperbolicSchlafli.Tetrahedron.AngleDiff
public import HyperbolicSchlafli.Tetrahedron.VolumeDiff

/-!
# Schlafli

Full differential Schläfli formula for a compact non-degenerate
hyperbolic tetrahedron on `𝒰` (Theorem 2.5.1) and along smooth 1-parameter families.
-/

@[expose] public section

noncomputable section

open Finset Set
open scoped Topology

namespace HyperbolicSchlafli

/-- Theorem 2.5.1, Eq. (2.34): differential Schläfli formula `K · dV = (1/2) ∑_{i<j} lᵢⱼ · dθᵢⱼ`.

Теорема 2.5.1, формула (2.34): дифференциальная формула Шлефли для тетраэдра на `𝒰`. -/
theorem schlafli_tetrahedron {K : ℝ} (hK : K < 0)
    {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    K • fderiv ℝ (tetraVolume K) T =
      (1 / 2 : ℝ) • ∑ e ∈ tetraEdges,
        edgeLength K e.1 e.2 T • fderiv ℝ (edgeDihedralAngle e.1 e.2) T := by
  classical
  let X : Fin 4 → Fin 4 → Fin 4 → Fin 3 → ℝ := fun k j =>
    if h : k ≠ j then Classical.choose (exists_edgeDeform_tangent hK hT h) else 0
  have hX_val (k j : Fin 4) (hkj : k ≠ j) :
      X k j = Classical.choose (exists_edgeDeform_tangent hK hT hkj) := by
    simp [X, hkj]
  have hsupp : ∀ k j r : Fin 4, k ≠ j → r ≠ k → X k j r = 0 := by
    intro k j r hkj hrk
    rw [hX_val k j hkj]
    exact (Classical.choose_spec
      (Classical.choose_spec (exists_edgeDeform_tangent hK hT hkj))).2.1 r hrk
  have hdir : ∀ k j : Fin 4, k ≠ j →
      ∃ c : ℝ, c ≠ 0 ∧
        fderiv ℝ toKleinFun (T k) (X k j k) = c • (toKleinFun (T j) - toKleinFun (T k)) := by
    intro k j hkj
    rw [hX_val k j hkj]
    have hsp := Classical.choose_spec (exists_edgeDeform_tangent hK hT hkj)
    exact ⟨Classical.choose hsp, (Classical.choose_spec hsp).1, (Classical.choose_spec hsp).2.2.1⟩
  have hschlafli_gen : ∀ k j : Fin 4, k ≠ j →
      K * fderiv ℝ (tetraVolume K) T (X k j) =
        (1 / 2) * ∑ e ∈ tetraEdges,
          edgeLength K e.1 e.2 T * fderiv ℝ (edgeDihedralAngle e.1 e.2) T (X k j) := by
    intro k j hkj
    rw [hX_val k j hkj]
    exact (Classical.choose_spec
      (Classical.choose_spec (exists_edgeDeform_tangent hK hT hkj))).2.2.2
  let D : (Fin 4 → Fin 3 → ℝ) →L[ℝ] ℝ :=
    K • fderiv ℝ (tetraVolume K) T -
      (1 / 2 : ℝ) • ∑ e ∈ tetraEdges,
        edgeLength K e.1 e.2 T • fderiv ℝ (edgeDihedralAngle e.1 e.2) T
  have hker : Submodule.span ℝ {v | ∃ k j : Fin 4, k ≠ j ∧ v = X k j} ≤
      LinearMap.ker (D : (Fin 4 → Fin 3 → ℝ) →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, j, hkj, rfl⟩
    change D (X k j) = 0
    simp only [D, sub_apply, smul_apply, sum_apply, smul_eq_mul]
    linarith [hschlafli_gen k j hkj]
  rw [span_edgeDeform_eq_top hT X hsupp hdir] at hker
  ext v
  have hv : D v = 0 := hker (show v ∈ (⊤ : Submodule ℝ _) from trivial)
  simp only [D, sub_apply] at hv
  exact sub_eq_zero.mp hv

/-- Theorem 2.5.1 (1-parameter family): Schläfli formula along any smooth family `T(t) ∈ 𝒰`.

Теорема 2.5.1 (следствие): формула Шлефли вдоль любого гладкого семейства `T(t) ∈ 𝒰`. -/
theorem schlafli_tetrahedron_family {K : ℝ} (hK : K < 0)
    {γ : ℝ → Fin 4 → Fin 3 → ℝ} {t : ℝ}
    (hγT : γ t ∈ tetraSpace) (hγ : DifferentiableAt ℝ γ t) :
    K * deriv (fun s => tetraVolume K (γ s)) t =
      (1 / 2) * ∑ e ∈ tetraEdges,
        edgeLength K e.1 e.2 (γ t) * deriv (fun s => edgeDihedralAngle e.1 e.2 (γ s)) t := by
  have hV : deriv (fun s => tetraVolume K (γ s)) t =
      fderiv ℝ (tetraVolume K) (γ t) (deriv γ t) :=
    ((differentiableAt_tetraVolume hK hγT).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv
  have hθ (e : Fin 4 × Fin 4) (he : e ∈ tetraEdges) :
      deriv (fun s => edgeDihedralAngle e.1 e.2 (γ s)) t =
        fderiv ℝ (edgeDihedralAngle e.1 e.2) (γ t) (deriv γ t) := by
    have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp he).2
    exact ((differentiableAt_edgeDihedralAngle hγT hne).hasFDerivAt.comp_hasDerivAt t
      hγ.hasDerivAt).deriv
  rw [hV, Finset.sum_congr rfl fun e he => by rw [hθ e he]]
  have h := congrFun (congrArg DFunLike.coe (schlafli_tetrahedron hK hγT)) (deriv γ t)
  simpa only [smul_apply, sum_apply, smul_eq_mul] using h

end HyperbolicSchlafli

end
