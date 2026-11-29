/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Tetrahedron.EdgeIntersection
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.Tetrahedron.StandardPosition
public import HyperbolicSchlafli.Tetrahedron.VolumeDerivSplit
public import HyperbolicSchlafli.Tetrahedron.HemisphereParams
public import HyperbolicSchlafli.Model.HyperboloidModel
public import HyperbolicSchlafli.Tetrahedron.EdgeVertical

/-!
# PartialQ

Constancy of the three dihedral angles `θ₀₁`, `θ₀₂`, `θ₀₃` incident to `A₀` under variation
of `q`, and the partial derivative Schläfli identity `K · ∂V/∂q = (1/2) ∑ lᵢⱼ · ∂θᵢⱼ/∂q`
in standard position (Proposition 2.4.1).
-/

@[expose] public section

noncomputable section

open Finset Set
open scoped Topology

namespace HyperbolicSchlafli

/-- Множество всех 6 ребер тетраэдра `{(i, j) | 0 ≤ i < j ≤ 3}`. -/
def tetraEdges : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun e => e.1 < e.2

theorem sum_tetraEdges (f : Fin 4 × Fin 4 → ℝ) :
    ∑ e ∈ tetraEdges, f e =
      f (0, 1) + f (0, 2) + f (0, 3) + f (1, 2) + f (1, 3) + f (2, 3) := by
  have hset : tetraEdges = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
    decide
  rw [hset]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

namespace StdParams

/-- Proposition 2.4.1: constancy of dihedral angle `θ₀₁` along edge `A₀A₁` as `q` varies.

Предложение 2.4.1: двугранный угол `θ₀₁` при ребре `A₀A₁` не зависит от параметра `q`. -/
theorem hasDerivAt_theta01_q (P : StdParams) :
    HasDerivAt (fun q' => edgeDihedralAngle 0 1 (P.toTetraAtQ q')) 0 P.q := by
  refine (hasDerivAt_const P.q (edgeDihedralAngle 0 1 P.toTetra)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨P.hq0, P.hq1⟩] with q' hq'
  let P' := P.withQ q' hq'.1 hq'.2
  change edgeDihedralAngle 0 1 P'.toTetra = edgeDihedralAngle 0 1 P.toTetra
  unfold edgeDihedralAngle
  change Real.arccos (-minkowskiInner (oppFaceNormal P'.toTetra 2) (oppFaceNormal P'.toTetra 3)) =
    Real.arccos (-minkowskiInner (oppFaceNormal P.toTetra 2) (oppFaceNormal P.toTetra 3))
  rw [P'.oppFaceNormal_std_2, P'.oppFaceNormal_std_3, P.oppFaceNormal_std_2, P.oppFaceNormal_std_3]
  rfl

/-- Proposition 2.4.1: constancy of dihedral angle `θ₀₂` along edge `A₀A₂` as `q` varies.

Предложение 2.4.1: двугранный угол `θ₀₂` при ребре `A₀A₂` не зависит от параметра `q`. -/
theorem hasDerivAt_theta02_q (P : StdParams) :
    HasDerivAt (fun q' => edgeDihedralAngle 0 2 (P.toTetraAtQ q')) 0 P.q := by
  refine (hasDerivAt_const P.q (edgeDihedralAngle 0 2 P.toTetra)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨P.hq0, P.hq1⟩] with q' hq'
  let P' := P.withQ q' hq'.1 hq'.2
  change edgeDihedralAngle 0 2 P'.toTetra = edgeDihedralAngle 0 2 P.toTetra
  unfold edgeDihedralAngle
  change Real.arccos (-minkowskiInner (oppFaceNormal P'.toTetra 1) (oppFaceNormal P'.toTetra 3)) =
    Real.arccos (-minkowskiInner (oppFaceNormal P.toTetra 1) (oppFaceNormal P.toTetra 3))
  rw [P'.oppFaceNormal_std_1, P'.oppFaceNormal_std_3, P.oppFaceNormal_std_1, P.oppFaceNormal_std_3]
  rfl

/-- Proposition 2.4.1: constancy of dihedral angle `θ₀₃` along edge `A₀A₃` as `q` varies.

Предложение 2.4.1: двугранный угол `θ₀₃` при ребре `A₀A₃` не зависит от параметра `q`. -/
theorem hasDerivAt_theta03_q (P : StdParams) :
    HasDerivAt (fun q' => edgeDihedralAngle 0 3 (P.toTetraAtQ q')) 0 P.q := by
  refine (hasDerivAt_const P.q (edgeDihedralAngle 0 3 P.toTetra)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨P.hq0, P.hq1⟩] with q' hq'
  let P' := P.withQ q' hq'.1 hq'.2
  change edgeDihedralAngle 0 3 P'.toTetra = edgeDihedralAngle 0 3 P.toTetra
  unfold edgeDihedralAngle
  change Real.arccos (-minkowskiInner (oppFaceNormal P'.toTetra 1) (oppFaceNormal P'.toTetra 2)) =
    Real.arccos (-minkowskiInner (oppFaceNormal P.toTetra 1) (oppFaceNormal P.toTetra 2))
  rw [P'.oppFaceNormal_std_1, P'.oppFaceNormal_std_2, P.oppFaceNormal_std_1, P.oppFaceNormal_std_2]
  rfl

/-- Proposition 2.4.1, Eq. (2.33): Schläfli identity for `∂V/∂q` in standard position.

Предложение 2.4.1, формула (2.33): формула Шлефли для частной производной `∂V/∂q`. -/
theorem partial_q_schlafli (P : StdParams) {K : ℝ} (hK : K < 0) :
    K * deriv (fun q' => tetraVolume K (P.toTetraAtQ q')) P.q =
      (1 / 2) * ∑ e ∈ tetraEdges,
        edgeLength K e.1 e.2 P.toTetra *
          deriv (fun q' => edgeDihedralAngle e.1 e.2 (P.toTetraAtQ q')) P.q := by
  rw [sum_tetraEdges, (P.hasDerivAt_tetraVolume_q hK).deriv,
    P.I1Double_eq_edges hK, P.I2Double_eq_edges hK,
    P.hasDerivAt_theta01_q.deriv, P.hasDerivAt_theta02_q.deriv, P.hasDerivAt_theta03_q.deriv]
  have h1 := P.edge_A1A2_contrib hK
  have h2 := P.edge_A2A3_contrib hK
  have h3 := P.edge_A1A3_contrib hK
  linarith

end StdParams

end HyperbolicSchlafli

end
