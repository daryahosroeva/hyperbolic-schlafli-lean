/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Tetrahedron.PartialQ
public import HyperbolicSchlafli.Tetrahedron.AngleDiff
public import HyperbolicSchlafli.Tetrahedron.VolumeDiff
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.Model.KleinModel
public import HyperbolicSchlafli.Model.Isometries
public import HyperbolicSchlafli.Tetrahedron.StandardPosition
public import HyperbolicSchlafli.Model.HyperboloidModel
public import HyperbolicSchlafli.MathlibAux
public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.Tetrahedron.VolumeDerivSplit
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# TangentBasis

Construction of the 12-vector geodesic tangent basis `X_{k,j}`
via the Klein ball model and spanning theorem `span_edgeDeform_eq_top`.
-/

@[expose] public section

noncomputable section

open Finset Set
open scoped Topology

namespace HyperbolicSchlafli

private lemma sum_tetraEdges_perm (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → Fin 4 → ℝ)
    (hsym : ∀ a b, f b a = f a b) :
    ∑ e ∈ tetraEdges, f (σ e.1) (σ e.2) = ∑ e ∈ tetraEdges, f e.1 e.2 := by
  let φ : Fin 4 × Fin 4 → Fin 4 × Fin 4 := fun e =>
    if σ e.1 < σ e.2 then (σ e.1, σ e.2) else (σ e.2, σ e.1)
  refine Finset.sum_bij (fun e _ => φ e) ?_ ?_ ?_ ?_
  · intro e he
    have hne : σ e.1 ≠ σ e.2 := fun h => ne_of_lt (Finset.mem_filter.mp he).2 (σ.injective h)
    simp only [tetraEdges, Finset.mem_filter, Finset.mem_univ, true_and, φ]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
  · intro e₁ he₁ e₂ he₂ heq
    have h1 : e₁.1 < e₁.2 := (Finset.mem_filter.mp he₁).2
    have h2 : e₂.1 < e₂.2 := (Finset.mem_filter.mp he₂).2
    simp only [φ] at heq
    split_ifs at heq with c1 c2 c2
    · exact Prod.ext (σ.injective (congrArg Prod.fst heq)) (σ.injective (congrArg Prod.snd heq))
    · have ha : e₁.1 = e₂.2 := σ.injective (congrArg Prod.fst heq)
      have hb : e₁.2 = e₂.1 := σ.injective (congrArg Prod.snd heq)
      omega
    · have ha : e₁.2 = e₂.1 := σ.injective (congrArg Prod.fst heq)
      have hb : e₁.1 = e₂.2 := σ.injective (congrArg Prod.snd heq)
      omega
    · exact Prod.ext (σ.injective (congrArg Prod.snd heq)) (σ.injective (congrArg Prod.fst heq))
  · intro e he
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
    have hne : σ.symm e.1 ≠ σ.symm e.2 := fun h => ne_of_lt hlt (σ.symm.injective h)
    by_cases hc : σ.symm e.1 < σ.symm e.2
    · refine ⟨(σ.symm e.1, σ.symm e.2), ?_, ?_⟩
      · simp [tetraEdges, hc]
      · simp [φ, hlt]
    · have hgt : σ.symm e.2 < σ.symm e.1 := lt_of_le_of_ne (not_lt.mp hc) (Ne.symm hne)
      refine ⟨(σ.symm e.2, σ.symm e.1), ?_, ?_⟩
      · simp [tetraEdges, hgt]
      · simp [φ, not_lt.mpr (le_of_lt hlt)]
  · intro e _
    simp only [φ]
    split_ifs
    · rfl
    · exact (hsym _ _).symm

private lemma edgeDeform_klein_dir {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {k j : Fin 4} {g : IsomPos} {P : StdParams}
    (hg_j : g.actFun (T j) = ![0, 0, 1]) (hg_k : g.actFun (T k) = ![0, 0, P.q])
    {v : Fin 3 → ℝ} (hv : HasDerivAt (fun q' : ℝ => g.inv.actFun ![0, 0, q']) v P.q) :
    ∃ c : ℝ, c ≠ 0 ∧
      fderiv ℝ toKleinFun (T k) v = c • (toKleinFun (T j) - toKleinFun (T k)) := by
  let uj : Fin 4 → ℝ := toHyperboloidFun (T j)
  let uk : Fin 4 → ℝ := toHyperboloidFun (T k)
  have huj0 : 0 < uj 0 := (toHyperboloidFun_mem (hT.1 j)).2
  have huk0 : 0 < uk 0 := (toHyperboloidFun_mem (hT.1 k)).2
  let c : ℝ := 2 / (1 - P.q ^ 2) * (uj 0 / uk 0)
  have hc_ne : c ≠ 0 := by
    have hq : 0 < 1 - P.q ^ 2 := by nlinarith [P.hq0, P.hq1]
    exact ne_of_gt (mul_pos (div_pos two_pos hq) (div_pos huj0 huk0))
  refine ⟨c, hc_ne, ?_⟩
  have hgi_k : g.inv.actFun ![0, 0, P.q] = T k := by rw [← hg_k, g.inv_actFun_actFun (hT.1 k)]
  have hgi_j : g.inv.actFun ![0, 0, 1] = T j := by rw [← hg_j, g.inv_actFun_actFun (hT.1 j)]
  have htk_diff : DifferentiableAt ℝ toKleinFun (T k) :=
    (toKleinFun_contDiffOn.contDiffAt (isOpen_upperHalfSpace.mem_nhds (hT.1 k))).differentiableAt
      (by simp)
  have hcomp_lhs : HasDerivAt (fun q' => toKleinFun (g.inv.actFun ![0, 0, q']))
      (fderiv ℝ toKleinFun (T k) v) P.q := by
    have h1 : HasFDerivAt toKleinFun (fderiv ℝ toKleinFun (T k)) (g.inv.actFun ![0, 0, P.q]) := by
      rw [hgi_k]; exact htk_diff.hasFDerivAt
    exact h1.comp_hasDerivAt P.q hv
  let vf : ℝ → Fin 4 → ℝ := fun q' =>
    ![(q' ^ 2 + 1) / (2 * q'), 0, 0, (q' ^ 2 - 1) / (2 * q')]
  let uf : ℝ → Fin 4 → ℝ := fun q' => g.inv.mat.mulVec (vf q')
  have hq_ne : P.q ≠ 0 := ne_of_gt P.hq0
  have h1q_ne : 1 - P.q ^ 2 ≠ 0 := ne_of_gt (by nlinarith [P.hq0, P.hq1])
  have hq1_ne : P.q ^ 2 - 1 ≠ 0 := by intro h; apply h1q_ne; linarith
  have hvf_deriv : HasDerivAt vf
      ![(P.q ^ 2 - 1) / (2 * P.q ^ 2), 0, 0, (P.q ^ 2 + 1) / (2 * P.q ^ 2)] P.q := by
    have hsq : HasDerivAt (fun q' : ℝ => q' ^ 2) (2 * P.q) P.q := by
      simpa using hasDerivAt_pow 2 P.q
    have hden : HasDerivAt (fun q' : ℝ => 2 * q') 2 P.q :=
      hasDerivAt_congr_deriv ((hasDerivAt_id P.q).const_mul (2 : ℝ)) (by ring)
    refine hasDerivAt_pi_real fun i => ?_
    fin_cases i
    · change HasDerivAt (fun q' => (q' ^ 2 + 1) / (2 * q')) ((P.q ^ 2 - 1) / (2 * P.q ^ 2)) P.q
      refine hasDerivAt_congr_deriv
        ((hsq.add (hasDerivAt_const P.q 1)).div hden (mul_ne_zero two_ne_zero hq_ne)) ?_
      simp only [Pi.add_apply]; field_simp [hq_ne]; ring
    · exact hasDerivAt_const P.q 0
    · exact hasDerivAt_const P.q 0
    · change HasDerivAt (fun q' => (q' ^ 2 - 1) / (2 * q')) ((P.q ^ 2 + 1) / (2 * P.q ^ 2)) P.q
      refine hasDerivAt_congr_deriv
        ((hsq.sub (hasDerivAt_const P.q 1)).div hden (mul_ne_zero two_ne_zero hq_ne)) ?_
      simp only [Pi.sub_apply]; field_simp [hq_ne]; ring
  let Mclm : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      g.inv.mat i 0 • (ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ) +
      g.inv.mat i 1 • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ) +
      g.inv.mat i 2 • (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ) +
      g.inv.mat i 3 • (ContinuousLinearMap.proj 3 : (Fin 4 → ℝ) →L[ℝ] ℝ)
  have hMclm (w : Fin 4 → ℝ) : Mclm w = g.inv.mat.mulVec w := by
    ext i; simp [Mclm, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have huf_deriv : HasDerivAt uf
      (g.inv.mat.mulVec ![(P.q ^ 2 - 1) / (2 * P.q ^ 2), 0, 0, (P.q ^ 2 + 1) / (2 * P.q ^ 2)])
      P.q := by
    have heq : uf = fun q' => Mclm (vf q') := by funext q'; exact (hMclm _).symm
    rw [heq, ← hMclm]
    exact Mclm.hasFDerivAt.comp_hasDerivAt P.q hvf_deriv
  let β : ℝ := 2 / (1 - P.q ^ 2)
  let α : ℝ := (P.q ^ 2 + 1) / (P.q * (P.q ^ 2 - 1))
  have hv_lin :
      ![(P.q ^ 2 - 1) / (2 * P.q ^ 2), 0, 0, (P.q ^ 2 + 1) / (2 * P.q ^ 2)] =
        β • toHyperboloidFun ![0, 0, 1] + α • toHyperboloidFun ![0, 0, P.q] := by
    ext i
    fin_cases i
    · change (P.q ^ 2 - 1) / (2 * P.q ^ 2) =
        β * ((0 ^ 2 + 0 ^ 2 + 1 ^ 2 + 1) / (2 * 1)) +
        α * ((0 ^ 2 + 0 ^ 2 + P.q ^ 2 + 1) / (2 * P.q))
      dsimp only [β, α]; field_simp [hq_ne, h1q_ne, hq1_ne]; ring
    · change (0 : ℝ) = β * (0 / 1) + α * (0 / P.q); ring
    · change (0 : ℝ) = β * (0 / 1) + α * (0 / P.q); ring
    · change (P.q ^ 2 + 1) / (2 * P.q ^ 2) =
        β * ((0 ^ 2 + 0 ^ 2 + 1 ^ 2 - 1) / (2 * 1)) +
        α * ((0 ^ 2 + 0 ^ 2 + P.q ^ 2 - 1) / (2 * P.q))
      dsimp only [β, α]; field_simp [hq_ne, h1q_ne, hq1_ne]; ring
  have huj_eq : g.inv.mat.mulVec (toHyperboloidFun ![0, 0, 1]) = uj := by
    have h1 : (![0, 0, 1] : Fin 3 → ℝ) ∈ upperHalfSpace := by change (0 : ℝ) < 1; norm_num
    have h := toHyperboloidFun_actFun g.inv h1
    rw [hgi_j] at h; exact h.symm
  have huk_eq : g.inv.mat.mulVec (toHyperboloidFun ![0, 0, P.q]) = uk := by
    have hq_uhs : (![0, 0, P.q] : Fin 3 → ℝ) ∈ upperHalfSpace := P.hq0
    have h := toHyperboloidFun_actFun g.inv hq_uhs
    rw [hgi_k] at h; exact h.symm
  have huf_q : uf P.q = uk := by
    have hvq : vf P.q = toHyperboloidFun ![0, 0, P.q] := by
      ext i; fin_cases i <;> simp [vf, toHyperboloidFun]
    simp only [uf, hvq, huk_eq]
  have huf_dval :
      g.inv.mat.mulVec ![(P.q ^ 2 - 1) / (2 * P.q ^ 2), 0, 0, (P.q ^ 2 + 1) / (2 * P.q ^ 2)] =
        β • uj + α • uk := by
    rw [hv_lin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, huj_eq, huk_eq]
  rw [huf_dval] at huf_deriv
  have hklein_of_hyp (p : Fin 3 → ℝ) (hp : p ∈ upperHalfSpace) (m : Fin 3) :
      toKleinFun p m = toHyperboloidFun p m.succ / toHyperboloidFun p 0 := by
    have hpz : p 2 ≠ 0 := ne_of_gt hp
    have hs : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1 ≠ 0 := by positivity
    fin_cases m <;> simp [toKleinFun, toHyperboloidFun] <;> field_simp [hpz, hs]
  have hcomp_rhs : HasDerivAt (fun q' => toKleinFun (g.inv.actFun ![0, 0, q']))
      (c • (toKleinFun (T j) - toKleinFun (T k))) P.q := by
    have hproj_deriv : HasDerivAt (fun q' => fun m : Fin 3 => uf q' m.succ / uf q' 0)
        (c • (toKleinFun (T j) - toKleinFun (T k))) P.q := by
      refine hasDerivAt_pi_real fun m => ?_
      have hdm : HasDerivAt (fun q' => uf q' m.succ) (β * uj m.succ + α * uk m.succ) P.q :=
        hasDerivAt_congr_deriv
          ((ContinuousLinearMap.proj m.succ :
            (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt P.q huf_deriv)
          rfl
      have hd0 : HasDerivAt (fun q' => uf q' 0) (β * uj 0 + α * uk 0) P.q :=
        hasDerivAt_congr_deriv
          ((ContinuousLinearMap.proj (0 : Fin 4) :
            (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt P.q huf_deriv)
          rfl
      refine hasDerivAt_congr_deriv (hdm.div hd0 (by rw [huf_q]; exact ne_of_gt huk0)) ?_
      simp only [huf_q, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [hklein_of_hyp (T j) (hT.1 j) m, hklein_of_hyp (T k) (hT.1 k) m]
      dsimp only [c, β, uj, uk]
      have huj0' : toHyperboloidFun (T j) 0 ≠ 0 := ne_of_gt huj0
      have huk0' : toHyperboloidFun (T k) 0 ≠ 0 := ne_of_gt huk0
      field_simp [huj0', huk0', h1q_ne]
      ring
    refine hproj_deriv.congr_of_eventuallyEq ?_
    have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝 P.q := isOpen_Ioi.mem_nhds P.hq0
    filter_upwards [hnhds] with q' hq'
    have hq'_uhs : (![0, 0, q'] : Fin 3 → ℝ) ∈ upperHalfSpace := hq'
    have hmem : g.inv.actFun ![0, 0, q'] ∈ upperHalfSpace := g.inv.actFun_mem hq'_uhs
    have huf_eq : uf q' = toHyperboloidFun (g.inv.actFun ![0, 0, q']) := by
      have hvq' : vf q' = toHyperboloidFun ![0, 0, q'] := by
        ext i; fin_cases i <;> simp [vf, toHyperboloidFun]
      rw [toHyperboloidFun_actFun g.inv hq'_uhs, ← hvq']
    ext m
    rw [hklein_of_hyp _ hmem m, huf_eq]
  exact hcomp_lhs.unique hcomp_rhs

/-- Section 2.5: geodesic edge-deformation tangent vector `X_{k,j} ∈ T_T 𝒰` for each `k ≠ j`.

Раздел 2.5: касательный вектор `X_{k,j} ∈ T_T 𝒰` геодезической деформации ребра `A_k A_j`. -/
theorem exists_edgeDeform_tangent {K : ℝ} (hK : K < 0)
    {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) {k j : Fin 4} (hkj : k ≠ j) :
    ∃ (X : Fin 4 → Fin 3 → ℝ) (c : ℝ),
      c ≠ 0 ∧
      (∀ r : Fin 4, r ≠ k → X r = 0) ∧
      fderiv ℝ toKleinFun (T k) (X k) = c • (toKleinFun (T j) - toKleinFun (T k)) ∧
      K * fderiv ℝ (tetraVolume K) T X =
        (1 / 2) * ∑ e ∈ tetraEdges,
          edgeLength K e.1 e.2 T * fderiv ℝ (edgeDihedralAngle e.1 e.2) T X := by
  rcases exists_isom_to_standardPosition hT hkj.symm with ⟨g, σ, P, hσ0, hσ1, hact⟩
  let γ : ℝ → Fin 4 → Fin 3 → ℝ := fun q' r =>
    if r = k then g.inv.actFun ![0, 0, q'] else T r
  have hg_j : g.actFun (T j) = ![0, 0, 1] := by simpa [hσ0, StdParams.toTetra] using hact 0
  have hg_k : g.actFun (T k) = ![0, 0, P.q] := by simpa [hσ1, StdParams.toTetra] using hact 1
  have hγ_q : γ P.q = T := by
    ext r i
    by_cases hrk : r = k
    · subst hrk
      simp only [γ, ↓reduceIte, ← hg_k, g.inv_actFun_actFun (hT.1 r)]
    · simp [γ, hrk]
  have hγ_act (q' : ℝ) (hq' : 0 < q') : g.actTetra (γ q' ∘ σ) = P.toTetraAtQ q' := by
    ext m i
    fin_cases m
    · have hne : σ 0 ≠ k := by rw [hσ0]; exact hkj.symm
      change g.actFun (if σ 0 = k then g.inv.actFun ![0, 0, q'] else T (σ 0)) i = P.toTetra 0 i
      simp only [hne, ↓reduceIte]; exact congrFun (hact 0) i
    · change g.actFun (if σ 1 = k then g.inv.actFun ![0, 0, q'] else T (σ 1)) i =
        (![0, 0, q'] : Fin 3 → ℝ) i
      simp only [hσ1, ↓reduceIte]
      have hgi : g.actFun (g.inv.actFun ![0, 0, q']) = ![0, 0, q'] := by
        rw [← IsomPos.comp_actFun g g.inv hq', IsomPos.comp_inv, IsomPos.id_actFun hq']
      rw [hgi]
    · have hne : σ 2 ≠ k := by rw [← hσ1]; exact fun h => absurd (σ.injective h) (by decide)
      change g.actFun (if σ 2 = k then g.inv.actFun ![0, 0, q'] else T (σ 2)) i = P.toTetra 2 i
      simp only [hne, ↓reduceIte]; exact congrFun (hact 2) i
    · have hne : σ 3 ≠ k := by rw [← hσ1]; exact fun h => absurd (σ.injective h) (by decide)
      change g.actFun (if σ 3 = k then g.inv.actFun ![0, 0, q'] else T (σ 3)) i = P.toTetra 3 i
      simp only [hne, ↓reduceIte]; exact congrFun (hact 3) i
  have hγ_mem (q' : ℝ) (h0 : 0 < q') (h1 : q' < 1) : γ q' ∈ tetraSpace := by
    have hP' : P.toTetraAtQ q' ∈ tetraSpace := (P.withQ q' h0 h1).toTetra_mem_tetraSpace
    have hinv : g.inv.actTetra (P.toTetraAtQ q') = γ q' ∘ σ := by
      rw [← hγ_act q' h0]
      ext m i
      have hm_uhs : γ q' (σ m) ∈ upperHalfSpace := by
        by_cases h : σ m = k
        · simp only [γ, h, ↓reduceIte]; exact g.inv.actFun_mem h0
        · simp only [γ, h, ↓reduceIte]; exact hT.1 (σ m)
      exact congrFun (g.inv_actFun_actFun hm_uhs) i
    have hγσ : (γ q' ∘ σ) ∈ tetraSpace := hinv ▸ g.inv.actTetra_mem hP'
    have hback : (γ q' ∘ σ) ∘ σ.symm = γ q' := by funext r; simp
    exact hback ▸ tetraSpace_comp_perm hγσ σ.symm
  have hcur_diff : DifferentiableAt ℝ (fun q' : ℝ => g.inv.actFun ![0, 0, q']) P.q := by
    have h1 : DifferentiableAt ℝ g.inv.actFun ![0, 0, P.q] :=
      (g.inv.actFun_contDiffOn.contDiffAt (isOpen_upperHalfSpace.mem_nhds P.hq0)).differentiableAt
        (by simp)
    have h2 : DifferentiableAt ℝ (fun q' : ℝ => (![0, 0, q'] : Fin 3 → ℝ)) P.q := by
      refine differentiableAt_pi.mpr fun i => ?_
      fin_cases i
      · exact differentiableAt_const 0
      · exact differentiableAt_const 0
      · exact differentiableAt_id
    change DifferentiableAt ℝ (g.inv.actFun ∘ fun q' : ℝ => (![0, 0, q'] : Fin 3 → ℝ)) P.q
    exact h1.comp P.q h2
  have hγ_diff : DifferentiableAt ℝ γ P.q := by
    refine differentiableAt_pi.mpr fun r => ?_
    by_cases hrk : r = k
    · subst hrk; simpa [γ] using hcur_diff
    · simp only [γ, hrk, ↓reduceIte]; exact differentiableAt_const (T r)
  let X : Fin 4 → Fin 3 → ℝ := deriv γ P.q
  have hγ_hasDeriv : HasDerivAt γ X P.q := hγ_diff.hasDerivAt
  have hX_supp : ∀ r : Fin 4, r ≠ k → X r = 0 := by
    intro r hrk
    have hproj : HasDerivAt (fun q' => γ q' r) (X r) P.q :=
      (ContinuousLinearMap.proj r :
        (Fin 4 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt P.q hγ_hasDeriv
    have hconst : HasDerivAt (fun q' => γ q' r) 0 P.q := by
      have heq : (fun q' => γ q' r) = fun _ => T r := by funext q'; simp [γ, hrk]
      rw [heq]; exact hasDerivAt_const P.q (T r)
    exact hproj.unique hconst
  have hXk : HasDerivAt (fun q' : ℝ => g.inv.actFun ![0, 0, q']) (X k) P.q := by
    have hproj : HasDerivAt (fun q' => γ q' k) (X k) P.q :=
      (ContinuousLinearMap.proj k :
        (Fin 4 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt P.q hγ_hasDeriv
    have heq : (fun q' => γ q' k) = fun q' => g.inv.actFun ![0, 0, q'] := by
      funext q'; simp [γ]
    rwa [heq] at hproj
  rcases edgeDeform_klein_dir hT hg_j hg_k hXk with ⟨c, hc_ne, hklein_dir⟩
  -- Переносим формулу Шлефли по параметру q из стандартной позиции на вектор X
  have hvol_eq : (fun q' => tetraVolume K (γ q')) =ᶠ[𝓝 P.q]
      (fun q' => tetraVolume K (P.toTetraAtQ q')) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨P.hq0, P.hq1⟩] with q' hq'
    have hγm := hγ_mem q' hq'.1 hq'.2
    have hγσ := tetraSpace_comp_perm hγm σ
    rw [← hγ_act q' hq'.1, g.tetraVolume_actTetra hK hγσ, tetraVolume_comp_perm K hγm σ]
  have hang_eq (a b : Fin 4) (hab : a ≠ b) :
      (fun q' => edgeDihedralAngle (σ a) (σ b) (γ q')) =ᶠ[𝓝 P.q]
        (fun q' => edgeDihedralAngle a b (P.toTetraAtQ q')) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨P.hq0, P.hq1⟩] with q' hq'
    have hγm := hγ_mem q' hq'.1 hq'.2
    have hγσ := tetraSpace_comp_perm hγm σ
    rw [← hγ_act q' hq'.1, g.edgeDihedralAngle_actTetra a b hγσ,
      edgeDihedralAngle_comp_perm hγm σ hab]
  have hlen_eq (a b : Fin 4) :
      edgeLength K (σ a) (σ b) T = edgeLength K a b P.toTetra := by
    have hTσ := tetraSpace_comp_perm hT σ
    have hact_eq : g.actTetra (T ∘ σ) = P.toTetra := by
      funext m; change g.actFun (T (σ m)) = P.toTetra m; exact hact m
    rw [← hact_eq, g.edgeLength_actTetra K a b hTσ]
    rfl
  have hdV :
      fderiv ℝ (tetraVolume K) T X = deriv (fun q' => tetraVolume K (P.toTetraAtQ q')) P.q := by
    have h1 : HasDerivAt (fun q' => tetraVolume K (γ q')) (fderiv ℝ (tetraVolume K) T X) P.q := by
      have hfd : HasFDerivAt (tetraVolume K) (fderiv ℝ (tetraVolume K) T) (γ P.q) := by
        rw [hγ_q]; exact (differentiableAt_tetraVolume hK hT).hasFDerivAt
      exact hfd.comp_hasDerivAt P.q hγ_hasDeriv
    rw [← h1.deriv, hvol_eq.deriv_eq]
  have hdθ (a b : Fin 4) (hab : a ≠ b) :
      fderiv ℝ (edgeDihedralAngle (σ a) (σ b)) T X =
        deriv (fun q' => edgeDihedralAngle a b (P.toTetraAtQ q')) P.q := by
    have hσab : σ a ≠ σ b := fun h => hab (σ.injective h)
    have h1 : HasDerivAt (fun q' => edgeDihedralAngle (σ a) (σ b) (γ q'))
        (fderiv ℝ (edgeDihedralAngle (σ a) (σ b)) T X) P.q := by
      have hfd : HasFDerivAt (edgeDihedralAngle (σ a) (σ b))
          (fderiv ℝ (edgeDihedralAngle (σ a) (σ b)) T) (γ P.q) := by
        rw [hγ_q]; exact (differentiableAt_edgeDihedralAngle hT hσab).hasFDerivAt
      exact hfd.comp_hasDerivAt P.q hγ_hasDeriv
    rw [← h1.deriv, (hang_eq a b hab).deriv_eq]
  have hschlafli_X :
      K * fderiv ℝ (tetraVolume K) T X =
        (1 / 2) * ∑ e ∈ tetraEdges,
          edgeLength K e.1 e.2 T * fderiv ℝ (edgeDihedralAngle e.1 e.2) T X := by
    rw [hdV, P.partial_q_schlafli hK]
    congr 1
    rw [← sum_tetraEdges_perm σ
      (fun a b => edgeLength K a b T * fderiv ℝ (edgeDihedralAngle a b) T X)
      (fun a b => by
        rw [edgeLength_symm]
        have hfun : edgeDihedralAngle b a = edgeDihedralAngle a b :=
          funext (edgeDihedralAngle_symm a b)
        rw [hfun])]
    refine Finset.sum_congr rfl fun e he => ?_
    have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp he).2
    rw [hlen_eq e.1 e.2, hdθ e.1 e.2 hne]
  exact ⟨X, c, hc_ne, hX_supp, hklein_dir, hschlafli_X⟩

/-- Section 2.5: the 12 edge-deformation vectors `{X_{k,j}}` span the tangent space `T_T 𝒰`.

Раздел 2.5: 12 векторов `{X_{k,j}}` порождают все 12-мерное касательное пространство `T_T 𝒰`. -/
theorem span_edgeDeform_eq_top {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 3 → ℝ)
    (hsupp : ∀ k j r : Fin 4, k ≠ j → r ≠ k → X k j r = 0)
    (hdir : ∀ k j : Fin 4, k ≠ j →
      ∃ c : ℝ, c ≠ 0 ∧
        fderiv ℝ toKleinFun (T k) (X k j k) = c • (toKleinFun (T j) - toKleinFun (T k))) :
    Submodule.span ℝ {v | ∃ k j : Fin 4, k ≠ j ∧ v = X k j} = ⊤ := by
  let S : Submodule ℝ (Fin 4 → Fin 3 → ℝ) :=
    Submodule.span ℝ {v | ∃ k j : Fin 4, k ≠ j ∧ v = X k j}
  -- Шаг 1: 4×4-матрица вершин в модели Клейна невырождена
  let KMat : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun m => ![1, toKleinFun (T m) 0, toKleinFun (T m) 1, toKleinFun (T m) 2]
  have hKMat_det : KMat.det ≠ 0 := by
    have heq : hyperboloidVertMat T =
        Matrix.diagonal (fun m : Fin 4 => toHyperboloidFun (T m) 0) * KMat := by
      ext m r
      rw [Matrix.diagonal_mul]
      have hz : T m 2 ≠ 0 := ne_of_gt (hT.1 m)
      have hs : T m 0 ^ 2 + T m 1 ^ 2 + T m 2 ^ 2 + 1 ≠ 0 := by positivity
      fin_cases r <;>
        simp [hyperboloidVertMat, KMat, toHyperboloidFun, toKleinFun] <;>
        field_simp [hz, hs]
    have hVne := hyperboloidVertMat_det_ne_zero hT
    rw [heq, Matrix.det_mul] at hVne
    exact right_ne_zero_of_mul hVne
  -- Шаг 2: для каждого k тройка {toKleinFun (T j) - toKleinFun (T k) | j ≠ k} порождает ℝ³
  have hspan_klein (k : Fin 4) :
      Submodule.span ℝ (Set.range fun i : Fin 3 =>
        toKleinFun (T (k.succAbove i)) - toKleinFun (T k)) = ⊤ := by
    have hlin : LinearIndependent ℝ (fun i : Fin 3 =>
        toKleinFun (T (k.succAbove i)) - toKleinFun (T k)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let a : Fin 4 → ℝ := k.insertNth (-(∑ i : Fin 3, g i)) g
      have ha_sum : ∑ m : Fin 4, a m = 0 := by
        rw [Fin.sum_univ_succAbove _ k]
        simp [a]
      have ha_vec : ∑ m : Fin 4, a m • toKleinFun (T m) = 0 := by
        rw [Fin.sum_univ_succAbove _ k]
        simp only [a, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        have h1 : (-(∑ i : Fin 3, g i)) • toKleinFun (T k) +
            ∑ i : Fin 3, g i • toKleinFun (T (k.succAbove i)) =
            ∑ i : Fin 3, g i • (toKleinFun (T (k.succAbove i)) - toKleinFun (T k)) := by
          ext r
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply,
            neg_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
          ring
        rw [h1, hg]
      have hmul0 : KMat.transpose.mulVec a = 0 := by
        ext r
        fin_cases r
        · simpa [KMat, Matrix.mulVec, dotProduct] using ha_sum
        · simpa [KMat, Matrix.mulVec, dotProduct, mul_comm] using congrFun ha_vec 0
        · simpa [KMat, Matrix.mulVec, dotProduct, mul_comm] using congrFun ha_vec 1
        · simpa [KMat, Matrix.mulVec, dotProduct, mul_comm] using congrFun ha_vec 2
      have hunit : IsUnit KMat.transpose.det := by
        rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hKMat_det
      have ha0 : a = 0 := by
        calc a = (KMat.transpose⁻¹ * KMat.transpose).mulVec a := by
              rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
          _ = KMat.transpose⁻¹.mulVec (KMat.transpose.mulVec a) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
      intro i
      have := congrFun ha0 (k.succAbove i)
      simpa [a] using this
    exact hlin.span_eq_top_of_card_eq_finrank (by simp)
  -- Шаг 3: для каждого k дифференциал fderiv toKleinFun (T k) обратим с обратным fderiv ofKleinFun
  have hsingle_mem (k : Fin 4) (v : Fin 3 → ℝ) : Pi.single k v ∈ S := by
    let Lk : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fderiv ℝ toKleinFun (T k)
    let Lk_inv : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fderiv ℝ ofKleinFun (toKleinFun (T k))
    have hcomp_id : Lk_inv.comp Lk = ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
      have h1 : HasFDerivAt toKleinFun Lk (T k) :=
        ((toKleinFun_contDiffOn.contDiffAt
          (isOpen_upperHalfSpace.mem_nhds (hT.1 k))).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt ofKleinFun Lk_inv (toKleinFun (T k)) :=
        ((ofKleinFun_contDiffOn.contDiffAt
          (isOpen_kleinBall.mem_nhds (toKleinFun_mem (hT.1 k)))).differentiableAt
          (by simp)).hasFDerivAt
      have hcomp := h2.comp (T k) h1
      have hev : (ofKleinFun ∘ toKleinFun) =ᶠ[𝓝 (T k)] id := by
        filter_upwards [isOpen_upperHalfSpace.mem_nhds (hT.1 k)] with p hp
        exact congrArg Subtype.val (ofKlein_toKlein ⟨p, hp⟩)
      exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (T k))
    have hsingle_gen (i : Fin 3) :
        Pi.single k (Lk_inv (toKleinFun (T (k.succAbove i)) - toKleinFun (T k))) ∈ S := by
      have hne : k ≠ k.succAbove i := (Fin.succAbove_ne k i).symm
      rcases hdir k (k.succAbove i) hne with ⟨c, hc, hdir_eq⟩
      have hX_single : X k (k.succAbove i) = Pi.single k (X k (k.succAbove i) k) := by
        ext r m
        by_cases hrk : r = k
        · subst hrk; simp
        · simp [hsupp k (k.succAbove i) r hne hrk, hrk]
      have hLk_inv_eq :
          Lk_inv (toKleinFun (T (k.succAbove i)) - toKleinFun (T k)) =
            c⁻¹ • X k (k.succAbove i) k := by
        have h1 : Lk_inv (Lk (X k (k.succAbove i) k)) = X k (k.succAbove i) k := by
          have := congrFun (congrArg DFunLike.coe hcomp_id) (X k (k.succAbove i) k)
          simpa using this
        have h2 : Lk_inv (c • (toKleinFun (T (k.succAbove i)) - toKleinFun (T k))) =
            X k (k.succAbove i) k := by
          rwa [← hdir_eq]
        rw [map_smul] at h2
        rw [← h2, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [hLk_inv_eq, Pi.single_smul, ← hX_single]
      exact S.smul_mem c⁻¹ (Submodule.subset_span ⟨k, k.succAbove i, hne, rfl⟩)
    let ψ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 3 → ℝ) :=
      (LinearMap.single ℝ (fun _ : Fin 4 => Fin 3 → ℝ) k).comp
        (Lk_inv : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    have hmap_le : Submodule.map ψ ⊤ ≤ S := by
      rw [← hspan_klein k, Submodule.map_span_le]
      rintro _ ⟨i, rfl⟩
      exact hsingle_gen i
    have hv_eq : Pi.single k v = ψ (Lk v) := by
      change (Pi.single k v : Fin 4 → Fin 3 → ℝ) = Pi.single k (Lk_inv (Lk v))
      have h1 : Lk_inv (Lk v) = v := by
        have := congrFun (congrArg DFunLike.coe hcomp_id) v
        simpa using this
      rw [h1]
    rw [hv_eq]
    exact hmap_le ⟨Lk v, trivial, rfl⟩
  -- Шаг 4: раскладываем произвольный вектор V по 4 вершинам
  rw [eq_top_iff]
  intro V _
  have hdecomp : V = ∑ k : Fin 4, Pi.single k (V k) := by
    ext r m
    simp only [Finset.sum_apply, Pi.single_apply, apply_ite (fun f : Fin 3 → ℝ => f m),
      Pi.zero_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hdecomp]
  exact S.sum_mem fun k _ => hsingle_mem k (V k)

end HyperbolicSchlafli

end
