/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
import HyperbolicSchlafli.Tetrahedron.PartialQ

/-!
# Schlafli

Differentiability of volume and dihedral angles on `𝒰`, construction of the 12-vector
geodesic tangent basis `X_{k,j}` via the Klein ball model, and the full differential
Schläfli formula for a compact non-degenerate hyperbolic tetrahedron (Theorem 2.5.1).
-/

noncomputable section

open Finset Set MeasureTheory SingularStokes
open scoped Topology

namespace HyperbolicSchlafli

/-! ### Вспомогательные леммы о перестановках, симметрии и гладкости нормалей -/

private lemma hasDerivAt_congr_deriv'' {f : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hd : f' = g') : HasDerivAt f g' x :=
  hd ▸ h

private lemma hasDerivAt_pi_real {ι : Type*} [Finite ι] {f : ℝ → ι → ℝ} {f' : ι → ℝ} {x : ℝ}
    (h : ∀ i, HasDerivAt (fun t => f t i) (f' i) x) :
    HasDerivAt f f' x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt f
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' i)) x :=
    hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt
  have heq : (ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' i)) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f' := by
    apply ContinuousLinearMap.ext
    intro t
    funext i
    simp
  rwa [heq] at hpi

private lemma toHyperboloidFun_actFun (g : IsomPos) {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    toHyperboloidFun (g.actFun p) = g.mat.mulVec (toHyperboloidFun p) :=
  congrArg Subtype.val (toHyperboloid_ofHyperboloid (g.actHyperboloid (toHyperboloid ⟨p, hp⟩)))

private lemma fin3_ext' {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  funext i; fin_cases i <;> assumption

private lemma fin4_ext' {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  funext i; fin_cases i <;> assumption

private lemma otherVerts_ne {i j : Fin 4} (hij : i ≠ j) :
    (otherVerts i j).1 ≠ (otherVerts i j).2 := by
  fin_cases i <;> fin_cases j <;> simp_all [otherVerts]

private lemma otherVerts_symm (i j : Fin 4) : otherVerts j i = otherVerts i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma edgeLength_symm (K : ℝ) (i j : Fin 4) (T : Fin 4 → Fin 3 → ℝ) :
    edgeLength K j i T = edgeLength K i j T := by
  unfold edgeLength
  have hcomm : minkowskiInner (toHyperboloidFun (T j)) (toHyperboloidFun (T i)) =
      minkowskiInner (toHyperboloidFun (T i)) (toHyperboloidFun (T j)) := by
    unfold minkowskiInner; ring
  rw [hcomm]

private lemma edgeDihedralAngle_symm (i j : Fin 4) (T : Fin 4 → Fin 3 → ℝ) :
    edgeDihedralAngle j i T = edgeDihedralAngle i j T := by
  unfold edgeDihedralAngle
  rw [otherVerts_symm]

private lemma tetraSpace_comp_perm {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (σ : Equiv.Perm (Fin 4)) : (T ∘ σ) ∈ tetraSpace := by
  have hpos : ∀ k : Fin 4, (T ∘ σ) k ∈ upperHalfSpace := fun k => hT.1 (σ k)
  rw [mem_tetraSpace_iff_not_coplanar hpos]
  intro H hmem
  exact (mem_tetraSpace_iff_not_coplanar hT.1).mp hT H fun k => by simpa using hmem (σ.symm k)

private lemma oppFaceNormal_comp_perm {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    oppFaceNormal (T ∘ σ) k = oppFaceNormal T (σ k) := by
  refine oppFaceNormal_eq_of_plane (tetraSpace_comp_perm hT σ) k (oppFacePlane hT (σ k)) ?_ ?_
  · intro m hmk
    exact oppFaceNormal_inner_vertex hT (fun h => hmk (σ.injective h))
  · exact oppFaceNormal_inner_self_neg hT (σ k)

private lemma tetraVolume_comp_perm (K : ℝ) {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (σ : Equiv.Perm (Fin 4)) :
    tetraVolume K (T ∘ σ) = tetraVolume K T := by
  have hset : tetraSet (T ∘ σ) = tetraSet T := by
    ext p
    simp only [tetraSet, mem_ofPred_eq, oppFaceNormal_comp_perm hT σ]
    constructor
    · rintro ⟨hp, hall⟩
      exact ⟨hp, fun k => by simpa using hall (σ.symm k)⟩
    · rintro ⟨hp, hall⟩
      exact ⟨hp, fun k => hall (σ k)⟩
  unfold tetraVolume
  rw [hset]

private lemma otherVerts_perm_set (σ : Equiv.Perm (Fin 4)) {i j : Fin 4} (hij : i ≠ j) :
    (otherVerts (σ i) (σ j) = (σ (otherVerts i j).1, σ (otherVerts i j).2)) ∨
    (otherVerts (σ i) (σ j) = (σ (otherVerts i j).2, σ (otherVerts i j).1)) := by
  have hmem (a b c : Fin 4) (hab : a ≠ b) :
      c = (otherVerts a b).1 ∨ c = (otherVerts a b).2 ↔ c ≠ a ∧ c ≠ b := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [otherVerts]
  have h1 : σ (otherVerts i j).1 ≠ σ i ∧ σ (otherVerts i j).1 ≠ σ j := by
    have h := (hmem i j (otherVerts i j).1 hij).mp (Or.inl rfl)
    exact ⟨fun e => h.1 (σ.injective e), fun e => h.2 (σ.injective e)⟩
  have h2 : σ (otherVerts i j).2 ≠ σ i ∧ σ (otherVerts i j).2 ≠ σ j := by
    have h := (hmem i j (otherVerts i j).2 hij).mp (Or.inr rfl)
    exact ⟨fun e => h.1 (σ.injective e), fun e => h.2 (σ.injective e)⟩
  have hσne : σ i ≠ σ j := fun e => hij (σ.injective e)
  have h1' := (hmem (σ i) (σ j) (σ (otherVerts i j).1) hσne).mpr h1
  have h2' := (hmem (σ i) (σ j) (σ (otherVerts i j).2) hσne).mpr h2
  have hne12 : σ (otherVerts i j).1 ≠ σ (otherVerts i j).2 := fun e =>
    otherVerts_ne hij (σ.injective e)
  rcases h1' with e1 | e1 <;> rcases h2' with e2 | e2
  · exact absurd (e1.trans e2.symm) hne12
  · left; exact Prod.ext e1.symm e2.symm
  · right; exact Prod.ext e2.symm e1.symm
  · exact absurd (e1.trans e2.symm) hne12

private lemma edgeDihedralAngle_comp_perm {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (σ : Equiv.Perm (Fin 4)) {i j : Fin 4} (hij : i ≠ j) :
    edgeDihedralAngle i j (T ∘ σ) = edgeDihedralAngle (σ i) (σ j) T := by
  unfold edgeDihedralAngle
  dsimp only
  rw [oppFaceNormal_comp_perm hT σ, oppFaceNormal_comp_perm hT σ]
  rcases otherVerts_perm_set σ hij with h | h
  · rw [h]
  · rw [h]
    have hcomm :
        minkowskiInner (oppFaceNormal T (σ (otherVerts i j).1))
          (oppFaceNormal T (σ (otherVerts i j).2)) =
        minkowskiInner (oppFaceNormal T (σ (otherVerts i j).2))
          (oppFaceNormal T (σ (otherVerts i j).1)) := by
      unfold minkowskiInner; ring
    rw [hcomm]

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

private lemma det_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {M : E → Matrix (Fin n) (Fin n) ℝ} {x : E}
    (hM : ∀ i j, ContDiffAt ℝ ⊤ (fun y => M y i j) x) :
    ContDiffAt ℝ ⊤ (fun y => (M y).det) x := by
  have heq : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M y (σ i) i := by
    funext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have hprod : ∀ s : Finset (Fin n), ContDiffAt ℝ ⊤ (fun y => ∏ i ∈ s, M y (σ i) i) x := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simpa using (contDiffAt_const : ContDiffAt ℝ ⊤ (fun _ : E => (1 : ℝ)) x)
    | insert a s ha ih =>
      have hmul : (fun y => ∏ i ∈ insert a s, M y (σ i) i) =
          fun y => M y (σ a) a * ∏ i ∈ s, M y (σ i) i := by
        funext y; exact Finset.prod_insert ha
      rw [hmul]
      exact (hM (σ a) a).mul ih
  exact hprod Finset.univ

private lemma contDiffAt_toHyperboloidFun {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    ContDiffAt ℝ ⊤ toHyperboloidFun p := by
  have hc (k : Fin 3) : ContDiffAt ℝ ⊤ (fun q : Fin 3 → ℝ => q k) p :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (i := k)).contDiffAt
  have hsum : ContDiffAt ℝ ⊤ (fun q : Fin 3 → ℝ => q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) p :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)
  have hz : p 2 ≠ 0 := ne_of_gt hp
  have h2z : 2 * p 2 ≠ 0 := mul_ne_zero two_ne_zero hz
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (hsum.add contDiffAt_const).div (contDiffAt_const.mul (hc 2)) h2z
  · exact (hc 0).div (hc 2) hz
  · exact (hc 1).div (hc 2) hz
  · exact (hsum.sub contDiffAt_const).div (contDiffAt_const.mul (hc 2)) h2z

private lemma contDiffAt_oppFaceNormal {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) (k : Fin 4) :
    ContDiffAt ℝ ⊤ (fun S => oppFaceNormal S k) T := by
  have hV_entry (i j : Fin 4) :
      ContDiffAt ℝ ⊤ (fun S : Fin 4 → Fin 3 → ℝ => hyperboloidVertMat S i j) T :=
    ((contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (i := j)).contDiffAt.comp _
      (contDiffAt_toHyperboloidFun (hT.1 i))).comp T
      (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => Fin 3 → ℝ) (i := i)).contDiffAt
  have hdet_cd : ContDiffAt ℝ ⊤ (fun S => (hyperboloidVertMat S).det) T :=
    det_contDiffAt hV_entry
  have hdet_ne : (hyperboloidVertMat T).det ≠ 0 := hyperboloidVertMat_det_ne_zero hT
  have hadj_entry (r c : Fin 4) :
      ContDiffAt ℝ ⊤ (fun S => (hyperboloidVertMat S).adjugate r c) T := by
    let er : Fin 4 → ℝ := Pi.single r 1
    have heq : (fun S => (hyperboloidVertMat S).adjugate r c) =
        fun S => ((hyperboloidVertMat S).updateRow c er).det := by
      funext S; exact Matrix.adjugate_apply _ r c
    rw [heq]
    refine det_contDiffAt fun i j => ?_
    by_cases hic : i = c
    · subst hic
      have hconst : (fun S : Fin 4 → Fin 3 → ℝ =>
          (hyperboloidVertMat S).updateRow i er i j) = fun _ => er j := by
        funext S; simp
      rw [hconst]; exact contDiffAt_const
    · have hsame : (fun S : Fin 4 → Fin 3 → ℝ =>
          (hyperboloidVertMat S).updateRow c er i j) =
          fun S => hyperboloidVertMat S i j := by
        funext S; simp [Matrix.updateRow_ne hic]
      rw [hsame]; exact hV_entry i j
  have hinv_entry (r : Fin 4) :
      ContDiffAt ℝ ⊤ (fun S => (hyperboloidVertMat S)⁻¹ r k) T := by
    have heq : (fun S => (hyperboloidVertMat S)⁻¹ r k) =
        fun S => ((hyperboloidVertMat S).det)⁻¹ * (hyperboloidVertMat S).adjugate r k := by
      funext S
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact (hdet_cd.inv hdet_ne).mul (hadj_entry r k)
  have hraw : ContDiffAt ℝ ⊤ (fun S => rawOppNormal S k) T := by
    refine contDiffAt_pi.mpr fun i => ?_
    have heq : (fun S => rawOppNormal S k i) =
        fun S => (if i = 0 then (-1 : ℝ) else 1) * (hyperboloidVertMat S)⁻¹ i k := by
      funext S
      fin_cases i <;> simp [rawOppNormal, minkowskiMat, Matrix.mulVec_diagonal]
    rw [heq]
    exact contDiffAt_const.mul (hinv_entry i)
  have hraw_coord (i : Fin 4) : ContDiffAt ℝ ⊤ (fun S => rawOppNormal S k i) T :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (i := i)).contDiffAt.comp T hraw
  have hnorm_cd : ContDiffAt ℝ ⊤
      (fun S => minkowskiInner (rawOppNormal S k) (rawOppNormal S k)) T := by
    have heq : (fun S => minkowskiInner (rawOppNormal S k) (rawOppNormal S k)) =
        fun S => -(rawOppNormal S k 0 * rawOppNormal S k 0) +
          rawOppNormal S k 1 * rawOppNormal S k 1 +
          rawOppNormal S k 2 * rawOppNormal S k 2 +
          rawOppNormal S k 3 * rawOppNormal S k 3 := by
      funext S; unfold minkowskiInner; ring
    rw [heq]
    exact (((((hraw_coord 0).mul (hraw_coord 0)).neg).add ((hraw_coord 1).mul (hraw_coord 1))).add
      ((hraw_coord 2).mul (hraw_coord 2))).add ((hraw_coord 3).mul (hraw_coord 3))
  have hnorm_pos : 0 < minkowskiInner (rawOppNormal T k) (rawOppNormal T k) := by
    by_contra hle
    have hle' : minkowskiInner (rawOppNormal T k) (rawOppNormal T k) ≤ 0 := not_lt.mp hle
    have hsq0 : Real.sqrt (minkowskiInner (rawOppNormal T k) (rawOppNormal T k)) = 0 :=
      Real.sqrt_eq_zero_of_nonpos hle'
    have h0 : oppFaceNormal T k = 0 := by
      unfold oppFaceNormal; rw [hsq0, inv_zero, neg_zero, zero_smul]
    have h1 := oppFaceNormal_norm_eq hT k
    rw [h0] at h1
    simp [minkowskiInner] at h1
  unfold oppFaceNormal
  exact ((hnorm_cd.sqrt (ne_of_gt hnorm_pos)).inv
    (ne_of_gt (Real.sqrt_pos.mpr hnorm_pos))).neg.smul hraw

private lemma minkowskiInner_sq_lt_one_of_orth_hyperboloid
    {v nr ns : Fin 4 → ℝ} (hv : v ∈ hyperboloidSet)
    (hnr : minkowskiInner nr nr = 1) (hns : minkowskiInner ns ns = 1)
    (hvi_r : minkowskiInner nr v = 0) (hvi_s : minkowskiInner ns v = 0)
    (hne : nr ≠ ns) (hne_neg : nr ≠ -ns) :
    (-minkowskiInner nr ns) ^ 2 < 1 := by
  let c := minkowskiInner nr ns
  let w : Fin 4 → ℝ := nr - c • ns
  have hw_coord (m : Fin 4) : w m = nr m - c * ns m := rfl
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hlin : ∀ m : Fin 4, nr m = c * ns m := fun m => by
      have hm : nr m - c * ns m = 0 := congrFun hw0 m
      linarith
    have hc2 : c ^ 2 = 1 := by
      have h1 : minkowskiInner nr nr = c ^ 2 * minkowskiInner ns ns := by
        unfold minkowskiInner
        simp only [hlin]
        ring
      rw [hnr, hns, mul_one] at h1
      exact h1.symm
    have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hc1 : c = 1 := sub_eq_zero.mp h1
      apply hne; ext m; rw [hlin m, hc1, one_mul]
    · have hcm1 : c = -1 := eq_neg_of_add_eq_zero_left h2
      apply hne_neg; ext m; change nr m = -ns m; rw [hlin m, hcm1, neg_one_mul]
  have horth : minkowskiInner w v = 0 := by
    have hexp : minkowskiInner w v = minkowskiInner nr v - c * minkowskiInner ns v := by
      unfold minkowskiInner
      simp only [hw_coord]
      ring
    rw [hexp, hvi_r, hvi_s, mul_zero, sub_zero]
  have hv1 : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = v 0 ^ 2 - 1 := by
    have h := hv.1; unfold minkowskiInner at h; linarith
  have hwv : w 0 * v 0 = w 1 * v 1 + w 2 * v 2 + w 3 * v 3 := by
    unfold minkowskiInner at horth; linarith
  have hcs : (w 1 * v 1 + w 2 * v 2 + w 3 * v 3) ^ 2 ≤
      (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    nlinarith [sq_nonneg (w 1 * v 2 - w 2 * v 1), sq_nonneg (w 1 * v 3 - w 3 * v 1),
      sq_nonneg (w 2 * v 3 - w 3 * v 2)]
  have hspatial_pos : 0 < w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
    by_contra hle
    have hle' : w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 ≤ 0 := not_lt.mp hle
    have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
    have hw2 : w 2 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
    have hw3 : w 3 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
    have hw0 : w 0 = 0 := by
      have h0 : w 0 * v 0 = 0 := by rw [hwv, hw1, hw2, hw3]; ring
      exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hv.2)
    apply hw_ne
    ext m; fin_cases m <;> simp [hw0, hw1, hw2, hw3]
  have hww_pos : 0 < minkowskiInner w w := by
    have hv0_sq : 0 < v 0 ^ 2 := sq_pos_of_pos hv.2
    have hsq : w 0 ^ 2 * v 0 ^ 2 ≤ (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) * (v 0 ^ 2 - 1) := by
      calc w 0 ^ 2 * v 0 ^ 2 = (w 0 * v 0) ^ 2 := by ring
        _ = (w 1 * v 1 + w 2 * v 2 + w 3 * v 3) ^ 2 := by rw [hwv]
        _ ≤ (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := hcs
        _ = (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) * (v 0 ^ 2 - 1) := by rw [hv1]
    have hexp :
        v 0 ^ 2 * minkowskiInner w w =
          (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) * v 0 ^ 2 - w 0 ^ 2 * v 0 ^ 2 := by
      unfold minkowskiInner; ring
    have hmul : 0 < v 0 ^ 2 * minkowskiInner w w := by linarith
    exact pos_of_mul_pos_right hmul (le_of_lt hv0_sq)
  have hww_eq : minkowskiInner w w = 1 - c ^ 2 := by
    have hexp : minkowskiInner w w =
        minkowskiInner nr nr - 2 * c * minkowskiInner nr ns + c ^ 2 * minkowskiInner ns ns := by
      unfold minkowskiInner
      simp only [hw_coord]
      ring
    rw [hexp, hnr, hns]
    change 1 - 2 * c * c + c ^ 2 * 1 = 1 - c ^ 2
    ring
  change (-c) ^ 2 < 1
  rw [neg_sq]
  linarith

private lemma abs_cos_dihedral_lt_one {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {i j : Fin 4} (hij : i ≠ j) :
    (-minkowskiInner (oppFaceNormal T (otherVerts i j).1)
      (oppFaceNormal T (otherVerts i j).2)) ^ 2 < 1 := by
  let r := (otherVerts i j).1
  let s := (otherVerts i j).2
  have hir : i ≠ r := by
    dsimp only [r]
    fin_cases i <;> fin_cases j <;> simp_all [otherVerts]
  have his : i ≠ s := by
    dsimp only [s]
    fin_cases i <;> fin_cases j <;> simp_all [otherVerts]
  have hrs : r ≠ s := otherVerts_ne hij
  have hne : oppFaceNormal T r ≠ oppFaceNormal T s := by
    intro h
    have h1 := oppFaceNormal_inner_self_neg hT r
    rw [h, oppFaceNormal_inner_vertex hT hrs] at h1
    exact lt_irrefl 0 h1
  have hne_neg : oppFaceNormal T r ≠ -oppFaceNormal T s := by
    intro h
    have h1 := oppFaceNormal_inner_self_neg hT r
    rw [h] at h1
    have h2 : minkowskiInner (-oppFaceNormal T s) (toHyperboloidFun (T r)) =
        -minkowskiInner (oppFaceNormal T s) (toHyperboloidFun (T r)) := by
      simp only [minkowskiInner, Pi.neg_apply]; ring
    rw [h2, oppFaceNormal_inner_vertex hT hrs, neg_zero] at h1
    exact lt_irrefl 0 h1
  exact minkowskiInner_sq_lt_one_of_orth_hyperboloid
    (toHyperboloidFun_mem (hT.1 i))
    (oppFaceNormal_norm_eq hT r)
    (oppFaceNormal_norm_eq hT s)
    (oppFaceNormal_inner_vertex hT hir)
    (oppFaceNormal_inner_vertex hT his)
    hne hne_neg

private lemma differentiableAt_mul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => f y * g y) x :=
  hf.mul hg

private lemma differentiableAt_arccos_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (h1 : f x ≠ 1) (hm1 : f x ≠ -1) :
    DifferentiableAt ℝ (fun y => Real.arccos (f y)) x :=
  ((Real.hasDerivAt_arccos hm1 h1).hasFDerivAt.comp x hf.hasFDerivAt).differentiableAt

/-- Дифференцируемость двугранного угла θᵢⱼ в каждой точке пространства тетраэдров 𝒰. -/
theorem differentiableAt_edgeDihedralAngle {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {i j : Fin 4} (hij : i ≠ j) :
    DifferentiableAt ℝ (edgeDihedralAngle i j) T := by
  let r := (otherVerts i j).1
  let s := (otherVerts i j).2
  have hr : DifferentiableAt ℝ (fun S => oppFaceNormal S r) T :=
    (contDiffAt_oppFaceNormal hT r).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun S => oppFaceNormal S s) T :=
    (contDiffAt_oppFaceNormal hT s).differentiableAt (by simp)
  have hrc (m : Fin 4) : DifferentiableAt ℝ (fun S => oppFaceNormal S r m) T :=
    (ContinuousLinearMap.proj m : (Fin 4 → ℝ) →L[ℝ] ℝ).differentiableAt.comp T hr
  have hsc (m : Fin 4) : DifferentiableAt ℝ (fun S => oppFaceNormal S s m) T :=
    (ContinuousLinearMap.proj m : (Fin 4 → ℝ) →L[ℝ] ℝ).differentiableAt.comp T hs
  have hcos_diff : DifferentiableAt ℝ
      (fun S => -minkowskiInner (oppFaceNormal S r) (oppFaceNormal S s)) T := by
    have heq : (fun S => -minkowskiInner (oppFaceNormal S r) (oppFaceNormal S s)) =
        fun S => oppFaceNormal S r 0 * oppFaceNormal S s 0 -
          oppFaceNormal S r 1 * oppFaceNormal S s 1 -
          oppFaceNormal S r 2 * oppFaceNormal S s 2 -
          oppFaceNormal S r 3 * oppFaceNormal S s 3 := by
      funext S; unfold minkowskiInner; ring
    rw [heq]
    exact (((differentiableAt_mul_real (hrc 0) (hsc 0)).sub
      (differentiableAt_mul_real (hrc 1) (hsc 1))).sub
      (differentiableAt_mul_real (hrc 2) (hsc 2))).sub
      (differentiableAt_mul_real (hrc 3) (hsc 3))
  have hlt1 : (-minkowskiInner (oppFaceNormal T r) (oppFaceNormal T s)) ^ 2 < 1 :=
    abs_cos_dihedral_lt_one hT hij
  have hne1 : -minkowskiInner (oppFaceNormal T r) (oppFaceNormal T s) ≠ 1 := by
    intro h; rw [h] at hlt1; norm_num at hlt1
  have hnem1 : -minkowskiInner (oppFaceNormal T r) (oppFaceNormal T s) ≠ -1 := by
    intro h; rw [h] at hlt1; norm_num at hlt1
  have hedge_eq : edgeDihedralAngle i j =
      fun S => Real.arccos (-minkowskiInner (oppFaceNormal S r) (oppFaceNormal S s)) := by
    funext S; rfl
  rw [hedge_eq]
  exact differentiableAt_arccos_comp hcos_diff hne1 hnem1

/-! ### Гладкая параметризация объема в окрестности стандартной позиции -/

/-- Рациональная матрица `R(u) ∈ SO(3)`, переводящая `-u` в `(0, 0, -1)` без сингулярностей
на области `1 + u₂ > 0`. -/
private def stereoRotMat (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1 - u 0 ^ 2 / (1 + u 2), -(u 0 * u 1) / (1 + u 2), -u 0],
      ![-(u 0 * u 1) / (1 + u 2), 1 - u 1 ^ 2 / (1 + u 2), -u 1],
      ![u 0, u 1, u 2]]

private lemma stereoRotMat_orth {u : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (hden : 1 + u 2 ≠ 0) :
    (stereoRotMat u).transpose * stereoRotMat u = 1 := by
  have h00 : (1 - u 0 ^ 2 / (1 + u 2)) ^ 2 + (-(u 0 * u 1) / (1 + u 2)) ^ 2 + u 0 ^ 2 = 1 := by
    have h : (1 - u 0 ^ 2 / (1 + u 2)) ^ 2 + (-(u 0 * u 1) / (1 + u 2)) ^ 2 + u 0 ^ 2 - 1 =
        u 0 ^ 2 / (1 + u 2) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) := by field_simp [hden]; ring
    rw [hu, sub_self, mul_zero] at h; linarith
  have h11 : (-(u 0 * u 1) / (1 + u 2)) ^ 2 + (1 - u 1 ^ 2 / (1 + u 2)) ^ 2 + u 1 ^ 2 = 1 := by
    have h : (-(u 0 * u 1) / (1 + u 2)) ^ 2 + (1 - u 1 ^ 2 / (1 + u 2)) ^ 2 + u 1 ^ 2 - 1 =
        u 1 ^ 2 / (1 + u 2) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) := by field_simp [hden]; ring
    rw [hu, sub_self, mul_zero] at h; linarith
  have h01 : (1 - u 0 ^ 2 / (1 + u 2)) * (-(u 0 * u 1) / (1 + u 2)) +
      (-(u 0 * u 1) / (1 + u 2)) * (1 - u 1 ^ 2 / (1 + u 2)) + u 0 * u 1 = 0 := by
    have h : (1 - u 0 ^ 2 / (1 + u 2)) * (-(u 0 * u 1) / (1 + u 2)) +
        (-(u 0 * u 1) / (1 + u 2)) * (1 - u 1 ^ 2 / (1 + u 2)) + u 0 * u 1 =
        u 0 * u 1 / (1 + u 2) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) := by field_simp [hden]; ring
    rw [hu, sub_self, mul_zero] at h; exact h
  have h02 : (1 - u 0 ^ 2 / (1 + u 2)) * (-u 0) + (-(u 0 * u 1) / (1 + u 2)) * (-u 1) +
      u 0 * u 2 = 0 := by
    have h : (1 - u 0 ^ 2 / (1 + u 2)) * (-u 0) + (-(u 0 * u 1) / (1 + u 2)) * (-u 1) +
        u 0 * u 2 =
        u 0 / (1 + u 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) := by field_simp [hden]; ring
    rw [hu, sub_self, mul_zero] at h; exact h
  have h12 : (-(u 0 * u 1) / (1 + u 2)) * (-u 0) + (1 - u 1 ^ 2 / (1 + u 2)) * (-u 1) +
      u 1 * u 2 = 0 := by
    have h : (-(u 0 * u 1) / (1 + u 2)) * (-u 0) + (1 - u 1 ^ 2 / (1 + u 2)) * (-u 1) +
        u 1 * u 2 =
        u 1 / (1 + u 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) := by field_simp [hden]; ring
    rw [hu, sub_self, mul_zero] at h; exact h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stereoRotMat, Matrix.mul_apply, Fin.sum_univ_three]
  · linarith [h00, show (1 - u 0 ^ 2 / (1 + u 2)) * (1 - u 0 ^ 2 / (1 + u 2)) =
      (1 - u 0 ^ 2 / (1 + u 2)) ^ 2 by ring,
      show (-(u 0 * u 1) / (1 + u 2)) * (-(u 0 * u 1) / (1 + u 2)) =
        (-(u 0 * u 1) / (1 + u 2)) ^ 2 by ring,
      show u 0 * u 0 = u 0 ^ 2 by ring]
  · linarith [h01]
  · linarith [h02]
  · linarith [h01, show (-(u 0 * u 1) / (1 + u 2)) * (1 - u 0 ^ 2 / (1 + u 2)) =
      (1 - u 0 ^ 2 / (1 + u 2)) * (-(u 0 * u 1) / (1 + u 2)) by ring,
      show (1 - u 1 ^ 2 / (1 + u 2)) * (-(u 0 * u 1) / (1 + u 2)) =
        (-(u 0 * u 1) / (1 + u 2)) * (1 - u 1 ^ 2 / (1 + u 2)) by ring,
      show u 1 * u 0 = u 0 * u 1 by ring]
  · linarith [h11, show (-(u 0 * u 1) / (1 + u 2)) * (-(u 0 * u 1) / (1 + u 2)) =
      (-(u 0 * u 1) / (1 + u 2)) ^ 2 by ring,
      show (1 - u 1 ^ 2 / (1 + u 2)) * (1 - u 1 ^ 2 / (1 + u 2)) =
        (1 - u 1 ^ 2 / (1 + u 2)) ^ 2 by ring,
      show u 1 * u 1 = u 1 ^ 2 by ring]
  · linarith [h12]
  · linarith [h02, show (-u 0) * (1 - u 0 ^ 2 / (1 + u 2)) =
      (1 - u 0 ^ 2 / (1 + u 2)) * (-u 0) by ring,
      show (-u 1) * (-(u 0 * u 1) / (1 + u 2)) = (-(u 0 * u 1) / (1 + u 2)) * (-u 1) by ring,
      show u 2 * u 0 = u 0 * u 2 by ring]
  · linarith [h12, show (-u 0) * (-(u 0 * u 1) / (1 + u 2)) =
      (-(u 0 * u 1) / (1 + u 2)) * (-u 0) by ring,
      show (-u 1) * (1 - u 1 ^ 2 / (1 + u 2)) = (1 - u 1 ^ 2 / (1 + u 2)) * (-u 1) by ring,
      show u 2 * u 1 = u 1 * u 2 by ring]
  · linarith [hu, show (-u 0) * (-u 0) = u 0 ^ 2 by ring,
      show (-u 1) * (-u 1) = u 1 ^ 2 by ring, show u 2 * u 2 = u 2 ^ 2 by ring]

private lemma stereoRotMat_det {u : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (hden : 1 + u 2 ≠ 0) :
    (stereoRotMat u).det = 1 := by
  simp only [stereoRotMat, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have h :
      (1 - u 0 ^ 2 / (1 + u 2)) * (1 - u 1 ^ 2 / (1 + u 2)) * u 2 -
        (1 - u 0 ^ 2 / (1 + u 2)) * (-u 1) * u 1 -
        (-(u 0 * u 1) / (1 + u 2)) * (-(u 0 * u 1) / (1 + u 2)) * u 2 +
        (-(u 0 * u 1) / (1 + u 2)) * (-u 1) * u 0 +
        (-u 0) * (-(u 0 * u 1) / (1 + u 2)) * u 1 -
        (-u 0) * (1 - u 1 ^ 2 / (1 + u 2)) * u 0 - 1 =
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) / (1 + u 2) := by
    field_simp [hden]; ring
  rw [hu, sub_self, zero_div] at h
  linarith

private lemma stereoRotMat_mulVec_neg {u : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (hden : 1 + u 2 ≠ 0) :
    (stereoRotMat u).mulVec (-u) = ![0, 0, -1] := by
  refine fin3_ext' ?_ ?_ ?_
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change (1 - u 0 ^ 2 / (1 + u 2)) * (-u 0) + (-(u 0 * u 1) / (1 + u 2)) * (-u 1) +
      (-u 0) * (-u 2) = 0
    have h : (1 - u 0 ^ 2 / (1 + u 2)) * (-u 0) + (-(u 0 * u 1) / (1 + u 2)) * (-u 1) +
        (-u 0) * (-u 2) =
        u 0 / (1 + u 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) := by field_simp [hden]; ring
    rw [h, hu, sub_self, mul_zero]
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change (-(u 0 * u 1) / (1 + u 2)) * (-u 0) + (1 - u 1 ^ 2 / (1 + u 2)) * (-u 1) +
      (-u 1) * (-u 2) = 0
    have h : (-(u 0 * u 1) / (1 + u 2)) * (-u 0) + (1 - u 1 ^ 2 / (1 + u 2)) * (-u 1) +
        (-u 1) * (-u 2) =
        u 1 / (1 + u 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1) := by field_simp [hden]; ring
    rw [h, hu, sub_self, mul_zero]
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change u 0 * (-u 0) + u 1 * (-u 1) + u 2 * (-u 2) = -1
    have h : u 0 * (-u 0) + u 1 * (-u 1) + u 2 * (-u 2) = -(u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by
      ring
    rw [h, hu]

private def vecOfStdParams (P : StdParams) : Fin 6 → ℝ :=
  ![P.q, P.x₂, P.z₂, P.x₃, P.y₃, P.z₃]

private def stdVolIntegrand (p : Fin 6 → ℝ) (s : Fin 2 → ℝ) : ℝ :=
  let q := p 0
  let x₂ := p 1
  let z₂ := p 2
  let x₃ := p 3
  let y₃ := p 4
  let z₃ := p 5
  let u0 := s 0 * ((1 - s 1) * x₂ + s 1 * x₃)
  let u1 := s 0 * s 1 * y₃
  let a0 := (x₂ ^ 2 + z₂ ^ 2 - 1) / (2 * x₂)
  let b0 := (x₃ ^ 2 + y₃ ^ 2 + z₃ ^ 2 - 1) / (2 * y₃) -
    x₃ * (x₂ ^ 2 + z₂ ^ 2 - 1) / (2 * x₂ * y₃)
  let D0 := (a0 ^ 2 + b0 ^ 2 + 1) - ((u0 - a0) ^ 2 + (u1 - b0) ^ 2)
  let a1 := (x₂ ^ 2 + z₂ ^ 2 - q ^ 2) / (2 * x₂)
  let b1 := (x₃ ^ 2 + y₃ ^ 2 + z₃ ^ 2 - q ^ 2) / (2 * y₃) -
    x₃ * (x₂ ^ 2 + z₂ ^ 2 - q ^ 2) / (2 * x₂ * y₃)
  let D1 := (a1 ^ 2 + b1 ^ 2 + q ^ 2) - ((u0 - a1) ^ 2 + (u1 - b1) ^ 2)
  (s 0 * x₂ * y₃) * (D0⁻¹ - D1⁻¹)

private def stdVolFun (K : ℝ) (p : Fin 6 → ℝ) : ℝ :=
  -(2 * Real.sqrt (-K) ^ 3)⁻¹ * ∫ s in unitCube 2, stdVolIntegrand p s

private lemma stdVolFun_eq_tetraVolume (P : StdParams) {K : ℝ} (hK : K < 0) :
    stdVolFun K (vecOfStdParams P) = tetraVolume K P.toTetra := by
  rw [P.tetraVolume_std_eq hK]
  unfold stdVolFun
  congr 1
  have hchange (f : (Fin 2 → ℝ) → ℝ) :
      (∫ u in P.omegaTriangle, f u) =
        ∫ s in unitCube 2, (s 0 * P.x₂ * P.y₃) * f (P.tauFun s) := by
    have hD_ae : P.omegaTriangle =ᵐ[volume] interior P.omegaTriangle := by
      rw [MeasureTheory.ae_eq_set]
      exact ⟨P.volume_omegaTriangle_diff_interior, by simp [Set.sdiff_eq_empty.mpr interior_subset]⟩
    rw [setIntegral_congr_set hD_ae, ← P.tauFun_bijOn.image_eq]
    have hopen_meas : MeasurableSet (openUnitCube 2) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have hf' : ∀ s ∈ openUnitCube 2,
        HasFDerivWithinAt P.tauFun (fderiv ℝ P.tauFun s) (openUnitCube 2) s := fun s _ =>
      (P.tauFun_contDiff.differentiable (by simp) s).hasFDerivAt.hasFDerivWithinAt
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      hopen_meas hf' P.tauFun_bijOn.injOn,
      ← setIntegral_congr_set (openUnitCube_ae_eq_unitCube 2)]
    refine setIntegral_congr_fun hopen_meas fun s hs => ?_
    change |LinearMap.det (fderiv ℝ P.tauFun s : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))| *
        f (P.tauFun s) = _
    rw [P.det_fderiv_tauFun, abs_of_pos (mul_pos (mul_pos (hs 0 trivial).1 P.hx₂) P.hy₃)]
  have hint0 : IntegrableOn (fun s : Fin 2 → ℝ => (s 0 * P.x₂ * P.y₃) * (P.D0 (P.tauFun s))⁻¹)
      (unitCube 2) volume := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    refine ((continuous_apply 0).mul continuous_const |>.mul continuous_const).continuousOn.mul ?_
    exact (P.continuous_D0.comp P.tauFun_contDiff.continuous).continuousOn.inv₀ fun s hs =>
      ne_of_gt (P.D0_pos_on_omega (P.tauFun_mapsTo_omegaTriangle hs))
  have hint1 : IntegrableOn (fun s : Fin 2 → ℝ => (s 0 * P.x₂ * P.y₃) * (P.D1 (P.tauFun s))⁻¹)
      (unitCube 2) volume := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    refine ((continuous_apply 0).mul continuous_const |>.mul continuous_const).continuousOn.mul ?_
    exact (P.continuous_D1.comp P.tauFun_contDiff.continuous).continuousOn.inv₀ fun s hs =>
      ne_of_gt (P.D1_pos_on_omega (P.tauFun_mapsTo_omegaTriangle hs))
  rw [hchange (fun u => (P.D0 u)⁻¹), hchange (fun u => (P.D1 u)⁻¹), ← integral_sub hint0 hint1]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  simp only [stdVolIntegrand, vecOfStdParams, StdParams.D0, StdParams.D1, StdParams.R0Sq,
    StdParams.R1Sq, StdParams.a0, StdParams.b0, StdParams.a1, StdParams.b1, StdParams.tauFun,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma differentiableAt_stdVolFun (P : StdParams) {K : ℝ} (_hK : K < 0) :
    DifferentiableAt ℝ (stdVolFun K) (vecOfStdParams P) := by
  let p₀ := vecOfStdParams P
  let D0p : (Fin 6 → ℝ) × (Fin 2 → ℝ) → ℝ := fun ps =>
    let p := ps.1; let s := ps.2
    let u0 := s 0 * ((1 - s 1) * p 1 + s 1 * p 3)
    let u1 := s 0 * s 1 * p 4
    let a0 := (p 1 ^ 2 + p 2 ^ 2 - 1) / (2 * p 1)
    let b0 := (p 3 ^ 2 + p 4 ^ 2 + p 5 ^ 2 - 1) / (2 * p 4) -
      p 3 * (p 1 ^ 2 + p 2 ^ 2 - 1) / (2 * p 1 * p 4)
    (a0 ^ 2 + b0 ^ 2 + 1) - ((u0 - a0) ^ 2 + (u1 - b0) ^ 2)
  let D1p : (Fin 6 → ℝ) × (Fin 2 → ℝ) → ℝ := fun ps =>
    let p := ps.1; let s := ps.2
    let u0 := s 0 * ((1 - s 1) * p 1 + s 1 * p 3)
    let u1 := s 0 * s 1 * p 4
    let a1 := (p 1 ^ 2 + p 2 ^ 2 - p 0 ^ 2) / (2 * p 1)
    let b1 := (p 3 ^ 2 + p 4 ^ 2 + p 5 ^ 2 - p 0 ^ 2) / (2 * p 4) -
      p 3 * (p 1 ^ 2 + p 2 ^ 2 - p 0 ^ 2) / (2 * p 1 * p 4)
    (a1 ^ 2 + b1 ^ 2 + p 0 ^ 2) - ((u0 - a1) ^ 2 + (u1 - b1) ^ 2)
  let W₀ : Set ((Fin 6 → ℝ) × (Fin 2 → ℝ)) := {ps | 0 < ps.1 1 ∧ 0 < ps.1 4}
  have hW₀ : IsOpen W₀ := by
    have heq : W₀ = {ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) | 0 < ps.1 1} ∩
        {ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) | 0 < ps.1 4} := rfl
    rw [heq]
    exact (isOpen_lt continuous_const ((continuous_apply 1).comp continuous_fst)).inter
      (isOpen_lt continuous_const ((continuous_apply 4).comp continuous_fst))
  have hp_cd (k : Fin 6) : ContDiffOn ℝ ⊤ (fun ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) => ps.1 k) W₀ :=
    ((contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 6 => ℝ) (i := k)).comp contDiff_fst).contDiffOn
  have hs_cd (k : Fin 2) : ContDiffOn ℝ ⊤ (fun ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) => ps.2 k) W₀ :=
    ((contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (i := k)).comp contDiff_snd).contDiffOn
  have h1_cd : ContDiffOn ℝ ⊤ (fun _ : (Fin 6 → ℝ) × (Fin 2 → ℝ) => (1 : ℝ)) W₀ := contDiffOn_const
  have h2_cd : ContDiffOn ℝ ⊤ (fun _ : (Fin 6 → ℝ) × (Fin 2 → ℝ) => (2 : ℝ)) W₀ := contDiffOn_const
  have h2x₂_ne : ∀ ps ∈ W₀, 2 * ps.1 1 ≠ 0 := fun _ h => mul_ne_zero two_ne_zero (ne_of_gt h.1)
  have h2y₃_ne : ∀ ps ∈ W₀, 2 * ps.1 4 ≠ 0 := fun _ h => mul_ne_zero two_ne_zero (ne_of_gt h.2)
  have h2xy_ne : ∀ ps ∈ W₀, 2 * ps.1 1 * ps.1 4 ≠ 0 := fun _ h =>
    mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt h.1)) (ne_of_gt h.2)
  have hu0_cd : ContDiffOn ℝ ⊤
      (fun ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        ps.2 0 * ((1 - ps.2 1) * ps.1 1 + ps.2 1 * ps.1 3)) W₀ :=
    (hs_cd 0).mul (((h1_cd.sub (hs_cd 1)).mul (hp_cd 1)).add ((hs_cd 1).mul (hp_cd 3)))
  have hu1_cd : ContDiffOn ℝ ⊤
      (fun ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) => ps.2 0 * ps.2 1 * ps.1 4) W₀ :=
    ((hs_cd 0).mul (hs_cd 1)).mul (hp_cd 4)
  have hD0_cd : ContDiffOn ℝ ⊤ D0p W₀ := by
    have ha0 := ((((hp_cd 1).pow 2).add ((hp_cd 2).pow 2)).sub h1_cd).div
      (h2_cd.mul (hp_cd 1)) h2x₂_ne
    have hb0 := (((((hp_cd 3).pow 2).add ((hp_cd 4).pow 2)).add ((hp_cd 5).pow 2)).sub
      h1_cd).div (h2_cd.mul (hp_cd 4)) h2y₃_ne |>.sub
      (((hp_cd 3).mul ((((hp_cd 1).pow 2).add ((hp_cd 2).pow 2)).sub h1_cd)).div
        ((h2_cd.mul (hp_cd 1)).mul (hp_cd 4)) h2xy_ne)
    exact (((ha0.pow 2).add (hb0.pow 2)).add h1_cd).sub
      (((hu0_cd.sub ha0).pow 2).add ((hu1_cd.sub hb0).pow 2))
  have hD1_cd : ContDiffOn ℝ ⊤ D1p W₀ := by
    have ha1 := ((((hp_cd 1).pow 2).add ((hp_cd 2).pow 2)).sub ((hp_cd 0).pow 2)).div
      (h2_cd.mul (hp_cd 1)) h2x₂_ne
    have hb1 := (((((hp_cd 3).pow 2).add ((hp_cd 4).pow 2)).add ((hp_cd 5).pow 2)).sub
      ((hp_cd 0).pow 2)).div (h2_cd.mul (hp_cd 4)) h2y₃_ne |>.sub
      (((hp_cd 3).mul ((((hp_cd 1).pow 2).add ((hp_cd 2).pow 2)).sub ((hp_cd 0).pow 2))).div
        ((h2_cd.mul (hp_cd 1)).mul (hp_cd 4)) h2xy_ne)
    exact (((ha1.pow 2).add (hb1.pow 2)).add ((hp_cd 0).pow 2)).sub
      (((hu0_cd.sub ha1).pow 2).add ((hu1_cd.sub hb1).pow 2))
  let W : Set ((Fin 6 → ℝ) × (Fin 2 → ℝ)) := W₀ ∩ {ps | 0 < D0p ps ∧ 0 < D1p ps}
  have hW : IsOpen W := by
    have h1 : IsOpen (W₀ ∩ D0p ⁻¹' Ioi 0) :=
      hD0_cd.continuousOn.isOpen_inter_preimage hW₀ isOpen_Ioi
    have h2 : IsOpen (W₀ ∩ D1p ⁻¹' Ioi 0) :=
      hD1_cd.continuousOn.isOpen_inter_preimage hW₀ isOpen_Ioi
    have heq : W = (W₀ ∩ D0p ⁻¹' Ioi 0) ∩ (W₀ ∩ D1p ⁻¹' Ioi 0) := by ext ps; simp [W]; tauto
    rw [heq]; exact h1.inter h2
  have hW_sub : W ⊆ W₀ := inter_subset_left
  have hp0_mem (s : Fin 2 → ℝ) (hs : s ∈ unitCube 2) : (p₀, s) ∈ W := by
    refine ⟨⟨P.hx₂, P.hy₃⟩, ?_, ?_⟩
    · change 0 < P.D0 (P.tauFun s)
      exact P.D0_pos_on_omega (P.tauFun_mapsTo_omegaTriangle hs)
    · change 0 < P.D1 (P.tauFun s)
      exact P.D1_pos_on_omega (P.tauFun_mapsTo_omegaTriangle hs)
  have htube : ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall p₀ δ ×ˢ unitCube 2 ⊆ W := by
    have hcover : ∀ s ∈ unitCube 2, ∃ U V, IsOpen U ∧ IsOpen V ∧ p₀ ∈ U ∧ s ∈ V ∧ U ×ˢ V ⊆ W :=
      fun s hs => isOpen_prod_iff.mp hW p₀ s (hp0_mem s hs)
    choose U V hUo hVo hpU hsV hUV using hcover
    let U' : {s // s ∈ unitCube 2} → Set (Fin 6 → ℝ) := fun s => U s.1 s.2
    let V' : {s // s ∈ unitCube 2} → Set (Fin 2 → ℝ) := fun s => V s.1 s.2
    rcases isCompact_Icc.elim_finite_subcover V' (fun s => hVo s.1 s.2)
      (fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, hsV s hs⟩) with ⟨t, ht⟩
    let Uall : Set (Fin 6 → ℝ) := ⋂ s ∈ t, U' s
    have hUall_open : IsOpen Uall := isOpen_biInter_finset fun s _ => hUo s.1 s.2
    have hp0_Uall : p₀ ∈ Uall := mem_iInter₂.mpr fun s _ => hpU s.1 s.2
    rcases Metric.isOpen_iff.mp hUall_open p₀ hp0_Uall with ⟨r, hr, hball⟩
    refine ⟨r / 2, half_pos hr, ?_⟩
    rintro ⟨p, s⟩ ⟨hp, hs⟩
    have hs_cov := ht hs
    simp only [mem_iUnion, exists_prop] at hs_cov
    rcases hs_cov with ⟨a, hat, hsa⟩
    have hp_ball : p ∈ Metric.ball p₀ r := by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hp; linarith
    have hp_Ua : p ∈ U' a := mem_iInter₂.mp (hball hp_ball) a hat
    exact hUV a.1 a.2 ⟨hp_Ua, hsa⟩
  rcases htube with ⟨δ, hδ, hbox⟩
  let H : (Fin 6 → ℝ) × (Fin 2 → ℝ) → ℝ := fun ps => stdVolIntegrand ps.1 ps.2
  have hH_cd : ContDiffOn ℝ ⊤ H W := by
    have hfac : ContDiffOn ℝ ⊤
        (fun ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) => ps.2 0 * ps.1 1 * ps.1 4) W :=
      (((hs_cd 0).mul (hp_cd 1)).mul (hp_cd 4)).mono hW_sub
    have h0inv : ContDiffOn ℝ ⊤ (fun ps => (D0p ps)⁻¹) W :=
      (hD0_cd.mono hW_sub).inv fun ps hps => ne_of_gt hps.2.1
    have h1inv : ContDiffOn ℝ ⊤ (fun ps => (D1p ps)⁻¹) W :=
      (hD1_cd.mono hW_sub).inv fun ps hps => ne_of_gt hps.2.2
    exact hfac.mul (h0inv.sub h1inv)
  let inl : (Fin 6 → ℝ) →L[ℝ] ((Fin 6 → ℝ) × (Fin 2 → ℝ)) :=
    ContinuousLinearMap.inl ℝ (Fin 6 → ℝ) (Fin 2 → ℝ)
  let F' : (Fin 6 → ℝ) → (Fin 2 → ℝ) → ((Fin 6 → ℝ) →L[ℝ] ℝ) :=
    fun p s => (fderiv ℝ H (p, s)).comp inl
  have hF'_cont : ContinuousOn (fun ps : (Fin 6 → ℝ) × (Fin 2 → ℝ) => F' ps.1 ps.2) W := by
    have hfderiv_cont : ContinuousOn (fderiv ℝ H) W :=
      hH_cd.continuousOn_fderiv_of_isOpen hW (by simp)
    have hcomp_cont : Continuous (fun L : ((Fin 6 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ => L.comp inl) :=
      (ContinuousLinearMap.compL ℝ (Fin 6 → ℝ) ((Fin 6 → ℝ) × (Fin 2 → ℝ)) ℝ).flip inl |>.continuous
    exact hcomp_cont.comp_continuousOn hfderiv_cont
  have hcomp_box : IsCompact (Metric.closedBall p₀ δ ×ˢ unitCube 2) :=
    (isCompact_closedBall p₀ δ).prod isCompact_Icc
  rcases hcomp_box.exists_bound_of_continuousOn (hF'_cont.mono hbox) with ⟨M, hM⟩
  have hball_mem : Metric.ball p₀ δ ∈ 𝓝 p₀ := Metric.ball_mem_nhds p₀ hδ
  have hF_meas : ∀ᶠ p in 𝓝 p₀,
      AEStronglyMeasurable (fun s => stdVolIntegrand p s) (volume.restrict (unitCube 2)) := by
    filter_upwards [hball_mem] with p hp
    have hcont : ContinuousOn (fun s => H (p, s)) (unitCube 2) :=
      hH_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs => hbox ⟨Metric.ball_subset_closedBall hp, hs⟩
    exact hcont.aestronglyMeasurable measurableSet_Icc
  have hF_int : Integrable (fun s => stdVolIntegrand p₀ s) (volume.restrict (unitCube 2)) :=
    (hH_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs => hbox ⟨Metric.mem_closedBall_self (le_of_lt hδ), hs⟩).integrableOn_compact
      isCompact_Icc
  have hF'_meas : AEStronglyMeasurable (F' p₀) (volume.restrict (unitCube 2)) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs => hbox ⟨Metric.mem_closedBall_self (le_of_lt hδ), hs⟩).aestronglyMeasurable
      measurableSet_Icc
  have h_bound : ∀ᵐ s ∂(volume.restrict (unitCube 2)),
      ∀ p ∈ Metric.ball p₀ δ, ‖F' p s‖ ≤ M :=
    ae_restrict_of_forall_mem measurableSet_Icc fun s hs p hp =>
      hM (p, s) ⟨Metric.ball_subset_closedBall hp, hs⟩
  have hbound_int : Integrable (fun _ : Fin 2 → ℝ => M) (volume.restrict (unitCube 2)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have h_diff : ∀ᵐ s ∂(volume.restrict (unitCube 2)),
      ∀ p ∈ Metric.ball p₀ δ, HasFDerivAt (fun p' => stdVolIntegrand p' s) (F' p s) p := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs p hp => ?_
    have hmemW : (p, s) ∈ W := hbox ⟨Metric.ball_subset_closedBall hp, hs⟩
    have hHd : HasFDerivAt H (fderiv ℝ H (p, s)) (p, s) :=
      ((hH_cd.contDiffAt (hW.mem_nhds hmemW)).differentiableAt (by simp)).hasFDerivAt
    have hprod : HasFDerivAt (fun p' : Fin 6 → ℝ => (p', s)) inl p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const s p)
    exact hHd.comp p hprod
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le hball_mem hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff
  exact (hmain.const_mul (-(2 * Real.sqrt (-K) ^ 3)⁻¹)).differentiableAt

/-! ### Гладкая локальная карта `stdParamMap` в стандартную позицию -/

private def stdT1 (T : Fin 4 → Fin 3 → ℝ) (k : Fin 4) : Fin 3 → ℝ :=
  ![(T k 0 - T 0 0) / T 0 2, (T k 1 - T 0 1) / T 0 2, T k 2 / T 0 2]

private def stdV1 (T : Fin 4 → Fin 3 → ℝ) : Fin 4 → ℝ :=
  toHyperboloidFun (stdT1 T 1)

private def stdR1 (T : Fin 4 → Fin 3 → ℝ) : ℝ :=
  Real.sqrt (stdV1 T 1 ^ 2 + stdV1 T 2 ^ 2 + stdV1 T 3 ^ 2)

private def stdU1 (T : Fin 4 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-stdV1 T 1 / stdR1 T, -stdV1 T 2 / stdR1 T, -stdV1 T 3 / stdR1 T]

private def stdM2 (T : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := stereoRotMat (stdU1 T)
  Matrix.of
    ![![1, 0, 0, 0],
      ![0, R 0 0, R 0 1, R 0 2],
      ![0, R 1 0, R 1 1, R 1 2],
      ![0, R 2 0, R 2 1, R 2 2]]

private def stdT2 (T : Fin 4 → Fin 3 → ℝ) (k : Fin 4) : Fin 3 → ℝ :=
  ofHyperboloidFun ((stdM2 T).mulVec (toHyperboloidFun (stdT1 T k)))

private def stdR2 (T : Fin 4 → Fin 3 → ℝ) : ℝ :=
  Real.sqrt (stdT2 T 2 0 ^ 2 + stdT2 T 2 1 ^ 2)

private def stdParamMap (T : Fin 4 → Fin 3 → ℝ) : Fin 6 → ℝ :=
  let c := stdT2 T 2 0 / stdR2 T
  let s := -(stdT2 T 2 1 / stdR2 T)
  ![(stdV1 T 0 + stdR1 T)⁻¹, stdR2 T, stdT2 T 2 2,
    c * stdT2 T 3 0 - s * stdT2 T 3 1,
    s * stdT2 T 3 0 + c * stdT2 T 3 1,
    stdT2 T 3 2]

private lemma stdT1_at_std (P₀ : StdParams) : stdT1 P₀.toTetra = P₀.toTetra := by
  ext k i; fin_cases k <;> fin_cases i <;> simp [stdT1, StdParams.toTetra]

private lemma stdV1_at_std (P₀ : StdParams) :
    stdV1 P₀.toTetra = ![(P₀.q ^ 2 + 1) / (2 * P₀.q), 0, 0, (P₀.q ^ 2 - 1) / (2 * P₀.q)] := by
  unfold stdV1
  rw [stdT1_at_std]
  ext i; fin_cases i <;> simp [toHyperboloidFun, StdParams.toTetra]

private lemma stdR1_at_std (P₀ : StdParams) :
    stdR1 P₀.toTetra = (1 - P₀.q ^ 2) / (2 * P₀.q) := by
  unfold stdR1
  rw [stdV1_at_std]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : (0 : ℝ) ^ 2 + 0 ^ 2 + ((P₀.q ^ 2 - 1) / (2 * P₀.q)) ^ 2 =
      ((1 - P₀.q ^ 2) / (2 * P₀.q)) ^ 2 := by ring
  have hnn : 0 ≤ (1 - P₀.q ^ 2) / (2 * P₀.q) :=
    le_of_lt (div_pos (by nlinarith [P₀.hq0, P₀.hq1]) (mul_pos two_pos P₀.hq0))
  rw [h1, Real.sqrt_sq hnn]

private lemma stdU1_at_std (P₀ : StdParams) : stdU1 P₀.toTetra = ![0, 0, 1] := by
  have hv1 : stdV1 P₀.toTetra 1 = 0 := by rw [stdV1_at_std]; rfl
  have hv2 : stdV1 P₀.toTetra 2 = 0 := by rw [stdV1_at_std]; rfl
  have hv3 : stdV1 P₀.toTetra 3 = (P₀.q ^ 2 - 1) / (2 * P₀.q) := by rw [stdV1_at_std]; rfl
  ext i
  fin_cases i
  · change -stdV1 P₀.toTetra 1 / stdR1 P₀.toTetra = 0
    rw [hv1]; simp
  · change -stdV1 P₀.toTetra 2 / stdR1 P₀.toTetra = 0
    rw [hv2]; simp
  · change -stdV1 P₀.toTetra 3 / stdR1 P₀.toTetra = 1
    rw [hv3, stdR1_at_std]
    have hq : 1 - P₀.q ^ 2 ≠ 0 := ne_of_gt (by nlinarith [P₀.hq0, P₀.hq1])
    field_simp [ne_of_gt P₀.hq0, hq]; ring

private lemma stdM2_at_std (P₀ : StdParams) : stdM2 P₀.toTetra = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stdM2, stdU1_at_std, stereoRotMat]

private lemma stdT2_at_std (P₀ : StdParams) : stdT2 P₀.toTetra = P₀.toTetra := by
  ext k i
  change ofHyperboloidFun ((stdM2 P₀.toTetra).mulVec (toHyperboloidFun (stdT1 P₀.toTetra k))) i =
    P₀.toTetra k i
  rw [stdM2_at_std, Matrix.one_mulVec, stdT1_at_std]
  exact congrFun (congrArg Subtype.val
    (ofHyperboloid_toHyperboloid ⟨P₀.toTetra k, P₀.toTetra_mem_tetraSpace.1 k⟩)) i

private lemma stdR2_at_std (P₀ : StdParams) : stdR2 P₀.toTetra = P₀.x₂ := by
  unfold stdR2
  rw [stdT2_at_std]
  change Real.sqrt (P₀.x₂ ^ 2 + 0 ^ 2) = P₀.x₂
  rw [show P₀.x₂ ^ 2 + 0 ^ 2 = P₀.x₂ ^ 2 by ring, Real.sqrt_sq (le_of_lt P₀.hx₂)]

private lemma stdParamMap_at_std (P₀ : StdParams) :
    stdParamMap P₀.toTetra = vecOfStdParams P₀ := by
  unfold stdParamMap vecOfStdParams
  dsimp only
  rw [stdV1_at_std, stdR1_at_std, stdT2_at_std, stdR2_at_std]
  ext i
  fin_cases i
  · change ((P₀.q ^ 2 + 1) / (2 * P₀.q) + (1 - P₀.q ^ 2) / (2 * P₀.q))⁻¹ = P₀.q
    field_simp [ne_of_gt P₀.hq0]; ring
  · rfl
  · rfl
  · change P₀.x₂ / P₀.x₂ * P₀.x₃ - -(0 / P₀.x₂) * P₀.y₃ = P₀.x₃
    field_simp [ne_of_gt P₀.hx₂]; ring
  · change -(0 / P₀.x₂) * P₀.x₃ + P₀.x₂ / P₀.x₂ * P₀.y₃ = P₀.y₃
    field_simp [ne_of_gt P₀.hx₂]; ring
  · rfl

private lemma contDiffAt_stdT1 (P₀ : StdParams) (k : Fin 4) :
    ContDiffAt ℝ ⊤ (fun T => stdT1 T k) P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hc (a : Fin 4) (b : Fin 3) : ContDiffAt ℝ ⊤ (fun T : Fin 4 → Fin 3 → ℝ => T a b) T₀ :=
    ((contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (i := b)).comp
      (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => Fin 3 → ℝ) (i := a))).contDiffAt
  have hz0 : T₀ 0 2 ≠ 0 := by change (1 : ℝ) ≠ 0; norm_num
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact ((hc k 0).sub (hc 0 0)).div (hc 0 2) hz0
  · exact ((hc k 1).sub (hc 0 1)).div (hc 0 2) hz0
  · exact (hc k 2).div (hc 0 2) hz0

private lemma contDiffAt_stdV1 (P₀ : StdParams) :
    ContDiffAt ℝ ⊤ stdV1 P₀.toTetra := by
  have h1 : stdT1 P₀.toTetra 1 ∈ upperHalfSpace := by rw [stdT1_at_std]; exact P₀.hq0
  exact (contDiffAt_toHyperboloidFun h1).comp P₀.toTetra (contDiffAt_stdT1 P₀ 1)

private lemma contDiffAt_stdR1 (P₀ : StdParams) :
    ContDiffAt ℝ ⊤ stdR1 P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hv1_c (i : Fin 4) : ContDiffAt ℝ ⊤ (fun T => stdV1 T i) T₀ :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (i := i)).contDiffAt.comp T₀
      (contDiffAt_stdV1 P₀)
  have hrf_pos0 : 0 < stdR1 T₀ := by
    rw [stdR1_at_std]
    exact div_pos (by nlinarith [P₀.hq0, P₀.hq1]) (mul_pos two_pos P₀.hq0)
  have hsum := (((hv1_c 1).pow 2).add ((hv1_c 2).pow 2)).add ((hv1_c 3).pow 2)
  have hne : stdV1 T₀ 1 ^ 2 + stdV1 T₀ 2 ^ 2 + stdV1 T₀ 3 ^ 2 ≠ 0 := by
    have hpos : 0 < stdR1 T₀ ^ 2 := sq_pos_of_pos hrf_pos0
    unfold stdR1 at hpos
    rw [Real.sq_sqrt (by positivity)] at hpos
    exact ne_of_gt hpos
  exact hsum.sqrt hne

private lemma contDiffAt_stdU1_coord (P₀ : StdParams) (i : Fin 3) :
    ContDiffAt ℝ ⊤ (fun T => stdU1 T i) P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hv1_c (r : Fin 4) : ContDiffAt ℝ ⊤ (fun T => stdV1 T r) T₀ :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (i := r)).contDiffAt.comp T₀
      (contDiffAt_stdV1 P₀)
  have hrf_cd : ContDiffAt ℝ ⊤ stdR1 T₀ := contDiffAt_stdR1 P₀
  have hrf_ne : stdR1 T₀ ≠ 0 := by
    rw [stdR1_at_std]
    exact ne_of_gt (div_pos (by nlinarith [P₀.hq0, P₀.hq1]) (mul_pos two_pos P₀.hq0))
  fin_cases i
  · exact (hv1_c 1).neg.div hrf_cd hrf_ne
  · exact (hv1_c 2).neg.div hrf_cd hrf_ne
  · exact (hv1_c 3).neg.div hrf_cd hrf_ne

private lemma contDiffAt_stdM2_entry (P₀ : StdParams) (i j : Fin 4) :
    ContDiffAt ℝ ⊤ (fun T => stdM2 T i j) P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hu0 := contDiffAt_stdU1_coord P₀ 0
  have hu1 := contDiffAt_stdU1_coord P₀ 1
  have hu2 := contDiffAt_stdU1_coord P₀ 2
  have hden : ContDiffAt ℝ ⊤ (fun T => 1 + stdU1 T 2) T₀ := contDiffAt_const.add hu2
  have hden_ne : 1 + stdU1 T₀ 2 ≠ 0 := by rw [stdU1_at_std]; norm_num
  fin_cases i <;> fin_cases j
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const.sub ((hu0.pow 2).div hden hden_ne)
  · exact ((hu0.mul hu1).neg).div hden hden_ne
  · exact hu0.neg
  · exact contDiffAt_const
  · exact ((hu0.mul hu1).neg).div hden hden_ne
  · exact contDiffAt_const.sub ((hu1.pow 2).div hden hden_ne)
  · exact hu1.neg
  · exact contDiffAt_const
  · exact hu0
  · exact hu1
  · exact hu2

private lemma contDiffAt_stdT2 (P₀ : StdParams) (k : Fin 4) :
    ContDiffAt ℝ ⊤ (fun T => stdT2 T k) P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hvk_cd : ContDiffAt ℝ ⊤ (fun T => toHyperboloidFun (stdT1 T k)) T₀ := by
    have hk : stdT1 T₀ k ∈ upperHalfSpace := by
      rw [stdT1_at_std]; exact P₀.toTetra_mem_tetraSpace.1 k
    exact (contDiffAt_toHyperboloidFun hk).comp T₀ (contDiffAt_stdT1 P₀ k)
  have hvk_c (r : Fin 4) : ContDiffAt ℝ ⊤ (fun T => toHyperboloidFun (stdT1 T k) r) T₀ :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (i := r)).contDiffAt.comp T₀ hvk_cd
  have hmv_c (i : Fin 4) : ContDiffAt ℝ ⊤
      (fun T => (stdM2 T).mulVec (toHyperboloidFun (stdT1 T k)) i) T₀ := by
    have heq : (fun T => (stdM2 T).mulVec (toHyperboloidFun (stdT1 T k)) i) =
        fun T => ∑ r : Fin 4, stdM2 T i r * toHyperboloidFun (stdT1 T k) r := by
      funext T; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact ContDiffAt.sum fun r _ => (contDiffAt_stdM2_entry P₀ i r).mul (hvk_c r)
  have hden_cd := (hmv_c 0).sub (hmv_c 3)
  have hden_ne : (stdM2 T₀).mulVec (toHyperboloidFun (stdT1 T₀ k)) 0 -
      (stdM2 T₀).mulVec (toHyperboloidFun (stdT1 T₀ k)) 3 ≠ 0 := by
    rw [stdM2_at_std, Matrix.one_mulVec, stdT1_at_std]
    exact ne_of_gt (sub_pos_of_mem_hyperboloid
      (toHyperboloidFun_mem (P₀.toTetra_mem_tetraSpace.1 k)))
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (hmv_c 1).div hden_cd hden_ne
  · exact (hmv_c 2).div hden_cd hden_ne
  · exact contDiffAt_const.div hden_cd hden_ne

private lemma contDiffAt_stdR2 (P₀ : StdParams) :
    ContDiffAt ℝ ⊤ stdR2 P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hT2_c (i : Fin 3) : ContDiffAt ℝ ⊤ (fun T => stdT2 T 2 i) T₀ :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (i := i)).contDiffAt.comp T₀
      (contDiffAt_stdT2 P₀ 2)
  have hsum := ((hT2_c 0).pow 2).add ((hT2_c 1).pow 2)
  have hne : stdT2 T₀ 2 0 ^ 2 + stdT2 T₀ 2 1 ^ 2 ≠ 0 := by
    rw [stdT2_at_std]
    change P₀.x₂ ^ 2 + 0 ^ 2 ≠ 0
    exact ne_of_gt (by have hx := P₀.hx₂; positivity)
  exact hsum.sqrt hne

private lemma contDiffAt_stdParamMap (P₀ : StdParams) :
    ContDiffAt ℝ ⊤ stdParamMap P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hv1_0 : ContDiffAt ℝ ⊤ (fun T => stdV1 T 0) T₀ :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (i := 0)).contDiffAt.comp T₀
      (contDiffAt_stdV1 P₀)
  have hrf_cd := contDiffAt_stdR1 P₀
  have hr2_cd := contDiffAt_stdR2 P₀
  have hT2_c (k : Fin 4) (i : Fin 3) : ContDiffAt ℝ ⊤ (fun T => stdT2 T k i) T₀ :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (i := i)).contDiffAt.comp T₀
      (contDiffAt_stdT2 P₀ k)
  have hc_cd := (hT2_c 2 0).div hr2_cd (by rw [stdR2_at_std]; exact ne_of_gt P₀.hx₂)
  have hs_cd := ((hT2_c 2 1).div hr2_cd (by rw [stdR2_at_std]; exact ne_of_gt P₀.hx₂)).neg
  have hqden_ne : stdV1 T₀ 0 + stdR1 T₀ ≠ 0 := by
    rw [stdV1_at_std, stdR1_at_std]; simp only [Matrix.cons_val_zero]
    have hval : (P₀.q ^ 2 + 1) / (2 * P₀.q) + (1 - P₀.q ^ 2) / (2 * P₀.q) = 1 / P₀.q := by
      field_simp [ne_of_gt P₀.hq0]; ring
    rw [hval]
    exact one_div_ne_zero (ne_of_gt P₀.hq0)
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (hv1_0.add hrf_cd).inv hqden_ne
  · exact hr2_cd
  · exact hT2_c 2 2
  · exact (hc_cd.mul (hT2_c 3 0)).sub (hs_cd.mul (hT2_c 3 1))
  · exact (hs_cd.mul (hT2_c 3 0)).add (hc_cd.mul (hT2_c 3 1))
  · exact hT2_c 3 2

private def rotXY' (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : IsomPos :=
  IsomPos.rotOrigin
    (Matrix.of ![![c, -s, 0], ![s, c, 0], ![0, 0, 1]])
    (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hcs])
    (by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [hcs])

private lemma rotXY'_actFun (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    (rotXY' c s hcs).actFun p = ![c * p 0 - s * p 1, s * p 0 + c * p 1, p 2] := by
  have hp2 : p 2 ≠ 0 := ne_of_gt hp
  refine fin3_ext' ?_ ?_ ?_
  · change ofHyperboloidFun ((rotXY' c s hcs).mat.mulVec (toHyperboloidFun p)) 0 =
      c * p 0 - s * p 1
    simp only [ofHyperboloidFun_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      rotXY', IsomPos.rotOrigin, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hp2]; ring
  · change ofHyperboloidFun ((rotXY' c s hcs).mat.mulVec (toHyperboloidFun p)) 1 =
      s * p 0 + c * p 1
    simp only [ofHyperboloidFun_one, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      rotXY', IsomPos.rotOrigin, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hp2]; ring
  · change ofHyperboloidFun ((rotXY' c s hcs).mat.mulVec (toHyperboloidFun p)) 2 = p 2
    simp only [ofHyperboloidFun_two, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      rotXY', IsomPos.rotOrigin, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hp2]; ring

private lemma tetraVolume_eq_stdVolFun_of_stdParamMap {K : ℝ} (hK : K < 0)
    {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (hrf_pos : 0 < stdR1 T) (hu2_pos : 0 < 1 + stdU1 T 2) (hr2_pos : 0 < stdR2 T)
    (hq0 : 0 < stdParamMap T 0) (hq1 : stdParamMap T 0 < 1)
    (hx2 : 0 < stdParamMap T 1) (hz2 : 0 < stdParamMap T 2)
    (hy3 : 0 < stdParamMap T 4) (hz3 : 0 < stdParamMap T 5) :
    tetraVolume K T = stdVolFun K (stdParamMap T) := by
  let P : StdParams :=
    { q := stdParamMap T 0, x₂ := stdParamMap T 1, z₂ := stdParamMap T 2,
      x₃ := stdParamMap T 3, y₃ := stdParamMap T 4, z₃ := stdParamMap T 5,
      hq0 := hq0, hq1 := hq1, hx₂ := hx2, hz₂ := hz2, hy₃ := hy3, hz₃ := hz3 }
  have hPvec : vecOfStdParams P = stdParamMap T := by
    ext i; fin_cases i <;> rfl
  rw [← hPvec, stdVolFun_eq_tetraVolume P hK]
  have hz0 : 0 < T 0 2 := hT.1 0
  let g₁ : IsomPos :=
    (IsomPos.homothety (T 0 2)⁻¹ (inv_pos.mpr hz0)).comp (IsomPos.horizShift (-T 0 0) (-T 0 1))
  have hg₁_eq (k : Fin 4) : g₁.actFun (T k) = stdT1 T k := by
    have hk : 0 < T k 2 := hT.1 k
    rw [IsomPos.comp_actFun _ _ hk, IsomPos.horizShift_actFun _ _ hk,
      IsomPos.homothety_actFun (inv_pos.mpr hz0) (by change 0 < T k 2; exact hk)]
    ext i; fin_cases i <;> simp [stdT1, div_eq_inv_mul, sub_eq_add_neg]
  have hT1_uhs (k : Fin 4) : stdT1 T k ∈ upperHalfSpace := by
    rw [← hg₁_eq k]; exact g₁.actFun_mem (hT.1 k)
  have huf_unit : stdU1 T 0 ^ 2 + stdU1 T 1 ^ 2 + stdU1 T 2 ^ 2 = 1 := by
    have hr2_eq : stdR1 T ^ 2 = stdV1 T 1 ^ 2 + stdV1 T 2 ^ 2 + stdV1 T 3 ^ 2 :=
      Real.sq_sqrt (by positivity)
    change (-stdV1 T 1 / stdR1 T) ^ 2 + (-stdV1 T 2 / stdR1 T) ^ 2 +
      (-stdV1 T 3 / stdR1 T) ^ 2 = 1
    field_simp [ne_of_gt hrf_pos]
    linarith [hr2_eq]
  let g₂ : IsomPos :=
    IsomPos.rotOrigin (stereoRotMat (stdU1 T))
      (stereoRotMat_orth huf_unit (ne_of_gt hu2_pos))
      (stereoRotMat_det huf_unit (ne_of_gt hu2_pos))
  have hM2_eq : g₂.mat = stdM2 T := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₂, IsomPos.rotOrigin, stdM2]
  have hg₂_eq (k : Fin 4) : g₂.actFun (stdT1 T k) = stdT2 T k := by
    change ofHyperboloidFun (g₂.mat.mulVec (toHyperboloidFun (stdT1 T k))) = _
    rw [hM2_eq]; rfl
  have hT2_uhs (k : Fin 4) : stdT2 T k ∈ upperHalfSpace := by
    rw [← hg₂_eq k]; exact g₂.actFun_mem (hT1_uhs k)
  have hT2_0' : stdT2 T 0 = ![0, 0, 1] := by
    have h10 : stdT1 T 0 = ![0, 0, 1] := by
      ext i; fin_cases i <;> simp [stdT1, div_self (ne_of_gt hz0)]
    rw [← hg₂_eq 0, h10]
    exact IsomPos.rotOrigin_fix_base _ _ _
  have hT2_1' : stdT2 T 1 = ![0, 0, (stdV1 T 0 + stdR1 T)⁻¹] := by
    change ofHyperboloidFun ((stdM2 T).mulVec (stdV1 T)) = _
    have hmul : (stdM2 T).mulVec (stdV1 T) = ![stdV1 T 0, 0, 0, -stdR1 T] := by
      have hrot := stereoRotMat_mulVec_neg huf_unit (ne_of_gt hu2_pos)
      have hv1 : stdV1 T 1 = stdR1 T * (-(stdU1 T 0)) := by
        change stdV1 T 1 = stdR1 T * -(-stdV1 T 1 / stdR1 T); field_simp [ne_of_gt hrf_pos]
      have hv2 : stdV1 T 2 = stdR1 T * (-(stdU1 T 1)) := by
        change stdV1 T 2 = stdR1 T * -(-stdV1 T 2 / stdR1 T); field_simp [ne_of_gt hrf_pos]
      have hv3 : stdV1 T 3 = stdR1 T * (-(stdU1 T 2)) := by
        change stdV1 T 3 = stdR1 T * -(-stdV1 T 3 / stdR1 T); field_simp [ne_of_gt hrf_pos]
      have hr0 : stereoRotMat (stdU1 T) 0 0 * (-stdU1 T 0) +
          stereoRotMat (stdU1 T) 0 1 * (-stdU1 T 1) +
          stereoRotMat (stdU1 T) 0 2 * (-stdU1 T 2) = 0 := by
        have h := congrFun hrot 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.neg_apply,
          Matrix.cons_val_zero] at h
        linarith
      have hr1 : stereoRotMat (stdU1 T) 1 0 * (-stdU1 T 0) +
          stereoRotMat (stdU1 T) 1 1 * (-stdU1 T 1) +
          stereoRotMat (stdU1 T) 1 2 * (-stdU1 T 2) = 0 := by
        have h := congrFun hrot 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.neg_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero] at h
        linarith
      have hr2 : stereoRotMat (stdU1 T) 2 0 * (-stdU1 T 0) +
          stereoRotMat (stdU1 T) 2 1 * (-stdU1 T 1) +
          stereoRotMat (stdU1 T) 2 2 * (-stdU1 T 2) = -1 := by
        have h := congrFun hrot 2
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.neg_apply,
          Matrix.cons_val] at h
        linarith
      refine fin4_ext' ?_ ?_ ?_ ?_
      · simp [stdM2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        have hrow :
            stdM2 T 1 0 * stdV1 T 0 + stdM2 T 1 1 * stdV1 T 1 +
              stdM2 T 1 2 * stdV1 T 2 + stdM2 T 1 3 * stdV1 T 3 =
            stereoRotMat (stdU1 T) 0 0 * stdV1 T 1 +
              stereoRotMat (stdU1 T) 0 1 * stdV1 T 2 +
              stereoRotMat (stdU1 T) 0 2 * stdV1 T 3 := by
          simp [stdM2]
        rw [hrow, hv1, hv2, hv3]
        change _ = 0
        calc stereoRotMat (stdU1 T) 0 0 * (stdR1 T * -stdU1 T 0) +
              stereoRotMat (stdU1 T) 0 1 * (stdR1 T * -stdU1 T 1) +
              stereoRotMat (stdU1 T) 0 2 * (stdR1 T * -stdU1 T 2)
          _ = stdR1 T * (stereoRotMat (stdU1 T) 0 0 * (-stdU1 T 0) +
                stereoRotMat (stdU1 T) 0 1 * (-stdU1 T 1) +
                stereoRotMat (stdU1 T) 0 2 * (-stdU1 T 2)) := by ring
          _ = 0 := by rw [hr0]; ring
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        have hrow :
            stdM2 T 2 0 * stdV1 T 0 + stdM2 T 2 1 * stdV1 T 1 +
              stdM2 T 2 2 * stdV1 T 2 + stdM2 T 2 3 * stdV1 T 3 =
            stereoRotMat (stdU1 T) 1 0 * stdV1 T 1 +
              stereoRotMat (stdU1 T) 1 1 * stdV1 T 2 +
              stereoRotMat (stdU1 T) 1 2 * stdV1 T 3 := by
          simp [stdM2]
        rw [hrow, hv1, hv2, hv3]
        change _ = 0
        calc stereoRotMat (stdU1 T) 1 0 * (stdR1 T * -stdU1 T 0) +
              stereoRotMat (stdU1 T) 1 1 * (stdR1 T * -stdU1 T 1) +
              stereoRotMat (stdU1 T) 1 2 * (stdR1 T * -stdU1 T 2)
          _ = stdR1 T * (stereoRotMat (stdU1 T) 1 0 * (-stdU1 T 0) +
                stereoRotMat (stdU1 T) 1 1 * (-stdU1 T 1) +
                stereoRotMat (stdU1 T) 1 2 * (-stdU1 T 2)) := by ring
          _ = 0 := by rw [hr1]; ring
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        have hrow :
            stdM2 T 3 0 * stdV1 T 0 + stdM2 T 3 1 * stdV1 T 1 +
              stdM2 T 3 2 * stdV1 T 2 + stdM2 T 3 3 * stdV1 T 3 =
            stereoRotMat (stdU1 T) 2 0 * stdV1 T 1 +
              stereoRotMat (stdU1 T) 2 1 * stdV1 T 2 +
              stereoRotMat (stdU1 T) 2 2 * stdV1 T 3 := by
          simp [stdM2]
        rw [hrow, hv1, hv2, hv3]
        change _ = -stdR1 T
        calc stereoRotMat (stdU1 T) 2 0 * (stdR1 T * -stdU1 T 0) +
              stereoRotMat (stdU1 T) 2 1 * (stdR1 T * -stdU1 T 1) +
              stereoRotMat (stdU1 T) 2 2 * (stdR1 T * -stdU1 T 2)
          _ = stdR1 T * (stereoRotMat (stdU1 T) 2 0 * (-stdU1 T 0) +
                stereoRotMat (stdU1 T) 2 1 * (-stdU1 T 1) +
                stereoRotMat (stdU1 T) 2 2 * (-stdU1 T 2)) := by ring
          _ = -stdR1 T := by rw [hr2]; ring
    rw [hmul]
    ext i; fin_cases i <;> simp [ofHyperboloidFun, sub_neg_eq_add]
  have hcs3 : (stdT2 T 2 0 / stdR2 T) ^ 2 + (-(stdT2 T 2 1 / stdR2 T)) ^ 2 = 1 := by
    have hr2_sq : stdR2 T ^ 2 = stdT2 T 2 0 ^ 2 + stdT2 T 2 1 ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [ne_of_gt hr2_pos]; linarith [hr2_sq]
  let g₃ : IsomPos := rotXY' (stdT2 T 2 0 / stdR2 T) (-(stdT2 T 2 1 / stdR2 T)) hcs3
  let g : IsomPos := g₃.comp (g₂.comp g₁)
  have hg_eq : g.actTetra T = P.toTetra := by
    have hstep (k : Fin 4) : g.actTetra T k =
        ![stdT2 T 2 0 / stdR2 T * stdT2 T k 0 - -(stdT2 T 2 1 / stdR2 T) * stdT2 T k 1,
          -(stdT2 T 2 1 / stdR2 T) * stdT2 T k 0 + stdT2 T 2 0 / stdR2 T * stdT2 T k 1,
          stdT2 T k 2] := by
      change (g₃.comp (g₂.comp g₁)).actFun (T k) = _
      rw [IsomPos.comp_actFun g₃ (g₂.comp g₁) (hT.1 k),
        IsomPos.comp_actFun g₂ g₁ (hT.1 k), hg₁_eq k, hg₂_eq k,
        rotXY'_actFun _ _ hcs3 (hT2_uhs k)]
    refine fin4_ext' ?_ ?_ ?_ ?_
    · rw [hstep 0, hT2_0']; refine fin3_ext' ?_ ?_ ?_ <;> simp [P, StdParams.toTetra]
    · rw [hstep 1, hT2_1']; refine fin3_ext' ?_ ?_ ?_ <;> simp [P, StdParams.toTetra, stdParamMap]
    · rw [hstep 2]
      have hr2_sq : stdR2 T ^ 2 = stdT2 T 2 0 ^ 2 + stdT2 T 2 1 ^ 2 := Real.sq_sqrt (by positivity)
      refine fin3_ext' ?_ ?_ ?_
      · change stdT2 T 2 0 / stdR2 T * stdT2 T 2 0 - -(stdT2 T 2 1 / stdR2 T) * stdT2 T 2 1 =
          stdR2 T
        field_simp [ne_of_gt hr2_pos]; linarith [hr2_sq]
      · change -(stdT2 T 2 1 / stdR2 T) * stdT2 T 2 0 + stdT2 T 2 0 / stdR2 T * stdT2 T 2 1 = 0
        ring
      · rfl
    · rw [hstep 3]; exact fin3_ext' rfl rfl rfl
  rw [← hg_eq, g.tetraVolume_actTetra hK hT]

private lemma differentiableAt_tetraVolume_std (P₀ : StdParams) {K : ℝ} (hK : K < 0) :
    DifferentiableAt ℝ (tetraVolume K) P₀.toTetra := by
  let T₀ := P₀.toTetra
  have hparam_cd := contDiffAt_stdParamMap P₀
  have hrf_cd := contDiffAt_stdR1 P₀
  have huf2_cd := contDiffAt_stdU1_coord P₀ 2
  have hr2_cd := contDiffAt_stdR2 P₀
  have hparam_0 := stdParamMap_at_std P₀
  have hrf_pos0 : 0 < stdR1 T₀ := by
    rw [stdR1_at_std]; exact div_pos (by nlinarith [P₀.hq0, P₀.hq1]) (mul_pos two_pos P₀.hq0)
  have hcomp_diff : DifferentiableAt ℝ (fun T => stdVolFun K (stdParamMap T)) T₀ := by
    have h1 : DifferentiableAt ℝ (stdVolFun K) (stdParamMap T₀) := by
      rw [hparam_0]; exact differentiableAt_stdVolFun P₀ hK
    exact h1.comp T₀ (hparam_cd.differentiableAt (by simp))
  refine hcomp_diff.congr_of_eventuallyEq ?_
  have hcont_param := hparam_cd.continuousAt
  have hopen_param : ∀ᶠ T in 𝓝 T₀,
      0 < stdParamMap T 0 ∧ stdParamMap T 0 < 1 ∧ 0 < stdParamMap T 1 ∧
      0 < stdParamMap T 2 ∧ 0 < stdParamMap T 4 ∧ 0 < stdParamMap T 5 := by
    have h1 : ∀ᶠ T in 𝓝 T₀, 0 < stdParamMap T 0 :=
      ((continuous_apply 0).continuousAt.comp hcont_param).eventually
        (isOpen_Ioi.mem_nhds (by
          change 0 < stdParamMap T₀ 0; rw [hparam_0]; exact P₀.hq0))
    have h2 : ∀ᶠ T in 𝓝 T₀, stdParamMap T 0 < 1 :=
      ((continuous_apply 0).continuousAt.comp hcont_param).eventually
        (isOpen_Iio.mem_nhds (by
          change stdParamMap T₀ 0 < 1; rw [hparam_0]; exact P₀.hq1))
    have h3 : ∀ᶠ T in 𝓝 T₀, 0 < stdParamMap T 1 :=
      ((continuous_apply 1).continuousAt.comp hcont_param).eventually
        (isOpen_Ioi.mem_nhds (by
          change 0 < stdParamMap T₀ 1; rw [hparam_0]; exact P₀.hx₂))
    have h4 : ∀ᶠ T in 𝓝 T₀, 0 < stdParamMap T 2 :=
      ((continuous_apply 2).continuousAt.comp hcont_param).eventually
        (isOpen_Ioi.mem_nhds (by
          change 0 < stdParamMap T₀ 2; rw [hparam_0]; exact P₀.hz₂))
    have h5 : ∀ᶠ T in 𝓝 T₀, 0 < stdParamMap T 4 :=
      ((continuous_apply 4).continuousAt.comp hcont_param).eventually
        (isOpen_Ioi.mem_nhds (by
          change 0 < stdParamMap T₀ 4; rw [hparam_0]; exact P₀.hy₃))
    have h6 : ∀ᶠ T in 𝓝 T₀, 0 < stdParamMap T 5 :=
      ((continuous_apply 5).continuousAt.comp hcont_param).eventually
        (isOpen_Ioi.mem_nhds (by
          change 0 < stdParamMap T₀ 5; rw [hparam_0]; exact P₀.hz₃))
    filter_upwards [h1, h2, h3, h4, h5, h6] with T a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  have hopen_aux : ∀ᶠ T in 𝓝 T₀,
      T ∈ tetraSpace ∧ 0 < stdR1 T ∧ 0 < 1 + stdU1 T 2 ∧ 0 < stdR2 T := by
    have ha := isOpen_tetraSpace.mem_nhds P₀.toTetra_mem_tetraSpace
    have hb : ∀ᶠ T in 𝓝 T₀, 0 < stdR1 T :=
      hrf_cd.continuousAt.eventually (isOpen_Ioi.mem_nhds hrf_pos0)
    have hc : ∀ᶠ T in 𝓝 T₀, 0 < 1 + stdU1 T 2 :=
      (continuousAt_const.add huf2_cd.continuousAt).eventually
        (isOpen_Ioi.mem_nhds (by
          change 0 < 1 + stdU1 T₀ 2; rw [stdU1_at_std]; norm_num))
    have hd : ∀ᶠ T in 𝓝 T₀, 0 < stdR2 T :=
      hr2_cd.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [stdR2_at_std]; exact P₀.hx₂))
    filter_upwards [ha, hb, hc, hd] with T a b c d
    exact ⟨a, b, c, d⟩
  filter_upwards [hopen_param, hopen_aux] with T ⟨hq0, hq1, hx2, hz2, hy3, hz3⟩
    ⟨hT, hrf_pos, hu2_pos, hr2_pos⟩
  exact tetraVolume_eq_stdVolFun_of_stdParamMap hK hT hrf_pos hu2_pos hr2_pos
    hq0 hq1 hx2 hz2 hy3 hz3

/-- Дифференцируемость гиперболического объема тетраэдра в каждой точке 𝒰. -/
theorem differentiableAt_tetraVolume {K : ℝ} (hK : K < 0)
    {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    DifferentiableAt ℝ (tetraVolume K) T := by
  rcases exists_isom_to_standardPosition hT (by decide : (0 : Fin 4) ≠ 1) with ⟨g, σ, P, _, _, hact⟩
  let Φ : (Fin 4 → Fin 3 → ℝ) → (Fin 4 → Fin 3 → ℝ) := fun S => g.actTetra (S ∘ σ)
  have hΦT : Φ T = P.toTetra := by
    funext m; change g.actFun (T (σ m)) = P.toTetra m; exact hact m
  have hΦ_diff : DifferentiableAt ℝ Φ T := by
    refine differentiableAt_pi.mpr fun k => ?_
    have hg_diff : DifferentiableAt ℝ g.actFun (T (σ k)) :=
      (g.actFun_contDiffOn.contDiffAt
        (isOpen_upperHalfSpace.mem_nhds (hT.1 (σ k)))).differentiableAt (by simp)
    have hproj : DifferentiableAt ℝ (fun S : Fin 4 → Fin 3 → ℝ => S (σ k)) T :=
      (ContinuousLinearMap.proj (σ k) : (Fin 4 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).differentiableAt
    change DifferentiableAt ℝ (g.actFun ∘ fun S : Fin 4 → Fin 3 → ℝ => S (σ k)) T
    exact hg_diff.comp T hproj
  have hcomp : DifferentiableAt ℝ (fun S => tetraVolume K (Φ S)) T :=
    (by rw [hΦT]; exact differentiableAt_tetraVolume_std P hK :
      DifferentiableAt ℝ (tetraVolume K) (Φ T)).comp T hΦ_diff
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_tetraSpace.mem_nhds hT] with S hS
  have hSσ : (S ∘ σ) ∈ tetraSpace := tetraSpace_comp_perm hS σ
  change tetraVolume K S = tetraVolume K (g.actTetra (S ∘ σ))
  rw [g.tetraVolume_actTetra hK hSσ, tetraVolume_comp_perm K hS σ]

/-! ### Построение базиса касательных векторов `X_{k,j}` и теорема Шлефли -/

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
      hasDerivAt_congr_deriv'' ((hasDerivAt_id P.q).const_mul (2 : ℝ)) (by ring)
    refine hasDerivAt_pi_real fun i => ?_
    fin_cases i
    · change HasDerivAt (fun q' => (q' ^ 2 + 1) / (2 * q')) ((P.q ^ 2 - 1) / (2 * P.q ^ 2)) P.q
      refine hasDerivAt_congr_deriv''
        ((hsq.add (hasDerivAt_const P.q 1)).div hden (mul_ne_zero two_ne_zero hq_ne)) ?_
      simp only [Pi.add_apply]; field_simp [hq_ne]; ring
    · exact hasDerivAt_const P.q 0
    · exact hasDerivAt_const P.q 0
    · change HasDerivAt (fun q' => (q' ^ 2 - 1) / (2 * q')) ((P.q ^ 2 + 1) / (2 * P.q ^ 2)) P.q
      refine hasDerivAt_congr_deriv''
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
        hasDerivAt_congr_deriv''
          ((ContinuousLinearMap.proj m.succ :
            (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt P.q huf_deriv)
          rfl
      have hd0 : HasDerivAt (fun q' => uf q' 0) (β * uj 0 + α * uk 0) P.q :=
        hasDerivAt_congr_deriv''
          ((ContinuousLinearMap.proj (0 : Fin 4) :
            (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt P.q huf_deriv)
          rfl
      refine hasDerivAt_congr_deriv'' (hdm.div hd0 (by rw [huf_q]; exact ne_of_gt huk0)) ?_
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

/-- Для каждой упорядоченной пары вершин (k, j) (k ≠ j) существует касательный вектор X_{k,j}
в T_T 𝒰, сосредоточенный в вершине k, направленный вдоль геодезического ребра A_k A_j в модели
Клейна и удовлетворяющий тождеству Шлефли. -/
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

/-- Линейная оболочка 12 векторов {X_{k,j}}, касательных к геодезическим ребрам, совпадает
со всем 12-мерным касательным пространством (Fin 4 → Fin 3 → ℝ). -/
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

/-- Теорема 2.5.1: дифференциальная формула Шлефли для гиперболического тетраэдра на 𝒰:
`K · dV = (1/2) ∑_{i < j} lᵢⱼ · dθᵢⱼ`. -/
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

/-- Следствие: дифференциальная формула Шлефли вдоль любого гладкого однопараметрического
семейства тетраэдров T(t) ∈ 𝒰. -/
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
