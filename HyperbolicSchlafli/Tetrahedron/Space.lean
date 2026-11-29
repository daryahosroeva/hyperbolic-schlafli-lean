/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Model.Isometries
public import HyperbolicSchlafli.Model.HyperboloidModel
public import HyperbolicSchlafli.Model.Hyperplanes
public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.MathlibAux

/-!
# Space

Configuration space `𝒰 ⊂ (ℝ³₊)⁴` of non-degenerate compact hyperbolic tetrahedra,
outward-oriented face normals in `𝔼^{3,1}`, edge lengths, dihedral angles,
hyperbolic volume, and invariance under `Isom⁺(ℍ³)`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace HyperbolicSchlafli

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] {s : Finset β}
    {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x => ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma toHyperboloidFun_actFun (g : IsomPos) {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    toHyperboloidFun (g.actFun p) = g.mat.mulVec (toHyperboloidFun p) :=
  congrArg Subtype.val
    (toHyperboloid_ofHyperboloid (g.actHyperboloid (toHyperboloid ⟨p, hp⟩)))

private lemma mulVec_single_one (M : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4) :
    M.mulVec (Pi.single k 1) = fun r => M r k := by
  ext r
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma minkowskiInner_pos_of_orth_hyperboloid {v w : Fin 4 → ℝ}
    (hv : v ∈ hyperboloidSet) (hw : w ≠ 0) (horth : minkowskiInner w v = 0) :
    0 < minkowskiInner w w := by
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
    apply hw
    ext i; fin_cases i <;> simp [hw0, hw1, hw2, hw3]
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

/-- Матрица условия компланарности четырех вершин в модели Пуанкаре. -/
def coplanarityMat (T : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun k : Fin 4 =>
    ![T k 0 ^ 2 + T k 1 ^ 2 + T k 2 ^ 2, T k 0, T k 1, 1]

/-- Определитель компланарности четырех вершин в ℝ³₊. -/
def coplanarityDet (T : Fin 4 → Fin 3 → ℝ) : ℝ :=
  (coplanarityMat T).det

/-- Section 2.1: open 12-dimensional space `𝒰 ⊂ (ℝ³₊)⁴` of non-degenerate compact tetrahedra.

Раздел 2.1: открытое 12-мерное пространство невырожденных компактных тетраэдров `𝒰 ⊂ (ℝ³₊)⁴`. -/
def tetraSpace : Set (Fin 4 → Fin 3 → ℝ) :=
  {T | (∀ k : Fin 4, T k ∈ upperHalfSpace) ∧ coplanarityDet T ≠ 0}

/-- Lemma 2.1.1: the configuration space `𝒰` of non-degenerate tetrahedra is open in `(ℝ³)⁴`.

Лемма 2.1.1: пространство невырожденных тетраэдров `𝒰` открыто в `(ℝ³)⁴`. -/
theorem isOpen_tetraSpace : IsOpen tetraSpace := by
  have hcoord (k : Fin 4) (j : Fin 3) : Continuous (fun T : Fin 4 → Fin 3 → ℝ => T k j) :=
    (continuous_apply j).comp (continuous_apply k)
  have hentry (i j : Fin 4) : Continuous (fun T : Fin 4 → Fin 3 → ℝ => coplanarityMat T i j) := by
    fin_cases j
    · exact (((hcoord i 0).pow 2).add ((hcoord i 1).pow 2)).add ((hcoord i 2).pow 2)
    · exact hcoord i 0
    · exact hcoord i 1
    · exact continuous_const
  have hdet_cont : Continuous coplanarityDet := by
    have heq : coplanarityDet = fun T =>
        ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (coplanarityMat T (σ 0) 0 * coplanarityMat T (σ 1) 1 *
            coplanarityMat T (σ 2) 2 * coplanarityMat T (σ 3) 3) := by
      funext T
      simp only [coplanarityDet, Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Fin.prod_univ_four]
    rw [heq]
    refine continuous_sum_finset (s := Finset.univ) fun σ _ => continuous_const.mul ?_
    exact (((hentry (σ 0) 0).mul (hentry (σ 1) 1)).mul (hentry (σ 2) 2)).mul (hentry (σ 3) 3)
  have hopen1 : IsOpen {T : Fin 4 → Fin 3 → ℝ | ∀ k : Fin 4, T k ∈ upperHalfSpace} := by
    have heq : {T : Fin 4 → Fin 3 → ℝ | ∀ k : Fin 4, T k ∈ upperHalfSpace} =
        ⋂ k : Fin 4, (fun T : Fin 4 → Fin 3 → ℝ => T k) ⁻¹' upperHalfSpace := by
      ext T; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun k => isOpen_upperHalfSpace.preimage (continuous_apply k)
  have hopen2 : IsOpen {T : Fin 4 → Fin 3 → ℝ | coplanarityDet T ≠ 0} :=
    isOpen_ne_fun hdet_cont continuous_const
  exact hopen1.inter hopen2

/-- Матрица координат четырех вершин тетраэдра в модели гиперболоида ℋ³ ⊂ 𝔼^{3,1}. -/
def hyperboloidVertMat (T : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun k : Fin 4 => toHyperboloidFun (T k)

private def coplanarityToHypMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![(1 : ℝ) / 2, 0, 0, 1 / 2],
      ![0, 1, 0, 0],
      ![0, 0, 1, 0],
      ![1 / 2, 0, 0, -(1 / 2)]]

private lemma coplanarityToHypMat_det : coplanarityToHypMat.det = -(1 / 2 : ℝ) := by
  have h0 : coplanarityToHypMat.submatrix Fin.succ (Fin.succAbove 0) =
      Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, -(1 / 2)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h3 : coplanarityToHypMat.submatrix Fin.succ (Fin.succAbove 3) =
      Matrix.of ![![(0 : ℝ), 1, 0], ![0, 0, 1], ![1 / 2, 0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [h0, h3]
  simp only [coplanarityToHypMat, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma hyperboloidVertMat_eq (T : Fin 4 → Fin 3 → ℝ) :
    hyperboloidVertMat T =
      Matrix.diagonal (fun k : Fin 4 => (T k 2)⁻¹) * (coplanarityMat T * coplanarityToHypMat) := by
  ext k j
  rw [Matrix.diagonal_mul]
  simp only [hyperboloidVertMat, coplanarityMat, coplanarityToHypMat, Matrix.mul_apply,
    Matrix.of_apply, Fin.sum_univ_four]
  fin_cases j <;>
    simp [toHyperboloidFun, div_eq_mul_inv] <;>
    ring

private lemma hyperboloidVertMat_det_eq (T : Fin 4 → Fin 3 → ℝ) :
    (hyperboloidVertMat T).det =
      (∏ k : Fin 4, (T k 2)⁻¹) * coplanarityDet T * (-(1 / 2 : ℝ)) := by
  rw [hyperboloidVertMat_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    coplanarityToHypMat_det, ← mul_assoc]
  rfl

/-- Невырожденность матрицы вершин в ℋ³ для любого T ∈ 𝒰. -/
theorem hyperboloidVertMat_det_ne_zero {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    (hyperboloidVertMat T).det ≠ 0 := by
  rw [hyperboloidVertMat_det_eq]
  have hprod : (∏ k : Fin 4, (T k 2)⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => inv_ne_zero (ne_of_gt (hT.1 k))
  exact mul_ne_zero (mul_ne_zero hprod hT.2) (by norm_num)

/-- Lemma 2.1.1: membership in `𝒰` is equivalent to four vertices not lying on one hyperplane.

Лемма 2.1.1: принадлежность `𝒰` равносильна некомпланарности четырех вершин в `ℍ³`. -/
theorem mem_tetraSpace_iff_not_coplanar {T : Fin 4 → Fin 3 → ℝ}
    (hpos : ∀ k : Fin 4, T k ∈ upperHalfSpace) :
    T ∈ tetraSpace ↔ ∀ H : HyperbolicPlane, ¬ ∀ k : Fin 4, (⟨T k, hpos k⟩ : H3) ∈ H.planeSet := by
  constructor
  · intro hT H hmem
    have hunit : IsUnit (hyperboloidVertMat T).det :=
      isUnit_iff_ne_zero.mpr (hyperboloidVertMat_det_ne_zero hT)
    let u : Fin 4 → ℝ := minkowskiMat.mulVec H.normal
    have hmul0 : (hyperboloidVertMat T).mulVec u = 0 := by
      ext k
      have hk : minkowskiInner H.normal (toHyperboloidFun (T k)) = 0 := hmem k
      rw [minkowskiInner_comm, minkowskiInner_eq_dotProduct] at hk
      simpa [Matrix.mulVec, hyperboloidVertMat, u] using hk
    have hu0 : u = 0 := by
      calc u = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec u := (Matrix.one_mulVec u).symm
        _ = ((hyperboloidVertMat T)⁻¹ * hyperboloidVertMat T).mulVec u := by
            rw [Matrix.nonsing_inv_mul _ hunit]
        _ = (hyperboloidVertMat T)⁻¹.mulVec ((hyperboloidVertMat T).mulVec u) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
    have hnorm0 : H.normal = 0 := by
      calc H.normal = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec H.normal := (Matrix.one_mulVec _).symm
        _ = (minkowskiMat * minkowskiMat).mulVec H.normal := by rw [minkowskiMat_mul_self]
        _ = minkowskiMat.mulVec u := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hu0, Matrix.mulVec_zero]
    have h1 := H.norm_eq
    rw [hnorm0] at h1
    simp [minkowskiInner] at h1
  · intro hnot
    refine ⟨hpos, ?_⟩
    intro hdet0
    have hV0 : (hyperboloidVertMat T).det = 0 := by
      rw [hyperboloidVertMat_det_eq, hdet0, mul_zero, zero_mul]
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hV0 with ⟨u, hu_ne, hu_zero⟩
    let w : Fin 4 → ℝ := minkowskiMat.mulVec u
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hu_ne
      calc u = (minkowskiMat * minkowskiMat).mulVec u := by
            rw [minkowskiMat_mul_self, Matrix.one_mulVec]
        _ = minkowskiMat.mulVec w := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    have horth (k : Fin 4) : minkowskiInner w (toHyperboloidFun (T k)) = 0 := by
      rw [minkowskiInner_comm, minkowskiInner_eq_dotProduct]
      change dotProduct (toHyperboloidFun (T k)) (minkowskiMat.mulVec (minkowskiMat.mulVec u)) = 0
      rw [Matrix.mulVec_mulVec, minkowskiMat_mul_self, Matrix.one_mulVec]
      simpa [Matrix.mulVec, hyperboloidVertMat] using congrFun hu_zero k
    have hww_pos : 0 < minkowskiInner w w :=
      minkowskiInner_pos_of_orth_hyperboloid (toHyperboloidFun_mem (hpos 0)) hw_ne (horth 0)
    set s := Real.sqrt (minkowskiInner w w)
    have hs : 0 < s := Real.sqrt_pos.mpr hww_pos
    have hs2 : s ^ 2 = minkowskiInner w w := Real.sq_sqrt (le_of_lt hww_pos)
    let H : HyperbolicPlane :=
      { normal := s⁻¹ • w
        norm_eq := by
          rw [minkowskiInner_smul_left, minkowskiInner_smul_right, ← hs2, ← mul_assoc, ← sq,
            inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hs))] }
    apply hnot H
    intro k
    change minkowskiInner (s⁻¹ • w) (toHyperboloidFun (T k)) = 0
    rw [minkowskiInner_smul_left, horth k, mul_zero]

/-- Ненормированный вектор в 𝔼^{3,1}, ортогональный трем вершинам грани,
противоположной вершине k. -/
def rawOppNormal (T : Fin 4 → Fin 3 → ℝ) (k : Fin 4) : Fin 4 → ℝ :=
  minkowskiMat.mulVec fun r => (hyperboloidVertMat T)⁻¹ r k

private lemma rawOppNormal_inner_vertex {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (k m : Fin 4) :
    minkowskiInner (rawOppNormal T k) (toHyperboloidFun (T m)) = if m = k then 1 else 0 := by
  have hunit : IsUnit (hyperboloidVertMat T).det :=
    isUnit_iff_ne_zero.mpr (hyperboloidVertMat_det_ne_zero hT)
  have hmul : hyperboloidVertMat T * (hyperboloidVertMat T)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  have hmk := congrFun (congrFun hmul m) k
  rw [minkowskiInner_comm, minkowskiInner_eq_dotProduct, rawOppNormal, Matrix.mulVec_mulVec,
    minkowskiMat_mul_self, Matrix.one_mulVec]
  simpa [Matrix.mul_apply, dotProduct, hyperboloidVertMat, Matrix.one_apply] using hmk

private lemma rawOppNormal_norm_pos {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) (k : Fin 4) :
    0 < minkowskiInner (rawOppNormal T k) (rawOppNormal T k) := by
  have hne : rawOppNormal T k ≠ 0 := by
    intro h0
    have h1 := rawOppNormal_inner_vertex hT k k
    rw [h0] at h1
    simp [minkowskiInner] at h1
  let m : Fin 4 := if k = 0 then 1 else 0
  have hmk : m ≠ k := by fin_cases k <;> decide
  have horth : minkowskiInner (rawOppNormal T k) (toHyperboloidFun (T m)) = 0 := by
    rw [rawOppNormal_inner_vertex hT k m]
    simp [hmk]
  exact minkowskiInner_pos_of_orth_hyperboloid (toHyperboloidFun_mem (hT.1 m)) hne horth

/-- Section 2.1: unit outward normal in `𝔼^{3,1}` to the face opposite vertex `k`.

Раздел 2.1: внешняя единичная нормаль в `𝔼^{3,1}` к грани тетраэдра, противоположной вершине
`k`. -/
def oppFaceNormal (T : Fin 4 → Fin 3 → ℝ) (k : Fin 4) : Fin 4 → ℝ :=
  -(Real.sqrt (minkowskiInner (rawOppNormal T k) (rawOppNormal T k)))⁻¹ • rawOppNormal T k

/-- Внешняя нормаль к грани противоположной вершине k пространственноподобна и имеет длину 1. -/
theorem oppFaceNormal_norm_eq {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) (k : Fin 4) :
    minkowskiInner (oppFaceNormal T k) (oppFaceNormal T k) = 1 := by
  have hpos := rawOppNormal_norm_pos hT k
  set s := Real.sqrt (minkowskiInner (rawOppNormal T k) (rawOppNormal T k))
  have hs : 0 < s := Real.sqrt_pos.mpr hpos
  have hs2 : s ^ 2 = minkowskiInner (rawOppNormal T k) (rawOppNormal T k) :=
    Real.sq_sqrt (le_of_lt hpos)
  change minkowskiInner (-s⁻¹ • rawOppNormal T k) (-s⁻¹ • rawOppNormal T k) = 1
  rw [minkowskiInner_smul_left, minkowskiInner_smul_right, ← hs2, ← mul_assoc, neg_mul_neg, ← sq,
    inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hs))]

/-- Грань с нормалью `oppFaceNormal T k` проходит через три вершины `m ≠ k`. -/
theorem oppFaceNormal_inner_vertex {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {k m : Fin 4} (hmk : m ≠ k) :
    minkowskiInner (oppFaceNormal T k) (toHyperboloidFun (T m)) = 0 := by
  unfold oppFaceNormal
  rw [minkowskiInner_smul_left, rawOppNormal_inner_vertex hT k m]
  simp [hmk]

/-- Противоположная вершина k лежит строго внутри полупространства грани k. -/
theorem oppFaceNormal_inner_self_neg {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) (k : Fin 4) :
    minkowskiInner (oppFaceNormal T k) (toHyperboloidFun (T k)) < 0 := by
  have hpos := rawOppNormal_norm_pos hT k
  have hs : 0 < Real.sqrt (minkowskiInner (rawOppNormal T k) (rawOppNormal T k)) :=
    Real.sqrt_pos.mpr hpos
  unfold oppFaceNormal
  rw [minkowskiInner_smul_left, rawOppNormal_inner_vertex hT k k]
  simp only [↓reduceIte, mul_one]
  exact neg_lt_zero.mpr (inv_pos.mpr hs)

/-- Ориентированная гиперболическая плоскость грани, противоположной вершине k. -/
def oppFacePlane {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) (k : Fin 4) : HyperbolicPlane where
  normal := oppFaceNormal T k
  norm_eq := oppFaceNormal_norm_eq hT k

/-- Два дополнительных индекса вершин, отличных от i и j (при i ≠ j). -/
def otherVerts (i j : Fin 4) : Fin 4 × Fin 4 :=
  match i.1, j.1 with
  | 0, 1 | 1, 0 => (2, 3)
  | 0, 2 | 2, 0 => (1, 3)
  | 0, 3 | 3, 0 => (1, 2)
  | 1, 2 | 2, 1 => (0, 3)
  | 1, 3 | 3, 1 => (0, 2)
  | 2, 3 | 3, 2 => (0, 1)
  | _, _ => (0, 0)

/-- Section 2.1: hyperbolic length `l_{ij}(T)` of edge `A_i A_j` for curvature `K < 0`.

Раздел 2.1: гиперболическая длина ребра `A_i A_j` при кривизне `K < 0`. -/
def edgeLength (K : ℝ) (i j : Fin 4) (T : Fin 4 → Fin 3 → ℝ) : ℝ :=
  arcosh (-minkowskiInner (toHyperboloidFun (T i)) (toHyperboloidFun (T j))) / Real.sqrt (-K)

/-- Section 2.1: interior dihedral angle `θ_{ij}(T)` along edge `A_i A_j`.

Раздел 2.1: внутренний двугранный угол `θ_{ij}(T)` при ребре `A_i A_j`. -/
def edgeDihedralAngle (i j : Fin 4) (T : Fin 4 → Fin 3 → ℝ) : ℝ :=
  let (r, s) := otherVerts i j
  Real.arccos (-minkowskiInner (oppFaceNormal T r) (oppFaceNormal T s))

/-- Section 2.1: closed compact hyperbolic tetrahedron `T` as intersection of four half-spaces.

Раздел 2.1: замкнутый гиперболический тетраэдр `T` как пересечение четырех полупространств. -/
def tetraSet (T : Fin 4 → Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {p | p ∈ upperHalfSpace ∧
    ∀ k : Fin 4, minkowskiInner (oppFaceNormal T k) (toHyperboloidFun p) ≤ 0}

/-- Section 2.1: hyperbolic volume `V_K(T)` of a tetrahedron `T` for curvature `K < 0`.

Раздел 2.1: гиперболический объем тетраэдра `T` при кривизне `K < 0`. -/
def tetraVolume (K : ℝ) (T : Fin 4 → Fin 3 → ℝ) : ℝ :=
  hypVolume K (tetraSet T)

/-- Действие изометрии g ∈ Isom⁺(ℍ³) на четверке вершин тетраэдра. -/
def IsomPos.actTetra (g : IsomPos) (T : Fin 4 → Fin 3 → ℝ) : Fin 4 → Fin 3 → ℝ :=
  fun k => g.actFun (T k)

private lemma hyperboloidVertMat_actTetra (g : IsomPos) {T : Fin 4 → Fin 3 → ℝ}
    (hpos : ∀ k : Fin 4, T k ∈ upperHalfSpace) :
    hyperboloidVertMat (g.actTetra T) = hyperboloidVertMat T * g.mat.transpose := by
  ext k j
  simp only [hyperboloidVertMat, IsomPos.actTetra, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [toHyperboloidFun_actFun g (hpos k)]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- Section 2.1: invariance of `𝒰` under the action of `Isom⁺(ℍ³)`.

Раздел 2.1: инвариантность пространства `𝒰` относительно действия `Isom⁺(ℍ³)`. -/
theorem IsomPos.actTetra_mem (g : IsomPos) {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    g.actTetra T ∈ tetraSpace := by
  refine ⟨fun k => g.actFun_mem (hT.1 k), ?_⟩
  have hVne : (hyperboloidVertMat (g.actTetra T)).det ≠ 0 := by
    rw [hyperboloidVertMat_actTetra g hT.1, Matrix.det_mul, Matrix.det_transpose,
      g.det_eq_one, mul_one]
    exact hyperboloidVertMat_det_ne_zero hT
  intro hzero
  apply hVne
  rw [hyperboloidVertMat_det_eq, hzero, mul_zero, zero_mul]

private lemma hyperboloidVertMat_actTetra_inv (g : IsomPos) {T : Fin 4 → Fin 3 → ℝ}
    (hT : T ∈ tetraSpace) :
    (hyperboloidVertMat (g.actTetra T))⁻¹ =
      minkowskiMat * g.mat * minkowskiMat * (hyperboloidVertMat T)⁻¹ := by
  have hT' : g.actTetra T ∈ tetraSpace := g.actTetra_mem hT
  have hu : IsUnit (hyperboloidVertMat T).det :=
    isUnit_iff_ne_zero.mpr (hyperboloidVertMat_det_ne_zero hT)
  have hu' : IsUnit (hyperboloidVertMat (g.actTetra T)).det :=
    isUnit_iff_ne_zero.mpr (hyperboloidVertMat_det_ne_zero hT')
  have hprod :
      hyperboloidVertMat (g.actTetra T) *
        (minkowskiMat * g.mat * minkowskiMat * (hyperboloidVertMat T)⁻¹) = 1 := by
    rw [hyperboloidVertMat_actTetra g hT.1]
    calc (hyperboloidVertMat T * g.mat.transpose) *
          (minkowskiMat * g.mat * minkowskiMat * (hyperboloidVertMat T)⁻¹)
      _ = hyperboloidVertMat T * (g.mat.transpose * minkowskiMat * g.mat) *
          minkowskiMat * (hyperboloidVertMat T)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = hyperboloidVertMat T * (minkowskiMat * minkowskiMat) * (hyperboloidVertMat T)⁻¹ := by
          rw [g.preserves_minkowski]; simp only [Matrix.mul_assoc]
      _ = hyperboloidVertMat T * (hyperboloidVertMat T)⁻¹ := by
          rw [minkowskiMat_mul_self, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ hu
  calc (hyperboloidVertMat (g.actTetra T))⁻¹
    _ = (hyperboloidVertMat (g.actTetra T))⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (hyperboloidVertMat (g.actTetra T))⁻¹ *
          (hyperboloidVertMat (g.actTetra T) *
            (minkowskiMat * g.mat * minkowskiMat * (hyperboloidVertMat T)⁻¹)) := by rw [hprod]
    _ = ((hyperboloidVertMat (g.actTetra T))⁻¹ * hyperboloidVertMat (g.actTetra T)) *
          (minkowskiMat * g.mat * minkowskiMat * (hyperboloidVertMat T)⁻¹) :=
          (Matrix.mul_assoc _ _ _).symm
    _ = minkowskiMat * g.mat * minkowskiMat * (hyperboloidVertMat T)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hu', Matrix.one_mul]

private lemma rawOppNormal_actTetra (g : IsomPos) {T : Fin 4 → Fin 3 → ℝ}
    (hT : T ∈ tetraSpace) (k : Fin 4) :
    rawOppNormal (g.actTetra T) k = g.mat.mulVec (rawOppNormal T k) := by
  unfold rawOppNormal
  rw [← mulVec_single_one, ← mulVec_single_one, hyperboloidVertMat_actTetra_inv g hT]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  simp only [← Matrix.mul_assoc, minkowskiMat_mul_self, Matrix.one_mul]

/-- Эквивариантность внешних нормалей граней относительно Isom⁺(ℍ³). -/
theorem IsomPos.oppFaceNormal_actTetra (g : IsomPos) {T : Fin 4 → Fin 3 → ℝ}
    (hT : T ∈ tetraSpace) (k : Fin 4) :
    oppFaceNormal (g.actTetra T) k = g.mat.mulVec (oppFaceNormal T k) := by
  unfold oppFaceNormal
  rw [rawOppNormal_actTetra g hT k, g.minkowskiInner_mulVec, Matrix.mulVec_smul]

/-- Section 2.1: invariance of edge lengths `l_{ij}` under `Isom⁺(ℍ³)`.

Раздел 2.1: инвариантность длины ребра относительно `Isom⁺(ℍ³)`. -/
theorem IsomPos.edgeLength_actTetra (g : IsomPos) (K : ℝ) (i j : Fin 4)
    {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    edgeLength K i j (g.actTetra T) = edgeLength K i j T := by
  unfold edgeLength IsomPos.actTetra
  rw [toHyperboloidFun_actFun g (hT.1 i), toHyperboloidFun_actFun g (hT.1 j),
    g.minkowskiInner_mulVec]

/-- Section 2.1: invariance of dihedral angles `θ_{ij}` under `Isom⁺(ℍ³)`.

Раздел 2.1: инвариантность двугранного угла относительно `Isom⁺(ℍ³)`. -/
theorem IsomPos.edgeDihedralAngle_actTetra (g : IsomPos) (i j : Fin 4)
    {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    edgeDihedralAngle i j (g.actTetra T) = edgeDihedralAngle i j T := by
  unfold edgeDihedralAngle
  dsimp only
  rw [g.oppFaceNormal_actTetra hT, g.oppFaceNormal_actTetra hT, g.minkowskiInner_mulVec]

private lemma measurable_toHyperboloidFun_coord (r : Fin 4) :
    Measurable (fun p : Fin 3 → ℝ => toHyperboloidFun p r) := by
  have hc (i : Fin 3) : Measurable (fun p : Fin 3 → ℝ => p i) := measurable_pi_apply i
  have hsum : Measurable (fun p : Fin 3 → ℝ => p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) :=
    (((hc 0).pow_const 2).add ((hc 1).pow_const 2)).add ((hc 2).pow_const 2)
  fin_cases r
  · exact (hsum.add measurable_const).div (measurable_const.mul (hc 2))
  · exact (hc 0).div (hc 2)
  · exact (hc 1).div (hc 2)
  · exact (hsum.sub measurable_const).div (measurable_const.mul (hc 2))

private lemma measurable_minkowskiInner_toHyperboloid (v : Fin 4 → ℝ) :
    Measurable (fun p : Fin 3 → ℝ => minkowskiInner v (toHyperboloidFun p)) := by
  unfold minkowskiInner
  exact (((measurable_const.mul (measurable_toHyperboloidFun_coord 0)).add
    (measurable_const.mul (measurable_toHyperboloidFun_coord 1))).add
    (measurable_const.mul (measurable_toHyperboloidFun_coord 2))).add
    (measurable_const.mul (measurable_toHyperboloidFun_coord 3))

private lemma measurableSet_tetraSet (T : Fin 4 → Fin 3 → ℝ) : MeasurableSet (tetraSet T) := by
  have heq : tetraSet T =
      upperHalfSpace ∩ ⋂ k : Fin 4,
        {p : Fin 3 → ℝ | minkowskiInner (oppFaceNormal T k) (toHyperboloidFun p) ≤ 0} := by
    ext p; simp [tetraSet]
  rw [heq]
  exact isOpen_upperHalfSpace.measurableSet.inter
    (MeasurableSet.iInter fun k =>
      measurableSet_le (measurable_minkowskiInner_toHyperboloid (oppFaceNormal T k))
        measurable_const)

lemma tetraSet_actTetra (g : IsomPos) {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    tetraSet (g.actTetra T) = g.actFun '' tetraSet T := by
  ext q
  constructor
  · intro hq
    refine ⟨g.inv.actFun q, ⟨g.inv.actFun_mem hq.1, fun k => ?_⟩, ?_⟩
    · have hact : g.actFun (g.inv.actFun q) = q := by
        rw [← IsomPos.comp_actFun g g.inv hq.1, IsomPos.comp_inv, IsomPos.id_actFun hq.1]
      have hk := hq.2 k
      rw [g.oppFaceNormal_actTetra hT k, ← hact,
        toHyperboloidFun_actFun g (g.inv.actFun_mem hq.1), g.minkowskiInner_mulVec] at hk
      exact hk
    · rw [← IsomPos.comp_actFun g g.inv hq.1, IsomPos.comp_inv, IsomPos.id_actFun hq.1]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨g.actFun_mem hp.1, fun k => ?_⟩
    rw [g.oppFaceNormal_actTetra hT k, toHyperboloidFun_actFun g hp.1, g.minkowskiInner_mulVec]
    exact hp.2 k

/-- Section 2.1: invariance of tetrahedron volume `V_K` under `Isom⁺(ℍ³)`.

Раздел 2.1: инвариантность объема тетраэдра относительно `Isom⁺(ℍ³)`. -/
theorem IsomPos.tetraVolume_actTetra (g : IsomPos) {K : ℝ} (hK : K < 0)
    {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    tetraVolume K (g.actTetra T) = tetraVolume K T := by
  unfold tetraVolume
  rw [tetraSet_actTetra g hT]
  exact g.hypVolume_image hK (fun _ hp => hp.1) (measurableSet_tetraSet T)

/-- Единственность внешней единичной нормали грани тетраэдра: любая `H : HyperbolicPlane`,
проходящая через 3 вершины `m ≠ k` и имеющая строго отрицательное скалярное произведение
с вершиной `k`, совпадает с `oppFaceNormal T k`. -/
theorem oppFaceNormal_eq_of_plane {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (k : Fin 4) (H : HyperbolicPlane)
    (horth : ∀ m : Fin 4, m ≠ k → minkowskiInner H.normal (toHyperboloidFun (T m)) = 0)
    (hneg : minkowskiInner H.normal (toHyperboloidFun (T k)) < 0) :
    oppFaceNormal T k = H.normal := by
  set c := minkowskiInner H.normal (toHyperboloidFun (T k))
  let u : Fin 4 → ℝ := minkowskiMat.mulVec H.normal
  have hmul : (hyperboloidVertMat T).mulVec u = c • Pi.single k 1 := by
    ext m
    have hm : (hyperboloidVertMat T).mulVec u m =
        minkowskiInner H.normal (toHyperboloidFun (T m)) := by
      rw [minkowskiInner_comm, minkowskiInner_eq_dotProduct]
      rfl
    rw [hm]
    by_cases hmk : m = k
    · subst hmk; simp [c]
    · simp [horth m hmk, hmk]
  have hunit : IsUnit (hyperboloidVertMat T).det :=
    isUnit_iff_ne_zero.mpr (hyperboloidVertMat_det_ne_zero hT)
  have hu : u = c • (fun r => (hyperboloidVertMat T)⁻¹ r k) := by
    calc u = ((hyperboloidVertMat T)⁻¹ * hyperboloidVertMat T).mulVec u := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = (hyperboloidVertMat T)⁻¹.mulVec ((hyperboloidVertMat T).mulVec u) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = c • (hyperboloidVertMat T)⁻¹.mulVec (Pi.single k 1) := by
          rw [hmul, Matrix.mulVec_smul]
      _ = c • (fun r => (hyperboloidVertMat T)⁻¹ r k) := by
          congr 1; ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hH : H.normal = c • rawOppNormal T k := by
    calc H.normal = (minkowskiMat * minkowskiMat).mulVec H.normal := by
          rw [minkowskiMat_mul_self, Matrix.one_mulVec]
      _ = minkowskiMat.mulVec u := (Matrix.mulVec_mulVec _ _ _).symm
      _ = c • rawOppNormal T k := by rw [hu, Matrix.mulVec_smul]; rfl
  have hnorm := H.norm_eq
  rw [hH, minkowskiInner_smul_left, minkowskiInner_smul_right, ← mul_assoc, ← sq] at hnorm
  have hc_neg : c < 0 := hneg
  have hpos_raw : 0 < minkowskiInner (rawOppNormal T k) (rawOppNormal T k) := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_neg hc_neg
    nlinarith
  have hsq : (-c) ^ 2 = (minkowskiInner (rawOppNormal T k) (rawOppNormal T k))⁻¹ := by
    have hne : minkowskiInner (rawOppNormal T k) (rawOppNormal T k) ≠ 0 := ne_of_gt hpos_raw
    field_simp [hne]
    nlinarith
  have hc_eq : c = -(Real.sqrt (minkowskiInner (rawOppNormal T k) (rawOppNormal T k)))⁻¹ := by
    have h1 : -c = Real.sqrt (minkowskiInner (rawOppNormal T k) (rawOppNormal T k))⁻¹ := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ -c), hsq]
    rw [Real.sqrt_inv] at h1
    linarith
  rw [hH, hc_eq]
  rfl

lemma otherVerts_ne {i j : Fin 4} (hij : i ≠ j) :
    (otherVerts i j).1 ≠ (otherVerts i j).2 := by
  fin_cases i <;> fin_cases j <;> simp_all [otherVerts]

lemma otherVerts_symm (i j : Fin 4) : otherVerts j i = otherVerts i j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma edgeLength_symm (K : ℝ) (i j : Fin 4) (T : Fin 4 → Fin 3 → ℝ) :
    edgeLength K j i T = edgeLength K i j T := by
  unfold edgeLength
  rw [minkowskiInner_comm]

lemma edgeDihedralAngle_symm (i j : Fin 4) (T : Fin 4 → Fin 3 → ℝ) :
    edgeDihedralAngle j i T = edgeDihedralAngle i j T := by
  unfold edgeDihedralAngle
  rw [otherVerts_symm]

lemma tetraSpace_comp_perm {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (σ : Equiv.Perm (Fin 4)) : (T ∘ σ) ∈ tetraSpace := by
  have hpos : ∀ k : Fin 4, (T ∘ σ) k ∈ upperHalfSpace := fun k => hT.1 (σ k)
  rw [mem_tetraSpace_iff_not_coplanar hpos]
  intro H hmem
  exact (mem_tetraSpace_iff_not_coplanar hT.1).mp hT H fun k => by simpa using hmem (σ.symm k)

lemma oppFaceNormal_comp_perm {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    oppFaceNormal (T ∘ σ) k = oppFaceNormal T (σ k) := by
  refine oppFaceNormal_eq_of_plane (tetraSpace_comp_perm hT σ) k (oppFacePlane hT (σ k)) ?_ ?_
  · intro m hmk
    exact oppFaceNormal_inner_vertex hT (fun h => hmk (σ.injective h))
  · exact oppFaceNormal_inner_self_neg hT (σ k)

lemma tetraSet_comp_perm {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (σ : Equiv.Perm (Fin 4)) :
    tetraSet (T ∘ σ) = tetraSet T := by
  ext p
  simp only [tetraSet, mem_ofPred_eq, oppFaceNormal_comp_perm hT σ]
  constructor
  · rintro ⟨hp, hall⟩
    exact ⟨hp, fun k => by simpa using hall (σ.symm k)⟩
  · rintro ⟨hp, hall⟩
    exact ⟨hp, fun k => hall (σ k)⟩

lemma tetraVolume_comp_perm (K : ℝ) {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (σ : Equiv.Perm (Fin 4)) :
    tetraVolume K (T ∘ σ) = tetraVolume K T := by
  unfold tetraVolume
  rw [tetraSet_comp_perm hT σ]

lemma otherVerts_perm_set (σ : Equiv.Perm (Fin 4)) {i j : Fin 4} (hij : i ≠ j) :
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

lemma edgeDihedralAngle_comp_perm {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (σ : Equiv.Perm (Fin 4)) {i j : Fin 4} (hij : i ≠ j) :
    edgeDihedralAngle i j (T ∘ σ) = edgeDihedralAngle (σ i) (σ j) T := by
  unfold edgeDihedralAngle
  dsimp only
  rw [oppFaceNormal_comp_perm hT σ, oppFaceNormal_comp_perm hT σ]
  rcases otherVerts_perm_set σ hij with h | h
  · rw [h]
  · rw [h, minkowskiInner_comm]

end HyperbolicSchlafli

end
