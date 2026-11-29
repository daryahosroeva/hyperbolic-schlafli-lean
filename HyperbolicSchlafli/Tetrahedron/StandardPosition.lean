/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
import HyperbolicSchlafli.Tetrahedron.Space

/-!
# StandardPosition

Standard position of a compact non-degenerate hyperbolic tetrahedron in `ℝ³₊`:
`A₀(0, 0, 1)`, `A₁(0, 0, q)`, `A₂(x₂, 0, z₂)`, `A₃(x₃, y₃, z₃)` with `0 < q < 1`,
`x₂ > 0`, `z₂ > 0`, `y₃ > 0`, `z₃ > 0`, and reduction of any tetrahedron to standard position.
-/

noncomputable section

namespace HyperbolicSchlafli

private lemma det_fin4_expand' (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
               M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
               M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
               M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
               M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
               M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
               M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  have h0 : M.submatrix Fin.succ (Fin.succAbove 0) =
      Matrix.of ![![M 1 1, M 1 2, M 1 3], ![M 2 1, M 2 2, M 2 3], ![M 3 1, M 3 2, M 3 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h1 : M.submatrix Fin.succ (Fin.succAbove 1) =
      Matrix.of ![![M 1 0, M 1 2, M 1 3], ![M 2 0, M 2 2, M 2 3], ![M 3 0, M 3 2, M 3 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : M.submatrix Fin.succ (Fin.succAbove 2) =
      Matrix.of ![![M 1 0, M 1 1, M 1 3], ![M 2 0, M 2 1, M 2 3], ![M 3 0, M 3 1, M 3 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h3 : M.submatrix Fin.succ (Fin.succAbove 3) =
      Matrix.of ![![M 1 0, M 1 1, M 1 2], ![M 2 0, M 2 1, M 2 2], ![M 3 0, M 3 1, M 3 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [h0, h1, h2, h3]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num
  ring

private lemma eq_zero_of_sq_add_sq_le_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 0) :
    a = 0 ∧ b = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

private lemma coplanarityDet_eq_zero_of_three_on_z_axis {T : Fin 4 → Fin 3 → ℝ} {q : ℝ}
    (h0 : T 0 = ![0, 0, 1]) (h1 : T 1 = ![0, 0, q]) (hx2 : T 2 0 = 0) (hy2 : T 2 1 = 0) :
    coplanarityDet T = 0 := by
  unfold coplanarityDet
  rw [det_fin4_expand']
  simp only [coplanarityMat, Matrix.of_apply, h0, h1, hx2, hy2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma coplanarityDet_eq_zero_of_y_eq_zero {T : Fin 4 → Fin 3 → ℝ}
    (h0 : T 0 1 = 0) (h1 : T 1 1 = 0) (h2 : T 2 1 = 0) (h3 : T 3 1 = 0) :
    coplanarityDet T = 0 := by
  unfold coplanarityDet
  refine Matrix.det_eq_zero_of_column_eq_zero 2 fun k => ?_
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma perm_tetraSpace {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (σ : Equiv.Perm (Fin 4)) : (T ∘ σ) ∈ tetraSpace := by
  refine ⟨fun k => hT.1 (σ k), ?_⟩
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if j = σ i then 1 else 0
  let Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if j = σ.symm i then 1 else 0
  have hPQ : Q * P = 1 := by
    ext i j
    simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Equiv.apply_symm_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hsub : coplanarityMat (T ∘ σ) = P * coplanarityMat T := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp [coplanarityMat]
  intro hzero
  have hdet0 : (Q * coplanarityMat (T ∘ σ)).det = 0 := by
    rw [Matrix.det_mul, show (coplanarityMat (T ∘ σ)).det = 0 from hzero, mul_zero]
  rw [hsub, ← Matrix.mul_assoc, hPQ, Matrix.one_mul] at hdet0
  exact hT.2 hdet0

private def rotXY (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : IsomPos :=
  IsomPos.rotOrigin
    (Matrix.of ![![c, -s, 0], ![s, c, 0], ![0, 0, 1]])
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
        nlinarith)
    (by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      nlinarith)

private lemma rotXY_actFun (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace) :
    (rotXY c s hcs).actFun p = ![c * p 0 - s * p 1, s * p 0 + c * p 1, p 2] := by
  have hz : p 2 ≠ 0 := ne_of_gt hp
  ext i
  fin_cases i
  · change ofHyperboloidFun ((rotXY c s hcs).mat.mulVec (toHyperboloidFun p)) 0 =
      c * p 0 - s * p 1
    simp only [ofHyperboloidFun_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      rotXY, IsomPos.rotOrigin, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hz]
    ring
  · change ofHyperboloidFun ((rotXY c s hcs).mat.mulVec (toHyperboloidFun p)) 1 =
      s * p 0 + c * p 1
    simp only [ofHyperboloidFun_one, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      rotXY, IsomPos.rotOrigin, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hz]
    ring
  · change ofHyperboloidFun ((rotXY c s hcs).mat.mulVec (toHyperboloidFun p)) 2 = p 2
    simp only [ofHyperboloidFun_two, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toHyperboloidFun_zero, toHyperboloidFun_one, toHyperboloidFun_two, toHyperboloidFun_three,
      rotXY, IsomPos.rotOrigin, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hz]
    ring

private def rotXZ (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : IsomPos :=
  IsomPos.rotOrigin
    (Matrix.of ![![c, 0, s], ![0, 1, 0], ![-s, 0, c]])
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
        nlinarith)
    (by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      nlinarith)

private lemma exists_rotOrigin_to_down_z {p : Fin 3 → ℝ} (hp : p ∈ upperHalfSpace)
    (hne : p ≠ ![0, 0, 1]) :
    ∃ (g : IsomPos) (q : ℝ),
      0 < q ∧ q < 1 ∧ g.actFun ![0, 0, 1] = ![0, 0, 1] ∧ g.actFun p = ![0, 0, q] := by
  let v := toHyperboloidFun p
  have hv : v ∈ hyperboloidSet := toHyperboloidFun_mem hp
  have hv_sq : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = v 0 ^ 2 - 1 := by
    have h := hv.1; unfold minkowskiInner at h; linarith
  have hspatial_pos : 0 < v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    by_contra hle
    have hle' : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 ≤ 0 := not_lt.mp hle
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have hv3 : v 3 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have hv0 : v 0 = 1 := by nlinarith [hv.2, hv_sq, hv1, hv2, hv3]
    have hveq : v = ![1, 0, 0, 0] := by
      ext i; fin_cases i <;> simp [hv0, hv1, hv2, hv3]
    have hp_eq : p = ofHyperboloidFun v :=
      (congrArg Subtype.val (ofHyperboloid_toHyperboloid ⟨p, hp⟩)).symm
    apply hne
    rw [hp_eq, hveq]
    ext i; fin_cases i <;> simp [ofHyperboloidFun]
  set r := Real.sqrt (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hspatial_pos
  have hr2 : r ^ 2 = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := Real.sq_sqrt (le_of_lt hspatial_pos)
  set ρ := Real.sqrt (v 1 ^ 2 + v 2 ^ 2)
  have hρ2 : ρ ^ 2 = v 1 ^ 2 + v 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hbase_mem : (![0, 0, 1] : Fin 3 → ℝ) ∈ upperHalfSpace := by change (0 : ℝ) < 1; norm_num
  have hstep1 : ∃ g₁ : IsomPos,
      g₁.actFun ![0, 0, 1] = ![0, 0, 1] ∧
      g₁.mat.mulVec v = ![v 0, ρ, 0, v 3] := by
    by_cases hρ0 : ρ = 0
    · have hsum0 : v 1 ^ 2 + v 2 ^ 2 ≤ 0 := by rw [← hρ2, hρ0]; norm_num
      rcases eq_zero_of_sq_add_sq_le_zero hsum0 with ⟨hv1, hv2⟩
      refine ⟨IsomPos.id, IsomPos.id_actFun hbase_mem, ?_⟩
      ext i; fin_cases i <;> simp [IsomPos.id, hρ0, hv1, hv2]
    · have hcs : (v 1 / ρ) ^ 2 + (-(v 2 / ρ)) ^ 2 = 1 := by
        field_simp [hρ0]; linarith [hρ2]
      refine ⟨rotXY (v 1 / ρ) (-(v 2 / ρ)) hcs, IsomPos.rotOrigin_fix_base _ _ _, ?_⟩
      ext i
      fin_cases i
      · simp [rotXY, IsomPos.rotOrigin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp [rotXY, IsomPos.rotOrigin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        field_simp [hρ0]; nlinarith [hρ2]
      · simp [rotXY, IsomPos.rotOrigin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        ring
      · simp [rotXY, IsomPos.rotOrigin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rcases hstep1 with ⟨g₁, hg₁_base, hg₁_v⟩
  have hcs2 : (-(v 3 / r)) ^ 2 + (ρ / r) ^ 2 = 1 := by
    field_simp [ne_of_gt hr]; linarith [hρ2, hr2]
  let g₂ : IsomPos := rotXZ (-(v 3 / r)) (ρ / r) hcs2
  let g : IsomPos := g₂.comp g₁
  set q := (v 0 + r)⁻¹
  have hv0_gt1 : 1 < v 0 := by nlinarith [hv.2, hv_sq, hspatial_pos]
  have hq0 : 0 < q := inv_pos.mpr (by linarith [hv.2, hr])
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨g, q, hq0, hq1, ?_, ?_⟩
  · rw [IsomPos.comp_actFun g₂ g₁ hbase_mem, hg₁_base]
    exact IsomPos.rotOrigin_fix_base _ _ _
  · change ofHyperboloidFun ((g₂.mat * g₁.mat).mulVec v) = ![0, 0, q]
    rw [← Matrix.mulVec_mulVec, hg₁_v]
    have hmul : g₂.mat.mulVec ![v 0, ρ, 0, v 3] = ![v 0, 0, 0, -r] := by
      ext i
      fin_cases i
      · simp [g₂, rotXZ, IsomPos.rotOrigin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp [g₂, rotXZ, IsomPos.rotOrigin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        ring
      · simp [g₂, rotXZ, IsomPos.rotOrigin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp [g₂, rotXZ, IsomPos.rotOrigin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        field_simp [ne_of_gt hr]; nlinarith [hρ2, hr2]
    rw [hmul]
    ext i
    fin_cases i <;> simp [ofHyperboloidFun, q, sub_neg_eq_add]

/-- Шесть параметров тетраэдра в стандартной позиции (Определение 2.1.1). -/
structure StdParams where
  q : ℝ
  x₂ : ℝ
  z₂ : ℝ
  x₃ : ℝ
  y₃ : ℝ
  z₃ : ℝ
  hq0 : 0 < q
  hq1 : q < 1
  hx₂ : 0 < x₂
  hz₂ : 0 < z₂
  hy₃ : 0 < y₃
  hz₃ : 0 < z₃

namespace StdParams

/-- Четверка вершин тетраэдра в стандартной позиции:
`A₀(0,0,1)`, `A₁(0,0,q)`, `A₂(x₂,0,z₂)`, `A₃(x₃,y₃,z₃)`. -/
def toTetra (P : StdParams) : Fin 4 → Fin 3 → ℝ :=
  ![![0, 0, 1], ![0, 0, P.q], ![P.x₂, 0, P.z₂], ![P.x₃, P.y₃, P.z₃]]

/-- Замена только параметра q при фиксированных (x₂, z₂, x₃, y₃, z₃). -/
def withQ (P : StdParams) (q' : ℝ) (hq'0 : 0 < q') (hq'1 : q' < 1) : StdParams :=
  { P with q := q', hq0 := hq'0, hq1 := hq'1 }

/-- Всякий тетраэдр в стандартной позиции является невырожденным (принадлежит 𝒰). -/
theorem toTetra_mem_tetraSpace (P : StdParams) : P.toTetra ∈ tetraSpace := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · change (0 : ℝ) < 1; norm_num
    · exact P.hq0
    · exact P.hz₂
    · exact P.hz₃
  · have hdet : coplanarityDet P.toTetra = P.x₂ * P.y₃ * (1 - P.q ^ 2) := by
      unfold coplanarityDet
      rw [det_fin4_expand']
      simp only [coplanarityMat, toTetra, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hdet]
    have hq : 0 < 1 - P.q ^ 2 := by nlinarith [P.hq0, P.hq1]
    exact ne_of_gt (mul_pos (mul_pos P.hx₂ P.hy₃) hq)

end StdParams

/-- Предикат нахождения тетраэдра в стандартной позиции. -/
def IsStandardPosition (T : Fin 4 → Fin 3 → ℝ) : Prop :=
  ∃ P : StdParams, T = P.toTetra

private lemma step1_move_v0_to_base {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    ∃ g : IsomPos, g.actTetra T 0 = ![0, 0, 1] := by
  have hz : 0 < T 0 2 := hT.1 0
  have hT0 : T 0 ∈ upperHalfSpace := hz
  let g : IsomPos :=
    (IsomPos.homothety (T 0 2)⁻¹ (inv_pos.mpr hz)).comp
      (IsomPos.horizShift (-T 0 0) (-T 0 1))
  refine ⟨g, ?_⟩
  change g.actFun (T 0) = ![0, 0, 1]
  rw [IsomPos.comp_actFun _ _ hT0, IsomPos.horizShift_actFun _ _ hT0,
    IsomPos.homothety_actFun (inv_pos.mpr hz) (by change 0 < T 0 2; exact hz)]
  ext i; fin_cases i <;> simp [inv_mul_cancel₀ (ne_of_gt hz)]

private lemma step2_move_v1_to_z {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    (h0 : T 0 = ![0, 0, 1]) :
    ∃ (g : IsomPos) (q : ℝ),
      0 < q ∧ q < 1 ∧ g.actTetra T 0 = ![0, 0, 1] ∧ g.actTetra T 1 = ![0, 0, q] := by
  have h1_ne : T 1 ≠ ![0, 0, 1] := by
    intro heq
    have hrow : coplanarityMat T 0 = coplanarityMat T 1 := by
      ext r; simp [coplanarityMat, h0, heq]
    exact hT.2 (Matrix.det_zero_of_row_eq (by decide : (0 : Fin 4) ≠ 1) hrow)
  rcases exists_rotOrigin_to_down_z (hT.1 1) h1_ne with ⟨g, q, hq0, hq1, hg0, hg1⟩
  exact ⟨g, q, hq0, hq1, by change g.actFun (T 0) = _; rw [h0, hg0], hg1⟩

private lemma step3_move_v2_to_xz {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {q : ℝ} (hq0 : 0 < q) (h0 : T 0 = ![0, 0, 1]) (h1 : T 1 = ![0, 0, q]) :
    ∃ (g : IsomPos) (x₂ z₂ : ℝ),
      0 < x₂ ∧ 0 < z₂ ∧ g.actTetra T 0 = ![0, 0, 1] ∧ g.actTetra T 1 = ![0, 0, q] ∧
      g.actTetra T 2 = ![x₂, 0, z₂] := by
  have hr2_sq_pos : 0 < T 2 0 ^ 2 + T 2 1 ^ 2 := by
    by_contra hle
    rcases eq_zero_of_sq_add_sq_le_zero (not_lt.mp hle) with ⟨hx0, hy0⟩
    exact hT.2 (coplanarityDet_eq_zero_of_three_on_z_axis h0 h1 hx0 hy0)
  set r₂ := Real.sqrt (T 2 0 ^ 2 + T 2 1 ^ 2)
  have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr hr2_sq_pos
  have hr₂_sq : r₂ ^ 2 = T 2 0 ^ 2 + T 2 1 ^ 2 := Real.sq_sqrt (le_of_lt hr2_sq_pos)
  have hcs : (T 2 0 / r₂) ^ 2 + (-(T 2 1 / r₂)) ^ 2 = 1 := by
    field_simp [ne_of_gt hr₂]; linarith [hr₂_sq]
  let g : IsomPos := rotXY (T 2 0 / r₂) (-(T 2 1 / r₂)) hcs
  refine ⟨g, r₂, T 2 2, hr₂, hT.1 2, ?_, ?_, ?_⟩
  · change g.actFun (T 0) = ![0, 0, 1]
    rw [h0, rotXY_actFun _ _ hcs (by change (0 : ℝ) < 1; norm_num)]
    ext i; fin_cases i <;> simp
  · change g.actFun (T 1) = ![0, 0, q]
    rw [h1, rotXY_actFun _ _ hcs (by change 0 < q; exact hq0)]
    ext i; fin_cases i <;> simp
  · change g.actFun (T 2) = ![r₂, 0, T 2 2]
    rw [rotXY_actFun _ _ hcs (hT.1 2)]
    ext i
    fin_cases i
    · change T 2 0 / r₂ * T 2 0 - -(T 2 1 / r₂) * T 2 1 = r₂
      field_simp [ne_of_gt hr₂]; linarith [hr₂_sq]
    · change -(T 2 1 / r₂) * T 2 0 + T 2 0 / r₂ * T 2 1 = 0
      ring
    · rfl

private lemma step4_to_std {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {q x₂ z₂ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx₂ : 0 < x₂) (hz₂ : 0 < z₂)
    (h0 : T 0 = ![0, 0, 1]) (h1 : T 1 = ![0, 0, q]) (h2 : T 2 = ![x₂, 0, z₂]) :
    ∃ (g : IsomPos) (τ : Equiv.Perm (Fin 4)) (P : StdParams),
      τ 0 = 0 ∧ τ 1 = 1 ∧ (∀ i : Fin 4, g.actFun (T (τ i)) = P.toTetra i) := by
  have hy₃_ne : T 3 1 ≠ 0 := by
    intro hy0
    have hy0' : T 0 1 = 0 := by rw [h0]; simp
    have hy1' : T 1 1 = 0 := by rw [h1]; simp
    have hy2' : T 2 1 = 0 := by rw [h2]; simp
    exact hT.2 (coplanarityDet_eq_zero_of_y_eq_zero hy0' hy1' hy2' hy0)
  rcases lt_or_gt_of_ne hy₃_ne with hy_neg | hy_pos
  · have hr₃_sq_pos : 0 < T 3 0 ^ 2 + T 3 1 ^ 2 := by
      have : 0 < T 3 1 ^ 2 := sq_pos_of_neg hy_neg
      linarith [sq_nonneg (T 3 0)]
    set r₃ := Real.sqrt (T 3 0 ^ 2 + T 3 1 ^ 2)
    have hr₃ : 0 < r₃ := Real.sqrt_pos.mpr hr₃_sq_pos
    have hr₃_sq : r₃ ^ 2 = T 3 0 ^ 2 + T 3 1 ^ 2 := Real.sq_sqrt (le_of_lt hr₃_sq_pos)
    have hcs : (T 3 0 / r₃) ^ 2 + (-(T 3 1 / r₃)) ^ 2 = 1 := by
      field_simp [ne_of_gt hr₃]; linarith [hr₃_sq]
    let g : IsomPos := rotXY (T 3 0 / r₃) (-(T 3 1 / r₃)) hcs
    let τ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let P : StdParams :=
      { q := q
        x₂ := r₃
        z₂ := T 3 2
        x₃ := T 3 0 / r₃ * x₂
        y₃ := -(T 3 1 / r₃) * x₂
        z₃ := z₂
        hq0 := hq0
        hq1 := hq1
        hx₂ := hr₃
        hz₂ := hT.1 3
        hy₃ := by
          have hneg : 0 < -(T 3 1 / r₃) := by
            have : T 3 1 / r₃ < 0 := div_neg_of_neg_of_pos hy_neg hr₃
            linarith
          exact mul_pos hneg hx₂
        hz₃ := hz₂ }
    refine ⟨g, τ, P, by decide, by decide, ?_⟩
    intro i
    fin_cases i
    · have hτ : τ 0 = 0 := by decide
      change g.actFun (T (τ 0)) = P.toTetra 0
      rw [hτ, h0, rotXY_actFun _ _ hcs (by change (0 : ℝ) < 1; norm_num)]
      ext m; fin_cases m <;> simp [P, StdParams.toTetra]
    · have hτ : τ 1 = 1 := by decide
      change g.actFun (T (τ 1)) = P.toTetra 1
      rw [hτ, h1, rotXY_actFun _ _ hcs (by change 0 < q; exact hq0)]
      ext m; fin_cases m <;> simp [P, StdParams.toTetra]
    · have hτ : τ 2 = 3 := by decide
      change g.actFun (T (τ 2)) = P.toTetra 2
      rw [hτ, rotXY_actFun _ _ hcs (hT.1 3)]
      ext m
      fin_cases m
      · change T 3 0 / r₃ * T 3 0 - -(T 3 1 / r₃) * T 3 1 = r₃
        field_simp [ne_of_gt hr₃]; linarith [hr₃_sq]
      · change -(T 3 1 / r₃) * T 3 0 + T 3 0 / r₃ * T 3 1 = 0
        ring
      · rfl
    · have hτ : τ 3 = 2 := by decide
      change g.actFun (T (τ 3)) = P.toTetra 3
      rw [hτ, h2, rotXY_actFun _ _ hcs (by change 0 < z₂; exact hz₂)]
      ext m; fin_cases m <;> simp [P, StdParams.toTetra]
  · let P : StdParams :=
      { q := q
        x₂ := x₂
        z₂ := z₂
        x₃ := T 3 0
        y₃ := T 3 1
        z₃ := T 3 2
        hq0 := hq0
        hq1 := hq1
        hx₂ := hx₂
        hz₂ := hz₂
        hy₃ := hy_pos
        hz₃ := hT.1 3 }
    refine ⟨IsomPos.id, Equiv.refl (Fin 4), P, rfl, rfl, ?_⟩
    intro i
    rw [Equiv.refl_apply, IsomPos.id_actFun (hT.1 i)]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · ext m; fin_cases m <;> rfl

private lemma actTetra_apply' (g : IsomPos) (T : Fin 4 → Fin 3 → ℝ) (k : Fin 4) :
    g.actTetra T k = g.actFun (T k) := rfl

private lemma exists_perm_01 {j k : Fin 4} (hjk : j ≠ k) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = j ∧ σ 1 = k := by
  let s1 : Equiv.Perm (Fin 4) := Equiv.swap 0 j
  let k' : Fin 4 := s1.symm k
  have hk'0 : k' ≠ 0 := by
    intro h0
    have hk : k = s1 0 := by simpa [k'] using congrArg s1 h0
    simp [s1] at hk
    exact hjk hk.symm
  let s2 : Equiv.Perm (Fin 4) := Equiv.swap 1 k'
  refine ⟨s2.trans s1, ?_, ?_⟩
  · have h01 : (0 : Fin 4) ≠ 1 := by decide
    simp [s2, s1, Equiv.swap_apply_of_ne_of_ne h01 hk'0.symm]
  · simp [s2, k']

/-- Предложение 2.1.1: приведение произвольного тетраэдра T ∈ 𝒰 с выделенной парой вершин (A_j, A_k)
к стандартной позиции с помощью сохраняющей ориентацию изометрии φ ∈ Isom⁺(ℍ³). -/
theorem exists_isom_to_standardPosition {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {j k : Fin 4} (hjk : j ≠ k) :
    ∃ (g : IsomPos) (σ : Equiv.Perm (Fin 4)) (P : StdParams),
      σ 0 = j ∧ σ 1 = k ∧ (∀ i : Fin 4, g.actFun (T (σ i)) = P.toTetra i) := by
  rcases exists_perm_01 hjk with ⟨σ₀, hσ₀0, hσ₀1⟩
  have hT₀ : (T ∘ σ₀) ∈ tetraSpace := perm_tetraSpace hT σ₀
  rcases step1_move_v0_to_base hT₀ with ⟨g₁, hT₁0⟩
  have hT₁ : g₁.actTetra (T ∘ σ₀) ∈ tetraSpace := g₁.actTetra_mem hT₀
  rcases step2_move_v1_to_z hT₁ hT₁0 with ⟨g₂, q, hq0, hq1, hT₂0, hT₂1⟩
  have hT₂ : g₂.actTetra (g₁.actTetra (T ∘ σ₀)) ∈ tetraSpace := g₂.actTetra_mem hT₁
  rcases step3_move_v2_to_xz hT₂ hq0 hT₂0 hT₂1 with ⟨g₃, x₂, z₂, hx₂, hz₂, hT₃0, hT₃1, hT₃2⟩
  have hT₃ : g₃.actTetra (g₂.actTetra (g₁.actTetra (T ∘ σ₀))) ∈ tetraSpace := g₃.actTetra_mem hT₂
  rcases step4_to_std hT₃ hq0 hq1 hx₂ hz₂ hT₃0 hT₃1 hT₃2 with ⟨g₄, τ, P, hτ0, hτ1, hact⟩
  refine ⟨g₄.comp (g₃.comp (g₂.comp g₁)), τ.trans σ₀, P, ?_, ?_, ?_⟩
  · rw [Equiv.trans_apply, hτ0, hσ₀0]
  · rw [Equiv.trans_apply, hτ1, hσ₀1]
  · intro i
    have hi : T (σ₀ (τ i)) ∈ upperHalfSpace := hT.1 (σ₀ (τ i))
    rw [Equiv.trans_apply,
      IsomPos.comp_actFun g₄ (g₃.comp (g₂.comp g₁)) hi,
      IsomPos.comp_actFun g₃ (g₂.comp g₁) hi,
      IsomPos.comp_actFun g₂ g₁ hi]
    have hact_i := hact i
    rw [actTetra_apply', actTetra_apply', actTetra_apply', Function.comp_apply] at hact_i
    exact hact_i

end HyperbolicSchlafli

end
