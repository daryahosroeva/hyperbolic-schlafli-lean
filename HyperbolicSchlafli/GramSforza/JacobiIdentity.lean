/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Matrix.Block
public import HyperbolicSchlafli.GramSforza.GramMatrix

import HyperbolicSchlafli.MathlibAux
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# JacobiIdentity

Jacobi's complementary minor theorem (Theorem 4.1.3):
- general identity `det (adjugate M)|_I = (det M)^{|I| - 1} · det M|_{I^c}` for arbitrary `n × n`
  matrices via block multiplication;
- polynomial `2 × 2` specialization `c_{33} c_{44} - c_{34}² = Δ · sin² α` (valid even when
  `Δ = 0`) used in Sforza's formula (Eq. (4.3.1)).
-/

@[expose] public section

noncomputable section

set_option linter.style.longLine false

open Matrix

namespace HyperbolicSchlafli

/-! ### Общее тождество Якоби (Теорема 4.1.3) -/

/-- Theorem 4.1.3 (polynomial form): `det M · det(adj M|_I) = (det M)^|I| · det(M|_{I^c})`.

Теорема 4.1.3 (полиномиальная форма): тождество Якоби без деления на `det M`. -/
theorem jacobi_identity_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (M : Matrix γ γ ℝ) (e : α ⊕ β ≃ γ) :
    M.det * (M.adjugate.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det =
      M.det ^ Fintype.card α * (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det := by
  let B : Matrix (α ⊕ β) (α ⊕ β) ℝ := M.submatrix e e
  let A : Matrix (α ⊕ β) (α ⊕ β) ℝ := M.adjugate.submatrix e e
  have hBdet : B.det = M.det := Matrix.det_submatrix_equiv_self e M
  have hBA : B * A = M.det • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) := by
    ext x y
    simp only [B, A, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [Fintype.sum_equiv e
      (fun j => M (e x) (e j) * M.adjugate (e j) (e y))
      (fun j => M (e x) j * M.adjugate j (e y)) (fun _ => rfl)]
    have hmul := congrFun (congrFun (Matrix.mul_adjugate M) (e x)) (e y)
    simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      e.injective.eq_iff] using hmul
  let X : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
    Matrix.fromBlocks A.toBlocks₁₁ 0 A.toBlocks₂₁ (1 : Matrix β β ℝ)
  have hBX : B * X =
      Matrix.fromBlocks (M.det • (1 : Matrix α α ℝ)) B.toBlocks₁₂ 0 B.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
    rw [Matrix.fromBlocks_multiply]
    have hBA_blocks :
        Matrix.fromBlocks
          (B.toBlocks₁₁ * A.toBlocks₁₁ + B.toBlocks₁₂ * A.toBlocks₂₁)
          (B.toBlocks₁₁ * A.toBlocks₁₂ + B.toBlocks₁₂ * A.toBlocks₂₂)
          (B.toBlocks₂₁ * A.toBlocks₁₁ + B.toBlocks₂₂ * A.toBlocks₂₁)
          (B.toBlocks₂₁ * A.toBlocks₁₂ + B.toBlocks₂₂ * A.toBlocks₂₂) =
        Matrix.fromBlocks (M.det • (1 : Matrix α α ℝ)) 0 0 (M.det • (1 : Matrix β β ℝ)) := by
      rw [← Matrix.fromBlocks_multiply, Matrix.fromBlocks_toBlocks B,
        Matrix.fromBlocks_toBlocks A, hBA]
      ext x y
      cases x <;> cases y <;> simp [Matrix.fromBlocks, Matrix.one_apply]
    have h11 : B.toBlocks₁₁ * A.toBlocks₁₁ + B.toBlocks₁₂ * A.toBlocks₂₁ =
        M.det • (1 : Matrix α α ℝ) := by
      have := congrArg Matrix.toBlocks₁₁ hBA_blocks
      exact this
    have h21 : B.toBlocks₂₁ * A.toBlocks₁₁ + B.toBlocks₂₂ * A.toBlocks₂₁ = 0 := by
      have := congrArg Matrix.toBlocks₂₁ hBA_blocks
      exact this
    simp only [h11, h21, Matrix.mul_zero, zero_add, Matrix.mul_one]
  have hdet_eq := congrArg Matrix.det hBX
  rw [Matrix.det_mul, hBdet, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one] at hdet_eq
  exact hdet_eq

/-- Theorem 4.1.3, Eq. (4.4): Jacobi's complementary minor theorem
`det(adj M|_I) = Δ^{k-1} det(M|_{I^c})`.

Теорема 4.1.3, формула (4.4): тождество Якоби для дополнительных миноров. -/
theorem jacobi_identity {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (M : Matrix γ γ ℝ) (e : α ⊕ β ≃ γ) (hdet : M.det ≠ 0) (hk : 1 ≤ Fintype.card α) :
    (M.adjugate.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det =
      M.det ^ (Fintype.card α - 1) * (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det := by
  have hmul := jacobi_identity_mul M e
  have hpow : M.det ^ Fintype.card α = M.det * M.det ^ (Fintype.card α - 1) := by
    conv_lhs => rw [show Fintype.card α = (Fintype.card α - 1) + 1 by omega, pow_succ']
  rw [hpow, mul_assoc] at hmul
  exact mul_left_cancel₀ hdet hmul

/-! ### Специализация для минора `2 × 2` матрицы `4 × 4` -/

private lemma det_submatrix_fin3_explicit (M : Matrix (Fin 4) (Fin 4) ℝ) (r c : Fin 4) :
    M.adjugate r c =
      (-1 : ℝ) ^ ((r : ℕ) + (c : ℕ)) *
        (M.submatrix c.succAbove r.succAbove).det := by
  rw [Matrix.adjugate_apply]
  have hdet := Matrix.det_succ_row M c
  have hterm (j : Fin 4) :
      (-1 : ℝ) ^ ((c : ℕ) + (j : ℕ)) *
          (Matrix.updateRow M c (Pi.single r 1) c j) *
          ((Matrix.updateRow M c (Pi.single r 1)).submatrix c.succAbove j.succAbove).det =
        if j = r then
          (-1 : ℝ) ^ ((r : ℕ) + (c : ℕ)) * (M.submatrix c.succAbove r.succAbove).det
        else 0 := by
    simp only [Matrix.updateRow_self, Pi.single_apply]
    split_ifs with hjr
    · have hsub : (Matrix.updateRow M c (Pi.single r 1)).submatrix (Fin.succAbove c) (Fin.succAbove j) =
          M.submatrix (Fin.succAbove c) (Fin.succAbove j) := by
        ext a b
        simp [Matrix.submatrix_apply]
      rw [hsub, hjr, mul_one, add_comm]
    · simp
  rw [Matrix.det_succ_row (Matrix.updateRow M c (Pi.single r 1)) c]
  simp_rw [hterm]
  simp

/-- Theorem 4.1.3 (`4 × 4` case): polynomial `2 × 2` Jacobi identity on indices `{2, 3}` (valid at
`Δ = 0`).

Теорема 4.1.3 (случай `4 × 4`): полиномиальное тождество Якоби на индексах `{2, 3}`. -/
theorem jacobi_4x4_minor_23 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.adjugate 2 2 * M.adjugate 3 3 - M.adjugate 2 3 * M.adjugate 3 2 =
      M.det * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  have h22 : M.adjugate 2 2 =
      M 0 0 * M 1 1 * M 3 3 - M 0 0 * M 1 3 * M 3 1 -
      M 0 1 * M 1 0 * M 3 3 + M 0 1 * M 1 3 * M 3 0 +
      M 0 3 * M 1 0 * M 3 1 - M 0 3 * M 1 1 * M 3 0 := by
    rw [det_submatrix_fin3_explicit, Matrix.det_fin_three]
    norm_num [Fin.succAbove]
  have h33 : M.adjugate 3 3 =
      M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 -
      M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0 +
      M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 := by
    rw [det_submatrix_fin3_explicit, Matrix.det_fin_three]
    norm_num [Fin.succAbove]
  have h23 : M.adjugate 2 3 =
      -(M 0 0 * M 1 1 * M 2 3 - M 0 0 * M 1 3 * M 2 1 -
        M 0 1 * M 1 0 * M 2 3 + M 0 1 * M 1 3 * M 2 0 +
        M 0 3 * M 1 0 * M 2 1 - M 0 3 * M 1 1 * M 2 0) := by
    rw [det_submatrix_fin3_explicit, Matrix.det_fin_three]
    norm_num [Fin.succAbove]
  have h32 : M.adjugate 3 2 =
      -(M 0 0 * M 1 1 * M 3 2 - M 0 0 * M 1 2 * M 3 1 -
        M 0 1 * M 1 0 * M 3 2 + M 0 1 * M 1 2 * M 3 0 +
        M 0 2 * M 1 0 * M 3 1 - M 0 2 * M 1 1 * M 3 0) := by
    rw [det_submatrix_fin3_explicit, Matrix.det_fin_three]
    norm_num [Fin.succAbove]
  rw [h22, h33, h23, h32, det_fin4_expand]
  ring

/-- Eq. (4.12): Gram-matrix specialization `c₃₃ c₄₄ - c₃₄² = det G · sin² α` (0-indexed `{2, 3}`).

Формула (4.12): специализация тождества Якоби `c₃₃ c₄₄ - c₃₄² = det G · sin² α`. -/
theorem jacobi_gram_34 (α B C D E F : ℝ) :
    let G := angleGramMatrix α B C D E F
    cofactorMat G 2 2 * cofactorMat G 3 3 - cofactorMat G 2 3 ^ 2 =
      G.det * Real.sin α ^ 2 := by
  intro G
  have hsym : cofactorMat G 3 2 = cofactorMat G 2 3 := by
    have h := congrFun (congrFun (cofactorMat_transpose_of_symm (angleGramMatrix_transpose α B C D E F)) 2) 3
    exact h
  have hj := jacobi_4x4_minor_23 G
  change cofactorMat G 2 2 * cofactorMat G 3 3 - cofactorMat G 2 3 * cofactorMat G 3 2 = _ at hj
  rw [hsym, ← sq] at hj
  have h00 : G 0 0 = 1 := rfl
  have h11 : G 1 1 = 1 := rfl
  have h01 : G 0 1 = -Real.cos α := rfl
  have h10 : G 1 0 = -Real.cos α := rfl
  rw [h00, h11, h01, h10] at hj
  have hsin : 1 * 1 - -Real.cos α * -Real.cos α = Real.sin α ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq α]
  rwa [hsin] at hj

end HyperbolicSchlafli

end
