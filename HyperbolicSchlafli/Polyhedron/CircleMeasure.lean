/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CircleMeasure

1D Lebesgue angular measure on `S¹ ≃ [0, 2π)`: periodicity, half-circles (`π`),
sectors (`arccos (-(n₁ · n₂))`), and finite unions with measure-zero overlaps.
-/

@[expose] public section

noncomputable section

open Finset Set MeasureTheory

namespace HyperbolicSchlafli

private lemma periodic_volume_Ico {E : Set ℝ} (hEm : MeasurableSet E)
    (hper : ∀ x : ℝ, x + 2 * Real.pi ∈ E ↔ x ∈ E) (c : ℝ) :
    volume (E ∩ Ico c (c + 2 * Real.pi)) = volume (E ∩ Ico 0 (2 * Real.pi)) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hper_int (k : ℤ) (x : ℝ) : x + (k : ℝ) * (2 * Real.pi) ∈ E ↔ x ∈ E := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [add_mul, one_mul, ← add_assoc, hper, ih]
    | pred k ih =>
      push_cast at ih ⊢
      rw [sub_mul, one_mul, ← hper (x + (-(k : ℝ) * (2 * Real.pi) - 2 * Real.pi)),
        show x + (-(k : ℝ) * (2 * Real.pi) - 2 * Real.pi) + 2 * Real.pi =
          x + -(k : ℝ) * (2 * Real.pi) by ring, ih]
  have hstep (r : ℝ) (hr0 : 0 ≤ r) (hr2 : r < 2 * Real.pi) :
      volume (E ∩ Ico r (r + 2 * Real.pi)) = volume (E ∩ Ico 0 (2 * Real.pi)) := by
    have h1 : E ∩ Ico 0 (2 * Real.pi) = (E ∩ Ico 0 r) ∪ (E ∩ Ico r (2 * Real.pi)) := by
      ext x; simp only [mem_inter_iff, Set.mem_union, Set.mem_Ico]
      constructor
      · rintro ⟨hx, h0, hlt⟩
        by_cases hxr : x < r
        · exact Or.inl ⟨hx, h0, hxr⟩
        · exact Or.inr ⟨hx, not_lt.mp hxr, hlt⟩
      · rintro (⟨hx, h0, hlt⟩ | ⟨hx, h0, hlt⟩)
        · exact ⟨hx, h0, lt_trans hlt hr2⟩
        · exact ⟨hx, le_trans hr0 h0, hlt⟩
    have h2 : E ∩ Ico r (r + 2 * Real.pi) =
        (E ∩ Ico r (2 * Real.pi)) ∪ (E ∩ Ico (2 * Real.pi) (r + 2 * Real.pi)) := by
      ext x; simp only [mem_inter_iff, Set.mem_union, Set.mem_Ico]
      constructor
      · rintro ⟨hx, h0, hlt⟩
        by_cases hx2 : x < 2 * Real.pi
        · exact Or.inl ⟨hx, h0, hx2⟩
        · exact Or.inr ⟨hx, not_lt.mp hx2, hlt⟩
      · rintro (⟨hx, h0, hlt⟩ | ⟨hx, h0, hlt⟩)
        · exact ⟨hx, h0, by linarith⟩
        · exact ⟨hx, le_trans (le_of_lt hr2) h0, hlt⟩
    have hshift : E ∩ Ico (2 * Real.pi) (r + 2 * Real.pi) =
        (fun x => x + -(2 * Real.pi)) ⁻¹' (E ∩ Ico 0 r) := by
      ext x
      simp only [mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
      have hxE : x ∈ E ↔ x + -(2 * Real.pi) ∈ E := by
        have h := hper (x + -(2 * Real.pi))
        rw [show x + -(2 * Real.pi) + 2 * Real.pi = x by ring] at h
        exact h
      rw [hxE]
      constructor <;> rintro ⟨hE, hlo, hhi⟩ <;> exact ⟨hE, by linarith, by linarith⟩
    have hd1 : Disjoint (E ∩ Ico 0 r) (E ∩ Ico r (2 * Real.pi)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.2.1 h1.2.2
    have hd2 : Disjoint (E ∩ Ico r (2 * Real.pi)) (E ∩ Ico (2 * Real.pi) (r + 2 * Real.pi)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.2.1 h1.2.2
    rw [h1, h2, measure_union hd1 (hEm.inter measurableSet_Ico),
      measure_union hd2 (hEm.inter measurableSet_Ico), hshift, measure_preimage_add_right, add_comm]
  let k : ℤ := Int.floor (c / (2 * Real.pi))
  let r : ℝ := c - (k : ℝ) * (2 * Real.pi)
  have hr0 : 0 ≤ r := by
    have h := Int.floor_le (c / (2 * Real.pi))
    rw [le_div_iff₀ h2pi] at h
    dsimp only [r, k]; linarith
  have hr2 : r < 2 * Real.pi := by
    have h := Int.lt_floor_add_one (c / (2 * Real.pi))
    rw [div_lt_iff₀ h2pi] at h
    dsimp only [r, k]; linarith
  have hpre : E ∩ Ico c (c + 2 * Real.pi) =
      (fun x => x + -((k : ℝ) * (2 * Real.pi))) ⁻¹' (E ∩ Ico r (r + 2 * Real.pi)) := by
    ext x
    simp only [mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    have hxE : x ∈ E ↔ x + -((k : ℝ) * (2 * Real.pi)) ∈ E := by
      have h := hper_int k (x + -((k : ℝ) * (2 * Real.pi)))
      rw [show x + -((k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) = x by ring] at h
      exact h
    rw [hxE]
    dsimp only [r]
    constructor <;> rintro ⟨hE, hlo, hhi⟩ <;> exact ⟨hE, by linarith, by linarith⟩
  rw [hpre, measure_preimage_add_right, hstep r hr0 hr2]

private lemma exists_angle_of_unit_vec {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ α : ℝ, Real.cos α = a ∧ Real.sin α = b := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  by_cases hb : 0 ≤ b
  · refine ⟨Real.arccos a, Real.cos_arccos ha1 ha2, ?_⟩
    rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb]
  · refine ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos ha1 ha2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, show 1 - a ^ 2 = (-b) ^ 2 by linarith,
      Real.sqrt_sq (by linarith)]
    ring

private lemma cos_le_zero_iff_Icc {ψ : ℝ} (hψ : ψ ∈ Ico 0 (2 * Real.pi)) :
    Real.cos ψ ≤ 0 ↔ ψ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) := by
  constructor
  · intro hle
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hpos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1], not_le.mp hlt⟩
      linarith
    · by_contra hgt
      have hpos : 0 < Real.cos (ψ - 2 * Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [not_le.mp hgt], by linarith [hψ.2]⟩
      rw [Real.cos_sub_two_pi] at hpos
      linarith
  · intro hmem
    have hcos : Real.cos ψ = -Real.cos (ψ - Real.pi) := by
      have h := Real.cos_add_pi (ψ - Real.pi)
      rw [sub_add_cancel] at h
      exact h
    rw [hcos]
    have hnn : 0 ≤ Real.cos (ψ - Real.pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    linarith

private lemma cos_lt_zero_iff_Ioo {ψ : ℝ} (hψ : ψ ∈ Ico 0 (2 * Real.pi)) :
    Real.cos ψ < 0 ↔ ψ ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
  constructor
  · intro hlt
    have hmem := (cos_le_zero_iff_Icc hψ).mp (le_of_lt hlt)
    refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
    · intro h; rw [← h, Real.cos_pi_div_two] at hlt; exact lt_irrefl 0 hlt
    · intro h
      have h0 : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
          Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      rw [h, h0] at hlt; exact lt_irrefl 0 hlt
  · intro hmem
    have hcos : Real.cos ψ = -Real.cos (ψ - Real.pi) := by
      have h := Real.cos_add_pi (ψ - Real.pi)
      rw [sub_add_cancel] at h
      exact h
    rw [hcos]
    have hpos : 0 < Real.cos (ψ - Real.pi) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    linarith

lemma volume_halfCircle_Ico {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    volume ({φ : ℝ | a * Real.cos φ + b * Real.sin φ ≤ 0} ∩ Ico 0 (2 * Real.pi)) =
      ENNReal.ofReal Real.pi := by
  rcases exists_angle_of_unit_vec hab with ⟨α, hca, hsa⟩
  let E : Set ℝ := {φ | a * Real.cos φ + b * Real.sin φ ≤ 0}
  have hEm : MeasurableSet E :=
    (isClosed_le ((continuous_const.mul Real.continuous_cos).add
      (continuous_const.mul Real.continuous_sin)) continuous_const).measurableSet
  have hper : ∀ x : ℝ, x + 2 * Real.pi ∈ E ↔ x ∈ E := fun x => by
    simp only [E, mem_ofPred_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [← periodic_volume_Ico hEm hper α]
  have hpre : E ∩ Ico α (α + 2 * Real.pi) =
      (fun x => x + (-α)) ⁻¹' Icc (Real.pi / 2) (3 * Real.pi / 2) := by
    ext x
    simp only [E, mem_inter_iff, mem_ofPred_eq, Set.mem_Ico, Set.mem_preimage]
    have hcos : a * Real.cos x + b * Real.sin x = Real.cos (x + (-α)) := by
      rw [← hca, ← hsa, ← sub_eq_add_neg, Real.cos_sub]; ring
    rw [hcos]
    constructor
    · rintro ⟨hle, hlo, hhi⟩
      exact (cos_le_zero_iff_Icc ⟨by linarith, by linarith⟩).mp hle
    · intro hmem
      have hIco : x + (-α) ∈ Ico 0 (2 * Real.pi) :=
        ⟨by linarith [hmem.1, Real.pi_pos], by linarith [hmem.2, Real.pi_pos]⟩
      exact ⟨(cos_le_zero_iff_Icc hIco).mpr hmem, by linarith [hIco.1], by linarith [hIco.2]⟩
  rw [hpre, measure_preimage_add_right, Real.volume_Icc]
  congr 1; ring

lemma volume_sector_Ico {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : a₁ ^ 2 + b₁ ^ 2 = 1) (h2 : a₂ ^ 2 + b₂ ^ 2 = 1)
    (hne : ¬ (a₁ = a₂ ∧ b₁ = b₂)) (hne_neg : ¬ (a₁ = -a₂ ∧ b₁ = -b₂)) :
    let S : Set ℝ := {φ | a₁ * Real.cos φ + b₁ * Real.sin φ ≤ 0 ∧
      a₂ * Real.cos φ + b₂ * Real.sin φ ≤ 0}
    let S₀ : Set ℝ := {φ | a₁ * Real.cos φ + b₁ * Real.sin φ < 0 ∧
      a₂ * Real.cos φ + b₂ * Real.sin φ < 0}
    volume (S ∩ Ico 0 (2 * Real.pi)) = ENNReal.ofReal (Real.arccos (-(a₁ * a₂ + b₁ * b₂))) ∧
    volume ((S \ S₀) ∩ Ico 0 (2 * Real.pi)) = 0 := by
  have hlag : (a₁ * a₂ + b₁ * b₂) ^ 2 + (a₁ * b₂ - b₁ * a₂) ^ 2 = 1 := by
    have h : (a₁ * a₂ + b₁ * b₂) ^ 2 + (a₁ * b₂ - b₁ * a₂) ^ 2 =
        (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by ring
    rw [h, h1, h2, mul_one]
  have hcross_ne : a₁ * b₂ - b₁ * a₂ ≠ 0 := by
    intro h0
    have hdot2 : (a₁ * a₂ + b₁ * b₂) ^ 2 = 1 := by nlinarith
    have hfac : (a₁ * a₂ + b₁ * b₂ - 1) * (a₁ * a₂ + b₁ * b₂ + 1) = 0 := by linear_combination hdot2
    rcases mul_eq_zero.mp hfac with hp | hm
    · apply hne
      have hsq : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = 0 := by nlinarith
      exact ⟨by nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (b₁ - b₂)],
        by nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (b₁ - b₂)]⟩
    · apply hne_neg
      have hsq : (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 = 0 := by nlinarith
      exact ⟨by nlinarith [sq_nonneg (a₁ + a₂), sq_nonneg (b₁ + b₂)],
        by nlinarith [sq_nonneg (a₁ + a₂), sq_nonneg (b₁ + b₂)]⟩
  wlog hcross_pos : 0 < a₁ * b₂ - b₁ * a₂ generalizing a₁ b₁ a₂ b₂
  · have hpos' : 0 < a₂ * b₁ - b₂ * a₁ := by
      have hlt : a₁ * b₂ - b₁ * a₂ < 0 := lt_of_le_of_ne (not_lt.mp hcross_pos) hcross_ne
      linarith
    have hswap := this h2 h1 (fun h => hne ⟨h.1.symm, h.2.symm⟩)
      (fun h => hne_neg ⟨by linarith [h.1], by linarith [h.2]⟩)
      (by linarith) (ne_of_gt hpos') hpos'
    dsimp only at hswap ⊢
    have hEqS : ({φ : ℝ | a₁ * Real.cos φ + b₁ * Real.sin φ ≤ 0 ∧
        a₂ * Real.cos φ + b₂ * Real.sin φ ≤ 0} : Set ℝ) =
        {φ | a₂ * Real.cos φ + b₂ * Real.sin φ ≤ 0 ∧
          a₁ * Real.cos φ + b₁ * Real.sin φ ≤ 0} := by ext φ; simp [and_comm]
    have hEqS0 : ({φ : ℝ | a₁ * Real.cos φ + b₁ * Real.sin φ < 0 ∧
        a₂ * Real.cos φ + b₂ * Real.sin φ < 0} : Set ℝ) =
        {φ | a₂ * Real.cos φ + b₂ * Real.sin φ < 0 ∧
          a₁ * Real.cos φ + b₁ * Real.sin φ < 0} := by ext φ; simp [and_comm]
    rw [hEqS, hEqS0, show a₁ * a₂ + b₁ * b₂ = a₂ * a₁ + b₂ * b₁ by ring]
    exact hswap
  intro S S₀
  set θ := Real.arccos (-(a₁ * a₂ + b₁ * b₂))
  have hdot_sq : (a₁ * a₂ + b₁ * b₂) ^ 2 < 1 := by nlinarith [sq_pos_of_pos hcross_pos]
  have hcos_gt : -1 < -(a₁ * a₂ + b₁ * b₂) := by nlinarith
  have hcos_lt : -(a₁ * a₂ + b₁ * b₂) < 1 := by nlinarith
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hcos_lt
  have hθ_lt_pi : θ < Real.pi := Real.arccos_lt_pi.mpr hcos_gt
  have hcosθ : Real.cos θ = -(a₁ * a₂ + b₁ * b₂) :=
    Real.cos_arccos (le_of_lt hcos_gt) (le_of_lt hcos_lt)
  have hsinθ : Real.sin θ = a₁ * b₂ - b₁ * a₂ := by
    rw [Real.sin_arccos, neg_sq,
      show 1 - (a₁ * a₂ + b₁ * b₂) ^ 2 = (a₁ * b₂ - b₁ * a₂) ^ 2 by linarith,
      Real.sqrt_sq (le_of_lt hcross_pos)]
  rcases exists_angle_of_unit_vec h1 with ⟨α₁, hc1, hs1⟩
  have hrot2 (x : ℝ) : a₂ * Real.cos x + b₂ * Real.sin x =
      Real.cos ((x + (-α₁)) - (Real.pi - θ)) := by
    rw [Real.cos_sub, Real.cos_pi_sub, Real.sin_pi_sub, hcosθ, hsinθ, ← sub_eq_add_neg,
      Real.cos_sub, Real.sin_sub, hc1, hs1]
    linear_combination -(Real.cos x * a₂ + Real.sin x * b₂) * h1
  have hrot1 (x : ℝ) : a₁ * Real.cos x + b₁ * Real.sin x = Real.cos (x + (-α₁)) := by
    rw [← hc1, ← hs1, ← sub_eq_add_neg, Real.cos_sub]; ring
  have hSm : MeasurableSet S :=
    ((isClosed_le ((continuous_const.mul Real.continuous_cos).add
      (continuous_const.mul Real.continuous_sin)) continuous_const).inter
      (isClosed_le ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin)) continuous_const)).measurableSet
  have hS0m : MeasurableSet S₀ :=
    ((isOpen_lt ((continuous_const.mul Real.continuous_cos).add
      (continuous_const.mul Real.continuous_sin)) continuous_const).inter
      (isOpen_lt ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin)) continuous_const)).measurableSet
  have hperS : ∀ x : ℝ, x + 2 * Real.pi ∈ S ↔ x ∈ S := fun x => by
    simp only [S, mem_ofPred_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hperS0 : ∀ x : ℝ, x + 2 * Real.pi ∈ S₀ ↔ x ∈ S₀ := fun x => by
    simp only [S₀, mem_ofPred_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hpreS : S ∩ Ico α₁ (α₁ + 2 * Real.pi) =
      (fun x => x + (-α₁)) ⁻¹' Icc (3 * Real.pi / 2 - θ) (3 * Real.pi / 2) := by
    ext x
    simp only [S, mem_inter_iff, mem_ofPred_eq, Set.mem_Ico, Set.mem_preimage, hrot1, hrot2]
    constructor
    · rintro ⟨⟨hc1', hc2'⟩, hlo, hhi⟩
      have hψ := (cos_le_zero_iff_Icc ⟨by linarith, by linarith⟩).mp hc1'
      refine ⟨?_, hψ.2⟩
      by_contra hlt
      have hu : x + (-α₁) - (Real.pi - θ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hψ.1, hθ_pos], by linarith [not_le.mp hlt]⟩
      linarith [Real.cos_pos_of_mem_Ioo hu]
    · intro hmem
      have hIco : x + (-α₁) ∈ Ico 0 (2 * Real.pi) :=
        ⟨by linarith [hmem.1, hθ_lt_pi, Real.pi_pos], by linarith [hmem.2, Real.pi_pos]⟩
      have hc1' : Real.cos (x + (-α₁)) ≤ 0 :=
        (cos_le_zero_iff_Icc hIco).mpr ⟨by linarith [hmem.1, hθ_lt_pi], hmem.2⟩
      have hu_Ico : x + (-α₁) - (Real.pi - θ) ∈ Ico 0 (2 * Real.pi) :=
        ⟨by linarith [hmem.1, Real.pi_pos], by linarith [hmem.2, hθ_lt_pi, Real.pi_pos]⟩
      have hc2' : Real.cos (x + (-α₁) - (Real.pi - θ)) ≤ 0 :=
        (cos_le_zero_iff_Icc hu_Ico).mpr ⟨by linarith [hmem.1], by linarith [hmem.2, hθ_lt_pi]⟩
      exact ⟨⟨hc1', hc2'⟩, by linarith [hIco.1], by linarith [hIco.2]⟩
  have hpreS0 : S₀ ∩ Ico α₁ (α₁ + 2 * Real.pi) =
      (fun x => x + (-α₁)) ⁻¹' Ioo (3 * Real.pi / 2 - θ) (3 * Real.pi / 2) := by
    ext x
    simp only [S₀, mem_inter_iff, mem_ofPred_eq, Set.mem_Ico, Set.mem_preimage, hrot1, hrot2]
    constructor
    · rintro ⟨⟨hc1', hc2'⟩, hlo, hhi⟩
      have hψ := (cos_lt_zero_iff_Ioo ⟨by linarith, by linarith⟩).mp hc1'
      refine ⟨?_, hψ.2⟩
      by_contra hle
      have hu : x + (-α₁) - (Real.pi - θ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hψ.1, hθ_pos], by linarith [not_lt.mp hle]⟩
      linarith [Real.cos_nonneg_of_mem_Icc hu]
    · intro hmem
      have hIco : x + (-α₁) ∈ Ico 0 (2 * Real.pi) :=
        ⟨by linarith [hmem.1, hθ_lt_pi, Real.pi_pos], by linarith [hmem.2, Real.pi_pos]⟩
      have hc1' : Real.cos (x + (-α₁)) < 0 :=
        (cos_lt_zero_iff_Ioo hIco).mpr ⟨by linarith [hmem.1, hθ_lt_pi], hmem.2⟩
      have hu_Ico : x + (-α₁) - (Real.pi - θ) ∈ Ico 0 (2 * Real.pi) :=
        ⟨by linarith [hmem.1, Real.pi_pos], by linarith [hmem.2, hθ_lt_pi, Real.pi_pos]⟩
      have hc2' : Real.cos (x + (-α₁) - (Real.pi - θ)) < 0 :=
        (cos_lt_zero_iff_Ioo hu_Ico).mpr ⟨by linarith [hmem.1], by linarith [hmem.2, hθ_lt_pi]⟩
      exact ⟨⟨hc1', hc2'⟩, by linarith [hIco.1], by linarith [hIco.2]⟩
  constructor
  · rw [← periodic_volume_Ico hSm hperS α₁, hpreS, measure_preimage_add_right, Real.volume_Icc]
    congr 1; ring
  · have hperDiff : ∀ x : ℝ, x + 2 * Real.pi ∈ S \ S₀ ↔ x ∈ S \ S₀ := fun x => by
      simp only [Set.mem_sdiff, hperS, hperS0]
    rw [← periodic_volume_Ico (hSm.diff hS0m) hperDiff α₁]
    have hdiff_eq : (S \ S₀) ∩ Ico α₁ (α₁ + 2 * Real.pi) =
        (S ∩ Ico α₁ (α₁ + 2 * Real.pi)) \ (S₀ ∩ Ico α₁ (α₁ + 2 * Real.pi)) := by
      ext x
      exact ⟨fun ⟨⟨hS, hS0⟩, hI⟩ => ⟨⟨hS, hI⟩, fun h => hS0 h.1⟩,
        fun ⟨⟨hS, hI⟩, hnot⟩ => ⟨⟨hS, fun hS0 => hnot ⟨hS0, hI⟩⟩, hI⟩⟩
    rw [hdiff_eq, hpreS, hpreS0, ← Set.preimage_sdiff, measure_preimage_add_right]
    have hsub2 : Icc (3 * Real.pi / 2 - θ) (3 * Real.pi / 2) \
        Ioo (3 * Real.pi / 2 - θ) (3 * Real.pi / 2) ⊆
        ({3 * Real.pi / 2 - θ} : Set ℝ) ∪ {3 * Real.pi / 2} := by
      intro x ⟨⟨h1, h2⟩, hnot⟩
      by_cases hx1 : x = 3 * Real.pi / 2 - θ
      · exact Or.inl hx1
      · right; by_contra hx2
        exact hnot ⟨lt_of_le_of_ne h1 (Ne.symm hx1), lt_of_le_of_ne h2 hx2⟩
    refine measure_mono_null hsub2 ?_
    rw [measure_union_null_iff]
    exact ⟨Real.volume_singleton, Real.volume_singleton⟩

lemma exists_pos_forall_lt {α : Type*} [Finite α] (r : α → ℝ) (hr : ∀ a, 0 < r a) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ a, r₀ < r a := by
  classical
  let : Fintype α := Fintype.ofFinite α
  have h : ∀ s : Finset α, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ a ∈ s, r₀ < r a := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, fun _ h => by simp at h⟩
    | @insert a s _ ih =>
      rcases ih with ⟨r₁, hr₁, hlt₁⟩
      refine ⟨min (r a / 2) r₁, lt_min (half_pos (hr a)) hr₁, fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hr b))
      · exact lt_of_le_of_lt (min_le_right _ _) (hlt₁ b hbs)
  rcases h Finset.univ with ⟨r₀, hr₀, hall⟩
  exact ⟨r₀, hr₀, fun a => hall a (Finset.mem_univ a)⟩

lemma volume_biUnion_finset_of_inter_null {ι : Type*} (s : Finset ι)
    (A : ι → Set ℝ) (hAm : ∀ i ∈ s, MeasurableSet (A i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → volume (A i ∩ A j) = 0) :
    volume (⋃ i ∈ s, A i) = ∑ i ∈ s, volume (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hu : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by ext x; simp
    rw [hu, Finset.sum_insert ha]
    set B := ⋃ i ∈ s, A i
    have hBm : MeasurableSet B := Finset.measurableSet_biUnion s fun i hi =>
      hAm i (Finset.mem_insert_of_mem hi)
    have hnull : volume (A a ∩ B) = 0 := by
      rw [Set.inter_iUnion₂]
      have hbi : ∀ t : Finset ι, (∀ i ∈ t, volume (A a ∩ A i) = 0) →
          volume (⋃ i ∈ t, A a ∩ A i) = 0 := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | @insert b t _ iht =>
          have h1 : (⋃ i ∈ insert b t, A a ∩ A i) = (A a ∩ A b) ∪ ⋃ i ∈ t, A a ∩ A i := by
            ext x; simp
          rw [h1, measure_union_null_iff]
          exact ⟨ht b (Finset.mem_insert_self b t),
            iht fun i hi => ht i (Finset.mem_insert_of_mem hi)⟩
      exact hbi s fun i hi => hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        fun h => ha (h ▸ hi)
    have hBA_ae : (B \ A a : Set ℝ) =ᵐ[volume] B := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by simp, ?_⟩
      have hsub : B \ (B \ A a) ⊆ A a ∩ B := fun x ⟨hxB, hnot⟩ =>
        ⟨by by_contra hna; exact hnot ⟨hxB, hna⟩, hxB⟩
      exact measure_mono_null hsub hnull
    have hEq : A a ∪ B = A a ∪ (B \ A a) := by ext x; by_cases hx : x ∈ A a <;> simp [hx]
    have hd : Disjoint (A a) (B \ A a) := Set.disjoint_left.mpr fun _ hx h => h.2 hx
    rw [hEq, measure_union hd (hBm.diff (hAm a (Finset.mem_insert_self a s))),
      measure_congr hBA_ae,
      ih (fun i hi => hAm i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij)]

end HyperbolicSchlafli

end
