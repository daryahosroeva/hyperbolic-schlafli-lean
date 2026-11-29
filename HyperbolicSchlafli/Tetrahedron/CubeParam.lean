/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Tetrahedron.HemisphereParams
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.Tetrahedron.StandardPosition
public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.Model.Isometries
public import HyperbolicSchlafli.MathlibAux
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# CubeParam

Smooth singular 2-cube `τ` parametrizing the projection triangle `Ω`, smooth singular 3-cube `σ`
parametrizing a hyperbolic tetrahedron in standard position, integral volume representation
(Proposition 2.2.1), and Sabitov's Stokes representation for arbitrary tetrahedra
(Proposition 2.2.2).
-/

@[expose] public section

noncomputable section

open Set MeasureTheory SingularStokes
open scoped Topology

namespace HyperbolicSchlafli

private lemma volume_graph_fin3_eq_zero {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) :
    volume {p : Fin 3 → ℝ | p 2 = f ![p 0, p 1]} = 0 := by
  let S : Set (Fin 3 → ℝ) := {p | p 2 = f ![p 0, p 1]}
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hpre : S = e ⁻¹' {q : ℝ × (Fin 2 → ℝ) | q.1 = f q.2} := by
    ext p
    have hproj : Fin.removeNth (2 : Fin 3) p = ![p 0, p 1] := by
      ext i; fin_cases i <;> rfl
    simp [S, e, hproj]
  have hmeas_T : MeasurableSet {q : ℝ × (Fin 2 → ℝ) | q.1 = f q.2} :=
    isClosed_eq continuous_fst (hf.comp continuous_snd) |>.measurableSet
  rw [show volume S = (volume.prod volume) {q : ℝ × (Fin 2 → ℝ) | q.1 = f q.2} by
    rw [hpre, hmp.measure_preimage hmeas_T.nullMeasurableSet]]
  rw [Measure.prod_apply_symm hmeas_T]
  simp

private lemma faceInclusion_2_proj (b : Bool) (s : Fin 2 → ℝ) :
    ![faceInclusion (2 : Fin 3) b s 0, faceInclusion (2 : Fin 3) b s 1] = s := by
  ext r
  fin_cases r
  · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (2 : Fin 3) (faceVal b) s 0
  · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (2 : Fin 3) (faceVal b) s 1

namespace StdParams

/-- Открытая область в ℝ², на которой обе полусферы S₀ и S₁ определены (D₀ > 0 и D₁ > 0). -/
def posHeightDomain (P : StdParams) : Set (Fin 2 → ℝ) :=
  {u | 0 < P.D0 u ∧ 0 < P.D1 u}

theorem continuous_D0 (P : StdParams) : Continuous P.D0 := by
  unfold D0
  exact continuous_const.sub
    ((((continuous_apply 0).sub continuous_const).pow 2).add
      (((continuous_apply 1).sub continuous_const).pow 2))

theorem continuous_D1 (P : StdParams) : Continuous P.D1 := by
  unfold D1
  exact continuous_const.sub
    ((((continuous_apply 0).sub continuous_const).pow 2).add
      (((continuous_apply 1).sub continuous_const).pow 2))

theorem isOpen_posHeightDomain (P : StdParams) : IsOpen P.posHeightDomain := by
  have heq : P.posHeightDomain = {u | 0 < P.D0 u} ∩ {u | 0 < P.D1 u} := rfl
  rw [heq]
  exact (isOpen_lt continuous_const P.continuous_D0).inter
    (isOpen_lt continuous_const P.continuous_D1)

theorem omegaTriangle_subset_posHeightDomain (P : StdParams) :
    P.omegaTriangle ⊆ P.posHeightDomain := fun _ hu =>
  ⟨P.D0_pos_on_omega hu, P.D1_pos_on_omega hu⟩

theorem D0_contDiff (P : StdParams) : ContDiff ℝ ⊤ P.D0 := by
  have hc (k : Fin 2) : ContDiff ℝ ⊤ (fun u : Fin 2 → ℝ => u k) :=
    contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (i := k)
  unfold D0
  exact contDiff_const.sub
    ((((hc 0).sub contDiff_const).pow 2).add (((hc 1).sub contDiff_const).pow 2))

theorem D1_contDiff (P : StdParams) : ContDiff ℝ ⊤ P.D1 := by
  have hc (k : Fin 2) : ContDiff ℝ ⊤ (fun u : Fin 2 → ℝ => u k) :=
    contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (i := k)
  unfold D1
  exact contDiff_const.sub
    ((((hc 0).sub contDiff_const).pow 2).add (((hc 1).sub contDiff_const).pow 2))

/-- Отображение τ : ℝ² → ℝ², параметризующее треугольник проекции Ω = O A'₂ A'₃. -/
def tauFun (P : StdParams) (t : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![t 0 * ((1 - t 1) * P.x₂ + t 1 * P.x₃), t 0 * t 1 * P.y₃]

theorem tauFun_contDiff (P : StdParams) : ContDiff ℝ ⊤ P.tauFun := by
  have hc (k : Fin 2) : ContDiff ℝ ⊤ (fun t : Fin 2 → ℝ => t k) :=
    contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (i := k)
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact (hc 0).mul (((contDiff_const.sub (hc 1)).mul contDiff_const).add
      ((hc 1).mul contDiff_const))
  · exact ((hc 0).mul (hc 1)).mul contDiff_const

theorem tauFun_mapsTo_omegaTriangle (P : StdParams) :
    MapsTo P.tauFun (unitCube 2) P.omegaTriangle := by
  intro t ht
  refine ⟨t 0 * (1 - t 1), t 0 * t 1,
    mul_nonneg (ht.1 0) (sub_nonneg.mpr (ht.2 1)),
    mul_nonneg (ht.1 0) (ht.1 1), ?_, ?_⟩
  · have hsum : t 0 * (1 - t 1) + t 0 * t 1 = t 0 := by ring
    have h0 : t 0 ≤ 1 := ht.2 0
    linarith
  · ext i
    fin_cases i
    · simp [tauFun]; ring
    · simp [tauFun]

theorem omegaTriangle_eq_image_tauFun (P : StdParams) :
    P.omegaTriangle = P.tauFun '' unitCube 2 := by
  ext u
  constructor
  · rintro ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
    by_cases hs : t₁ + t₂ = 0
    · have h1 : t₁ = 0 := by linarith
      have h2 : t₂ = 0 := by linarith
      refine ⟨![0, 0], ⟨fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> norm_num⟩, ?_⟩
      ext i; fin_cases i <;> simp [tauFun, h1, h2]
    · have hpos : 0 < t₁ + t₂ := lt_of_le_of_ne (by linarith) (Ne.symm hs)
      refine ⟨![t₁ + t₂, t₂ / (t₁ + t₂)], ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · fin_cases i
        · exact le_of_lt hpos
        · exact div_nonneg ht₂ (le_of_lt hpos)
      · fin_cases i
        · exact hsum
        · exact (div_le_one hpos).mpr (by linarith)
      · ext i
        fin_cases i
        · change (t₁ + t₂) * ((1 - t₂ / (t₁ + t₂)) * P.x₂ + t₂ / (t₁ + t₂) * P.x₃) =
            t₁ * P.x₂ + t₂ * P.x₃
          field_simp [ne_of_gt hpos]; ring
        · change (t₁ + t₂) * (t₂ / (t₁ + t₂)) * P.y₃ = t₂ * P.y₃
          field_simp [ne_of_gt hpos]
  · rintro ⟨t, ht, rfl⟩
    exact P.tauFun_mapsTo_omegaTriangle ht

theorem isCompact_omegaTriangle (P : StdParams) : IsCompact P.omegaTriangle := by
  rw [P.omegaTriangle_eq_image_tauFun]
  exact isCompact_Icc.image P.tauFun_contDiff.continuous

/-- Отображение σ : ℝ³ → ℝ³, параметризующее тетраэдр в стандартной позиции между z₁ и z₀. -/
def sigmaFun (P : StdParams) (t : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let u := P.tauFun ![t 0, t 1]
  ![u 0, u 1, (1 - t 2) * P.z1 u + t 2 * P.z0 u]

/-- Eq. (2.6): smooth singular 2-cube `τ` parametrizing the projection triangle `Ω = O A'₂ A'₃`.

Формула (2.6): гладкий сингулярный 2-куб `τ`, параметризующий треугольник проекции `Ω`. -/
def tauCube (P : StdParams) : SmoothSingularCube 2 2 P.posHeightDomain where
  toFun := P.tauFun
  exists_open_nbhd := by
    refine ⟨P.tauFun ⁻¹' P.posHeightDomain,
      P.isOpen_posHeightDomain.preimage P.tauFun_contDiff.continuous,
      fun t ht => P.omegaTriangle_subset_posHeightDomain (P.tauFun_mapsTo_omegaTriangle ht),
      P.tauFun_contDiff.contDiffOn,
      mapsTo_preimage _ _⟩

/-- Eq. (2.7): smooth singular 3-cube `σ` parametrizing a standard-position tetrahedron in `ℝ³₊`.

Формула (2.7): гладкий сингулярный 3-куб `σ` для тетраэдра в стандартной позиции в `ℝ³₊`. -/
def sigmaCube (P : StdParams) : SmoothSingularCube 3 3 upperHalfSpace where
  toFun := P.sigmaFun
  exists_open_nbhd := by
    let proj2 : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun t => ![t 0, t 1]
    have hproj_cd : ContDiff ℝ ⊤ proj2 := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (i := 0)
      · exact contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (i := 1)
    let U₀ : Set (Fin 3 → ℝ) := (P.tauFun ∘ proj2) ⁻¹' P.posHeightDomain
    have hU₀ : IsOpen U₀ :=
      P.isOpen_posHeightDomain.preimage (P.tauFun_contDiff.continuous.comp hproj_cd.continuous)
    have hcont_z2 : Continuous (fun t : Fin 3 → ℝ => P.sigmaFun t 2) := by
      have ht : Continuous (P.tauFun ∘ proj2) :=
        P.tauFun_contDiff.continuous.comp hproj_cd.continuous
      exact ((continuous_const.sub (continuous_apply 2)).mul
        ((P.continuous_D1.comp ht).sqrt)).add
        ((continuous_apply 2).mul ((P.continuous_D0.comp ht).sqrt))
    let U : Set (Fin 3 → ℝ) := U₀ ∩ {t | 0 < P.sigmaFun t 2}
    have hU : IsOpen U := hU₀.inter (isOpen_lt continuous_const hcont_z2)
    have hsub : unitCube 3 ⊆ U := by
      intro t ht
      have ht2 : ![t 0, t 1] ∈ unitCube 2 :=
        ⟨fun i => by fin_cases i <;> [exact ht.1 0; exact ht.1 1],
         fun i => by fin_cases i <;> [exact ht.2 0; exact ht.2 1]⟩
      have hu : P.tauFun ![t 0, t 1] ∈ P.omegaTriangle := P.tauFun_mapsTo_omegaTriangle ht2
      refine ⟨P.omegaTriangle_subset_posHeightDomain hu, ?_⟩
      change 0 < (1 - t 2) * P.z1 (P.tauFun ![t 0, t 1]) + t 2 * P.z0 (P.tauFun ![t 0, t 1])
      have hz1 : 0 < P.z1 (P.tauFun ![t 0, t 1]) := Real.sqrt_pos.mpr (P.D1_pos_on_omega hu)
      have hz0 : 0 < P.z0 (P.tauFun ![t 0, t 1]) := Real.sqrt_pos.mpr (P.D0_pos_on_omega hu)
      have hw0 : 0 ≤ t 2 := ht.1 2
      have hw1 : t 2 ≤ 1 := ht.2 2
      nlinarith [min_le_left (P.z1 (P.tauFun ![t 0, t 1])) (P.z0 (P.tauFun ![t 0, t 1])),
        min_le_right (P.z1 (P.tauFun ![t 0, t 1])) (P.z0 (P.tauFun ![t 0, t 1])),
        lt_min hz1 hz0]
    have hsmooth : ContDiffOn ℝ ⊤ P.sigmaFun U := by
      have htau : ContDiffOn ℝ ⊤ (fun t => P.tauFun (proj2 t)) U :=
        (P.tauFun_contDiff.comp hproj_cd).contDiffOn
      have hD0 : ContDiffOn ℝ ⊤ (fun t => P.D0 (P.tauFun (proj2 t))) U :=
        P.D0_contDiff.comp_contDiffOn htau
      have hD1 : ContDiffOn ℝ ⊤ (fun t => P.D1 (P.tauFun (proj2 t))) U :=
        P.D1_contDiff.comp_contDiffOn htau
      have hz0 : ContDiffOn ℝ ⊤ (fun t => P.z0 (P.tauFun (proj2 t))) U :=
        hD0.sqrt fun t ht => ne_of_gt ht.1.1
      have hz1 : ContDiffOn ℝ ⊤ (fun t => P.z1 (P.tauFun (proj2 t))) U :=
        hD1.sqrt fun t ht => ne_of_gt ht.1.2
      have hw : ContDiffOn ℝ ⊤ (fun t : Fin 3 → ℝ => t 2) U :=
        (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) (i := 2)).contDiffOn
      refine contDiffOn_pi.mpr fun i => ?_
      fin_cases i
      · exact (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (i := 0)).comp_contDiffOn htau
      · exact (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) (i := 1)).comp_contDiffOn htau
      · exact ((contDiffOn_const.sub hw).mul hz1).add (hw.mul hz0)
    exact ⟨U, hU, hsub, hsmooth, fun _ ht => ht.2⟩

private lemma hasFDerivAt_tauFun (P : StdParams) (t : Fin 2 → ℝ) :
    HasFDerivAt P.tauFun
      (ContinuousLinearMap.pi
        ![((1 - t 1) * P.x₂ + t 1 * P.x₃) • (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) +
            (t 0 * (P.x₃ - P.x₂)) • (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ),
          (t 1 * P.y₃) • (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) +
            (t 0 * P.y₃) • (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)]) t := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let Lc : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ![((1 - t 1) * P.x₂ + t 1 * P.x₃) • p0 + (t 0 * (P.x₃ - P.x₂)) • p1,
      (t 1 * P.y₃) • p0 + (t 0 * P.y₃) • p1]
  change HasFDerivAt P.tauFun (ContinuousLinearMap.pi Lc) t
  refine hasFDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · have hlin : HasFDerivAt (fun s : Fin 2 → ℝ => (1 - s 1) * P.x₂ + s 1 * P.x₃)
        ((P.x₃ - P.x₂) • p1) t :=
      hasFDerivAt_eq_of
        ((((hasFDerivAt_const (1 : ℝ) t).sub (p1.hasFDerivAt (x := t))).mul_const P.x₂).add
          ((p1.hasFDerivAt (x := t)).mul_const P.x₃))
        rfl
        (by ext v; simp [p1]; ring)
    refine hasFDerivAt_eq_of ((p0.hasFDerivAt (x := t)).mul hlin) ?_ ?_
    · funext s; simp [tauFun, p0]
    · ext v; simp [Lc, p0, p1]; ring
  · refine hasFDerivAt_eq_of
      (((p0.hasFDerivAt (x := t)).mul (p1.hasFDerivAt (x := t))).mul_const P.y₃) ?_ ?_
    · funext s; simp [tauFun, p0, p1]
    · ext v; simp [Lc, p0, p1]; ring

/-- Якобиан отображения τ: det Dτ(u, v) = u · x₂ · y₃ > 0 на (0, 1)². -/
theorem det_fderiv_tauFun (P : StdParams) (t : Fin 2 → ℝ) :
    LinearMap.det (fderiv ℝ P.tauFun t : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
      t 0 * P.x₂ * P.y₃ := by
  rw [(P.hasFDerivAt_tauFun t).fderiv]
  let b := Pi.basisFun ℝ (Fin 2)
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [b, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, smul_eq_mul]
  norm_num
  ring

/-- Якобиан отображения σ: det Dσ(u, v, w) = u · x₂ · y₃ · (z₀(τ(u, v)) - z₁(τ(u, v))). -/
theorem det_fderiv_sigmaFun (P : StdParams) {t : Fin 3 → ℝ} (ht : t ∈ openUnitCube 3) :
    LinearMap.det (fderiv ℝ P.sigmaFun t : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      t 0 * P.x₂ * P.y₃ * (P.z0 (P.tauFun ![t 0, t 1]) - P.z1 (P.tauFun ![t 0, t 1])) := by
  rcases P.sigmaCube.exists_open_nbhd with ⟨U, hU, hsub, hsmooth, _⟩
  have hdiff : DifferentiableAt ℝ P.sigmaFun t :=
    (hsmooth.contDiffAt (hU.mem_nhds (hsub (openUnitCube_subset_unitCube 3 ht)))).differentiableAt
      (by simp)
  let proj2CLM : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1]
  have hproj2 (x : Fin 3 → ℝ) : proj2CLM x = ![x 0, x 1] := by
    ext i; fin_cases i <;> simp [proj2CLM]
  have hxy : HasFDerivAt (fun x : Fin 3 → ℝ => P.tauFun ![x 0, x 1])
      ((fderiv ℝ P.tauFun ![t 0, t 1]).comp proj2CLM) t := by
    have htau_fd : HasFDerivAt P.tauFun (fderiv ℝ P.tauFun ![t 0, t 1]) (proj2CLM t) := by
      rw [hproj2]
      have h0 := P.hasFDerivAt_tauFun ![t 0, t 1]
      rwa [← h0.fderiv] at h0
    refine hasFDerivAt_eq_of (htau_fd.comp t proj2CLM.hasFDerivAt) ?_ rfl
    funext x; simp [hproj2]
  have hcol_xy (k : Fin 2) (v : Fin 3 → ℝ) :
      fderiv ℝ P.sigmaFun t v k.castSucc =
        fderiv ℝ P.tauFun ![t 0, t 1] ![v 0, v 1] k := by
    have hcomp := (ContinuousLinearMap.proj k.castSucc : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp t
      hdiff.hasFDerivAt
    have hcomp2 := (ContinuousLinearMap.proj k : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp t hxy
    have hcomp2' : HasFDerivAt (fun x : Fin 3 → ℝ => P.sigmaFun x k.castSucc)
        ((ContinuousLinearMap.proj k : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
          ((fderiv ℝ P.tauFun ![t 0, t 1]).comp proj2CLM)) t :=
      hasFDerivAt_eq_of hcomp2 (by funext x; fin_cases k <;> rfl) rfl
    have heq := hcomp.unique hcomp2'
    have hv := congrFun (congrArg DFunLike.coe heq) v
    simpa [hproj2] using hv
  have hcol2_z :
      fderiv ℝ P.sigmaFun t (Pi.single 2 1) 2 =
        P.z0 (P.tauFun ![t 0, t 1]) - P.z1 (P.tauFun ![t 0, t 1]) := by
    let e2 : Fin 3 → ℝ := Pi.single 2 1
    let γ : ℝ → Fin 3 → ℝ := fun w => t + (w - t 2) • e2
    have hγ0 : γ (t 2) = t := by simp [γ]
    have hγ_deriv : HasDerivAt γ e2 (t 2) := by
      have h1 : HasDerivAt (fun w : ℝ => (w - t 2) • e2) e2 (t 2) := by
        have h0 := ((hasDerivAt_id (t 2)).sub (hasDerivAt_const (t 2) (t 2))).smul_const e2
        rw [sub_zero, one_smul] at h0
        exact h0
      have h2 := (hasDerivAt_const (t 2) t).add h1
      rw [zero_add] at h2
      exact h2
    have hsig2 : HasFDerivAt (fun x : Fin 3 → ℝ => P.sigmaFun x 2)
        ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ P.sigmaFun t))
        (γ (t 2)) := by
      rw [hγ0]
      exact (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp t hdiff.hasFDerivAt
    have hcomp := hsig2.comp_hasDerivAt (t 2) hγ_deriv
    have hlin : HasDerivAt
        (fun w : ℝ => (1 - w) * P.z1 (P.tauFun ![t 0, t 1]) + w * P.z0 (P.tauFun ![t 0, t 1]))
        (P.z0 (P.tauFun ![t 0, t 1]) - P.z1 (P.tauFun ![t 0, t 1])) (t 2) := by
      let z1v := P.z1 (P.tauFun ![t 0, t 1])
      let z0v := P.z0 (P.tauFun ![t 0, t 1])
      have h1 : HasDerivAt (fun w : ℝ => (1 - w) * z1v + w * z0v)
          ((0 - 1) * z1v + 1 * z0v) (t 2) :=
        (((hasDerivAt_const (t 2) (1 : ℝ)).sub (hasDerivAt_id (t 2))).mul_const z1v).add
          ((hasDerivAt_id (t 2)).mul_const z0v)
      have hd : (0 - 1) * z1v + 1 * z0v = z0v - z1v := by ring
      rwa [hd] at h1
    have hfun : (fun w : ℝ => P.sigmaFun (γ w) 2) =
        fun w => (1 - w) * P.z1 (P.tauFun ![t 0, t 1]) + w * P.z0 (P.tauFun ![t 0, t 1]) := by
      funext w
      have h01 : ![γ w 0, γ w 1] = ![t 0, t 1] := by
        ext i; fin_cases i <;> simp [γ, e2]
      have h2 : γ w 2 = w := by simp [γ, e2]
      simp [sigmaFun, h01, h2]
    have huniq := hcomp.unique (by rwa [← hfun] at hlin)
    simpa [e2] using huniq
  let b := Pi.basisFun ℝ (Fin 3)
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  set M := LinearMap.toMatrix b b (fderiv ℝ P.sigmaFun t : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
  let e2 : Fin 3 → ℝ := Pi.single 2 1
  have he2_01 : ![e2 0, e2 1] = (0 : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp [e2]
  have hM02 : M 0 2 = 0 := by
    change fderiv ℝ P.sigmaFun t e2 (0 : Fin 2).castSucc = 0
    rw [hcol_xy 0 e2, he2_01, map_zero]; rfl
  have hM12 : M 1 2 = 0 := by
    change fderiv ℝ P.sigmaFun t e2 (1 : Fin 2).castSucc = 0
    rw [hcol_xy 1 e2, he2_01, map_zero]; rfl
  have hM22 : M 2 2 = P.z0 (P.tauFun ![t 0, t 1]) - P.z1 (P.tauFun ![t 0, t 1]) := hcol2_z
  have hM_sub (i j : Fin 2) :
      M i.castSucc j.castSucc = fderiv ℝ P.tauFun ![t 0, t 1] (Pi.single j 1) i := by
    let ej : Fin 3 → ℝ := Pi.single j.castSucc 1
    change fderiv ℝ P.sigmaFun t ej i.castSucc = _
    rw [hcol_xy i ej]
    have hv : ![ej 0, ej 1] = Pi.single j 1 := by
      ext r; fin_cases j <;> fin_cases r <;> simp [ej]
    rw [hv]
  have hdet2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = t 0 * P.x₂ * P.y₃ := by
    have h00 : M 0 0 = fderiv ℝ P.tauFun ![t 0, t 1] (Pi.single 0 1) 0 := hM_sub 0 0
    have h01 : M 0 1 = fderiv ℝ P.tauFun ![t 0, t 1] (Pi.single 1 1) 0 := hM_sub 0 1
    have h10 : M 1 0 = fderiv ℝ P.tauFun ![t 0, t 1] (Pi.single 0 1) 1 := hM_sub 1 0
    have h11 : M 1 1 = fderiv ℝ P.tauFun ![t 0, t 1] (Pi.single 1 1) 1 := hM_sub 1 1
    have htau := P.det_fderiv_tauFun ![t 0, t 1]
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two] at htau
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
      ContinuousLinearMap.coe_coe] at htau
    rw [h00, h01, h10, h11]
    exact htau
  rw [hM02, hM12]
  have hexp :
      M 0 0 * M 1 1 * M 2 2 - M 0 0 * 0 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
        M 0 1 * 0 * M 2 0 + 0 * M 1 0 * M 2 1 - 0 * M 1 1 * M 2 0 =
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) * M 2 2 := by ring
  rw [hexp, hdet2, hM22]

private def openOmega (P : StdParams) : Set (Fin 2 → ℝ) :=
  {u | 0 < u 1 ∧ 0 < P.y₃ * u 0 - P.x₃ * u 1 ∧
       P.y₃ * u 0 + (P.x₂ - P.x₃) * u 1 < P.x₂ * P.y₃}

private lemma mem_omegaTriangle_iff_ineq (P : StdParams) (u : Fin 2 → ℝ) :
    u ∈ P.omegaTriangle ↔
      0 ≤ u 1 ∧ 0 ≤ P.y₃ * u 0 - P.x₃ * u 1 ∧
        P.y₃ * u 0 + (P.x₂ - P.x₃) * u 1 ≤ P.x₂ * P.y₃ := by
  constructor
  · rintro ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨mul_nonneg ht₂ (le_of_lt P.hy₃), ?_, ?_⟩
    · have heq : P.y₃ * (t₁ * P.x₂ + t₂ * P.x₃) - P.x₃ * (t₂ * P.y₃) = t₁ * (P.x₂ * P.y₃) := by
        ring
      rw [heq]; exact mul_nonneg ht₁ (le_of_lt (mul_pos P.hx₂ P.hy₃))
    · have heq : P.y₃ * (t₁ * P.x₂ + t₂ * P.x₃) + (P.x₂ - P.x₃) * (t₂ * P.y₃) =
          (t₁ + t₂) * (P.x₂ * P.y₃) := by ring
      rw [heq]
      nlinarith [mul_pos P.hx₂ P.hy₃]
  · rintro ⟨h1, h2, h3⟩
    let t₁ : ℝ := (P.y₃ * u 0 - P.x₃ * u 1) / (P.x₂ * P.y₃)
    let t₂ : ℝ := u 1 / P.y₃
    refine ⟨t₁, t₂, div_nonneg h2 (le_of_lt (mul_pos P.hx₂ P.hy₃)),
      div_nonneg h1 (le_of_lt P.hy₃), ?_, ?_⟩
    · have hsum_eq : t₁ + t₂ = (P.y₃ * u 0 + (P.x₂ - P.x₃) * u 1) / (P.x₂ * P.y₃) := by
        simp only [t₁, t₂]; field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃]; ring
      rw [hsum_eq, div_le_one (mul_pos P.hx₂ P.hy₃)]
      exact h3
    · ext i
      fin_cases i
      · change u 0 = t₁ * P.x₂ + t₂ * P.x₃
        dsimp only [t₁, t₂]
        field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃]; ring
      · change u 1 = t₂ * P.y₃
        dsimp only [t₂]
        field_simp [ne_of_gt P.hy₃]

private lemma interior_omegaTriangle_eq (P : StdParams) :
    interior P.omegaTriangle = P.openOmega := by
  have hopen : IsOpen P.openOmega := by
    have heq : P.openOmega =
        {u : Fin 2 → ℝ | 0 < u 1} ∩
        ({u : Fin 2 → ℝ | 0 < P.y₃ * u 0 - P.x₃ * u 1} ∩
         {u : Fin 2 → ℝ | P.y₃ * u 0 + (P.x₂ - P.x₃) * u 1 < P.x₂ * P.y₃}) := by
      ext u; simp [openOmega]
    rw [heq]
    have hc0 : Continuous (fun u : Fin 2 → ℝ => u 0) := continuous_apply 0
    have hc1 : Continuous (fun u : Fin 2 → ℝ => u 1) := continuous_apply 1
    exact (isOpen_lt continuous_const hc1).inter
      ((isOpen_lt continuous_const
          ((continuous_const.mul hc0).sub (continuous_const.mul hc1))).inter
        (isOpen_lt ((continuous_const.mul hc0).add (continuous_const.mul hc1)) continuous_const))
  have hsub : P.openOmega ⊆ P.omegaTriangle := fun u hu =>
    (P.mem_omegaTriangle_iff_ineq u).mpr ⟨le_of_lt hu.1, le_of_lt hu.2.1, le_of_lt hu.2.2⟩
  refine Subset.antisymm ?_ (interior_maximal hsub hopen)
  intro u hu
  have hmem := (P.mem_omegaTriangle_iff_ineq u).mp (interior_subset hu)
  rcases Metric.isOpen_iff.mp isOpen_interior u hu with ⟨ε, hε, hball⟩
  have hstep (v : Fin 2 → ℝ) (hv : dist v u < ε) :
      0 ≤ v 1 ∧ 0 ≤ P.y₃ * v 0 - P.x₃ * v 1 ∧
        P.y₃ * v 0 + (P.x₂ - P.x₃) * v 1 ≤ P.x₂ * P.y₃ :=
    (P.mem_omegaTriangle_iff_ineq v).mp (interior_subset (hball hv))
  refine ⟨?_, ?_, ?_⟩
  · by_contra hle
    have h0 : u 1 = 0 := le_antisymm (not_lt.mp hle) hmem.1
    let v : Fin 2 → ℝ := ![u 0, -(ε / 2)]
    have hdist : dist v u < ε := by
      rw [dist_pi_lt_iff hε]
      intro i; fin_cases i
      · simp [v, hε]
      · change dist (-(ε / 2)) (u 1) < ε
        rw [h0, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
        linarith
    have := (hstep v hdist).1
    simp [v] at this; linarith
  · by_contra hle
    have h0 : P.y₃ * u 0 - P.x₃ * u 1 = 0 := le_antisymm (not_lt.mp hle) hmem.2.1
    let v : Fin 2 → ℝ := ![u 0 - ε / 2, u 1]
    have hdist : dist v u < ε := by
      rw [dist_pi_lt_iff hε]
      intro i; fin_cases i
      · change dist (u 0 - ε / 2) (u 0) < ε
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
        linarith
      · simp [v, hε]
    have := (hstep v hdist).2.1
    simp [v] at this; nlinarith [P.hy₃]
  · by_contra hge
    have h0 : P.y₃ * u 0 + (P.x₂ - P.x₃) * u 1 = P.x₂ * P.y₃ :=
      le_antisymm hmem.2.2 (not_lt.mp hge)
    let v : Fin 2 → ℝ := ![u 0 + ε / 2, u 1]
    have hdist : dist v u < ε := by
      rw [dist_pi_lt_iff hε]
      intro i; fin_cases i
      · change dist (u 0 + ε / 2) (u 0) < ε
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
        linarith
      · simp [v, hε]
    have := (hstep v hdist).2.2
    simp [v] at this; nlinarith [P.hy₃]

/-- Граница треугольника Ω имеет нулевую 2-мерную меру Лебега. -/
theorem volume_omegaTriangle_diff_interior (P : StdParams) :
    volume (P.omegaTriangle \ interior P.omegaTriangle) = 0 := by
  rw [P.interior_omegaTriangle_eq]
  let L₁ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  let L₂ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := P.y₃ • LinearMap.proj 0 - P.x₃ • LinearMap.proj 1
  let L₃ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := P.y₃ • LinearMap.proj 0 + (P.x₂ - P.x₃) • LinearMap.proj 1
  have hL₁ : L₁ ≠ 0 := by
    intro h; have := congrFun (congrArg DFunLike.coe h) ![0, 1]; simp [L₁] at this
  have hL₂ : L₂ ≠ 0 := by
    intro h; have := congrFun (congrArg DFunLike.coe h) ![1, 0]
    simp [L₂] at this; linarith [P.hy₃]
  have hL₃ : L₃ ≠ 0 := by
    intro h; have := congrFun (congrArg DFunLike.coe h) ![1, 0]
    simp [L₃] at this; linarith [P.hy₃]
  have hsub : P.omegaTriangle \ P.openOmega ⊆
      {u | L₁ u = 0} ∪ ({u | L₂ u = 0} ∪ {u | L₃ u = P.x₂ * P.y₃}) := by
    intro u ⟨hu, hnot⟩
    have hineq := (P.mem_omegaTriangle_iff_ineq u).mp hu
    by_cases h1 : 0 < u 1
    · by_cases h2 : 0 < P.y₃ * u 0 - P.x₃ * u 1
      · right; right
        have h3 : ¬ P.y₃ * u 0 + (P.x₂ - P.x₃) * u 1 < P.x₂ * P.y₃ := fun h3 => hnot ⟨h1, h2, h3⟩
        change P.y₃ * u 0 + (P.x₂ - P.x₃) * u 1 = P.x₂ * P.y₃
        linarith [hineq.2.2]
      · right; left
        change P.y₃ * u 0 - P.x₃ * u 1 = 0
        linarith [hineq.2.1]
    · left
      change u 1 = 0
      linarith [hineq.1]
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff, measure_union_null_iff]
  exact ⟨volume_linear_level_eq_zero L₁ hL₁ 0,
    volume_linear_level_eq_zero L₂ hL₂ 0,
    volume_linear_level_eq_zero L₃ hL₃ (P.x₂ * P.y₃)⟩

/-- Отображение τ биективно отображает открытый квадрат (0, 1)² на внутренность Ω°. -/
theorem tauFun_bijOn (P : StdParams) :
    BijOn P.tauFun (openUnitCube 2) (interior P.omegaTriangle) := by
  rw [P.interior_omegaTriangle_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have ht0 : 0 < t 0 ∧ t 0 < 1 := ht 0 trivial
    have ht1 : 0 < t 1 ∧ t 1 < 1 := ht 1 trivial
    refine ⟨by simp only [tauFun, Matrix.cons_val_one, Matrix.cons_val_zero]
               exact mul_pos (mul_pos ht0.1 ht1.1) P.hy₃, ?_, ?_⟩
    · simp only [tauFun, Matrix.cons_val_zero, Matrix.cons_val_one]
      have heq : P.y₃ * (t 0 * ((1 - t 1) * P.x₂ + t 1 * P.x₃)) - P.x₃ * (t 0 * t 1 * P.y₃) =
          t 0 * (1 - t 1) * P.x₂ * P.y₃ := by ring
      rw [heq]
      have h1 : 0 < 1 - t 1 := sub_pos.mpr ht1.2
      exact mul_pos (mul_pos (mul_pos ht0.1 h1) P.hx₂) P.hy₃
    · simp only [tauFun, Matrix.cons_val_zero, Matrix.cons_val_one]
      have heq : P.y₃ * (t 0 * ((1 - t 1) * P.x₂ + t 1 * P.x₃)) +
          (P.x₂ - P.x₃) * (t 0 * t 1 * P.y₃) = t 0 * (P.x₂ * P.y₃) := by ring
      rw [heq]
      nlinarith [mul_pos P.hx₂ P.hy₃, ht0.2]
  · intro s hs t ht heq
    have hs0 : 0 < s 0 := (hs 0 trivial).1
    have ht0 : 0 < t 0 := (ht 0 trivial).1
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    simp only [tauFun, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hst1 : s 0 * s 1 = t 0 * t 1 := by nlinarith [P.hy₃]
    have h0' : s 0 * P.x₂ + (s 0 * s 1) * (P.x₃ - P.x₂) =
        t 0 * P.x₂ + (t 0 * t 1) * (P.x₃ - P.x₂) := by
      calc s 0 * P.x₂ + (s 0 * s 1) * (P.x₃ - P.x₂)
        _ = s 0 * ((1 - s 1) * P.x₂ + s 1 * P.x₃) := by ring
        _ = t 0 * ((1 - t 1) * P.x₂ + t 1 * P.x₃) := h0
        _ = t 0 * P.x₂ + (t 0 * t 1) * (P.x₃ - P.x₂) := by ring
    rw [hst1] at h0'
    have hst0 : s 0 = t 0 := by nlinarith [P.hx₂]
    rw [hst0] at hst1
    have hs1 : s 1 = t 1 := by nlinarith [ht0]
    ext i; fin_cases i <;> assumption
  · intro u hu
    let t₁ : ℝ := (P.y₃ * u 0 - P.x₃ * u 1) / (P.x₂ * P.y₃)
    let t₂ : ℝ := u 1 / P.y₃
    have ht₁ : 0 < t₁ := div_pos hu.2.1 (mul_pos P.hx₂ P.hy₃)
    have ht₂ : 0 < t₂ := div_pos hu.1 P.hy₃
    have hsum_pos : 0 < t₁ + t₂ := add_pos ht₁ ht₂
    have hsum_lt : t₁ + t₂ < 1 := by
      have hsum_eq : t₁ + t₂ = (P.y₃ * u 0 + (P.x₂ - P.x₃) * u 1) / (P.x₂ * P.y₃) := by
        simp only [t₁, t₂]; field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃]; ring
      rw [hsum_eq, div_lt_one (mul_pos P.hx₂ P.hy₃)]
      exact hu.2.2
    refine ⟨![t₁ + t₂, t₂ / (t₁ + t₂)], fun i _ => ?_, ?_⟩
    · fin_cases i
      · exact ⟨hsum_pos, hsum_lt⟩
      · exact ⟨div_pos ht₂ hsum_pos, (div_lt_one hsum_pos).mpr (by linarith)⟩
    · ext i
      fin_cases i
      · change (t₁ + t₂) * ((1 - t₂ / (t₁ + t₂)) * P.x₂ + t₂ / (t₁ + t₂) * P.x₃) = u 0
        have hstep : (t₁ + t₂) * ((1 - t₂ / (t₁ + t₂)) * P.x₂ + t₂ / (t₁ + t₂) * P.x₃) =
            t₁ * P.x₂ + t₂ * P.x₃ := by field_simp [ne_of_gt hsum_pos]; ring
        rw [hstep]
        dsimp only [t₁, t₂]
        field_simp [ne_of_gt P.hx₂, ne_of_gt P.hy₃]; ring
      · change (t₁ + t₂) * (t₂ / (t₁ + t₂)) * P.y₃ = u 1
        have hstep : (t₁ + t₂) * (t₂ / (t₁ + t₂)) * P.y₃ = t₂ * P.y₃ := by
          field_simp [ne_of_gt hsum_pos]
        rw [hstep]
        dsimp only [t₂]
        field_simp [ne_of_gt P.hy₃]

private def openTetra (P : StdParams) : Set (Fin 3 → ℝ) :=
  {p | ![p 0, p 1] ∈ P.openOmega ∧ P.z1 ![p 0, p 1] < p 2 ∧ p 2 < P.z0 ![p 0, p 1]}

private lemma interior_tetraSet_eq (P : StdParams) :
    interior (tetraSet P.toTetra) = P.openTetra := by
  let proj : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun p => ![p 0, p 1]
  have hproj : Continuous proj :=
    continuous_pi fun i => by fin_cases i <;> [exact continuous_apply 0; exact continuous_apply 1]
  have hopen_om : IsOpen P.openOmega := by
    rw [← P.interior_omegaTriangle_eq]; exact isOpen_interior
  have hopen : IsOpen P.openTetra := by
    have heq : P.openTetra =
        proj ⁻¹' P.openOmega ∩
        ({p : Fin 3 → ℝ | P.z1 (proj p) < p 2} ∩ {p : Fin 3 → ℝ | p 2 < P.z0 (proj p)}) := by
      ext p; simp [openTetra, proj]
    rw [heq]
    exact (hopen_om.preimage hproj).inter
      ((isOpen_lt (P.continuous_D1.comp hproj).sqrt (continuous_apply 2)).inter
        (isOpen_lt (continuous_apply 2) (P.continuous_D0.comp hproj).sqrt))
  have hsub : P.openTetra ⊆ tetraSet P.toTetra := fun p hp =>
    (P.mem_tetraSet_std_iff p).mpr
      ⟨interior_subset (by rw [P.interior_omegaTriangle_eq]; exact hp.1),
       le_of_lt hp.2.1, le_of_lt hp.2.2⟩
  refine Subset.antisymm ?_ (interior_maximal hsub hopen)
  intro p hp
  have hmem := (P.mem_tetraSet_std_iff p).mp (interior_subset hp)
  rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨ε, hε, hball⟩
  have hstep (q : Fin 3 → ℝ) (hq : dist q p < ε) :=
    (P.mem_tetraSet_std_iff q).mp (interior_subset (hball hq))
  refine ⟨?_, ?_, ?_⟩
  · rw [← P.interior_omegaTriangle_eq]
    have hnbhd : Metric.ball ![p 0, p 1] ε ⊆ P.omegaTriangle := by
      intro u hu
      rw [Metric.mem_ball, dist_pi_lt_iff hε] at hu
      let q : Fin 3 → ℝ := ![u 0, u 1, p 2]
      have hdist : dist q p < ε := by
        rw [dist_pi_lt_iff hε]
        intro i; fin_cases i
        · exact hu 0
        · exact hu 1
        · simp [q, hε]
      have hu_eq : ![q 0, q 1] = u := by ext i; fin_cases i <;> rfl
      rw [← hu_eq]
      exact (hstep q hdist).1
    exact mem_interior.mpr ⟨Metric.ball ![p 0, p 1] ε, hnbhd, Metric.isOpen_ball,
      Metric.mem_ball_self hε⟩
  · by_contra hle
    have h0 : p 2 = P.z1 ![p 0, p 1] := le_antisymm (not_lt.mp hle) hmem.2.1
    let q : Fin 3 → ℝ := ![p 0, p 1, p 2 - ε / 2]
    have hdist : dist q p < ε := by
      rw [dist_pi_lt_iff hε]
      intro i; fin_cases i
      · simp [q, hε]
      · simp [q, hε]
      · change dist (p 2 - ε / 2) (p 2) < ε
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
        linarith
    have := (hstep q hdist).2.1
    have h01 : ![q 0, q 1] = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
    rw [h01] at this
    change P.z1 ![p 0, p 1] ≤ p 2 - ε / 2 at this
    linarith
  · by_contra hge
    have h0 : p 2 = P.z0 ![p 0, p 1] := le_antisymm hmem.2.2 (not_lt.mp hge)
    let q : Fin 3 → ℝ := ![p 0, p 1, p 2 + ε / 2]
    have hdist : dist q p < ε := by
      rw [dist_pi_lt_iff hε]
      intro i; fin_cases i
      · simp [q, hε]
      · simp [q, hε]
      · change dist (p 2 + ε / 2) (p 2) < ε
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
        linarith
    have := (hstep q hdist).2.2
    have h01 : ![q 0, q 1] = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
    rw [h01] at this
    change p 2 + ε / 2 ≤ P.z0 ![p 0, p 1] at this
    linarith

/-- Граница тетраэдра в стандартной позиции имеет нулевую 3-мерную меру Лебега. -/
theorem volume_tetraSet_std_diff_interior (P : StdParams) :
    volume (tetraSet P.toTetra \ interior (tetraSet P.toTetra)) = 0 := by
  rw [P.interior_tetraSet_eq]
  let L₁ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  let L₂ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := P.y₃ • LinearMap.proj 0 - P.x₃ • LinearMap.proj 1
  let L₃ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := P.y₃ • LinearMap.proj 0 + (P.x₂ - P.x₃) • LinearMap.proj 1
  have hL₁ : L₁ ≠ 0 := by
    intro h; have := congrFun (congrArg DFunLike.coe h) ![0, 1, 0]; simp [L₁] at this
  have hL₂ : L₂ ≠ 0 := by
    intro h; have := congrFun (congrArg DFunLike.coe h) ![1, 0, 0]
    simp [L₂] at this; linarith [P.hy₃]
  have hL₃ : L₃ ≠ 0 := by
    intro h; have := congrFun (congrArg DFunLike.coe h) ![1, 0, 0]
    simp [L₃] at this; linarith [P.hy₃]
  have hsub : tetraSet P.toTetra \ P.openTetra ⊆
      ({p | L₁ p = 0} ∪ {p | L₂ p = 0} ∪ {p | L₃ p = P.x₂ * P.y₃}) ∪
      ({p | p 2 = P.z1 ![p 0, p 1]} ∪ {p | p 2 = P.z0 ![p 0, p 1]}) := by
    intro p ⟨hp, hnot⟩
    have hmem := (P.mem_tetraSet_std_iff p).mp hp
    have hineq := (P.mem_omegaTriangle_iff_ineq ![p 0, p 1]).mp hmem.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hineq
    by_cases hom : ![p 0, p 1] ∈ P.openOmega
    · right
      by_cases h1 : P.z1 ![p 0, p 1] < p 2
      · right
        have h2 : ¬ p 2 < P.z0 ![p 0, p 1] := fun h2 => hnot ⟨hom, h1, h2⟩
        change p 2 = P.z0 ![p 0, p 1]
        linarith [hmem.2.2]
      · left
        change p 2 = P.z1 ![p 0, p 1]
        linarith [hmem.2.1]
    · left
      by_cases h1 : 0 < p 1
      · by_cases h2 : 0 < P.y₃ * p 0 - P.x₃ * p 1
        · right
          have h3 : ¬ P.y₃ * p 0 + (P.x₂ - P.x₃) * p 1 < P.x₂ * P.y₃ :=
            fun h3 => hom ⟨h1, h2, h3⟩
          change P.y₃ * p 0 + (P.x₂ - P.x₃) * p 1 = P.x₂ * P.y₃
          linarith [hineq.2.2]
        · left; right
          change P.y₃ * p 0 - P.x₃ * p 1 = 0
          linarith [hineq.2.1]
      · left; left
        change p 1 = 0
        linarith [hineq.1]
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff, measure_union_null_iff, measure_union_null_iff,
    measure_union_null_iff]
  exact ⟨⟨⟨volume_linear_level_eq_zero L₁ hL₁ 0, volume_linear_level_eq_zero L₂ hL₂ 0⟩,
    volume_linear_level_eq_zero L₃ hL₃ (P.x₂ * P.y₃)⟩,
    volume_graph_fin3_eq_zero P.continuous_D1.sqrt,
    volume_graph_fin3_eq_zero P.continuous_D0.sqrt⟩

/-- Отображение σ биективно отображает открытый куб (0, 1)³ на внутренность тетраэдра T°. -/
theorem sigmaFun_bijOn (P : StdParams) :
    BijOn P.sigmaFun (openUnitCube 3) (interior (tetraSet P.toTetra)) := by
  rw [P.interior_tetraSet_eq]
  have htau := P.tauFun_bijOn
  rw [P.interior_omegaTriangle_eq] at htau
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have ht2 : ![t 0, t 1] ∈ openUnitCube 2 := fun i _ => by
      fin_cases i <;> [exact ht 0 trivial; exact ht 1 trivial]
    have hu : P.tauFun ![t 0, t 1] ∈ P.openOmega := htau.mapsTo ht2
    have hlt : P.z1 (P.tauFun ![t 0, t 1]) < P.z0 (P.tauFun ![t 0, t 1]) := by
      have h0 : 0 < t 0 ∧ t 0 < 1 := ht 0 trivial
      have h1 : 0 < t 1 ∧ t 1 < 1 := ht 1 trivial
      have h := P.z1_lt_z0_of_lt_one
        (mul_nonneg (le_of_lt h0.1) (le_of_lt (sub_pos.mpr h1.2)))
        (mul_nonneg (le_of_lt h0.1) (le_of_lt h1.1))
        (by linarith [h0.2])
      have heq : ![t 0 * (1 - t 1) * P.x₂ + t 0 * t 1 * P.x₃, t 0 * t 1 * P.y₃] =
          P.tauFun ![t 0, t 1] := by
        ext i; fin_cases i
        · simp [tauFun]; ring
        · simp [tauFun]
      rwa [heq] at h
    have hw : 0 < t 2 ∧ t 2 < 1 := ht 2 trivial
    have h01 : ![P.sigmaFun t 0, P.sigmaFun t 1] = P.tauFun ![t 0, t 1] := by
      ext i; fin_cases i <;> rfl
    refine ⟨by rwa [h01], ?_, ?_⟩
    · rw [h01]; change P.z1 _ < (1 - t 2) * P.z1 _ + t 2 * P.z0 _; nlinarith
    · rw [h01]; change (1 - t 2) * P.z1 _ + t 2 * P.z0 _ < P.z0 _; nlinarith
  · intro s hs t ht heq
    have hs2 : ![s 0, s 1] ∈ openUnitCube 2 := fun i _ => by
      fin_cases i <;> [exact hs 0 trivial; exact hs 1 trivial]
    have ht2 : ![t 0, t 1] ∈ openUnitCube 2 := fun i _ => by
      fin_cases i <;> [exact ht 0 trivial; exact ht 1 trivial]
    have htau_eq : P.tauFun ![s 0, s 1] = P.tauFun ![t 0, t 1] := by
      ext i; fin_cases i <;> [exact congrFun heq 0; exact congrFun heq 1]
    have h2_eq := htau.injOn hs2 ht2 htau_eq
    have h0 : s 0 = t 0 := congrFun h2_eq 0
    have h1 : s 1 = t 1 := congrFun h2_eq 1
    have hlt : P.z1 (P.tauFun ![t 0, t 1]) < P.z0 (P.tauFun ![t 0, t 1]) := by
      have ht0 : 0 < t 0 ∧ t 0 < 1 := ht 0 trivial
      have ht1 : 0 < t 1 ∧ t 1 < 1 := ht 1 trivial
      have h := P.z1_lt_z0_of_lt_one
        (mul_nonneg (le_of_lt ht0.1) (le_of_lt (sub_pos.mpr ht1.2)))
        (mul_nonneg (le_of_lt ht0.1) (le_of_lt ht1.1))
        (by linarith [ht0.2])
      have heq' : ![t 0 * (1 - t 1) * P.x₂ + t 0 * t 1 * P.x₃, t 0 * t 1 * P.y₃] =
          P.tauFun ![t 0, t 1] := by
        ext i; fin_cases i
        · simp [tauFun]; ring
        · simp [tauFun]
      rwa [heq'] at h
    have hz_eq := congrFun heq 2
    simp only [sigmaFun, h0, h1, Matrix.cons_val] at hz_eq
    have h2 : s 2 = t 2 := by nlinarith [hlt, hz_eq]
    ext i; fin_cases i <;> assumption
  · intro p hp
    rcases htau.surjOn hp.1 with ⟨s, hs, hs_eq⟩
    have hgap : 0 < P.z0 ![p 0, p 1] - P.z1 ![p 0, p 1] := by linarith [hp.2.1, hp.2.2]
    let w : ℝ := (p 2 - P.z1 ![p 0, p 1]) / (P.z0 ![p 0, p 1] - P.z1 ![p 0, p 1])
    refine ⟨![s 0, s 1, w], fun i _ => ?_, ?_⟩
    · fin_cases i
      · exact hs 0 trivial
      · exact hs 1 trivial
      · exact ⟨div_pos (sub_pos.mpr hp.2.1) hgap, (div_lt_one hgap).mpr (by linarith [hp.2.2])⟩
    · have hs01 : ![s 0, s 1] = s := by ext i; fin_cases i <;> rfl
      ext i
      fin_cases i
      · change P.tauFun ![s 0, s 1] 0 = p 0; rw [hs01, hs_eq]; rfl
      · change P.tauFun ![s 0, s 1] 1 = p 1; rw [hs01, hs_eq]; rfl
      · change (1 - w) * P.z1 (P.tauFun ![s 0, s 1]) + w * P.z0 (P.tauFun ![s 0, s 1]) = p 2
        rw [hs01, hs_eq]
        simp only [w]
        field_simp [ne_of_gt hgap]
        ring

private lemma isCompact_tetraSet_std (P : StdParams) : IsCompact (tetraSet P.toTetra) := by
  have heq : tetraSet P.toTetra = P.sigmaFun '' unitCube 3 := by
    ext p
    constructor
    · intro hp
      have hmem := (P.mem_tetraSet_std_iff p).mp hp
      rw [P.omegaTriangle_eq_image_tauFun] at hmem
      rcases hmem.1 with ⟨s, hs, hs_eq⟩
      by_cases hgap : P.z1 ![p 0, p 1] = P.z0 ![p 0, p 1]
      · refine ⟨![s 0, s 1, 0], ⟨fun i => by fin_cases i <;> [exact hs.1 0; exact hs.1 1; rfl],
          fun i => by fin_cases i <;> [exact hs.2 0; exact hs.2 1; norm_num]⟩, ?_⟩
        have hs01 : ![s 0, s 1] = s := by ext i; fin_cases i <;> rfl
        ext i; fin_cases i
        · change P.tauFun ![s 0, s 1] 0 = p 0; rw [hs01, hs_eq]; rfl
        · change P.tauFun ![s 0, s 1] 1 = p 1; rw [hs01, hs_eq]; rfl
        · change (1 - 0) * P.z1 (P.tauFun ![s 0, s 1]) + 0 * P.z0 (P.tauFun ![s 0, s 1]) = p 2
          rw [hs01, hs_eq]; linarith [hmem.2.1, hmem.2.2, hgap]
      · have hpos : 0 < P.z0 ![p 0, p 1] - P.z1 ![p 0, p 1] :=
          sub_pos.mpr (lt_of_le_of_ne (le_trans hmem.2.1 hmem.2.2) hgap)
        let w := (p 2 - P.z1 ![p 0, p 1]) / (P.z0 ![p 0, p 1] - P.z1 ![p 0, p 1])
        refine ⟨![s 0, s 1, w], ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
        · fin_cases i
          · exact hs.1 0
          · exact hs.1 1
          · exact div_nonneg (sub_nonneg.mpr hmem.2.1) (le_of_lt hpos)
        · fin_cases i
          · exact hs.2 0
          · exact hs.2 1
          · exact (div_le_one hpos).mpr (by linarith [hmem.2.2])
        · have hs01 : ![s 0, s 1] = s := by ext i; fin_cases i <;> rfl
          ext i; fin_cases i
          · change P.tauFun ![s 0, s 1] 0 = p 0; rw [hs01, hs_eq]; rfl
          · change P.tauFun ![s 0, s 1] 1 = p 1; rw [hs01, hs_eq]; rfl
          · change (1 - w) * P.z1 (P.tauFun ![s 0, s 1]) + w * P.z0 (P.tauFun ![s 0, s 1]) = p 2
            rw [hs01, hs_eq]; simp only [w]; field_simp [ne_of_gt hpos]; ring
    · rintro ⟨t, ht, rfl⟩
      rw [P.mem_tetraSet_std_iff]
      have ht2 : ![t 0, t 1] ∈ unitCube 2 :=
        ⟨fun i => by fin_cases i <;> [exact ht.1 0; exact ht.1 1],
         fun i => by fin_cases i <;> [exact ht.2 0; exact ht.2 1]⟩
      have hu := P.tauFun_mapsTo_omegaTriangle ht2
      have hle := P.z1_le_z0_on_omega hu
      have hw0 : 0 ≤ t 2 := ht.1 2
      have hw1 : t 2 ≤ 1 := ht.2 2
      have h01 : ![P.sigmaFun t 0, P.sigmaFun t 1] = P.tauFun ![t 0, t 1] := by
        ext i; fin_cases i <;> rfl
      rw [h01]
      refine ⟨hu, ?_, ?_⟩
      · change P.z1 _ ≤ (1 - t 2) * P.z1 _ + t 2 * P.z0 _; nlinarith
      · change (1 - t 2) * P.z1 _ + t 2 * P.z0 _ ≤ P.z0 _; nlinarith
  rw [heq]
  rcases P.sigmaCube.exists_open_nbhd with ⟨U, _, hsub, hsmooth, _⟩
  exact isCompact_Icc.image_of_continuousOn (hsmooth.continuousOn.mono hsub)

private lemma pullback_sabitovForm_eq_zero_of_xy_indep_second
    {φ : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {t : Fin 2 → ℝ}
    (hdiff : DifferentiableAt ℝ φ t)
    (hx : ∀ w : ℝ, φ ![t 0, w] 0 = φ t 0)
    (hy : ∀ w : ℝ, φ ![t 0, w] 1 = φ t 1) :
    pullbackForm φ sabitovForm t (fun j => Pi.single j 1) = 0 := by
  let e1 : Fin 2 → ℝ := Pi.single 1 1
  have hcol1 (k : Fin 3) (hk : ∀ w : ℝ, φ ![t 0, w] k = φ t k) :
      fderiv ℝ φ t e1 k = 0 := by
    let γ : ℝ → Fin 2 → ℝ := fun w => t + (w - t 1) • e1
    have hγ0 : γ (t 1) = t := by simp [γ]
    have hγ_eq (w : ℝ) : γ w = ![t 0, w] := by ext i; fin_cases i <;> simp [γ, e1]
    have hγ_deriv : HasDerivAt γ e1 (t 1) := by
      have h1 : HasDerivAt (fun w : ℝ => (w - t 1) • e1) e1 (t 1) := by
        have h0 := ((hasDerivAt_id (t 1)).sub (hasDerivAt_const (t 1) (t 1))).smul_const e1
        rw [sub_zero, one_smul] at h0
        exact h0
      have h2 := (hasDerivAt_const (t 1) t).add h1
      rw [zero_add] at h2
      exact h2
    have hφk : HasFDerivAt (fun s : Fin 2 → ℝ => φ s k)
        ((ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ φ t)) (γ (t 1)) := by
      rw [hγ0]
      exact (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp t hdiff.hasFDerivAt
    have hcomp := hφk.comp_hasDerivAt (t 1) hγ_deriv
    have hconst : HasDerivAt (fun w => φ (γ w) k) 0 (t 1) := by
      have hfun : (fun w => φ (γ w) k) = fun _ => φ t k := by
        funext w; rw [hγ_eq w, hk w]
      rw [hfun]; exact hasDerivAt_const (t 1) _
    simpa using hcomp.unique hconst
  have h0 : fderiv ℝ φ t e1 0 = 0 := hcol1 0 hx
  have h1 : fderiv ℝ φ t e1 1 = 0 := hcol1 1 hy
  simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_apply, sabitovForm, mkForm2_dim3_apply]
  change 0 * _ + 0 * _ + _ * (fderiv ℝ φ t (Pi.single 0 1) 0 * fderiv ℝ φ t e1 1 -
    fderiv ℝ φ t (Pi.single 0 1) 1 * fderiv ℝ φ t e1 0) = 0
  rw [h0, h1]
  ring

private lemma integrateCube_sigmaFace_lateral_zero (P : StdParams)
    (i : Fin 2) (b : Bool) :
    integrateCube (singularFace P.sigmaCube i.castSucc b) sabitovForm = 0 := by
  unfold integrateCube
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  rcases (singularFace P.sigmaCube i.castSucc b).exists_open_nbhd with ⟨U, hU, hsub, hsmooth, _⟩
  have hdiff : DifferentiableAt ℝ (singularFace P.sigmaCube i.castSucc b).toFun t :=
    (hsmooth.contDiffAt (hU.mem_nhds (hsub ht))).differentiableAt (by simp)
  have h01 (w : ℝ) :
      ![faceInclusion i.castSucc b ![t 0, w] 0, faceInclusion i.castSucc b ![t 0, w] 1] =
      ![faceInclusion i.castSucc b t 0, faceInclusion i.castSucc b t 1] := by
    fin_cases i
    · ext r
      fin_cases r
      · change (0 : Fin 3).insertNth (α := fun _ => ℝ) (faceVal b) ![t 0, w] 0 =
          (0 : Fin 3).insertNth (α := fun _ => ℝ) (faceVal b) t 0
        rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      · change (0 : Fin 3).insertNth (α := fun _ => ℝ) (faceVal b) ![t 0, w]
            ((0 : Fin 3).succAbove 0) =
          (0 : Fin 3).insertNth (α := fun _ => ℝ) (faceVal b) t ((0 : Fin 3).succAbove 0)
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl
    · ext r
      fin_cases r
      · change (1 : Fin 3).insertNth (α := fun _ => ℝ) (faceVal b) ![t 0, w]
            ((1 : Fin 3).succAbove 0) =
          (1 : Fin 3).insertNth (α := fun _ => ℝ) (faceVal b) t ((1 : Fin 3).succAbove 0)
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl
      · change (1 : Fin 3).insertNth (α := fun _ => ℝ) (faceVal b) ![t 0, w] 1 =
          (1 : Fin 3).insertNth (α := fun _ => ℝ) (faceVal b) t 1
        rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  refine pullback_sabitovForm_eq_zero_of_xy_indep_second hdiff ?_ ?_
  · intro w
    change P.tauFun ![faceInclusion i.castSucc b ![t 0, w] 0,
      faceInclusion i.castSucc b ![t 0, w] 1] 0 =
      P.tauFun ![faceInclusion i.castSucc b t 0, faceInclusion i.castSucc b t 1] 0
    rw [h01 w]
  · intro w
    change P.tauFun ![faceInclusion i.castSucc b ![t 0, w] 0,
      faceInclusion i.castSucc b ![t 0, w] 1] 1 =
      P.tauFun ![faceInclusion i.castSucc b t 0, faceInclusion i.castSucc b t 1] 1
    rw [h01 w]

private lemma integrateCube_sigmaFace_top_or_bot (P : StdParams) (b : Bool) :
    integrateCube (singularFace P.sigmaCube 2 b) sabitovForm =
      ∫ u in P.omegaTriangle, (if b then P.D0 u else P.D1 u)⁻¹ := by
  let f : (Fin 2 → ℝ) → ℝ := fun u => (if b then P.D0 u else P.D1 u)⁻¹
  let ω₂ : DiffForm 2 2 := fun u => f u • basisAlt ![0, 1]
  have hdet_tau : ∀ x ∈ openUnitCube 2,
      0 ≤ (1 : ℝ) *
        LinearMap.det (fderiv ℝ P.tauCube.toFun x : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) := by
    intro x hx
    change 0 ≤ 1 * LinearMap.det (fderiv ℝ P.tauFun x : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    rw [one_mul, P.det_fderiv_tauFun]
    exact le_of_lt (mul_pos (mul_pos (hx 0 trivial).1 P.hx₂) P.hy₃)
  have hdom := SingularStokes.integral_domain_eq_integrateCube 1 (Or.inl rfl)
    P.volume_omegaTriangle_diff_interior P.tauCube P.tauFun_bijOn hdet_tau ω₂
  have hlhs : (∫ u in P.omegaTriangle, ω₂ u (fun j => Pi.single j 1)) =
      ∫ u in P.omegaTriangle, f u := by
    refine setIntegral_congr_fun P.isCompact_omegaTriangle.measurableSet fun u _ => ?_
    simp [ω₂, basisAlt_apply, Matrix.det_fin_two]
  rw [hlhs, one_mul] at hdom
  rw [hdom]
  unfold integrateCube
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rcases (singularFace P.sigmaCube 2 b).exists_open_nbhd with ⟨U, hU, hsub, hsmooth, _⟩
  have hdiff : DifferentiableAt ℝ (singularFace P.sigmaCube 2 b).toFun t :=
    (hsmooth.contDiffAt (hU.mem_nhds (hsub ht))).differentiableAt (by simp)
  have hxy (k : Fin 2) (v : Fin 2 → ℝ) :
      fderiv ℝ (singularFace P.sigmaCube 2 b).toFun t v k.castSucc =
        fderiv ℝ P.tauFun t v k := by
    have hfun : (fun s : Fin 2 → ℝ => (singularFace P.sigmaCube 2 b).toFun s k.castSucc) =
        fun s => P.tauFun s k := by
      funext s
      have h01 := faceInclusion_2_proj b s
      fin_cases k <;> simp [singularFace, sigmaCube, sigmaFun, h01]
    have h1 := (ContinuousLinearMap.proj k.castSucc : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp t
      hdiff.hasFDerivAt
    have h2 := (ContinuousLinearMap.proj k : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp t
      (P.tauFun_contDiff.differentiable (by simp) t).hasFDerivAt
    have heq := h1.unique (hasFDerivAt_eq_of h2 hfun.symm rfl)
    simpa using congrFun (congrArg DFunLike.coe heq) v
  have hz_sq : ((singularFace P.sigmaCube 2 b).toFun t 2) ^ 2 =
      if b then P.D0 (P.tauFun t) else P.D1 (P.tauFun t) := by
    have hu : P.tauFun t ∈ P.omegaTriangle := P.tauFun_mapsTo_omegaTriangle ht
    have h01 := faceInclusion_2_proj b t
    cases b
    · change ((1 - faceInclusion (2 : Fin 3) false t 2) *
          P.z1 (P.tauFun ![faceInclusion (2 : Fin 3) false t 0,
            faceInclusion (2 : Fin 3) false t 1]) +
        faceInclusion (2 : Fin 3) false t 2 *
          P.z0 (P.tauFun ![faceInclusion (2 : Fin 3) false t 0,
            faceInclusion (2 : Fin 3) false t 1])) ^ 2 = P.D1 (P.tauFun t)
      rw [h01]
      simp only [faceInclusion, Fin.insertNth_apply_same, faceVal, Bool.false_eq_true, ↓reduceIte,
        sub_zero, one_mul, zero_mul, add_zero]
      exact Real.sq_sqrt (le_of_lt (P.D1_pos_on_omega hu))
    · change ((1 - faceInclusion (2 : Fin 3) true t 2) *
          P.z1 (P.tauFun ![faceInclusion (2 : Fin 3) true t 0,
            faceInclusion (2 : Fin 3) true t 1]) +
        faceInclusion (2 : Fin 3) true t 2 *
          P.z0 (P.tauFun ![faceInclusion (2 : Fin 3) true t 0,
            faceInclusion (2 : Fin 3) true t 1])) ^ 2 = P.D0 (P.tauFun t)
      rw [h01]
      simp only [faceInclusion, Fin.insertNth_apply_same, faceVal, ↓reduceIte,
        sub_self, zero_mul, one_mul, zero_add]
      exact Real.sq_sqrt (le_of_lt (P.D0_pos_on_omega hu))
  simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_apply, sabitovForm, mkForm2_dim3_apply, ω₂, basisAlt_apply, Matrix.det_fin_two,
    Matrix.of_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, f, tauCube,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h00 : fderiv ℝ (singularFace P.sigmaCube 2 b).toFun t (Pi.single 0 1) 0 =
      fderiv ℝ P.tauFun t (Pi.single 0 1) 0 := hxy 0 (Pi.single 0 1)
  have h01 : fderiv ℝ (singularFace P.sigmaCube 2 b).toFun t (Pi.single 1 1) 0 =
      fderiv ℝ P.tauFun t (Pi.single 1 1) 0 := hxy 0 (Pi.single 1 1)
  have h10 : fderiv ℝ (singularFace P.sigmaCube 2 b).toFun t (Pi.single 0 1) 1 =
      fderiv ℝ P.tauFun t (Pi.single 0 1) 1 := hxy 1 (Pi.single 0 1)
  have h11 : fderiv ℝ (singularFace P.sigmaCube 2 b).toFun t (Pi.single 1 1) 1 =
      fderiv ℝ P.tauFun t (Pi.single 1 1) 1 := hxy 1 (Pi.single 1 1)
  rw [hz_sq, h00, h01, h10, h11]
  ring

/-- Proposition 2.2.1, Eq. (2.8): integral volume formula for a tetrahedron in standard position.

Предложение 2.2.1, формула (2.8): интегральная формула объема тетраэдра в стандартной позиции. -/
theorem tetraVolume_std_eq (P : StdParams) {K : ℝ} (hK : K < 0) :
    tetraVolume K P.toTetra =
      -(2 * Real.sqrt (-K) ^ 3)⁻¹ *
        ((∫ u in P.omegaTriangle, (P.D0 u)⁻¹) - (∫ u in P.omegaTriangle, (P.D1 u)⁻¹)) := by
  have hvol_stokes :
      tetraVolume K P.toTetra =
        -(2 * Real.sqrt (-K) ^ 3)⁻¹ * integrateCube P.sigmaCube (extDeriv sabitovForm) := by
    unfold tetraVolume hypVolume
    have hcongr : (∫ p in tetraSet P.toTetra, volumeDensity K p) =
        ∫ p in tetraSet P.toTetra,
          -(2 * Real.sqrt (-K) ^ 3)⁻¹ * extDeriv sabitovForm p (fun j => Pi.single j 1) :=
      setIntegral_congr_fun P.isCompact_tetraSet_std.measurableSet fun p hp =>
        volumeDensity_eq_extDeriv hK hp.1
    rw [hcongr, integral_const_mul]
    congr 1
    have hdet : ∀ t ∈ openUnitCube 3,
        0 ≤ (1 : ℝ) *
          LinearMap.det (fderiv ℝ P.sigmaCube.toFun t : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) := by
      intro t ht
      change 0 ≤ 1 * LinearMap.det (fderiv ℝ P.sigmaFun t : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
      rw [one_mul, P.det_fderiv_sigmaFun ht]
      have h0 : 0 < t 0 ∧ t 0 < 1 := ht 0 trivial
      have h1 : 0 < t 1 ∧ t 1 < 1 := ht 1 trivial
      have hlt : P.z1 (P.tauFun ![t 0, t 1]) < P.z0 (P.tauFun ![t 0, t 1]) := by
        have h := P.z1_lt_z0_of_lt_one
          (mul_nonneg (le_of_lt h0.1) (le_of_lt (sub_pos.mpr h1.2)))
          (mul_nonneg (le_of_lt h0.1) (le_of_lt h1.1))
          (by linarith [h0.2])
        have heq' : ![t 0 * (1 - t 1) * P.x₂ + t 0 * t 1 * P.x₃, t 0 * t 1 * P.y₃] =
            P.tauFun ![t 0, t 1] := by
          ext i; fin_cases i
          · simp [tauFun]; ring
          · simp [tauFun]
        rwa [heq'] at h
      exact le_of_lt (mul_pos (mul_pos (mul_pos h0.1 P.hx₂) P.hy₃) (sub_pos.mpr hlt))
    have hdom := SingularStokes.integral_domain_eq_integrateCube 1 (Or.inl rfl)
      P.volume_tetraSet_std_diff_interior P.sigmaCube P.sigmaFun_bijOn hdet (extDeriv sabitovForm)
    simpa only [one_mul] using hdom
  rw [hvol_stokes, SingularStokes.stokes_cube_sum isOpen_upperHalfSpace P.sigmaCube
    sabitovForm_contDiffOn, Fin.sum_univ_three]
  have h0t : integrateCube (singularFace P.sigmaCube 0 true) sabitovForm = 0 :=
    P.integrateCube_sigmaFace_lateral_zero 0 true
  have h0f : integrateCube (singularFace P.sigmaCube 0 false) sabitovForm = 0 :=
    P.integrateCube_sigmaFace_lateral_zero 0 false
  have h1t : integrateCube (singularFace P.sigmaCube 1 true) sabitovForm = 0 :=
    P.integrateCube_sigmaFace_lateral_zero 1 true
  have h1f : integrateCube (singularFace P.sigmaCube 1 false) sabitovForm = 0 :=
    P.integrateCube_sigmaFace_lateral_zero 1 false
  have h2t := P.integrateCube_sigmaFace_top_or_bot true
  have h2f := P.integrateCube_sigmaFace_top_or_bot false
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two, Even.neg_pow,
    one_pow, one_mul, neg_mul]
  rw [h0t, h0f, h1t, h1f, h2t, h2f]
  simp

/-- Замена переменных на треугольнике проекции `Ω` через
`SingularStokes.integral_domain_eq_integrateCube`. -/
theorem setIntegral_omegaTriangle_eq_unitCube (P : StdParams) (f : (Fin 2 → ℝ) → ℝ) :
    (∫ u in P.omegaTriangle, f u) =
      ∫ s in unitCube 2, (s 0 * P.x₂ * P.y₃) * f (P.tauFun s) := by
  let ω₂ : DiffForm 2 2 := fun u => f u • basisAlt ![0, 1]
  have hdet_tau : ∀ x ∈ openUnitCube 2,
      0 ≤ (1 : ℝ) *
        LinearMap.det (fderiv ℝ P.tauCube.toFun x : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) := by
    intro x hx
    change 0 ≤ 1 * LinearMap.det (fderiv ℝ P.tauFun x : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    rw [one_mul, P.det_fderiv_tauFun]
    exact le_of_lt (mul_pos (mul_pos (hx 0 trivial).1 P.hx₂) P.hy₃)
  have hdom := SingularStokes.integral_domain_eq_integrateCube 1 (Or.inl rfl)
    P.volume_omegaTriangle_diff_interior P.tauCube P.tauFun_bijOn hdet_tau ω₂
  have hlhs : (∫ u in P.omegaTriangle, ω₂ u (fun j => Pi.single j 1)) =
      ∫ u in P.omegaTriangle, f u := by
    refine setIntegral_congr_fun P.isCompact_omegaTriangle.measurableSet fun u _ => ?_
    simp [ω₂, basisAlt_apply, Matrix.det_fin_two]
  rw [hlhs, one_mul] at hdom
  rw [hdom]
  unfold integrateCube
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  have hdet2 :
      fderiv ℝ P.tauFun s (Pi.single 0 1) 0 * fderiv ℝ P.tauFun s (Pi.single 1 1) 1 -
        fderiv ℝ P.tauFun s (Pi.single 0 1) 1 * fderiv ℝ P.tauFun s (Pi.single 1 1) 0 =
      s 0 * P.x₂ * P.y₃ := by
    have htau := P.det_fderiv_tauFun s
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two] at htau
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
      ContinuousLinearMap.coe_coe] at htau
    rw [mul_comm (fderiv ℝ P.tauFun s (Pi.single 0 1) 1)]
    exact htau
  simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_apply, ω₂, basisAlt_apply, Matrix.det_fin_two, Matrix.of_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, tauCube, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [hdet2, mul_comm]
end StdParams

private lemma integrateCube_sabitovForm_eq_zero_of_indep_coord
    (φ : SmoothSingularCube 2 3 upperHalfSpace) (k : Fin 2)
    (hconst : ∀ t ∈ unitCube 2, ∀ w : ℝ, φ.toFun (Function.update t k w) = φ.toFun t) :
    integrateCube φ sabitovForm = 0 := by
  unfold integrateCube
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  rcases φ.exists_open_nbhd with ⟨U, hU, hsub, hsmooth, _⟩
  have hdiff : DifferentiableAt ℝ φ.toFun t :=
    (hsmooth.contDiffAt (hU.mem_nhds (hsub ht))).differentiableAt (by simp)
  let ek : Fin 2 → ℝ := Pi.single k 1
  let γ : ℝ → Fin 2 → ℝ := fun w => t + (w - t k) • ek
  have hγ0 : γ (t k) = t := by simp [γ]
  have hγ_eq (w : ℝ) : γ w = Function.update t k w := by
    ext i
    by_cases hik : i = k
    · subst hik; simp [γ, ek]
    · simp [γ, ek, hik]
  have hγ_deriv : HasDerivAt γ ek (t k) := by
    have h1 : HasDerivAt (fun w : ℝ => (w - t k) • ek) ek (t k) := by
      have h0 := ((hasDerivAt_id (t k)).sub (hasDerivAt_const (t k) (t k))).smul_const ek
      rw [sub_zero, one_smul] at h0
      exact h0
    have h2 := (hasDerivAt_const (t k) t).add h1
    rw [zero_add] at h2
    exact h2
  have hcomp : HasDerivAt (fun w => φ.toFun (γ w)) (fderiv ℝ φ.toFun t ek) (t k) := by
    have hfd : HasFDerivAt φ.toFun (fderiv ℝ φ.toFun t) (γ (t k)) := by
      rw [hγ0]; exact hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt (t k) hγ_deriv
  have hconst_d : HasDerivAt (fun w => φ.toFun (γ w)) 0 (t k) := by
    have hfun : (fun w => φ.toFun (γ w)) = fun _ => φ.toFun t := by
      funext w; rw [hγ_eq w, hconst t ht w]
    rw [hfun]; exact hasDerivAt_const (t k) _
  have hcol0 : fderiv ℝ φ.toFun t ek = 0 := hcomp.unique hconst_d
  simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_apply, sabitovForm, mkForm2_dim3_apply]
  fin_cases k
  · have h0 : fderiv ℝ φ.toFun t (Pi.single 0 1) = 0 := hcol0
    rw [h0]; simp
  · have h1 : fderiv ℝ φ.toFun t (Pi.single 1 1) = 0 := hcol0
    rw [h1]; simp

private lemma sigmaFun_face0_false (P : StdParams) (x y : ℝ) :
    P.sigmaFun ![0, x, y] = ![0, 0, (1 - y) * P.z1 ![0, 0] + y * P.z0 ![0, 0]] := by
  have htau : P.tauFun ![0, x] = ![0, 0] := by
    ext i; fin_cases i <;> simp [StdParams.tauFun]
  refine fin3_ext ?_ ?_ ?_
  · change P.tauFun ![0, x] 0 = 0; rw [htau]; rfl
  · change P.tauFun ![0, x] 1 = 0; rw [htau]; rfl
  · change (1 - y) * P.z1 (P.tauFun ![0, x]) + y * P.z0 (P.tauFun ![0, x]) =
      (1 - y) * P.z1 ![0, 0] + y * P.z0 ![0, 0]
    rw [htau]

private lemma sigmaFun_face0_true (P : StdParams) (x y : ℝ) :
    P.sigmaFun ![1, x, y] =
      ![P.tauFun ![1, x] 0, P.tauFun ![1, x] 1, P.z1 (P.tauFun ![1, x])] := by
  have htau_eq : P.tauFun ![1, x] = ![(1 - x) * P.x₂ + x * P.x₃, x * P.y₃] := by
    ext i; fin_cases i <;> simp [StdParams.tauFun]
  have hD_eq : P.D0 (P.tauFun ![1, x]) = P.D1 (P.tauFun ![1, x]) := by
    rw [htau_eq]
    have hdiff := P.D0_sub_D1_bary (1 - x) x
    have h0 : 1 - (1 - x) - x = 0 := by ring
    rw [h0, mul_zero] at hdiff
    linarith
  have hz_eq : P.z0 (P.tauFun ![1, x]) = P.z1 (P.tauFun ![1, x]) :=
    congrArg Real.sqrt hD_eq
  refine fin3_ext rfl rfl ?_
  change (1 - y) * P.z1 (P.tauFun ![1, x]) + y * P.z0 (P.tauFun ![1, x]) =
    P.z1 (P.tauFun ![1, x])
  rw [hz_eq]
  ring

/-- Proposition 2.2.2, Eq. (2.9): Sabitov's surface formula over the four oriented faces of
`T ∈ 𝒰`.

Предложение 2.2.2, формула (2.9): поверхностная формула Сабитова по 4 граням для `T ∈ 𝒰`. -/
theorem exists_cube_sabitov_four_faces {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {K : ℝ} (hK : K < 0) :
    ∃ σ : SmoothSingularCube 3 3 upperHalfSpace,
      BijOn σ.toFun (openUnitCube 3) (interior (tetraSet T)) ∧
      integrateCube (singularFace σ 0 false) sabitovForm = 0 ∧
      integrateCube (singularFace σ 0 true) sabitovForm = 0 ∧
      tetraVolume K T = -(2 * Real.sqrt (-K) ^ 3)⁻¹ * integrateCube σ (extDeriv sabitovForm) ∧
      tetraVolume K T = -(2 * Real.sqrt (-K) ^ 3)⁻¹ *
        (-(integrateCube (singularFace σ 1 true) sabitovForm -
            integrateCube (singularFace σ 1 false) sabitovForm) +
         (integrateCube (singularFace σ 2 true) sabitovForm -
            integrateCube (singularFace σ 2 false) sabitovForm)) := by
  rcases exists_isom_to_standardPosition hT (by decide : (0 : Fin 4) ≠ 1) with
    ⟨g, σp, P, _, _, hact⟩
  have hact_eq : g.actTetra (T ∘ σp) = P.toTetra := funext hact
  have hTσ : (T ∘ σp) ∈ tetraSpace := tetraSpace_comp_perm hT σp
  have hset_eq : tetraSet T = g.inv.actFun '' tetraSet P.toTetra := by
    have h1 : tetraSet (g.actTetra (T ∘ σp)) = g.actFun '' tetraSet (T ∘ σp) :=
      tetraSet_actTetra g hTσ
    rw [hact_eq, tetraSet_comp_perm hT σp] at h1
    ext p
    constructor
    · intro hp
      refine ⟨g.actFun p, ?_, g.inv_actFun_actFun hp.1⟩
      rw [h1]; exact ⟨p, hp, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      rw [h1] at hq
      rcases hq with ⟨p, hp, rfl⟩
      rwa [g.inv_actFun_actFun hp.1]
  let σTilde : SmoothSingularCube 3 3 upperHalfSpace :=
    { toFun := g.inv.actFun ∘ P.sigmaCube.toFun
      exists_open_nbhd := by
        rcases P.sigmaCube.exists_open_nbhd with ⟨U, hU, hsub, hsmooth, hmap⟩
        refine ⟨U, hU, hsub, g.inv.actFun_contDiffOn.comp hsmooth hmap,
          fun t ht => g.inv.actFun_mem (hmap ht)⟩ }
  have hint_eq : interior (tetraSet T) = g.inv.actFun '' interior (tetraSet P.toTetra) := by
    have hcont_g : ContinuousOn g.actFun upperHalfSpace := g.actFun_contDiffOn.continuousOn
    have hcont_gi : ContinuousOn g.inv.actFun upperHalfSpace := g.inv.actFun_contDiffOn.continuousOn
    refine Subset.antisymm ?_ ?_
    · intro p hp
      have hp_uhs : p ∈ upperHalfSpace := (interior_subset hp).1
      refine ⟨g.actFun p, ?_, g.inv_actFun_actFun hp_uhs⟩
      have hopen : IsOpen (upperHalfSpace ∩ g.inv.actFun ⁻¹' interior (tetraSet T)) :=
        hcont_gi.isOpen_inter_preimage isOpen_upperHalfSpace isOpen_interior
      have hsub_open : upperHalfSpace ∩ g.inv.actFun ⁻¹' interior (tetraSet T) ⊆
          tetraSet P.toTetra := by
        intro q ⟨hq_uhs, hq_int⟩
        have hmem : g.inv.actFun q ∈ tetraSet T := interior_subset hq_int
        rw [hset_eq] at hmem
        rcases hmem with ⟨r, hr, heq⟩
        have hr_eq : r = q := g.inv.actFun_injOn hr.1 hq_uhs heq
        rwa [← hr_eq]
      exact mem_interior.mpr ⟨_, hsub_open, hopen, g.actFun_mem hp_uhs,
        by simpa [g.inv_actFun_actFun hp_uhs] using hp⟩
    · have hopen : IsOpen (upperHalfSpace ∩ g.actFun ⁻¹' interior (tetraSet P.toTetra)) :=
        hcont_g.isOpen_inter_preimage isOpen_upperHalfSpace isOpen_interior
      have hsub_open : upperHalfSpace ∩ g.actFun ⁻¹' interior (tetraSet P.toTetra) ⊆
          tetraSet T := by
        intro p ⟨hp_uhs, hp_int⟩
        rw [hset_eq]
        exact ⟨g.actFun p, interior_subset hp_int, g.inv_actFun_actFun hp_uhs⟩
      rintro _ ⟨q, hq, rfl⟩
      have hq_uhs : q ∈ upperHalfSpace := (interior_subset hq).1
      have hgi_g : g.actFun (g.inv.actFun q) = q := by
        rw [← IsomPos.comp_actFun g g.inv hq_uhs, IsomPos.comp_inv, IsomPos.id_actFun hq_uhs]
      exact mem_interior.mpr ⟨_, hsub_open, hopen, g.inv.actFun_mem hq_uhs,
        by simpa [hgi_g] using hq⟩
  have hbij_gi : BijOn g.inv.actFun (interior (tetraSet P.toTetra)) (interior (tetraSet T)) := by
    refine ⟨fun q hq => by rw [hint_eq]; exact ⟨q, hq, rfl⟩,
      g.inv.actFun_injOn.mono fun _ hq => (interior_subset hq).1,
      fun p hp => by rw [hint_eq] at hp; exact hp⟩
  have hbij : BijOn σTilde.toFun (openUnitCube 3) (interior (tetraSet T)) :=
    hbij_gi.comp P.sigmaFun_bijOn
  have hbdry : volume (tetraSet T \ interior (tetraSet T)) = 0 := by
    set S := tetraSet P.toTetra \ interior (tetraSet P.toTetra)
    have hS_sub : S ⊆ upperHalfSpace := fun _ hp => hp.1.1
    have hT_diff : tetraSet T \ interior (tetraSet T) = g.inv.actFun '' S := by
      rw [hint_eq, hset_eq]
      ext p
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hnot⟩
        exact ⟨q, ⟨hq, fun hqi => hnot ⟨q, hqi, rfl⟩⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hnoti⟩, rfl⟩
        refine ⟨⟨q, hq, rfl⟩, ?_⟩
        rintro ⟨r, hri, heq⟩
        exact hnoti (g.inv.actFun_injOn (interior_subset hri).1 hq.1 heq ▸ hri)
    have hcomp_S : IsCompact S := P.isCompact_tetraSet_std.diff isOpen_interior
    have hcomp_img : IsCompact (g.inv.actFun '' S) :=
      hcomp_S.image_of_continuousOn (g.inv.actFun_contDiffOn.continuousOn.mono hS_sub)
    have hvol0 : hypVolume K (g.inv.actFun '' S) = 0 := by
      rw [g.inv.hypVolume_image hK hS_sub hcomp_S.measurableSet]
      unfold hypVolume
      rw [Measure.restrict_eq_zero.mpr P.volume_tetraSet_std_diff_interior, integral_zero_measure]
    have hcont_dens : ContinuousOn (volumeDensity K) (g.inv.actFun '' S) := by
      unfold volumeDensity
      refine ContinuousOn.inv₀
        (continuousOn_const.mul ((continuous_apply 2).continuousOn.pow 3)) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hz : 0 < g.inv.actFun p 2 := g.inv.actFun_mem (hS_sub hp)
      have hsq : 0 < Real.sqrt (-K) := Real.sqrt_pos.mpr (neg_pos.mpr hK)
      exact ne_of_gt (mul_pos (pow_pos hsq 3) (pow_pos hz 3))
    have hint_dens : IntegrableOn (volumeDensity K) (g.inv.actFun '' S) volume :=
      hcont_dens.integrableOn_compact hcomp_img
    have hpos_dens : ∀ q ∈ g.inv.actFun '' S, 0 < volumeDensity K q := by
      rintro _ ⟨p, hp, rfl⟩
      unfold volumeDensity
      have hz : 0 < g.inv.actFun p 2 := g.inv.actFun_mem (hS_sub hp)
      have hsq : 0 < Real.sqrt (-K) := Real.sqrt_pos.mpr (neg_pos.mpr hK)
      exact inv_pos.mpr (mul_pos (pow_pos hsq 3) (pow_pos hz 3))
    have hae0 : (volumeDensity K) =ᵐ[volume.restrict (g.inv.actFun '' S)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem hcomp_img.measurableSet fun q hq => le_of_lt (hpos_dens q hq))
        hint_dens).mp hvol0
    have hae_not : ∀ᵐ q ∂volume, q ∉ g.inv.actFun '' S := by
      filter_upwards [(ae_restrict_iff' hcomp_img.measurableSet).mp hae0] with q hq hmem
      exact ne_of_gt (hpos_dens q hmem) (hq hmem)
    rw [hT_diff]
    rw [ae_iff] at hae_not
    have hset : {q | ¬ q ∉ g.inv.actFun '' S} = g.inv.actFun '' S := by ext q; simp
    rwa [hset] at hae_not
  have hdet : ∀ t ∈ openUnitCube 3,
      0 ≤ (1 : ℝ) *
        LinearMap.det (fderiv ℝ σTilde.toFun t : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) := by
    intro t ht
    rw [one_mul]
    rcases P.sigmaCube.exists_open_nbhd with ⟨U, hU, hsub, hsmooth, hmap⟩
    have htU : t ∈ U := hsub (openUnitCube_subset_unitCube 3 ht)
    have hdiff_σ : DifferentiableAt ℝ P.sigmaFun t :=
      (hsmooth.contDiffAt (hU.mem_nhds htU)).differentiableAt (by simp)
    have hσ_uhs : P.sigmaFun t ∈ upperHalfSpace := hmap htU
    have hdiff_gi : DifferentiableAt ℝ g.inv.actFun (P.sigmaFun t) :=
      (g.inv.actFun_contDiffOn.contDiffAt (isOpen_upperHalfSpace.mem_nhds hσ_uhs)).differentiableAt
        (by simp)
    have hfcomp : fderiv ℝ σTilde.toFun t =
        (fderiv ℝ g.inv.actFun (P.sigmaFun t)).comp (fderiv ℝ P.sigmaFun t) :=
      fderiv_comp t hdiff_gi hdiff_σ
    have hlin : (fderiv ℝ σTilde.toFun t : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
        (fderiv ℝ g.inv.actFun (P.sigmaFun t) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).comp
          (fderiv ℝ P.sigmaFun t : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) := by
      apply LinearMap.ext
      intro v
      exact congrFun (congrArg DFunLike.coe hfcomp) v
    rw [hlin, LinearMap.det_comp, g.inv.det_fderiv_actFun hσ_uhs, P.det_fderiv_sigmaFun ht]
    have hq_pos : 0 < g.inv.actFun (P.sigmaFun t) 2 := g.inv.actFun_mem hσ_uhs
    have h0 : 0 < t 0 ∧ t 0 < 1 := ht 0 trivial
    have h1 : 0 < t 1 ∧ t 1 < 1 := ht 1 trivial
    have hlt : P.z1 (P.tauFun ![t 0, t 1]) < P.z0 (P.tauFun ![t 0, t 1]) := by
      have h := P.z1_lt_z0_of_lt_one
        (mul_nonneg (le_of_lt h0.1) (le_of_lt (sub_pos.mpr h1.2)))
        (mul_nonneg (le_of_lt h0.1) (le_of_lt h1.1))
        (by linarith [h0.2])
      have heq' : ![t 0 * (1 - t 1) * P.x₂ + t 0 * t 1 * P.x₃, t 0 * t 1 * P.y₃] =
          P.tauFun ![t 0, t 1] := by
        ext i; fin_cases i
        · simp [StdParams.tauFun]; ring
        · simp [StdParams.tauFun]
      rwa [heq'] at h
    have hdet1 : 0 < (g.inv.actFun (P.sigmaFun t) 2 / P.sigmaFun t 2) ^ 3 := by
      have hpz : 0 < P.sigmaFun t 2 := hσ_uhs
      positivity
    exact le_of_lt (mul_pos hdet1 (mul_pos (mul_pos (mul_pos h0.1 P.hx₂) P.hy₃) (sub_pos.mpr hlt)))
  have hface0 (b : Bool) (s : Fin 2 → ℝ) :
      faceInclusion (0 : Fin 3) b s = ![faceVal b, s 0, s 1] := by
    ext i; fin_cases i
    · exact Fin.insertNth_apply_same (α := fun _ => ℝ) (0 : Fin 3) (faceVal b) s
    · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin 3) (faceVal b) s 0
    · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin 3) (faceVal b) s 1
  have h0f : integrateCube (singularFace σTilde 0 false) sabitovForm = 0 := by
    refine integrateCube_sabitovForm_eq_zero_of_indep_coord _ 0 fun t _ w => ?_
    change g.inv.actFun (P.sigmaFun (faceInclusion 0 false (Function.update t 0 w))) =
      g.inv.actFun (P.sigmaFun (faceInclusion 0 false t))
    rw [hface0, hface0]
    simp only [faceVal, Bool.false_eq_true, ↓reduceIte]
    rw [sigmaFun_face0_false, sigmaFun_face0_false]
    simp
  have h0t : integrateCube (singularFace σTilde 0 true) sabitovForm = 0 := by
    refine integrateCube_sabitovForm_eq_zero_of_indep_coord _ 1 fun t _ w => ?_
    change g.inv.actFun (P.sigmaFun (faceInclusion 0 true (Function.update t 1 w))) =
      g.inv.actFun (P.sigmaFun (faceInclusion 0 true t))
    rw [hface0, hface0]
    simp only [faceVal, ↓reduceIte]
    rw [sigmaFun_face0_true, sigmaFun_face0_true]
    simp
  have hvol :
      tetraVolume K T =
      -(2 * Real.sqrt (-K) ^ 3)⁻¹ * integrateCube σTilde (extDeriv sabitovForm) := by
    unfold tetraVolume hypVolume
    have hmeas_T : MeasurableSet (tetraSet T) := by
      rw [hset_eq]
      exact (P.isCompact_tetraSet_std.image_of_continuousOn
        (g.inv.actFun_contDiffOn.continuousOn.mono fun _ hp => hp.1)).measurableSet
    have hcongr : (∫ p in tetraSet T, volumeDensity K p) =
        ∫ p in tetraSet T,
          -(2 * Real.sqrt (-K) ^ 3)⁻¹ * extDeriv sabitovForm p (fun j => Pi.single j 1) :=
      setIntegral_congr_fun hmeas_T fun p hp => volumeDensity_eq_extDeriv hK hp.1
    rw [hcongr, integral_const_mul]
    congr 1
    have hdom := SingularStokes.integral_domain_eq_integrateCube 1 (Or.inl rfl)
      hbdry σTilde hbij hdet (extDeriv sabitovForm)
    simpa only [one_mul] using hdom
  have hfour :
      tetraVolume K T = -(2 * Real.sqrt (-K) ^ 3)⁻¹ *
        (-(integrateCube (singularFace σTilde 1 true) sabitovForm -
            integrateCube (singularFace σTilde 1 false) sabitovForm) +
         (integrateCube (singularFace σTilde 2 true) sabitovForm -
            integrateCube (singularFace σTilde 2 false) sabitovForm)) := by
    rw [hvol, SingularStokes.stokes_cube_sum isOpen_upperHalfSpace σTilde sabitovForm_contDiffOn,
      Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two, Even.neg_pow,
      one_pow, one_mul, neg_mul]
    rw [h0t, h0f]
    ring
  exact ⟨σTilde, hbij, h0f, h0t, hvol, hfour⟩

/-- Proposition 2.2.2, Eq. (2.9): smooth singular 3-cube `σ̃` in `ℝ³₊` expressing `V_K(T)` via
`dω`.

Предложение 2.2.2, формула (2.9): гладкий 3-куб `σ̃` в `ℝ³₊`, выражающий объем `V_K(T)` через
`dω`. -/
theorem exists_cube_sabitov_any_tetrahedron {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace)
    {K : ℝ} (hK : K < 0) :
    ∃ σ : SmoothSingularCube 3 3 upperHalfSpace,
      BijOn σ.toFun (openUnitCube 3) (interior (tetraSet T)) ∧
      tetraVolume K T = -(2 * Real.sqrt (-K) ^ 3)⁻¹ * integrateCube σ (extDeriv sabitovForm) := by
  rcases exists_cube_sabitov_four_faces hT hK with ⟨σ, hbij, _, _, hvol, _⟩
  exact ⟨σ, hbij, hvol⟩

/-- Section 1.2: every non-degenerate hyperbolic tetrahedron `T ∈ 𝒰` is compact in `ℝ³`.

Раздел 1.2: всякий невырожденный тетраэдр `T ∈ 𝒰` компактен в `ℝ³`. -/
theorem isCompact_tetraSet {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    IsCompact (tetraSet T) := by
  rcases exists_isom_to_standardPosition hT (by decide : (0 : Fin 4) ≠ 1) with
    ⟨g, σp, P, _, _, hact⟩
  have hact_eq : g.actTetra (T ∘ σp) = P.toTetra := funext hact
  have hTσ : (T ∘ σp) ∈ tetraSpace := tetraSpace_comp_perm hT σp
  have hset_eq : tetraSet T = g.inv.actFun '' tetraSet P.toTetra := by
    have h1 := tetraSet_actTetra g hTσ
    rw [hact_eq, tetraSet_comp_perm hT σp] at h1
    ext p
    constructor
    · intro hp
      refine ⟨g.actFun p, ?_, g.inv_actFun_actFun hp.1⟩
      rw [h1]; exact ⟨p, hp, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      rw [h1] at hq
      rcases hq with ⟨p, hp, rfl⟩
      rwa [g.inv_actFun_actFun hp.1]
  rw [hset_eq]
  exact P.isCompact_tetraSet_std.image_of_continuousOn
    (g.inv.actFun_contDiffOn.continuousOn.mono fun _ hp => hp.1)

end HyperbolicSchlafli

end
