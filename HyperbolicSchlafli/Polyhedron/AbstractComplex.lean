/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import HyperbolicSchlafli.Tetrahedron.Schlafli
public import HyperbolicSchlafli.Tetrahedron.Space
public import HyperbolicSchlafli.Model.UpperHalfSpace
public import HyperbolicSchlafli.Tetrahedron.PartialQ
public import HyperbolicSchlafli.Model.Isometries
public import HyperbolicSchlafli.Tetrahedron.CubeParam
public import HyperbolicSchlafli.MathlibAux
public import HyperbolicSchlafli.Tetrahedron.VolumeDiff

/-!
# AbstractComplex

Layer 1 (combinatorial & analytical core) for Chapter 3:
- abstract proper simplicial triangulation of a compact domain `P ⊂ ℝ³₊` (Definition 3.1.1);
- volume additivity and cancellation of paired internal faces in Sabitov's surface formula
  using `SingularStokes.integrateCube_reverse` and `SingularStokes.integrateCube_congr`
  (Proposition 3.1.2);
- smooth 1-parameter families of triangulations of fixed combinatorial type and termwise
  differentiation of volume via Theorem 2.5.1 (Proposition 3.2.1).
-/

@[expose] public section

noncomputable section

open Finset Set MeasureTheory SingularStokes
open scoped Topology

namespace HyperbolicSchlafli

private lemma measure_biUnion_finset_null {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → Set α} (hf : ∀ b ∈ s, μ (f b) = 0) :
    μ (⋃ b ∈ s, f b) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hu : (⋃ b ∈ insert a s, f b) = f a ∪ ⋃ b ∈ s, f b := by ext x; simp
    rw [hu, measure_union_null_iff]
    exact ⟨hf a (Finset.mem_insert_self a s),
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)⟩

private lemma setIntegral_union_of_inter_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hnull : μ (A ∩ B) = 0)
    (hfA : IntegrableOn f A μ) (hfB : IntegrableOn f B μ) :
    (∫ x in A ∪ B, f x ∂μ) = (∫ x in A, f x ∂μ) + ∫ x in B, f x ∂μ := by
  have hBA_ae : (B \ A : Set α) =ᵐ[μ] B := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by simp, ?_⟩
    have hsub : B \ (B \ A) ⊆ A ∩ B := fun x ⟨hxB, hnot⟩ =>
      ⟨by by_contra hna; exact hnot ⟨hxB, hna⟩, hxB⟩
    exact measure_mono_null hsub hnull
  have hEq : A ∪ B = A ∪ (B \ A) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  have hdisj : Disjoint A (B \ A) := Set.disjoint_left.mpr fun _ hx h => h.2 hx
  rw [hEq, MeasureTheory.setIntegral_union hdisj (hB.diff hA) hfA (hfB.mono_set sdiff_subset),
    MeasureTheory.setIntegral_congr_set hBA_ae]

private lemma integrableOn_volumeDensity_tetraSet {K : ℝ} (hK : K < 0)
    {T : Fin 4 → Fin 3 → ℝ} (hT : T ∈ tetraSpace) :
    IntegrableOn (volumeDensity K) (tetraSet T) volume := by
  have hcont : ContinuousOn (volumeDensity K) (tetraSet T) := by
    unfold volumeDensity
    refine ContinuousOn.inv₀
      (continuousOn_const.mul ((continuous_apply 2).continuousOn.pow 3)) ?_
    intro p hp
    have hz : 0 < p 2 := hp.1
    have hsq : 0 < Real.sqrt (-K) := Real.sqrt_pos.mpr (neg_pos.mpr hK)
    exact ne_of_gt (mul_pos (pow_pos hsq 3) (pow_pos hz 3))
  exact hcont.integrableOn_compact (isCompact_tetraSet hT)

lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {x : ℝ} (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | @insert a s ha ih =>
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) =
        fun t => f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Lemma 3.3.1, Eq. (3.3): classification of complex edges into `ℰ⁽³⁾`, `ℰ⁽²⁾`, `ℰ⁽¹⁾`.

Лемма 3.3.1, формула (3.3): разбиение ребер комплекса на три класса `ℰ⁽³⁾`, `ℰ⁽²⁾`, `ℰ⁽¹⁾`. -/
inductive EdgeClass where
  | interior3  -- строго внутренние ребра `ℰ⁽³⁾` (`e° ⊂ P°`)
  | face2      -- внутренние ребра на двумерных гранях `ℰ⁽²⁾` (`e° ⊂ F°`)
  | boundary1  -- внешние ребра `ℰ⁽¹⁾` на ребрах `P`
  deriving DecidableEq, Repr

/-- Definition 3.1.1: proper simplicial triangulation `𝒯 = {T_k}` of a compact domain `P ⊂ ℝ³₊`.

Определение 3.1.1: правильная симплициальная триангуляция `𝒯 = {T_k}` области `P ⊂ ℝ³₊`. -/
structure SimplicialTetraComplex (P : Set (Fin 3 → ℝ)) where
  ι : Type
  [fintypeI : Fintype ι]
  [decEqI : DecidableEq ι]
  E : Type
  [fintypeE : Fintype E]
  [decEqE : DecidableEq E]
  /-- Четверки вершин каждого тетраэдра разбиения. -/
  tetra : ι → (Fin 4 → Fin 3 → ℝ)
  /-- Каждый тетраэдр невырожден (`T_k ∈ 𝒰`). -/
  mem_space : ∀ k : ι, tetra k ∈ tetraSpace
  /-- Условие 1 (Покрытие): `P = ⋃_k T_k`. -/
  cover : P = ⋃ k : ι, tetraSet (tetra k)
  /-- Следствие условия 2 (Согласованность по граням): попарные пересечения имеют меру нуль. -/
  pairwise_inter_null : ∀ k m : ι, k ≠ m → volume (tetraSet (tetra k) ∩ tetraSet (tetra m)) = 0
  /-- Отображение локальных ребер `(a, b) ∈ tetraEdges` тетраэдра `k` в глобальные ребра `E`. -/
  edgeOf : ι → (Fin 4 × Fin 4) → E
  /-- 6 локальных ребер одного тетраэдра отображаются в 6 различных глобальных ребер. -/
  edgeOf_injOn : ∀ k : ι, Set.InjOn (edgeOf k) (tetraEdges : Set (Fin 4 × Fin 4))
  /-- Согласованность длин: инцидентные тетраэдры задают одну и ту же длину общего ребра. -/
  edgeLen : ℝ → E → ℝ
  edgeLen_eq : ∀ (K : ℝ), K < 0 → ∀ (k : ι), ∀ e ∈ tetraEdges,
    edgeLength K e.1 e.2 (tetra k) = edgeLen K (edgeOf k e)

attribute [instance] SimplicialTetraComplex.fintypeI SimplicialTetraComplex.decEqI
  SimplicialTetraComplex.fintypeE SimplicialTetraComplex.decEqE

/-- Proposition 3.1.2: pairing of oppositely oriented internal 2-faces of a triangulation.

Предложение 3.1.2: спаривание противоположно ориентированных внутренних граней триангуляции. -/
structure FacePairing {A : Set (Fin 3 → ℝ)} {ιF : Type} [Fintype ιF] [DecidableEq ιF]
    (faceCube : ιF → SmoothSingularCube 2 3 A) where
  isBoundary : ιF → Prop
  [decBdry : DecidablePred isBoundary]
  /-- Инволюция, сопоставляющая каждой внутренней грани противоположную грань
  смежного тетраэдра. -/
  partner : ιF → ιF
  partner_invol : ∀ f, ¬ isBoundary f → partner (partner f) = f
  partner_ne : ∀ f, ¬ isBoundary f → partner f ≠ f
  partner_not_bdry : ∀ f, ¬ isBoundary f → ¬ isBoundary (partner f)
  /-- На паре внутренних граней кубы совпадают на открытой окрестности `(0,1)²` с точностью
  до обращения ориентации одной из координат (`reverseCube`). -/
  reverse_axis : ιF → Fin 2
  partner_agree_reverse : ∀ f, ¬ isBoundary f →
    ∃ V : Set (Fin 2 → ℝ), IsOpen V ∧ openUnitCube 2 ⊆ V ∧
      EqOn (faceCube (partner f)).toFun
        (reverseCube (faceCube f) (reverse_axis f)).toFun V

attribute [instance] FacePairing.decBdry

/-- Взаимное уничтожение интегралов по спаренным внутренним граням с противоположной
ориентацией через `SingularStokes.integrateCube_congr` и `SingularStokes.integrateCube_reverse`. -/
theorem sum_integrateCube_cancel_internal
    {A : Set (Fin 3 → ℝ)} {ιF : Type} [Fintype ιF] [DecidableEq ιF]
    {faceCube : ιF → SmoothSingularCube 2 3 A}
    (pair : FacePairing faceCube) (ω : DiffForm 2 3) :
    ∑ f : ιF, integrateCube (faceCube f) ω =
      ∑ f ∈ Finset.univ.filter (fun f => pair.isBoundary f), integrateCube (faceCube f) ω := by
  let I : Finset ιF := Finset.univ.filter (fun f => ¬ pair.isBoundary f)
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ιF))
    (p := fun f => pair.isBoundary f) (f := fun f => integrateCube (faceCube f) ω)
  have hcancel : ∑ f ∈ I, integrateCube (faceCube f) ω = 0 := by
    have hneg : ∑ f ∈ I, integrateCube (faceCube f) ω =
        -(∑ f ∈ I, integrateCube (faceCube f) ω) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun f _ => pair.partner f) ?_ ?_ ?_ ?_
      · intro f hf
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        exact pair.partner_not_bdry f hf
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
        have h := congrArg pair.partner heq
        rwa [pair.partner_invol f₁ hf₁, pair.partner_invol f₂ hf₂] at h
      · intro f hf
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        refine ⟨pair.partner f, ?_, pair.partner_invol f hf⟩
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        exact pair.partner_not_bdry f hf
      · intro f hf
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        rcases pair.partner_agree_reverse f hf with ⟨V, hV, hsub, heqOn⟩
        have hcongr : integrateCube (faceCube (pair.partner f)) ω =
            integrateCube (reverseCube (faceCube f) (pair.reverse_axis f)) ω :=
          SingularStokes.integrateCube_congr (faceCube (pair.partner f))
            (reverseCube (faceCube f) (pair.reverse_axis f)) ω hV hsub heqOn
        rw [hcongr, SingularStokes.integrateCube_reverse, neg_neg]
    linarith
  linarith

/-- Proposition 3.1.2, Eq. (3.1): volume additivity `V(P) = ∑_k V(T_k)` on a proper triangulation.

Предложение 3.1.2, формула (3.1): аддитивность гиперболического объема `V(P) = ∑_k V(T_k)`. -/
theorem hypVolume_eq_sum_tetra {P : Set (Fin 3 → ℝ)} (C : SimplicialTetraComplex P)
    {K : ℝ} (hK : K < 0) :
    hypVolume K P = ∑ k : C.ι, tetraVolume K (C.tetra k) := by
  have hstep : ∀ s : Finset C.ι,
      IntegrableOn (volumeDensity K) (⋃ k ∈ s, tetraSet (C.tetra k)) volume ∧
      (∫ p in ⋃ k ∈ s, tetraSet (C.tetra k), volumeDensity K p) =
        ∑ k ∈ s, tetraVolume K (C.tetra k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [integrableOn_empty]
    | @insert a s ha ih =>
      have hmeas_a : MeasurableSet (tetraSet (C.tetra a)) :=
        (isCompact_tetraSet (C.mem_space a)).measurableSet
      have hmeas_s : MeasurableSet (⋃ k ∈ s, tetraSet (C.tetra k)) :=
        Finset.measurableSet_biUnion s fun k _ => (isCompact_tetraSet (C.mem_space k)).measurableSet
      have hint_a : IntegrableOn (volumeDensity K) (tetraSet (C.tetra a)) volume :=
        integrableOn_volumeDensity_tetraSet hK (C.mem_space a)
      have hnull : volume (tetraSet (C.tetra a) ∩ ⋃ k ∈ s, tetraSet (C.tetra k)) = 0 := by
        rw [Set.inter_iUnion₂]
        exact measure_biUnion_finset_null s fun k hk =>
          C.pairwise_inter_null a k fun h => ha (h ▸ hk)
      have hunion : (⋃ k ∈ insert a s, tetraSet (C.tetra k)) =
          tetraSet (C.tetra a) ∪ ⋃ k ∈ s, tetraSet (C.tetra k) := by
        ext p; simp
      rw [hunion, Finset.sum_insert ha]
      refine ⟨hint_a.union ih.1, ?_⟩
      rw [setIntegral_union_of_inter_null hmeas_a hmeas_s hnull hint_a ih.1, ih.2]
      rfl
  have huniv : P = ⋃ k ∈ (Finset.univ : Finset C.ι), tetraSet (C.tetra k) :=
    C.cover.trans (by ext p; simp)
  unfold hypVolume
  exact (congrArg (fun S => ∫ p in S, volumeDensity K p) huniv).trans (hstep Finset.univ).2

/-- Proposition 3.1.2, Eq. (1.10): Sabitov's surface formula for `P` via internal face
cancellation.

Предложение 3.1.2, формула (1.10): поверхностная формула Сабитова для `P`. -/
theorem hypVolume_eq_sabitov_boundary_faces {P : Set (Fin 3 → ℝ)} (C : SimplicialTetraComplex P)
    {K : ℝ} (hK : K < 0)
    {ιF : Type} [Fintype ιF] [DecidableEq ιF]
    (faceCube : ιF → SmoothSingularCube 2 3 upperHalfSpace)
    (pair : FacePairing faceCube)
    (hsum_tetra : ∑ k : C.ι, tetraVolume K (C.tetra k) =
      -(2 * Real.sqrt (-K) ^ 3)⁻¹ * ∑ f : ιF, integrateCube (faceCube f) sabitovForm) :
    hypVolume K P =
      -(2 * Real.sqrt (-K) ^ 3)⁻¹ *
        ∑ f ∈ Finset.univ.filter (fun f => pair.isBoundary f),
          integrateCube (faceCube f) sabitovForm := by
  rw [hypVolume_eq_sum_tetra C hK, hsum_tetra, sum_integrateCube_cancel_internal pair sabitovForm]

/-- Гладкое однопараметрическое семейство правильных триангуляций фиксированного
комбинаторного типа `𝒯(t) = {T_k(t)}_{k ∈ ι}` вдоль деформации `P(t)`. -/
structure TriangulatedFamily (P : ℝ → Set (Fin 3 → ℝ)) where
  ι : Type
  [fintypeI : Fintype ι]
  [decEqI : DecidableEq ι]
  E : Type
  [fintypeE : Fintype E]
  [decEqE : DecidableEq E]
  /-- Траектории вершин каждого тетраэдра разбиения. -/
  tetra : ι → ℝ → (Fin 4 → Fin 3 → ℝ)
  /-- Фиксированная комбинаторика ребер комплекса. -/
  edgeOf : ι → (Fin 4 × Fin 4) → E
  edgeOf_injOn : ∀ k : ι, Set.InjOn (edgeOf k) (tetraEdges : Set (Fin 4 × Fin 4))
  /-- Классификация ребер комплекса на `ℰ⁽³⁾`, `ℰ⁽²⁾`, `ℰ⁽¹⁾`. -/
  edgeClass : E → EdgeClass
  /-- Общая гиперболическая длина ребра `e ∈ E` в момент времени `t`. -/
  edgeLen : ℝ → E → ℝ → ℝ
  /-- Область определения деформации (например, открытая окрестность `[0, 1]`). -/
  domain : Set ℝ
  /-- Для каждого `t ∈ domain` семейство задает правильную триангуляцию `P(t)`. -/
  mem_space : ∀ t ∈ domain, ∀ k : ι, tetra k t ∈ tetraSpace
  cover : ∀ t ∈ domain, P t = ⋃ k : ι, tetraSet (tetra k t)
  pairwise_inter_null : ∀ t ∈ domain, ∀ k m : ι, k ≠ m →
    volume (tetraSet (tetra k t) ∩ tetraSet (tetra m t)) = 0
  edgeLen_eq : ∀ (K : ℝ), K < 0 → ∀ t ∈ domain, ∀ (k : ι), ∀ e ∈ tetraEdges,
    edgeLength K e.1 e.2 (tetra k t) = edgeLen K (edgeOf k e) t
  /-- Гладкость траектории каждого тетраэдра в точке `t ∈ domain`. -/
  diff_tetra : ∀ t ∈ domain, ∀ k : ι, DifferentiableAt ℝ (tetra k) t

attribute [instance] TriangulatedFamily.fintypeI TriangulatedFamily.decEqI
  TriangulatedFamily.fintypeE TriangulatedFamily.decEqE

/-- Срез семейства триангуляций в фиксированный момент времени `t ∈ domain`. -/
def TriangulatedFamily.atTime {P : ℝ → Set (Fin 3 → ℝ)} (F : TriangulatedFamily P)
    {t : ℝ} (ht : t ∈ F.domain) : SimplicialTetraComplex (P t) where
  ι := F.ι
  E := F.E
  tetra := fun k => F.tetra k t
  mem_space := F.mem_space t ht
  cover := F.cover t ht
  pairwise_inter_null := F.pairwise_inter_null t ht
  edgeOf := F.edgeOf
  edgeOf_injOn := F.edgeOf_injOn
  edgeLen := fun K e => F.edgeLen K e t
  edgeLen_eq := fun K hK => F.edgeLen_eq K hK t ht

/-- Proposition 3.2.1, Eq. (3.2): termwise differentiation of triangulated polyhedron volume.

Предложение 3.2.1, формула (3.2): почленное дифференцирование суммы объемов триангуляции. -/
theorem deriv_polyhedronVolume_eq_double_sum {P : ℝ → Set (Fin 3 → ℝ)}
    (F : TriangulatedFamily P) {K : ℝ} (hK : K < 0)
    {t : ℝ} (ht : F.domain ∈ 𝓝 t) :
    HasDerivAt (fun s => hypVolume K (P s))
      ((1 / 2) * ∑ k : F.ι, ∑ e ∈ tetraEdges,
        edgeLength K e.1 e.2 (F.tetra k t) *
          deriv (fun s => edgeDihedralAngle e.1 e.2 (F.tetra k s)) t / K) t ∧
    K * deriv (fun s => hypVolume K (P s)) t =
      (1 / 2) * ∑ k : F.ι, ∑ e ∈ tetraEdges,
        edgeLength K e.1 e.2 (F.tetra k t) *
          deriv (fun s => edgeDihedralAngle e.1 e.2 (F.tetra k s)) t := by
  have ht_mem : t ∈ F.domain := mem_of_mem_nhds ht
  have hK0 : K ≠ 0 := ne_of_lt hK
  have hk_deriv (k : F.ι) :
      HasDerivAt (fun s => tetraVolume K (F.tetra k s))
        ((1 / 2) * ∑ e ∈ tetraEdges,
          edgeLength K e.1 e.2 (F.tetra k t) *
            deriv (fun s => edgeDihedralAngle e.1 e.2 (F.tetra k s)) t / K) t := by
    have hTk : F.tetra k t ∈ tetraSpace := F.mem_space t ht_mem k
    have hdiff_k : DifferentiableAt ℝ (F.tetra k) t := F.diff_tetra t ht_mem k
    have hVk : HasDerivAt (fun s => tetraVolume K (F.tetra k s))
        (deriv (fun s => tetraVolume K (F.tetra k s)) t) t :=
      ((differentiableAt_tetraVolume hK hTk).comp t hdiff_k).hasDerivAt
    have hsch := schlafli_tetrahedron_family hK hTk hdiff_k
    have hval : deriv (fun s => tetraVolume K (F.tetra k s)) t =
        (1 / 2) * ∑ e ∈ tetraEdges,
          edgeLength K e.1 e.2 (F.tetra k t) *
            deriv (fun s => edgeDihedralAngle e.1 e.2 (F.tetra k s)) t / K := by
      rw [← Finset.sum_div, ← mul_div_assoc]
      exact (eq_div_iff hK0).mpr (by rw [mul_comm]; exact hsch)
    exact hasDerivAt_congr_deriv hVk hval
  have hsum_deriv :
      HasDerivAt (fun s => ∑ k : F.ι, tetraVolume K (F.tetra k s))
        ((1 / 2) * ∑ k : F.ι, ∑ e ∈ tetraEdges,
          edgeLength K e.1 e.2 (F.tetra k t) *
            deriv (fun s => edgeDihedralAngle e.1 e.2 (F.tetra k s)) t / K) t := by
    have h := hasDerivAt_finset_sum Finset.univ fun k _ => hk_deriv k
    refine hasDerivAt_congr_deriv h ?_
    rw [Finset.mul_sum]
  have hev : (fun s => hypVolume K (P s)) =ᶠ[𝓝 t]
      (fun s => ∑ k : F.ι, tetraVolume K (F.tetra k s)) := by
    filter_upwards [ht] with s hs
    exact hypVolume_eq_sum_tetra (F.atTime hs) hK
  have hP_deriv :
      HasDerivAt (fun s => hypVolume K (P s))
        ((1 / 2) * ∑ k : F.ι, ∑ e ∈ tetraEdges,
          edgeLength K e.1 e.2 (F.tetra k t) *
            deriv (fun s => edgeDihedralAngle e.1 e.2 (F.tetra k s)) t / K) t :=
    hsum_deriv.congr_of_eventuallyEq hev
  refine ⟨hP_deriv, ?_⟩
  rw [hP_deriv.deriv]
  simp_rw [← Finset.sum_div]
  field_simp [hK0]

end HyperbolicSchlafli

end
