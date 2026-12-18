module

public import Bridges.GammaV7
public import Bridges.KahlerMetric

/-!
# Persistence of the Levi sign in Lemma 3.1

The defining functions are transported by the local identifications of
nearby fibers. Test their derivatives and Levi forms in moving frames.
Compactness is used first on the unit sphere and then on the boundary.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent
open Kahler Exterior Coefficients Filter Set
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

/-- The first derivatives in the directions v and iv, and the Levi value
on v, are continuous in a local moving frame. The frame accounts for
arbitrary choices of the preferred chart at different points. -/
def ContinuousLeviData {P : Type} [TopologicalSpace P] (a : P)
    (g : P → H 2 →L[ℝ] ℝ) (L : P → Piece (H 2) 2) : Prop :=
  ∃ A : P → H 2 ≃ₗ[ℝ] H 2, ∀ v : H 2,
    ContinuousAt (fun q : P × H 2 => g q.1 (A q.1 q.2)) (a, v) ∧
    ContinuousAt (fun q : P × H 2 => g q.1 (Complex.I • A q.1 q.2)) (a, v) ∧
    ContinuousAt (fun q : P × H 2 => thetaEntry (L q.1) (A q.1 q.2)) (a, v)

/-- In a varying complex tangent space strict negativity persists.
A direction which is not tangent at the center stays nontangent locally. -/
theorem ContinuousLeviData.persist {P : Type} [TopologicalSpace P] {a : P}
    {g : P → H 2 →L[ℝ] ℝ} {L : P → Piece (H 2) 2}
    (h : ContinuousLeviData a g L) (hr : g a ≠ 0)
    (hneg : ∀ v, Kahler.ComplexTangent (g a) v → v ≠ 0 → thetaEntry (L a) v < 0) :
    ∀ᶠ p in 𝓝 a, g p ≠ 0 ∧
      ∀ v, Kahler.ComplexTangent (g p) v → v ≠ 0 → thetaEntry (L p) v < 0 := by
  obtain ⟨A,hA⟩ := h
  have hreg : ∀ᶠ p in 𝓝 a, g p ≠ 0 := by
    have hex : ∃ w, g a w ≠ 0 := by
      by_contra! he
      exact hr (ContinuousLinearMap.ext fun w => he w)
    obtain ⟨w,hw⟩ := hex
    obtain ⟨u,rfl⟩ := (A a).surjective w
    have hc : ContinuousAt (fun p => g p (A p u)) a :=
      (hA u).1.tendsto.comp (continuousAt_id.prodMk_nhds continuousAt_const)
    filter_upwards [hc.eventually_ne hw] with p hp
    intro hzero
    exact hp (by rw [hzero]; rfl)
  let : ProperSpace (H 2) := FiniteDimensional.proper ℝ (H 2)
  have hu : ∀ᶠ p in 𝓝 a, ∀ v ∈ Metric.sphere (0 : H 2) 1,
      Kahler.ComplexTangent (g p) (A p v) → thetaEntry (L p) (A p v) < 0 := by
    apply (isCompact_sphere (0 : H 2) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hv0 : A a v ≠ 0 := by
      rw [map_ne_zero_iff _ (A a).injective]
      intro he
      simp [he] at hv
    by_cases h₁ : g a (A a v) = 0
    · by_cases h₂ : g a (Complex.I • A a v) = 0
      · filter_upwards [(hA v).2.2.eventually (gt_mem_nhds (hneg _ ⟨h₁,h₂⟩ hv0))] with q hq
        exact fun _ => hq
      · filter_upwards [(hA v).2.1.eventually_ne h₂] with q hq
        exact fun ht => (hq ht.2).elim
    · filter_upwards [(hA v).1.eventually_ne h₁] with q hq
      exact fun ht => (hq ht.1).elim
  filter_upwards [hreg,hu] with p hp hunit
  refine ⟨hp,?_⟩
  intro w ht hw
  obtain ⟨v,rfl⟩ := (A p).surjective w
  have hn := norm_pos_iff.mpr ((map_ne_zero_iff _ (A p).injective).mp hw)
  have hv : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : H 2) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  specialize hunit _ hv
  rw [map_smul,line_real_smul] at hunit
  have ht' : Kahler.ComplexTangent (g p) (‖v‖⁻¹ • A p v) := by
    unfold Kahler.ComplexTangent
    rw [smul_comm Complex.I, map_smul, map_smul, ht.1, ht.2, smul_zero]
    exact ⟨rfl,rfl⟩
  exact neg_of_mul_neg_right (hunit ht') (sq_nonneg _)

section Transport

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (H 2) X] [ChartedSpace (H 2) Y]

private theorem smooth_pullback {R : X → ℝ} {f : Y → X} {y : Y}
    (hf : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,H 2) ∞ f y)
    (hR : SmoothAt (H 2) R (f y)) : SmoothAt (H 2) (R ∘ f) y := by
  have hs : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ R (f y) := by
    rw [contMDiffAt_iff]
    simp only [extChartAt_model_space_eq_id,modelWithCornersSelf_coe,range_id,
      contDiffWithinAt_univ]
    refine ⟨?_,hR⟩
    let e := chartAt (H 2) (f y)
    have hm : f y ∈ e.source := mem_chart_source _ _
    have hc := hR.continuousAt.comp (e.continuousAt hm)
    refine hc.congr ?_
    filter_upwards [e.open_source.eventually_mem hm] with x hx
    exact congrArg R (e.left_inv hx)
  exact Coordinates.smooth_pull (hs.comp y hf)

omit [ChartedSpace (H 2) X] [ChartedSpace (H 2) Y] in
private theorem image_membership {e : OpenPartialHomeomorph X Y}
    {s : Set X} (hs : s ⊆ e.source) {v : Y} (hv : v ∈ e.target) :
    v ∈ e '' s ↔ e.symm v ∈ s := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    rwa [e.left_inv (hs hu)]
  · intro h
    exact ⟨_,h,e.right_inv hv⟩

/-- Local defining data at a single point of the boundary. -/
private def StrictAt (U : Set X) (x : X) : Prop :=
  ∃ R : X → ℝ,
    (∀ᶠ y in 𝓝 x, SmoothAt (H 2) R y) ∧ R x = 0 ∧ diff (H 2) R x ≠ 0 ∧
    (∀ᶠ y in 𝓝 x, y ∈ U ↔ R y < 0) ∧
    (∀ᶠ y in 𝓝 x, y ∈ frontier U ↔ R y = 0) ∧
    ∀ v, Kahler.ComplexTangent (diff (H 2) R x) v → v ≠ 0 →
      thetaEntry (levi (H 2) R x) v < 0

private theorem strictAt_image {U : Set X} {x : X} {R : X → ℝ}
    (hx : x ∈ frontier U) (e : OpenPartialHomeomorph X Y)
    (he : closure U ⊆ e.source) (hfr : frontier (e '' U) = e '' frontier U)
    (hs : ContMDiffOn 𝓘(ℝ,H 2) 𝓘(ℝ,H 2) ∞ e.symm e.target)
    (hr : ∀ᶠ u in 𝓝 x, SmoothAt (H 2) R u)
    (hu : ∀ᶠ u in 𝓝 x, u ∈ U ↔ R u < 0)
    (hb : ∀ᶠ u in 𝓝 x, u ∈ frontier U ↔ R u = 0)
    (hd : diff (H 2) (R ∘ e.symm) (e x) ≠ 0)
    (hl : ∀ v, Kahler.ComplexTangent (diff (H 2) (R ∘ e.symm) (e x)) v → v ≠ 0 →
      thetaEntry (levi (H 2) (R ∘ e.symm) (e x)) v < 0) :
    StrictAt (e '' U) (e x) := by
  have hsrc := he (frontier_subset_closure hx)
  have ht := e.open_target.eventually_mem (e.map_source hsrc)
  have hm : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hsrc] using (e.continuousAt_symm (e.map_source hsrc)).tendsto
  refine ⟨R ∘ e.symm,?_,?_,hd,?_,?_,hl⟩
  · filter_upwards [ht,hm.eventually hr] with v hv hv'
    exact smooth_pullback (hs.contMDiffAt (e.open_target.mem_nhds hv)) hv'
  · rw [Function.comp_apply,e.left_inv hsrc]
    exact hb.self_of_nhds.mp hx
  · filter_upwards [ht,hm.eventually hu] with v hv hv'
    exact (image_membership (subset_closure.trans he) hv).trans hv'
  · rw [hfr]
    filter_upwards [ht,hm.eventually hb] with v hv hv'
    exact (image_membership (frontier_subset_closure.trans he) hv).trans hv'

end Transport

variable {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    [∀ z, ChartedSpace (H 2) (F z)] {z : Circle}

/-- The component of the smooth variation of complex structures needed
in lines 935–937 of v7. Defining functions are pulled back by the inverse
identifications. No sign is prescribed for nearby parameters. -/
def MovingLevi (T : ∀ y : Circle, OpenPartialHomeomorph (F z) (F y))
    (U : Set (F z)) : Prop :=
  ∀ x ∈ frontier U, ∀ R : F z → ℝ, (∀ᶠ u in 𝓝 x, SmoothAt (H 2) R u) →
    ContinuousLeviData (z, x)
      (fun p : Circle × F z => diff (H 2) (R ∘ (T p.1).symm) (T p.1 p.2))
      (fun p : Circle × F z => levi (H 2) (R ∘ (T p.1).symm) (T p.1 p.2))

/-- Transport of the boundary in Lemma 3.1. Compactness makes the local
persistence of strict negativity uniform along the whole boundary. -/
theorem strongBoundary_persists [∀ z, T2Space (F z)]
    {U : Set (F z)} (ho : IsOpen U) (hk : IsCompact (closure U))
    (hb : StrongBoundary U)
    {T : ∀ y : Circle, OpenPartialHomeomorph (F z) (F y)}
    (hid : T z = OpenPartialHomeomorph.refl (F z)) (hm : MovingLevi T U)
    (ht : ∀ᶠ y in 𝓝 z, closure U ⊆ (T y).source ∧
      ContMDiffOn 𝓘(ℝ,H 2) 𝓘(ℝ,H 2) ∞ (T y).symm (T y).target) :
    ∀ᶠ y in 𝓝 z, StrongBoundary (T y '' U) := by
  have hf : ∀ᶠ y in 𝓝 z, frontier (T y '' U) = T y '' frontier U := by
    filter_upwards [ht] with y hy
    have hO := (T y).isOpen_image_of_subset_source ho (subset_closure.trans hy.1)
    have he := image_closure_of_isCompact hk ((T y).continuousOn.mono hy.1)
    rw [frontier,frontier,hO.interior_eq,ho.interior_eq,← he,
      image_sdiff_of_injOn ((T y).injOn.mono hy.1) subset_closure]
  have hK := hk.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hall : ∀ᶠ y in 𝓝 z, ∀ u ∈ frontier U,
      u ∈ frontier U → StrictAt (T y '' U) (T y u) := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨R,hs,_,hd,hu,hb',hl⟩ := hb x hx
    have hpers := (hm x hx R hs).persist (by dsimp only; rw [hid]; exact hd)
      (by dsimp only; rw [hid]; exact hl)
    have hlocal := hs.eventually_nhds.and (hu.eventually_nhds.and hb'.eventually_nhds)
    filter_upwards [(ht.and hf).prod_nhds hlocal,hpers] with p hp hneg
    rintro h
    exact strictAt_image h (T p.1) hp.1.1.1 hp.1.2 hp.1.1.2 hp.2.1 hp.2.2.1 hp.2.2.2
      hneg.1 hneg.2
  filter_upwards [hf,hall] with y hy ha
  intro v hv
  rw [hy] at hv
  obtain ⟨u,hu,rfl⟩ := hv
  exact ha u hu hu

/-- The geometric inputs from the local smooth identifications in the
second half of Lemma 3.1. The center fiber is identified by the identity. -/
def SmoothFiberCharts (ρ : ∀ z, F z → ℝ) : Prop :=
  ∀ z U, Candidate (ρ z) StrongBoundary U →
    ∃ T : ∀ y : Circle, OpenPartialHomeomorph (F z) (F y),
      T z = OpenPartialHomeomorph.refl (F z) ∧
      (∀ x ∈ closure U, ContinuousAt (fun p : Circle × F z => ρ p.1 (T p.1 p.2)) (z, x)) ∧
      MovingLevi T U ∧
      ∀ᶠ y in 𝓝 z, closure U ⊆ (T y).source ∧
        ContMDiffOn 𝓘(ℝ,H 2) 𝓘(ℝ,H 2) ∞ (T y).symm (T y).target ∧
        T y '' {x | ρ z x = 0} = {x | ρ y x = 0}

theorem SmoothFiberCharts.toFiberCharts [∀ z, T2Space (F z)] {ρ : ∀ z, F z → ℝ}
    (h : SmoothFiberCharts ρ) : FiberCharts ρ (fun _ => StrongBoundary) := by
  intro z U hU
  obtain ⟨T,hid,hc,hm,ht⟩ := h z U hU
  have hs := strongBoundary_persists hU.isOpen hU.compact hU.boundaryCondition hid hm
    (ht.mono fun _ hy => ⟨hy.1,hy.2.1⟩)
  refine ⟨T,?_,hc,?_⟩
  · intro x _
    rw [hid]
    rfl
  · filter_upwards [ht,hs] with y hy hy'
    exact ⟨hy.1,hy.2.2,hy'⟩

/-- Apply Theorem 1.2 with both parts of Lemma 3.1. Strict negativity on
nearby fibers now follows from the compact-boundary argument. -/
theorem theorem_1_2_of_smooth_motion [∀ z, T2Space (F z)]
    (ρ : ∀ z, F z → ℝ) (finiteType flat : Circle → Prop)
    (pshOn : ∀ z, Set (F z) → (F z → WithTop ℝ) → Prop)
    (hc : ∀ z, Continuous (ρ z)) (hn : ∀ z x, 0 ≤ ρ z x)
    (hk : ∀ z, IsCompact {x | ρ z x ≤ 1})
    (ht : SmoothFiberCharts ρ)
    (hFinite : ∀ z, holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z)
    (hUeda : ∀ z, finiteType z → StrictPotential (ρ z))
    (hInfinite : ∀ z, ¬ RootParameter z → ¬ finiteType z)
    (hFlat : ∀ z, flat z → ∃ V : Set (F z), IsOpen V ∧ {x | ρ z x = 0} ⊆ V ∧
      ∀ U, Candidate (ρ z) StrongBoundary U → ¬ closure U ⊆ V)
    (hKOiii : ∀ z, ClassGamma finiteType flat z → ¬ RootParameter z ∧ ¬ Linearizable z)
    (hKO : ∀ z, ¬ RootParameter z → ¬ Linearizable z → BoundedPSH (ρ z) (pshOn z)) :
    Dense {z : Circle | ¬ RootParameter z ∧ ClassGamma finiteType flat z ∧
      HasBasis (ρ z) StrongBoundary ∧ BoundedPSH (ρ z) (pshOn z)} := by
  exact theorem_1_2_v7 ρ finiteType flat pshOn hc hn hk ht.toFiberCharts
    hFinite hUeda hInfinite hFlat hKOiii hKO

end DivisorNeighborhoods.Gamma
