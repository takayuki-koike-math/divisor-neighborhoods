module

public import Bridges.TraceTensorSpaceV7
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Identification of the local weak limit in Lemma 2.3
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter Bidegree OneOne
open scoped Manifold Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ}

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {Ω : TopologicalSpace.Opens X}
    [ChartedSpace (H n) Ω] [IsManifold 𝓘(ℂ,H n) ∞ Ω] {κ : Kahler.Form (H n) Ω}
    (R : Reader κ)

/-- On a single piece the normalized matrix is read in one fixed chart. -/
def Reader.fixed (W : Set X) : Prop :=
  ∀ x y : Ω, x.val ∈ W → y.val ∈ W → R.center x = R.center y

omit [BorelSpace X] in
theorem Reader.extend_continuous {W : Set X} (hi : W ⊆ Ω) (hc : R.fixed W) (a : forms n Ω) :
    ContinuousOn (R.extend a) W := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  intro x
  let y : W → Ω := fun z => ⟨z.val,hi z.property⟩
  have hy : Continuous y := continuous_subtypeVal.subtype_mk _
  have he : W.domRestrict (R.extend a) = (fun z => readAt κ (R.center (y x)) (y z) a) := by
    funext z
    change R.extend a z.val = _
    rw [Reader.extend,dite_eq_left (show z.val ∈ Ω from hi z.property),hc (y x) (y z) x.property z.property]
    rfl
  rw [he]
  exact ((readAt_cont κ a _).continuousAt ((chartAt (H n) _).open_source.mem_nhds
    (R.inside (y x)))).comp hy.continuousAt

section Scalar

variable [T2Space X] [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X]

omit [ChartedSpace (H n) Ω] [IsManifold 𝓘(ℂ,H n) ∞ Ω] in
private theorem test_integrals_eq {W : Set X} (hw : IsOpen W)
    {z : Space μ n} {b : X → Fiber n} (hb : ContinuousOn b W)
    (he : ∀ g : X → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g → HasCompactSupport g →
      tsupport g ⊆ W → ∀ c : Fiber n,
      (∫ x, ⟪z x,g x • c⟫_ℝ ∂μ) = ∫ x, ⟪b x,g x • c⟫_ℝ ∂μ) :
    ∀ᵐ x ∂μ, x ∈ W → z x = b x := by
  let := Gluing.real_manifold (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have hz := (Lp.memLp z).locallyIntegrable (by norm_num)
  have hloc : LocallyIntegrableOn (⇑z - b) W μ :=
    (hz.locallyIntegrableOn W).sub (hb.locallyIntegrableOn hw.measurableSet)
  suffices h : ∀ᵐ x ∂μ, x ∈ W → (⇑z - b) x = 0 by
    filter_upwards [h] with x hx
    exact fun h => sub_eq_zero.mp (hx h)
  apply hw.ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ,H n) hloc
  intro g hg hk hs
  have hi : Integrable (fun x => g x • b x) μ := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport g) ?_).mp
    · exact (hg.continuous.continuousOn.smul (hb.mono hs)).integrableOn_compact hk
    · exact fun x hx => subset_tsupport g (show g x ≠ 0 from fun h => hx (by simp [h]))
  have hj := hz.integrable_smul_left_of_hasCompactSupport hg.continuous hk
  simp only [Pi.sub_apply,smul_sub]
  rw [integral_sub hj hi]
  have hu (c : Fiber n) :
      ⟪c,(∫ x, g x • z x ∂μ) - ∫ x, g x • b x ∂μ⟫_ℝ = 0 := by
    rw [inner_sub_right,← integral_inner hj c,← integral_inner hi c,sub_eq_zero]
    simpa only [real_inner_smul_right,real_inner_comm c] using he g hg hk hs c
  exact inner_self_eq_zero.mp (hu _)

/-- Vanishing outside Ω and equality of the ordinary test integrals
on the nonzero set of φ imply equality after multiplication by φ.
The full-measure open pieces avoid testing across frame changes. -/
theorem Reader.identify {ι : Type*} [Fintype ι] {V : ι → Set X}
    (w : LocalWeights n Ω V) (j₀ j : ι)
    (hR : R.regular (μ.comap (Subtype.val : Ω → X))) (a : forms n Ω) (z : Space μ n)
    (hout : ∀ᵐ x ∂μ, x ∉ Ω → z x = 0)
    (ht : ∀ W : Set X, IsOpen W → W ⊆ (Ω : Set X) ∩ {x | w.φ j x ≠ 0} → R.fixed W →
      ∀ g : X → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g → HasCompactSupport g →
      tsupport g ⊆ W → ∀ c : Fiber n,
      (∫ x, ⟪z x,g x • c⟫_ℝ ∂μ) = ∫ x, ⟪R.extend a x,g x • c⟫_ℝ ∂μ) :
    localWeight μ w j₀ j z.val = localWeight μ w j₀ j (R.field μ a) := by
  obtain ⟨W,ho,hc,hfull⟩ := hR
  let U := fun i => Subtype.val '' W i ∩ {x | w.φ j x ≠ 0}
  have htest (i : ℕ) : ∀ᵐ x ∂μ, x ∈ U i → z x = R.extend a x := by
    have hu : IsOpen (U i) := (Ω.isOpen.isOpenMap_subtypeVal _ (ho i)).inter
      (isOpen_ne_fun (w.smooth j).continuous continuous_const)
    have hi : U i ⊆ (Ω : Set X) ∩ {x | w.φ j x ≠ 0} :=
      fun _ hx => ⟨Subtype.coe_image_subset _ _ hx.1,hx.2⟩
    have hf : R.fixed (U i) := by
      intro x y hx hy
      obtain ⟨s,hs,he⟩ := hx.1
      obtain ⟨t,ht',he'⟩ := hy.1
      exact hc i x ((Subtype.ext he : s = x) ▸ hs) y ((Subtype.ext he' : t = y) ▸ ht')
    exact test_integrals_eq hu (R.extend_continuous (hi.trans inter_subset_left) hf a) (ht _ hu hi hf)
  have hcov : ∀ᵐ x ∂μ, x ∈ (Ω : Set X) → ∃ i, x ∈ Subtype.val '' W i := by
    rw [← ae_restrict_iff' Ω.isOpen.measurableSet,ae_restrict_iff_subtype Ω.isOpen.measurableSet]
    filter_upwards [hfull] with x hx
    obtain ⟨i,hi⟩ := hx
    exact ⟨i,x,hi,rfl⟩
  apply AEEqFun.ext
  filter_upwards [localWeight_ae μ w j₀ j z.val,localWeight_ae μ w j₀ j (R.field μ a),
    R.field_ae μ a,hcov,ae_all_iff.mpr htest,hout] with x hz ha hf hx he h0
  rw [hz,ha,hf]
  by_cases h : x ∈ Ω
  · obtain ⟨i,hi⟩ := hx h
    by_cases hj : w.φ j x = 0
    · simp [w.root_on j₀ j h,hj]
    · rw [he i ⟨hi,hj⟩]
  · rw [h0 h,Reader.extend,dite_eq_right h]

end Scalar

section Levels

variable [T2Space X] [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X]
    {ι : Type*} [Fintype ι] {V₀ : ι → Set X}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {U : Set X}

/-- The weak equation at a finite stage of the Stein exhaustion. -/
def OnSublevel (μ : Measure X) (P : SteinPotential n U)
    (rhs : Lp ℝ 2 μ) (d : testsIn (H n) U →ₗ[ℝ] V) (k : ℕ) (v : P.space d k) : Prop :=
  ∀ t : testsIn (H n) U, tsupport (t.val.val : X → ℝ) ⊆ P.sublevel k →
    ⟪(v : V),d t⟫_ℝ = -(∫ x in U, (4 * Real.pi * rhs x) * t.val.val x ∂μ)

/-- Finite-stage inputs of Lemma 2.3. The integration by parts formula
is needed only against compactly supported scalar tests in a fixed chart.
The same continuous functional acts on the gradient of the cut solution
and on the gradients of the sublevel solutions. No weak limit occurs here. -/
structure Sublevels (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (R : Reader κ)
    (w : LocalWeights n Ω V₀) (j₀ j : ι) (a : forms n Ω)
    (error : V →L[ℝ] V →L[ℝ] ℝ) (P : SteinPotential n U)
    (rhs : Lp ℝ 2 μ) (d : testsIn (H n) U →ₗ[ℝ] V) (u : V) where
  A : ∀ k (v : P.space d k), OnSublevel μ P rhs d k v → Space μ n
  smooth : ∀ k v hv,
    (∀ᵐ x ∂μ, x ∉ P.sublevel k → A k v hv x = 0) ∧
    ⇑(trace μ n (A k v hv)) =ᵐ[μ] (P.sublevel k).indicator rhs ∧
    Nonempty (SublevelStokes P k (square (trace μ n) (A k v hv))
      (‖w.weight μ j₀ j (trace μ n (A k v hv))‖ ^ 2 - ‖weight μ w j₀ j (A k v hv)‖ ^ 2)
      (error v v))
  test : ∀ W : Set X, IsOpen W → W ⊆ (Ω : Set X) ∩ {x | w.φ j x ≠ 0} → R.fixed W →
    ∀ g : X → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g → HasCompactSupport g →
    tsupport g ⊆ W → ∀ c : Fiber n, ∃ l : V →L[ℝ] ℝ,
      (∫ x, ⟪R.extend a x,g x • c⟫_ℝ ∂μ) = l u ∧
      ∀ k v hv, tsupport g ⊆ P.sublevel k → (∫ x, ⟪A k v hv x,g x • c⟫_ℝ ∂μ) = l v

namespace Sublevels

variable {R} {w : LocalWeights n Ω V₀} {j₀ j : ι} {a : forms n Ω}
    {error : V →L[ℝ] V →L[ℝ] ℝ} {P : SteinPotential n U}
    {rhs : Lp ℝ 2 μ} {d : testsIn (H n) U →ₗ[ℝ] V} {u : V}
    (q : Sublevels μ R w j₀ j a error P rhs d u)

private def Valid (r : Space μ n) (K : Set X) (l : V →L[ℝ] ℝ) : Prop :=
  IsCompact K ∧ K ⊆ U ∧ (∫ x, ⟪R.extend a x,r x⟫_ℝ ∂μ) = l u ∧
  ∀ k v hv, K ⊆ P.sublevel k → ⟪q.A k v hv,r⟫_ℝ = l v

omit [T2Space X] in
/-- Test the exterior part of the weak limit against itself. This also
handles the distinguished partition weight, which is one off Ω. -/
private theorem outside (hU : U = (Ω : Set X) ∩ V₀ j) (z : Space μ n)
    (hz : ∀ r K l, q.Valid r K l → ⟪z,r⟫_ℝ = ∫ x, ⟪R.extend a x,r x⟫_ℝ ∂μ) :
    ∀ᵐ x ∂μ, x ∉ Ω → z x = 0 := by
  have hm := (Lp.memLp z).indicator Ω.isOpen.measurableSet.compl.nullMeasurableSet
  let r := hm.toLp _
  have hr : ⇑r =ᵐ[μ] (Ω : Set X)ᶜ.indicator (⇑z) := hm.coeFn_toLp
  have hzero (b : X → Fiber n) (hb : ∀ᵐ x ∂μ, x ∉ Ω → b x = 0) :
      (∫ x, ⟪b x,r x⟫_ℝ ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hr,hb] with x hx hy
    rw [hx]
    by_cases h : x ∈ (Ω : Set X)
    · simp [h]
    · simp [hy h]
  have ha := hzero (R.extend a) (Eventually.of_forall fun x hx => by
    rw [Reader.extend,dite_eq_right hx])
  have hv : q.Valid r ∅ 0 := by
    refine ⟨isCompact_empty,empty_subset _,ha,?_⟩
    intro k v hv _
    rw [L2.inner_def]
    apply hzero
    filter_upwards [(q.smooth k v hv).1] with x hx
    exact fun h => hx (fun hh => h (show x ∈ (Ω : Set X) ∩ V₀ j from hU ▸ hh.1).1)
  have he : ⟪r,r⟫_ℝ = ⟪z,r⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr] with x hx
    by_cases h : x ∈ (Ω : Set X) <;> simp [hx,h]
  have hr0 : r = 0 := inner_self_eq_zero.mp (he.trans ((hz r ∅ 0 hv).trans ha))
  rw [hr0] at hr
  filter_upwards [hr,Lp.coeFn_zero (Fiber n) 2 μ] with x hx hy
  intro h
  rw [hy,indicator_of_mem (show x ∈ (Ω : Set X)ᶜ from h)] at hx
  exact hx.symm

include q in
/-- Recover the test system and the distributional identification required
by the weak compactness argument in Lemma 2.3. -/
theorem toSteinData (hR : R.regular (μ.comap (Subtype.val : Ω → X)))
    (hU : U = (Ω : Set X) ∩ V₀ j) :
    Nonempty (SteinData μ n V (trace μ n) (weight μ w j₀ j) (w.weight μ j₀ j)
      ((localWeight μ w j₀ j).comp (partition μ w j₀).into)
      (localWeight μ w j₀ j (R.field μ a)) error U P rhs d u) := by
  classical
  let S : Set (Space μ n) := {r | ∃ K l, q.Valid r K l}
  have choice (r : Space μ n) : ∃ K l, r ∈ S → q.Valid r K l := by
    by_cases hr : r ∈ S
    · obtain ⟨K,l,h⟩ := hr
      exact ⟨K,l,fun _ => h⟩
    · exact ⟨∅,0,fun h => (hr h).elim⟩
  choose K l hl using choice
  refine ⟨⟨S,K,fun r hr => ⟨(hl r hr).1,(hl r hr).2.1⟩,l,?_,?_⟩⟩
  · intro z hz
    have Htest (r) (hr : r ∈ S) :
        ⟪z,r⟫_ℝ = ∫ x, ⟪R.extend a x,r x⟫_ℝ ∂μ :=
      (hz r hr).trans (hl r hr).2.2.1.symm
    apply R.identify w j₀ j hR a z (q.outside hU z (fun r K l h => Htest r ⟨K,l,h⟩))
    intro W hw hi hc g hg hk hs c
    obtain ⟨p,hp,hv⟩ := q.test W hw hi hc g hg hk hs c
    have hm : MemLp (fun x => g x • c) 2 μ :=
      (hg.continuous.smul continuous_const).memLp_of_hasCompactSupport
        (hk.smul_right (f' := fun _ => c))
    let r := hm.toLp _
    have he (b : X → Fiber n) :
        (∫ x, ⟪b x,r x⟫_ℝ ∂μ) = ∫ x, ⟪b x,g x • c⟫_ℝ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with x hx
      exact congrArg (fun y => ⟪b x,y⟫_ℝ) hx
    have hr : r ∈ S := by
      refine ⟨tsupport g,p,hk,?_,(he _).trans hp,?_⟩
      · rw [hU]
        exact fun _ hx => ⟨(hi (hs hx)).1,w.supported j (subset_tsupport _ (hi (hs hx)).2)⟩
      · intro k v hv' h
        rw [L2.inner_def,he]
        exact hv k v hv' h
    have h := Htest r hr
    rwa [L2.inner_def,he,he] at h
  · intro k v hv
    exact ⟨q.A k v hv,(q.smooth k v hv).2.1,(q.smooth k v hv).2.2,
      fun r hr hk => (hl r hr).2.2.2 k v hv hk⟩

end Sublevels
end Levels
end DivisorNeighborhoods.Trace.Tensor
