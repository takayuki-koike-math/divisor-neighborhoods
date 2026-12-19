module

public import Bridges.TraceTestIntegralV7

/-!
# Testing the weak limit with the trace and mixed form in Lemma 2.3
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

open Coefficients Forms
variable {n : ℕ}

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {Ω : TopologicalSpace.Opens X}
    [ChartedSpace (H n) Ω] [IsManifold 𝓘(ℂ,H n) ∞ Ω]
    {κ : Kahler.Form (H n) Ω} {R : Reader κ}
variable [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X]
    {ι : Type*} [Fintype ι] {V₀ : ι → Set X} {w : LocalWeights n Ω V₀} {j₀ j : ι}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {U : Set X}
    {error : V →L[ℝ] V →L[ℝ] ℝ} {P : SteinPotential n U}
    {rhs : Lp ℝ 2 μ} {d : testsIn (H n) U →ₗ[ℝ] V} {u : V}

/-- Finite sublevel tensors with smooth scalar representatives on the
sublevel. The map J recovers the function from its Dirichlet gradient. -/
structure Approximants (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (R : Reader κ)
    (w : LocalWeights n Ω V₀) (j₀ j : ι) (J : V →L[ℝ] Lp ℝ 2 μ)
    (error : V →L[ℝ] V →L[ℝ] ℝ) (P : SteinPotential n U)
    (rhs : Lp ℝ 2 μ) (d : testsIn (H n) U →ₗ[ℝ] V) where
  A : ∀ k (v : P.space d k), OnSublevel μ P rhs d k v → Space μ n
  smooth : ∀ k v hv,
    (∀ᵐ x ∂μ, x ∉ P.sublevel k → A k v hv x = 0) ∧
    ⇑(trace μ n (A k v hv)) =ᵐ[μ] (P.sublevel k).indicator rhs ∧
    Nonempty (SublevelStokes P k (square (trace μ n) (A k v hv))
      (‖w.weight μ j₀ j (trace μ n (A k v hv))‖ ^ 2 - ‖weight μ w j₀ j (A k v hv)‖ ^ 2)
      (error v v))
  represents : ∀ k v hv, ∃ (f : Ω → ℝ) (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f),
    Agrees R (Subtype.val ⁻¹' P.sublevel k) (A k v hv) (J v) f hf

namespace Approximants

variable {J : V →L[ℝ] Lp ℝ 2 μ} (q : Approximants μ R w j₀ j J error P rhs d)
    {f : Ω → ℝ} {hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f}

/-- Tests may be used as soon as their compact support lies inside Uₖ. -/
def Valid (a : X → Fiber n) (u : V) (r : Space μ n) (K : Set X) (l : V →L[ℝ] ℝ) : Prop :=
  IsCompact K ∧ K ⊆ U ∧ (∫ x, ⟪a x,r x⟫_ℝ ∂μ) = l u ∧
  ∀ k v hv, K ⊆ P.sublevel k → ⟪q.A k v hv,r⟫_ℝ = l v

def Paired (a : forms n Ω) (u : V) (z : Space μ n) : Prop :=
  ∀ r K l, q.Valid (U.indicator (R.extend a)) u r K l →
    ⟪z,r⟫_ℝ = ∫ x, ⟪U.indicator (R.extend a) x,r x⟫_ℝ ∂μ

variable [SigmaCompactSpace Ω] [IsFiniteMeasure (μ.comap (Subtype.val : Ω → X))]

theorem detect (hn : 2 ≤ n)
    (hu : Agrees R (Subtype.val ⁻¹' U) (R.extend (hess f hf)) (J u) f hf)
    (z : Space μ n) (hz : q.Paired (hess f hf) u z)
    {p : Ω → Fiber n} (hp : TestDirection R (μ.comap (Subtype.val : Ω → X)) p) :
    ∀ᵐ y : Ω ∂μ.comap (Subtype.val : Ω → X), y.val ∈ U →
      ⟪z y.val - R.extend (hess f hf) y.val,p y⟫_ℝ = 0 := by
  have ho : IsOpen (Subtype.val ⁻¹' U : Set Ω) := P.opened.preimage continuous_subtypeVal
  apply hp.detect hn (hess f hf) z ho
  intro g hg hk hs
  obtain ⟨r,l,hr,ht⟩ := hp.functional J g hg hk
  have ht' : q.Valid (U.indicator (R.extend (hess f hf))) u r (Subtype.val '' tsupport g) l := by
    refine ⟨hk.image continuous_subtypeVal,?_,ht _ u f hf ?_,?_⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact hs hy
    · filter_upwards [hu] with y hy
      intro h
      rw [indicator_of_mem (show y.val ∈ U from hs h)]
      exact hy (hs h)
    · intro k v hv hi
      obtain ⟨b,hb,he⟩ := q.represents k v hv
      rw [L2.inner_def]
      apply ht _ _ b hb
      filter_upwards [he] with y hy
      exact fun h => hy (hi ⟨y,h,rfl⟩)
  rw [← hr,← L2.inner_def,hz r _ l ht',hr]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ tsupport g
  · rw [indicator_of_mem (show y.val ∈ U from hs h)]
  · simp [image_eq_zero_of_notMem_tsupport h]

variable {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) Ω]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ Ω]
    {I : Type} {c : I → OpenPartialHomeomorph Ω (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    (m : Kahler.Model C (id : Ω → Ω) (μ.comap (Subtype.val : Ω → X))
      κ.toBackground (LinearEquiv.refl ℂ (H n)))

include m in
theorem orthogonal (hn : 2 ≤ n)
    (hu : Agrees R (Subtype.val ⁻¹' U) (R.extend (hess f hf)) (J u) f hf)
    (z : Space μ n) (hz : q.Paired (hess f hf) u z)
    (b : Ω → ℝ) (hb : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ b) :
    ∀ᵐ y : Ω ∂μ.comap (Subtype.val : Ω → X), y.val ∈ U →
      ⟪R.value (hess b hb) y,z y.val - R.extend (hess f hf) y.val⟫_ℝ = 0 := by
  filter_upwards [q.detect hn hu z hz (trace_test R m hn),
    q.detect hn hu z hz (mixed_test R m hn b hb)] with y ht hm
  intro hy
  specialize ht hy
  specialize hm hy
  rw [traceDirection,real_inner_smul_right,unitTrace_inner,mul_eq_zero] at ht
  rw [mixedDirection_inner,ht.resolve_left (by positivity),zero_mul,zero_sub,mul_eq_zero] at hm
  exact neg_eq_zero.mp (hm.resolve_left (by positivity))

include m in
/-- Here f denotes the cutoff product. Test on all of U. The difference
between the weak limit and the zero extension of ddᶜ f is orthogonal to
that extension, so it is bounded in norm by the weak limit. It is therefore
an admissible L² test itself. No L² hypothesis on ddᶜ f is needed. -/
theorem identify (hn : 2 ≤ n) (hi : U ⊆ Ω)
    (hu : Agrees R (Subtype.val ⁻¹' U) (R.extend (hess f hf)) (J u) f hf)
    (z : Space μ n) (hz : q.Paired (hess f hf) u z) :
    ⇑z =ᵐ[μ] U.indicator (R.extend (hess f hf)) := by
  let a := U.indicator (R.extend (hess f hf))
  let e := fun x => z x - a x
  have ha : ∀ᵐ x ∂μ, ⟪a x,e x⟫_ℝ = 0 := by
    have h : ∀ᵐ x ∂μ, x ∈ (Ω : Set X) → ⟪a x,e x⟫_ℝ = 0 := by
      rw [← ae_restrict_iff' Ω.isOpen.measurableSet,ae_restrict_iff_subtype Ω.isOpen.measurableSet]
      filter_upwards [q.orthogonal m hn hu z hz f hf] with y hy
      by_cases h : y.val ∈ U
      · dsimp only [e,a]
        rw [indicator_of_mem h]
        nth_rw 1 [show R.extend (hess f hf) y.val = R.value (hess f hf) y from
          dite_eq_left y.property]
        exact hy h
      · simp [a,h]
    filter_upwards [h] with x hx
    by_cases hU : x ∈ U
    · exact hx (hi hU)
    · simp [a,hU]
  have he : ∀ᵐ x ∂μ, ⟪z x,e x⟫_ℝ = ⟪e x,e x⟫_ℝ := by
    filter_upwards [ha] with x hx
    nth_rw 2 [show e x = z x - a x from rfl]
    rw [inner_sub_left,hx,sub_zero]
  have hm : MemLp e 2 μ := by
    apply (Lp.memLp z).mono
      ((Lp.memLp z).aestronglyMeasurable.sub
        ((R.extend_measurable (hess f hf)).aestronglyMeasurable.indicator P.opened.measurableSet))
    filter_upwards [he] with x hx
    have h := real_inner_le_norm (z x) (e x)
    rw [hx,real_inner_self_eq_norm_sq,sq] at h
    change ‖e x‖ ≤ ‖z x‖
    rcases (norm_nonneg (e x)).eq_or_lt with h0|h0
    · rw [← h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right h h0
  let r := hm.toLp _
  have hr : ⇑r =ᵐ[μ] e := hm.coeFn_toLp
  have hzero : (∫ x, ⟪a x,r x⟫_ℝ ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ha,hr] with x hx hx'
    rw [hx',hx]
    rfl
  have hvalid : q.Valid a u r ∅ 0 := by
    refine ⟨isCompact_empty,empty_subset _,hzero,?_⟩
    intro k v hv _
    obtain ⟨b,hb,hrep⟩ := q.represents k v hv
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    have h : ∀ᵐ x ∂μ, x ∈ (Ω : Set X) → x ∈ P.sublevel k → ⟪q.A k v hv x,e x⟫_ℝ = 0 := by
      rw [← ae_restrict_iff' Ω.isOpen.measurableSet,ae_restrict_iff_subtype Ω.isOpen.measurableSet]
      filter_upwards [q.orthogonal m hn hu z hz b hb,hrep] with y hy hky
      intro h
      rw [(hky h).1]
      dsimp only [e,a]
      rw [indicator_of_mem h.1]
      exact hy h.1
    filter_upwards [h,hr,(q.smooth k v hv).1] with x hx hr' h0
    rw [hr']
    by_cases h : x ∈ P.sublevel k
    · exact hx (hi h.1) h
    · simp [h0 h]
  have hz0 : ⟪r,r⟫_ℝ = 0 := by
    refine Eq.trans ?_ ((hz r ∅ 0 hvalid).trans hzero)
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr,he] with x hx hy
    rw [hx,hy]
  rw [inner_self_eq_zero.mp hz0] at hr
  filter_upwards [hr,Lp.coeFn_zero (Fiber n) 2 μ] with x hx h0
  exact sub_eq_zero.mp (hx.symm.trans h0)

include q m in
/-- Recover the test system and the distributional identification required
by the weak compactness argument in Lemma 2.3. -/
theorem steinData (hn : 2 ≤ n) (hU : U = (Ω : Set X) ∩ V₀ j)
    (hu : Agrees R (Subtype.val ⁻¹' U) (R.extend (hess f hf)) (J u) f hf)
    {g : Ω → ℝ} (hg : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g)
    (he : ∀ y : Ω, w.φ j y.val ≠ 0 → R.value (hess f hf) y = R.value (hess g hg) y) :
    Nonempty (SteinData μ n V (trace μ n) (weight μ w j₀ j) (w.weight μ j₀ j)
      ((localWeight μ w j₀ j).comp (partition μ w j₀).into)
      (localWeight μ w j₀ j (R.field μ (hess g hg))) error U P rhs d u) := by
  classical
  let a := U.indicator (R.extend (hess f hf))
  let S : Set (Space μ n) := {r | ∃ K l, q.Valid a u r K l}
  have choice (r : Space μ n) : ∃ K l, r ∈ S → q.Valid a u r K l := by
    by_cases hr : r ∈ S
    · obtain ⟨K,l,h⟩ := hr
      exact ⟨K,l,fun _ => h⟩
    · exact ⟨∅,0,fun h => (hr h).elim⟩
  choose K l hl using choice
  refine ⟨⟨S,K,fun r hr => ⟨(hl r hr).1,(hl r hr).2.1⟩,l,?_,?_⟩⟩
  · intro z hz
    have Htest (r) (hr : r ∈ S) :
        ⟪z,r⟫_ℝ = ∫ x, ⟪a x,r x⟫_ℝ ∂μ :=
      (hz r hr).trans (hl r hr).2.2.1.symm
    have hi : U ⊆ Ω := hU ▸ inter_subset_left
    have hlim := q.identify m hn hi hu z (fun r K l h => Htest r ⟨K,l,h⟩)
    change localWeight μ w j₀ j z.val = localWeight μ w j₀ j (R.field μ (hess g hg))
    apply AEEqFun.ext
    filter_upwards [localWeight_ae μ w j₀ j z.val,
      localWeight_ae μ w j₀ j (R.field μ (hess g hg)),R.field_ae μ (hess g hg),hlim]
      with x hx hy hg' hl'
    rw [hx,hy,hg',hl']
    by_cases hΩ : x ∈ Ω
    · by_cases hφ : w.φ j x = 0
      · simp [w.root_on j₀ j hΩ,hφ]
      · have hxU : x ∈ U := hU ▸ ⟨hΩ,w.supported j (subset_tsupport _ hφ)⟩
        rw [indicator_of_mem hxU,Reader.extend,Reader.extend,dite_eq_left hΩ,dite_eq_left hΩ,
          he ⟨x,hΩ⟩ hφ]
    · rw [indicator_of_notMem (show x ∉ U from fun h => hΩ (hi h)),
        Reader.extend,dite_eq_right hΩ]
  · intro k v hv
    exact ⟨q.A k v hv,(q.smooth k v hv).2.1,(q.smooth k v hv).2.2,
      fun r hr hk => (hl r hr).2.2.2 k v hv hk⟩

end Approximants
end DivisorNeighborhoods.Trace.Tensor
