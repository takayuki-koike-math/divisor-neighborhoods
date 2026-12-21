module

public import Bridges.Normalized.AfterTheorem12
public import Bridges.ProofV7Puncture

/-!
# The consequence of Theorem 1.2 (3)

On the punctured open surface use the holomorphic disc test, with the
subharmonicity predicate of ANNS I.9. Extend the real function by the
value `⊤` on the curve and apply the bound in (3).
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Kahler
open scoped Topology Classical Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {C V : Set X}

/-- The extension in the paragraph following Theorem 1.2.
Only its restriction to the given neighborhood is used. -/
def extendTop (C : Set X) (f : X → ℝ) (x : X) : WithTop ℝ :=
  if x ∈ C then ⊤ else ↑(f x)

/-- Divergence through the complement gives continuity on the curve. -/
theorem continuousOn_extendTop (hC : IsClosed C) (ho : IsOpen V)
    {f : X → ℝ} (hf : ContinuousOn f (V \ C)) (ht : Tendsto f (punctured C) atTop) :
    ContinuousOn (extendTop C f) V := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  by_cases h : x ∈ C
  · rw [ContinuousAt,show extendTop C f x = ⊤ by simp [extendTop,h]]
    apply (WithTop.tendsto_nhds_top_iff _).mpr
    intro b
    have hb := eventually_inf_principal.mp (ht.eventually (eventually_gt_atTop b))
    filter_upwards [mem_nhdsSet_iff_forall.mp hb x h] with y hy
    by_cases h' : y ∈ C
    · simpa only [extendTop,ite_eq_left h'] using WithTop.coe_lt_top b
    · simpa only [extendTop,ite_eq_right h',WithTop.coe_lt_coe] using hy h'
  · have hn := (ho.sdiff hC).mem_nhds (show x ∈ V \ C from ⟨hx,h⟩)
    apply (WithTop.continuous_coe.continuousAt.comp (hf.continuousAt hn)).congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    exact ite_eq_right hy.2

/-- Apply (3) to that extension, using the same finite-valued disc
tests as in the proof of (3). -/
theorem BoundedPSH.not_tendsto (k : A.Pure 2) {ρ : X → ℝ}
    (hb : BoundedPSH ρ (pshRestriction k))
    (hC : IsClosed {x | ρ x = 0}) (hne : {x | ρ x = 0}.Nonempty)
    (ho : IsOpen V) (hi : {x | ρ x = 0} ⊆ V) {f : X → ℝ}
    (hc : ContinuousOn f (V \ {x | ρ x = 0}))
    (hp : Lecture.Plurisubharmonic k f (V \ {x | ρ x = 0})) :
    ¬ Tendsto f (punctured {x | ρ x = 0}) atTop := by
  intro ht
  obtain ⟨x,hx⟩ := hne
  apply hb.ne_top ho hi (continuousOn_extendTop hC ho hc ht)
    ⟨f,hp,fun y hy => ite_eq_right hy.2⟩ hx
  exact ite_eq_left hx

/-- Transfer the disc test from the open submanifold. The map `r`
just supplies arbitrary values outside `P`. On the image of the disc
it acts as the inverse of the inclusion. -/
private theorem psh_on_open (k : A.Pure 2) (P : TopologicalSpace.Opens X)
    (r : X → P) (hr : Function.LeftInverse r Subtype.val) {f : P → ℝ}
    (hp : Lecture.Plurisubharmonic (Atlas.open_pure k P) f univ) :
    Lecture.Plurisubharmonic k (f ∘ r) (P : Set X) := by
  let := k.charted
  let q := Atlas.open_pure k P
  let := q.charted
  intro D ho γ hg hv
  have he (z : ℂ) (hz : z ∈ D) : (r (γ z)).val = γ z :=
    congrArg Subtype.val (hr ⟨γ z,hv hz⟩)
  have hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ,H 2) (r ∘ γ) D := by
    intro z hz
    have h := hg.mdifferentiableAt (ho.mem_nhds hz)
    apply MDifferentiableAt.mdifferentiableWithinAt
    rw [mdifferentiableAt_iff] at h ⊢
    constructor
    · apply P.isOpenEmbedding'.isInducing.continuousAt_iff.mpr
      exact h.1.congr_of_eventuallyEq (ho.eventually_mem hz |>.mono he)
    · have hd := h.2
      simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,modelWithCornersSelf_coe,
        range_id,differentiableWithinAt_univ] at hd ⊢
      apply hd.congr_of_eventuallyEq
      filter_upwards [ho.eventually_mem hz] with y hy
      change q.coord (r (γ z)) (r (γ y)) = k.coord (γ z) (γ y)
      rw [Lecture.open_coord k,he z hz,he y hy]
  exact hp ho (r ∘ γ) hh (mapsTo_univ _ _)

/-- The sequence convention in the paper. A sequence in the punctured
open set approaches the curve if it is eventually in each neighborhood
of the curve. -/
def DivergesAlong (C : Set X) {P : TopologicalSpace.Opens X} (f : P → ℝ) : Prop :=
  ∀ u : ℕ → P, Tendsto (Subtype.val ∘ u) atTop (𝓝ˢ C) → Tendsto (f ∘ u) atTop atTop

/-- Check the sequence criterion at each point of the curve, where the
first countability of the surface applies. -/
theorem divergesAlong_iff [FirstCountableTopology X] {P : TopologicalSpace.Opens X}
    {f : P → ℝ} :
    DivergesAlong C f ↔ Tendsto f (comap (Subtype.val : P → X) (𝓝ˢ C)) atTop := by
  constructor
  · intro h
    have he : 𝓝ˢ C = ⨆ x ∈ C, 𝓝 x := by
      ext s
      simp [mem_nhdsSet_iff_forall]
    rw [he]
    simp only [comap_iSup,tendsto_iSup]
    intro x hx
    apply tendsto_of_seq_tendsto
    intro u hu
    exact h u ((tendsto_comap_iff.mp hu).mono_right (nhds_le_nhdsSet hx))
  · intro h u hu
    exact h.comp (tendsto_comap_iff.mpr hu)

/-- The real function is defined only on the punctured neighborhood.
Approach the curve there by pulling back its neighborhood filter,
as in the growth statement of Theorem 1.3. -/
def NoDivergentPSH (k : A.Pure 2) (C : Set X) (hC : IsClosed C) : Prop :=
  ∀ (V : Set X) (ho : IsOpen V), C ⊆ V →
    let P : TopologicalSpace.Opens X := ⟨V \ C,ho.sdiff hC⟩
    ¬ ∃ f : P → ℝ, Continuous f ∧
      Lecture.Plurisubharmonic (Atlas.open_pure k P) f univ ∧
      DivergesAlong C f

/-- Apply the exclusion to a function on the punctured open surface.
The auxiliary real function has no regularity requirement on the curve. -/
theorem BoundedPSH.no_divergent_psh [T2Space X] [FirstCountableTopology X]
    [ConnectedSpace X] [NoncompactSpace X]
    (k : A.Pure 2) {ρ : X → ℝ} (hb : BoundedPSH ρ (pshRestriction k))
    (hk : IsCompact {x | ρ x = 0}) (hne : {x | ρ x = 0}.Nonempty) :
    NoDivergentPSH k {x | ρ x = 0} hk.isClosed := by
  intro V ho hi P
  rintro ⟨f,hf,hp,ht⟩
  let C := {x | ρ x = 0}
  have hne' : (V \ C).Nonempty := by
    apply sdiff_nonempty.mpr
    intro hs
    have hc : IsOpen C := (Subset.antisymm hs hi) ▸ ho
    exact hk.ne_univ (IsClopen.eq_univ ⟨hk.isClosed,hc⟩ hne)
  let : Nonempty P := hne'.to_subtype
  let p := (Subtype.val : P → X)
  let r := Function.invFun p
  have hr : Function.LeftInverse r p := Function.leftInverse_invFun Subtype.val_injective
  have he : (f ∘ r) ∘ p = f := funext fun x => congrArg f (hr x)
  have hc : ContinuousOn (f ∘ r) (P : Set X) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous ((f ∘ r) ∘ p)
    rwa [he]
  apply hb.not_tendsto k hk.isClosed hne ho hi hc (psh_on_open k P r hr hp)
  have hm : map p (comap p (𝓝ˢ C)) = punctured C := VersionSeven.map_approach hk.isClosed ho hi
  rw [← hm,tendsto_map'_iff,he]
  exact divergesAlong_iff.mp ht

/-- The final sentence after (3) concerns levels of functions with
the same divergence condition. Levels are taken in the punctured set
and then included in the ambient surface. -/
theorem NoDivergentPSH.no_boundary_level {k : A.Pure 2} {ρ : X → ℝ}
    {hC : IsClosed {x | ρ x = 0}} (h : NoDivergentPSH k {x | ρ x = 0} hC)
    (ho : IsOpen V) (hi : {x | ρ x = 0} ⊆ V) :
    letI := k.charted
    let C := {x | ρ x = 0}
    let P : TopologicalSpace.Opens X := ⟨V \ C,ho.sdiff hC⟩
    ¬ ∃ (U : Set X) (f : P → ℝ) (t : ℝ), Candidate ρ StrongBoundary U ∧
      Continuous f ∧ Lecture.Plurisubharmonic (Atlas.open_pure k P) f univ ∧
      DivergesAlong C f ∧ frontier U = Subtype.val '' (f ⁻¹' {t}) := by
  let := k.charted
  intro C P
  rintro ⟨_,f,_,_,hc,hp,ht,_⟩
  exact h V ho hi ⟨f,hc,hp,ht⟩

namespace Family.Tubes
open Projection ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped ENat
attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

/-- Theorem 1.2, both neighborhood conclusions, and nonexistence of a
continuous plurisubharmonic function diverging along the very same curve. -/
theorem theorem_1_2_with_consequences :
    ∃ z : Circle, ∃ A : Atlas (Fiber z), ∃ k : A.Pure 2,
      A.Regular charts.atlas (inclusion.total z) ∧
      Immersive k charts.pure (inclusion.total z) ∧
      SquareRetraction A (tubes.curve z) ∧
      ConnectedSpace (Fiber z) ∧ NoncompactSpace (Fiber z) ∧
      letI := k.charted
      letI := k.complex ∞
      let C := tubes.curve z
      SquareCurve C ∧ Smooth C ∧ NormalChernZero z ∧
      NormalLineDegreeZero z A ∧ NormalDegreeZero z ∧ ANNSGamma C ∧
      InfiniteType C ∧ ¬ FlatNeighborhood C ∧
      ¬ RootParameter z ∧ ¬ TorsionNormal z ∧ ¬ Linearizable z ∧
      HasBasis (tubes.radial z) StrongBoundary ∧
      BoundedPSH (tubes.radial z) (pshRestriction k) ∧
      NeighborhoodConclusion C ∧
      NoDivergentPSH k C (tubes.square z).geometry.1.isClosed := by
  obtain ⟨z,A,k,hw,hi,hr,hco,hno,h⟩ := theorem_1_2_with_neighborhood
  let := k.charted
  let := k.complex ∞
  let : ConnectedSpace (Fiber z) := hco
  let : NoncompactSpace (Fiber z) := hno
  let : SecondCountableTopology (Fiber z) :=
    (inclusion.embedding.comp (tubes.embedding z)).secondCountableTopology
  obtain ⟨hs,hsm,hN,hd,hd',hγ,hu,hβ,hz,ht,hl,hb,hp,hw'⟩ := h
  exact ⟨z,A,k,hw,hi,hr,hco,hno,hs,hsm,hN,hd,hd',hγ,hu,hβ,hz,ht,hl,hb,hp,hw',
    hp.no_divergent_psh k hs.geometry.1 hs.geometry.2.nonempty⟩

end Family.Tubes
end DivisorNeighborhoods.Gamma
