module

public import Bridges.TraceChernExact
public import Bridges.TraceResolutionProofV7

/-!
# The vanishing of q without a pseudoconvex neighborhood

Use an auxiliary relatively compact open set containing the support.
There the direct ANNS formula gives the divisor integral on compact
tests. Extension by cutoff gives the closed current on X, so that the
curvature primitive near the support suffices to evaluate q.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter Kahler
open scoped Topology InnerProductSpace Manifold ContDiff NNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 6000

open MeasureTheory ANNS.ChapterIII ComplexTangent ComplexGeometry
open Hypersurface Defining Atlas.Pure LeviLeaf Exterior AnalyticGeometry

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (p : A.Pure n) (D : Weil.Divisor A.object)

/-- The ambient pairing vanishes for every reference metric. The
integration data, restriction of the Kähler background and closedness
of the current are part of the conclusion. -/
def AmbientQZero (hn : 2 ≤ n) (hdD : Weil.Effective D) :
    letI := p.charted
    letI := p.complex ∞
    ∀ {kX : Kahler.Background (H n) X}, kX.IsKahler → Prop := by
  let := p.charted
  let := p.complex ∞
  let : LocallyCompactSpace X := A.locallyCompact
  let : SigmaCompactSpace X := inferInstance
  intro kX hkX
  exact
    let W := Lecture.WeilFrames.choose A hdD
    let Lₓ := W.frames.bundle p
    let Y := Lecture.supportOf A D
    let coverX := W.cover
    let eX := W.frames.equations p
    ∃ Ω : TopologicalSpace.Opens X, Y ⊆ Ω ∧ IsCompact (closure (Ω : Set X)) ∧
    ∃ hne : Nonempty Ω,
    letI : Nonempty X := hne.map Subtype.val
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    let hd : 2 * Fintype.card (Fin n) = 2*n-1+1 := by rw [Fintype.card_fin]; omega
    let G := (Ambient.realize hkX hd).some
    letI := G.charts
    letI := G.smooth
    let μ := G.μ
    letI := G.finite
    let mX := G.domain.model (b := LinearEquiv.refl ℂ (H n)) G.cover continuous_id hkX hd G.volume
    let hΩ := OnOpen.pure n Ω
    letI := hΩ.charted
    letI := hΩ.complex ∞
    letI : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
    letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
    letI : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
    let ν := μ.comap (Subtype.val : Ω → X)
    let C := OnOpen.oriented hne G.cover
    let e := OnOpen.restrictEquations Ω eX
    ∃ κ : Kahler.Form (H n) Ω, Tensor.Restriction kX κ ∧
    (OnOpen.restrict_domain hne G.domain).HasVolume C κ.toBackground ν ∧
    ∃ m : Kahler.Model C (id : Ω → Ω) ν κ.toBackground (LinearEquiv.refl ℂ (H n)),
    ∃ TD : m.B →+ ℝ, (∀ i, Nonempty (PL.IntegrationData m TD (PL.frame hΩ e i))) ∧
    ∃ TX : mX.B →+ ℝ, DivisorPush G.domain G.cover hkX hd G.volume hne m Y TD TX ∧
    (∀ (TD' : m.B →+ ℝ) (TX' : mX.B →+ ℝ),
      (∀ i, Nonempty (PL.IntegrationData m TD' (PL.frame hΩ e i))) →
      DivisorPush G.domain G.cover hkX hd G.volume hne m Y TD' TX' → TX = TX') ∧
    (∀ v, TX (mX.D.d v) = 0) ∧ Nonempty (Reference Lₓ) ∧
    ∀ h : Reference Lₓ, qOmega G.domain G.cover hkX hd G.volume coverX TX h = 0

/-- The smooth comparison to locally constant transitions implies
q = 0. Compactness supplies the auxiliary open set for integration.
No pseudoconvexity, boundary smoothness or resolution is used. -/
theorem ambient_q_zero (hn : 2 ≤ n) (hdD : Weil.Effective D)
    (hk : IsCompact (Lecture.supportOf A D)) (hy : IsConnected (Lecture.supportOf A D)) :
    letI := p.charted
    letI := p.complex ∞
    ∀ {kX : Kahler.Background (H n) X} (hkX : kX.IsKahler),
    SmoothFlatNear ((Lecture.WeilFrames.choose A hdD).frames.bundle p) (Lecture.supportOf A D) →
      AmbientQZero p D hn hdD hkX := by
  let := p.charted
  let := p.complex ∞
  let : LocallyCompactSpace X := A.locallyCompact
  let : SigmaCompactSpace X := inferInstance
  intro kX hkX s
  unfold AmbientQZero
  let W := Lecture.WeilFrames.choose A hdD
  let Lₓ := W.frames.bundle p
  let Y := Lecture.supportOf A D
  let coverX := W.cover
  let eX := W.frames.equations p
  obtain ⟨K₀,hK₀,hYK,_⟩ := exists_compact_between hk isOpen_univ (subset_univ Y)
  let Ω : TopologicalSpace.Opens X := ⟨interior K₀,isOpen_interior⟩
  have hi : Y ⊆ Ω := hYK
  have hkΩ : IsCompact (closure (Ω : Set X)) :=
    hK₀.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hK₀.isClosed)
  have hne : Nonempty Ω := nonempty_coe_sort.mpr (hy.nonempty.mono hi)
  refine ⟨Ω,hi,hkΩ,hne,?_⟩
  let : Nonempty X := hne.map Subtype.val
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  intro hd G
  let := G.charts
  let := G.smooth
  intro μ
  let := G.finite
  intro mX hΩ
  let := hΩ.charted
  let := hΩ.complex ∞
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  intro ν C e
  let : IsFiniteMeasure ν := finite_volume μ Ω hkΩ
  let N := OnOpen.restrict_domain hne G.domain
  obtain ⟨κ,hω,hv⟩ := OnOpen.restriction hne G.domain G.cover hkX G.volume
  let cover := OnOpen.restrictCover Ω coverX
  let b := LinearEquiv.refl ℂ (H n)
  let m := N.model (b := b) C continuous_id κ.isKahler hd hv
  have hk' := Shrink.compact hi hk
  obtain ⟨g,K,hK,_,hout⟩ := initial_metric cover e hk'
  obtain ⟨R₀,hR,hclosed⟩ :=
    N.realize_curvature (b := b) C continuous_id cover g κ.isKahler hd hv
  have hdim : 2 * n = 2*n-1+1 := by simpa only [Fintype.card_fin] using hd
  have htop (x : Ω) (v : Total (H n)) (hz : part (2*n) v = 0) : m.top x v = 0 := by
    rw [hdim] at hz
    let u := (N.frames C).pointBasis x
    change part (2*n-1+1) v u / part (2*n-1+1) (Kahler.vol (κ.toBackground.frame b x)) u = 0
    rw [hz]
    exact zero_div _
  obtain ⟨TD,hTD,pl⟩ := PL.divisor hΩ cover e g m N κ.isKahler hv R₀ hR hK
    (fun x hx => (hout x hx).1) (fun i => by
      let d : PL.MetricData (PL.frame hΩ e i) κ.toBackground ν :=
        ⟨PL.Patch.metricChart (PL.frame_compatible hΩ e i) κ.toBackground C N
          κ.isKahler hdim hv⟩
      obtain ⟨F⟩ := PL.MetricData.forms m N (fun v => ((N.frames C).pair C).d_spec v)
        (fun v => ((N.frames C).pair C).c_spec v) (PL.frame_compatible hΩ e i) d
      exact ⟨(F.testData htop).localData⟩)
  obtain ⟨t,_,ht⟩ := equation_2_8 cover e g m TD pl R₀ hR hK (fun x hx => (hout x hx).1)
  obtain ⟨TX,hpush⟩ := ambient_divisor G.domain G.cover hkX hd G.volume hne m
    coverX eX hk' (fun v => ⟨v,fun _ => rfl⟩) TD pl
  have hcl : ∀ v, TX (mX.D.d v) = 0 := by
    apply DivisorPush.closed G.domain G.cover hkX hd G.volume hne m hpush hk'
      (divisor_closed m TD t R₀ hclosed (fun x => ⟨_,hR x⟩) ht)
    exact fun v => ⟨OnOpen.restrictForm hne G.domain G.cover v,
      OnOpen.restrictForm_d hne G.domain G.cover v⟩
  refine ⟨κ,hω,hv,m,TD,hTD,TX,hpush,?_,hcl,Lₓ.exists_reference coverX,
    qOmega_zero_of_smoothFlatNear G.domain G.cover hkX hd G.volume hne m coverX hk s hpush hcl⟩
  intro TD' TX' hTD' hpush'
  ext v
  obtain ⟨w,hw,heq⟩ := hpush.test v
  exact (hpush.action v w hw heq).trans
    ((PL.unique_of_integration cover hTD hTD' w hw).trans (hpush'.action v w hw heq).symm)

end DivisorNeighborhoods.Trace
