module

public import Bridges.EdgeOpenJet

/-!
# The Cartier bundle on an open neighborhood

Use the inclusion for the pullback. The analytic set and the metric
are specified on X, while the volume and the background live on O.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture.WeilFrames
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic FlatNear onDivisor FlatOnSupport)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}


open ANNS.HermitianMetric Bundle
open scoped Bundle Native
variable (O : TopologicalSpace.Opens X)

abbrev openMap {X : Type} [TopologicalSpace X] (O : TopologicalSpace.Opens X) : C(↥O,X) :=
  ContinuousMap.subtypeVal (O : Set X)

abbrev canonicalOn (x : O) : (openMap O *ᵖ (line A D).V) x :=
  Native.pullSection (openMap O) (canonicalAt A hd) x

theorem zero_on :
    Shrink.inside O (supportOf A D) = {x | canonicalOn hd O x = 0} :=
  Set.ext fun x => (canonical_zero A hd x.val).symm

theorem continuous_on :
    Continuous (fun x : O => (⟨x,canonicalOn hd O x⟩ :
      TotalSpace (H 1) (openMap O *ᵖ (line A D).V))) :=
  Native.section_continuous (openMap O) (canonical_continuous A hd)

abbrev metricOn (m : (line A D).data.Metric) :
    letI := Native.group (line A D).data
    letI := Native.normed (line A D).data
    ContinuousMetric (H 1) (openMap O *ᵖ (line A D).V) :=
  letI := Native.group (line A D).data
  letI := Native.normed (line A D).data
  Native.metric (openMap O) (fiberMetric m)

theorem potential_on (m : (line A D).data.Metric) :
    letI := Native.group (line A D).data
    letI := Native.normed (line A D).data
    potential (metricOn O m) (canonicalOn hd O) = logNorm hd m ∘ Subtype.val := rfl

theorem regular_on (m : (line A D).data.Metric) (x : O)
    (hx : x ∉ Shrink.inside O (supportOf A D)) :
    letI := (Atlas.open_pure h O).charted
    SmoothAt (H n) (logNorm hd m ∘ Subtype.val) x :=
  (Native.open_jet h (logNorm hd m) x).1.mpr (weight_regular h m hd hx)

theorem bundle_on (A : ComplexGeometry.Atlas X) (D : Weil.Divisor A.object) :
    letI := Native.group (line A D).data
    letI := Native.normed (line A D).data
    ∃ b : FiberBundle (H 1) (openMap O *ᵖ (line A D).V),
      letI := b; VectorBundle ℂ (H 1) (openMap O *ᵖ (line A D).V) := by
  let := Native.group (line A D).data
  let := Native.normed (line A D).data
  obtain ⟨b,hb⟩ := Native.bundle (line A D).data
  exact ⟨FiberBundle.pullback (openMap O), VectorBundle.pullback ℂ (openMap O)⟩

end DivisorNeighborhoods.Lecture.WeilFrames
