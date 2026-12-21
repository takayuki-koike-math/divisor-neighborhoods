module

public import Bridges.Normalized.Theorem12
public import Bridges.AfterTheorem11

/-!
# The elliptic curve inside a smaller open surface in §3

Use the preferred surface charts restricted to the smaller open set.
The projection and the section remain holomorphic, with the same
left inverse. In particular the curve has its induced complex atlas.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Filter Set Projection
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4500

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {C : Set X}

theorem SquareRetraction.submanifold (hr : SquareRetraction A C) :
    ∃ hs : IsSubmanifold A C, hs.atlas.Pure 1 := by
  obtain ⟨_,s,_,hs,_,rfl⟩ := hr
  let e := hs.biholo.symm
  exact ⟨hs.image,fun y => (e.dim_eq y).trans (square_pure (e.e y))⟩

theorem SquareRetraction.onOpen [T2Space X] (p : A.Pure 2) (hr : SquareRetraction A C)
    (V : TopologicalSpace.Opens X) (hV : C ⊆ V) :
    letI := p.charted
    letI := p.complex ∞
    SquareRetraction (Trace.OnOpen.complexAtlas 2 V) (Subtype.val ⁻¹' C : Set V) := by
  let := p.charted
  let := p.complex ∞
  let B := Trace.OnOpen.complexAtlas 2 V
  let q := Trace.OnOpen.pure 2 V
  have hj : B.Regular A (Subtype.val : V → X) := by
    intro x
    apply (Atlas.coordinates (q.admitted x) (p.admitted x.val) (q.mem x) (p.mem x.val)).mpr
    refine ⟨continuousAt_subtypeVal,?_⟩
    let c := chartAt (H 2) x
    change AnalyticAt ℂ (chartAt (H 2) x.val ∘ Subtype.val ∘ c.symm) (c x)
    apply analyticAt_id.congr
    filter_upwards [c.open_target.eventually_mem (c.map_source (mem_chart_source _ x))] with z hz
    exact (c.right_inv hz).symm
  obtain ⟨r,s,hr,hs,hleft,rfl⟩ := hr
  let s' : Square → V := fun x => ⟨s x,hV (mem_range_self x)⟩
  have hr' : B.Regular squareAtlas (r ∘ (Subtype.val : V → X)) :=
    fun x => (hr x.val).comp (hj x)
  have hs' : squareAtlas.Regular B s' := by
    intro x
    have h := (Atlas.regularAt_iff (p.admitted (s x)) (p.mem (s x))).mp
      (hs.toEmbedding.immersion.regular x)
    apply (Atlas.regularAt_iff (q.admitted (s' x)) (q.mem (s' x))).mpr
    have ht : Continuous s' := hs.toEmbedding.embedding.continuous.subtype_mk _
    exact ⟨ht.continuousAt, h.2⟩
  have hl : Function.LeftInverse (r ∘ (Subtype.val : V → X)) s' := hleft
  refine ⟨_,s',hr',SmoothLocus.section_embedding hs' hr' hl,hl,?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact mem_range_self x
  · rintro ⟨x,hx⟩
    exact ⟨x,Subtype.ext hx⟩

end DivisorNeighborhoods.Gamma
