module

public import Bridges.Normalized.FamilyWindow
public import Bridges.Normalized.FamilyGerm

/-!
# The total space of the suspension in §3

Use the same strip and transverse disc over the entire annulus. On a
slice the relation is precisely that of ANNS IV.7. For the topology
of the total space we need openness in all three variables.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600

open TopologicalSpace

theorem mem_window (s : annulus) (p : ℂ × ℂ) :
    (s,p) ∈ window ↔ p ∈ (data s).window := by
  unfold Data.window
  rw [source]
  exact Iff.rfl

theorem rel_iff (p q : Raw) :
    Rel p q ↔ p.1 = q.1 ∧ (data p.1).Related p.2 q.2 := by
  unfold Rel Crossing Data.Related
  rw [fiber,tau,Complex.I_im,← MarkedFiber.same_base 1]
  exact Iff.rfl

def relation : Setoid ↥window where
  r p q := Rel p.val q.val
  iseqv := by
    constructor
    · intro p
      exact (rel_iff _ _).mpr ⟨rfl,(data p.val.1).related_refl _⟩
    · intro p q h
      obtain ⟨e,k⟩ := (rel_iff _ _).mp h
      apply (rel_iff _ _).mpr
      exact ⟨e.symm,e ▸ (data p.val.1).related_symm k⟩
    · intro p q r h k
      obtain ⟨e,hp⟩ := (rel_iff _ _).mp h
      obtain ⟨d,hq⟩ := (rel_iff _ _).mp k
      have hr := (mem_window _ _).mp r.property
      rw [← d,← e] at hr
      rw [← e] at hq
      exact (rel_iff _ _).mpr ⟨e.trans d,(data p.val.1).related_trans
        ((mem_window _ _).mp p.property) hr hp hq⟩

def Total := Quotient relation

instance : TopologicalSpace Total := inferInstanceAs (TopologicalSpace (Quotient relation))

def proj : ↥window → Total := Quotient.mk relation

theorem proj_eq (p q : ↥window) : proj p = proj q ↔ Rel p.val q.val :=
  @Quotient.eq _ relation p q

theorem onto : Function.Surjective proj := Quotient.mk_surjective

theorem quotient : Topology.IsQuotientMap proj := isQuotientMap_quotient_mk' (s := relation)

theorem open_proj : IsOpenMap proj := by
  intro U hU
  apply quotient.isCoinducing.isOpen_preimage.mp
  have ho := saturation (Subtype.val '' U) (open_window.isOpenMap_subtypeVal U hU)
    (by rintro _ ⟨p,_,rfl⟩; exact p.property)
  convert ho.preimage (show Continuous (Subtype.val : ↥window → Raw) from continuous_subtypeVal) using 1
  ext p
  constructor
  · rintro ⟨q,hq,e⟩
    exact ⟨p.property,_,⟨q,hq,rfl⟩,(proj_eq _ _).mp e.symm⟩
  · rintro ⟨_,_,⟨q,hq,rfl⟩,h⟩
    exact ⟨q,hq,((proj_eq _ _).mpr h).symm⟩

instance : SecondCountableTopology Total :=
  TopologicalSpace.Quotient.secondCountableTopology (S := relation) open_proj

instance : SigmaCompactSpace Total := by
  let : LocallyCompactSpace ↥annulus := annulus.isOpen.locallyCompactSpace
  let : LocallyCompactSpace ↥window := open_window.locallyCompactSpace
  have h := isSigmaCompact_univ.image quotient.continuous
  rw [image_univ,onto.range_eq] at h
  exact isSigmaCompact_univ_iff.mp h

/-- Equality of parameters, equality on E, and the three closed
graphs for the transverse coordinates. -/
theorem closed_graph : IsClosed {x : ↥window × ↥window | Rel x.1.val x.2.val} := by
  let := square_discrete
  let : IsClosed (squareLattice : Set ℂ) := AddSubgroup.isClosed_of_discreteTopology
  have hs : Continuous (fun p : ↥window => p.val.1) := continuous_subtypeVal.fst
  have ha : Continuous (fun p : ↥window => squareProjection p.val.2.1) :=
    square_cover.continuous.comp continuous_subtypeVal.snd.fst
  have hi : Continuous (fun p : ↥window => p.val.2.1.im) :=
    Complex.continuous_im.comp continuous_subtypeVal.snd.fst
  have hu : Continuous (fun p : ↥window => p.val.2.2) := continuous_subtypeVal.snd.snd
  have hs' : Continuous (fun x : ↥window × ↥window => (x.1.val.1 : ℂ)) :=
    continuous_subtypeVal.comp (hs.comp continuous_fst)
  have hu' : Continuous (fun x : ↥window × ↥window => x.1.val.2.2) := hu.comp continuous_fst
  have hv' : Continuous (fun x : ↥window × ↥window => x.2.val.2.2) := hu.comp continuous_snd
  exact (isClosed_eq (hs.comp continuous_fst) (hs.comp continuous_snd)).inter
    ((isClosed_eq (ha.comp continuous_fst) (ha.comp continuous_snd)).inter
      (((isClosed_eq (hi.comp continuous_fst) (hi.comp continuous_snd)).inter
        (isClosed_eq hu' hv')).union
      (((isClosed_eq (hi.comp continuous_snd) ((hi.comp continuous_fst).add continuous_const)).inter
        (isClosed_eq hu' ((hs'.mul hv').add (hv'.pow 2)))).union
      ((isClosed_eq (hi.comp continuous_fst) ((hi.comp continuous_snd).add continuous_const)).inter
        (isClosed_eq hv' ((hs'.mul hu').add (hu'.pow 2)))))))

instance : T2Space Total := by
  apply t2_iff_isClosed_diagonal.mpr
  have h := (open_proj.prodMap open_proj).isQuotientMap
    (quotient.continuous.prodMap quotient.continuous) (onto.prodMap onto)
  apply h.isCoinducing.isClosed_preimage.mp
  have he : Prod.map proj proj ⁻¹' diagonal Total =
      {x : ↥window × ↥window | Rel x.1.val x.2.val} := Set.ext fun _ => proj_eq _ _
  rw [he]
  exact closed_graph

theorem origin : (⟨1,by change (3:ℝ)/4 < ‖(1:ℂ)‖ ∧ ‖(1:ℂ)‖ < 5/4; norm_num⟩,
    (0,0)) ∈ window :=
  (mem_window _ _).mpr (Data.zero _)

instance : Nonempty Total := ⟨proj ⟨_,origin⟩⟩

/-- Only its restriction to the open window is used. -/
def point (p : Raw) : Total :=
  if h : p ∈ window then proj ⟨p,h⟩ else proj ⟨_,origin⟩

theorem point_of {p : Raw} (h : p ∈ window) : point p = proj ⟨p,h⟩ := by simp [point,h]

theorem point_eq {p q : Raw} (hp : p ∈ window) (hq : q ∈ window) :
    point p = point q ↔ Rel p q := by
  rw [point_of hp,point_of hq,proj_eq]

theorem continuous_point : ContinuousOn point window := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact quotient.continuous.congr fun p => (point_of p.property).symm

theorem point_open {U : Set Raw} (ho : IsOpen U) (hu : U ⊆ window) :
    IsOpen (point '' U) := by
  have he : point '' U = proj '' (Subtype.val ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨_,hu hp⟩,hp,(point_of (hu hp)).symm⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_,hp,point_of p.property⟩
  rw [he]
  exact open_proj _ (ho.preimage continuous_subtypeVal)

end DivisorNeighborhoods.Gamma.Family
