module

public import Bridges.TraceLineClass
public import Bridges.FlatScalarsV7
public import Bridges.FlatReducedV7

/-!
# Forgetting the holomorphic frames of the unitary line on the support

On the common refinement of the divisor frames and the prescribed flat
frames, evaluate their change of coordinates in the reduced structure sheaf.
This gives the continuous gauge of ANNS I.7, even at singular points.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 5600

namespace DivisorNeighborhoods.Trace.RealClass
open CategoryTheory TopologicalSpace
open ANNS ANNS.ChapterII ANNS.ChapterII.Ringed Descent
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.Line Lecture.Line.Unitary
open CousinData Set
open scoped Topology Manifold ContDiff Classical

section Frames
variable {B : LocRingSpC} {M : Modules.Mod B.space.toRingedSpace}
    {U V T : Opens B.space} (e : Frame M U) (f : Frame M V)

private def changeAt (x : B.space) : ℂˣ :=
  if hx : x ∈ U ⊓ V then
    Units.map (B.value (U := U ⊓ V) ⟨x,hx⟩).toMonoidHom
      (Frame.trans e f inf_le_left inf_le_right)
  else 1

private theorem changeAt_eq (a : T ≤ U) (b : T ≤ V) (x : T) :
    (changeAt e f x.val).val = B.value x (Frame.coeff e f a b) := by
  let k : T ≤ U ⊓ V := le_inf a b
  rw [changeAt, dite_eq_left (k x.property)]
  have hr : Frame.resR k (Frame.coeff e f inf_le_left inf_le_right) =
      Frame.coeff e f a b := by
    unfold Frame.coeff
    rw [← Frame.val_res, ← Frame.vec_res, map_one]
  exact (value_res (R := B) k (Frame.coeff e f inf_le_left inf_le_right) x).symm.trans
    (congrArg (B.value x) hr)

private theorem continuous_changeAt (h : IsComplexSpace B) :
    ContinuousOn (changeAt e f) (↑(U ⊓ V) : Set B.space) := by
  apply Units.isEmbedding_val₀.continuousOn_iff.mpr
  rw [continuousOn_iff_continuous_domRestrict]
  apply (ReducedFunctions.continuous_value (U := U ⊓ V) h
    (Frame.coeff e f inf_le_left inf_le_right)).congr
  intro x
  exact (changeAt_eq e f inf_le_left inf_le_right x).symm

variable (u : SpaceBundle.Flat.Structure B M 1)

private def phaseLine : Cocycle u.frames.I B.space ℂˣ where
  U i := (u.frames.U i).carrier
  isOpen_U i := (u.frames.U i).isOpen
  cover x := Opens.mem_iSup.mp (by rw [u.frames.cover]; trivial)
  transition i j x := Units.mk0 _ (DivisorNeighborhoods.Flat.flat_ne (phase u) i j x)
  continuousOn_transition i j := by
    apply Units.isEmbedding_val₀.continuousOn_iff.mpr
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((phase u).toComplex_locallyConstant _ i j).continuous
  cocycle i j k x hi hj hk := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0, (phase u).toComplex_on _ i j x hi hj,
      (phase u).toComplex_on _ j k x hj hk, (phase u).toComplex_on _ i k x hi hk]
    exact congrArg (fun a : Circle => (a : ℂ)) ((phase u).law _ i j k x hi hj hk)

private theorem phaseLine_flat : (phaseLine u).IsFlat := by
  intro i j
  let lift : ℂ → ℂˣ := fun z => if h : z ≠ 0 then Units.mk0 z h else 1
  have he : (fun x : ↥((phaseLine u).U i ∩ (phaseLine u).U j) =>
      (phaseLine u).transition i j x) =
      lift ∘ (fun x => (phase u).toComplex _ i j x.val) := by
    funext x
    simp only [Function.comp_apply, lift, dite_eq_left
      (DivisorNeighborhoods.Flat.flat_ne (phase u) i j x.val)]
    rfl
  rw [he]
  exact ((phase u).toComplex_locallyConstant _ i j).comp lift

private theorem phaseLine_eq (i j : u.frames.I) (hi : T ≤ u.frames.U i)
    (hj : T ≤ u.frames.U j) (x : T) :
    ((phaseLine u).transition i j x.val).val =
      B.value x (Frame.coeff (u.frames.line.frame i) (u.frames.line.frame j) hi hj) := by
  refine (phase_apply u i j hi hj x).trans ?_
  apply congrArg (B.value x)
  exact congrArg (fun a => (unitSection B.space.toRingedSpace T a).toMul.val)
    (u.frames.line.edge_a i j hi hj)

end Frames

private theorem unitary_of_system {B : LocRingSpC} (h : IsComplexSpace B)
    {Y : TopCat.{0}} (p : C(Y,B.space)) (d : Line.System B.space.toRingedSpace)
    (c : Cocycle d.I Y ℂˣ) (ho : ∀ i x, x ∈ c.U i → p x ∈ d.U i)
    (hg : ∀ i j (x : Y) (T : Opens B.space) (hi : T ≤ d.U i) (hj : T ≤ d.U j)
      (hx : p x ∈ T), (c.transition i j x).val = B.value (U := T) ⟨p x,hx⟩ (d.atlas.g i j hi hj))
    (u : SpaceBundle.Flat.Structure B d.sheaf 1) : UnitaryOnSupport (X := Y) c := by
  let b := (phaseLine u).pullback p
  refine ⟨_, b, ?_, (phaseLine u).pullback_isFlat p (phaseLine_flat u),
    fun i j x _ _ => (phase u).toComplex_unit _ i j (p x)⟩
  let ψ := fun a : d.I × u.frames.I =>
    changeAt (u.frames.line.frame a.2) (d.atlas.basis a.1) ∘ p
  let D : Change c b (d.I × u.frames.I) :=
    { W := fun a => c.U a.1 ∩ b.U a.2
      opened := fun a => (c.isOpen_U _).inter (b.isOpen_U _)
      cover := by
        intro x
        obtain ⟨i,hi⟩ := c.cover x
        obtain ⟨j,hj⟩ := b.cover x
        exact ⟨(i,j),hi,hj⟩
      l := Prod.fst
      r := Prod.snd
      left := fun _ => inter_subset_left
      right := fun _ => inter_subset_right
      ψ := ψ
      cont := fun a =>
        (continuous_changeAt (u.frames.line.frame a.2) (d.atlas.basis a.1) h).comp
          p.continuous.continuousOn (fun x hx => ⟨hx.2, ho a.1 x hx.1⟩) }
  apply gauge_of_change D
  apply D.compatible_iff.mpr
  intro a e x ha he
  let T : Opens B.space := d.U a.1 ⊓ d.U e.1 ⊓ (u.frames.U a.2 ⊓ u.frames.U e.2)
  have ia : T ≤ d.U a.1 := inf_le_left.trans inf_le_left
  have ie : T ≤ d.U e.1 := inf_le_left.trans inf_le_right
  have ja : T ≤ u.frames.U a.2 := inf_le_right.trans inf_le_left
  have je : T ≤ u.frames.U e.2 := inf_le_right.trans inf_le_right
  let z : T := ⟨p x, ⟨ho _ x ha.1, ho _ x he.1⟩, ha.2, he.2⟩
  apply Units.ext
  change (changeAt (u.frames.line.frame a.2) (d.atlas.basis a.1) z.val).val *
      (c.transition a.1 e.1 x).val =
    ((phaseLine u).transition a.2 e.2 z.val).val *
      (changeAt (u.frames.line.frame e.2) (d.atlas.basis e.1) z.val).val
  rw [changeAt_eq _ _ ja ia z, changeAt_eq _ _ je ie z, phaseLine_eq u _ _ ja je z,
    hg a.1 e.1 x T ia ie z.property, ← d.atlas.coeff_g]
  change B.value z _ * B.value z _ = B.value z _ * B.value z _
  rw [← map_mul, ← map_mul, Frame.coeff_mul, Frame.coeff_mul]

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {D : Weil.Divisor A.object}

/-- Apply the flat structure on the reduced analytic support to the very
same line cocycle used for the curvature in Theorem 1.1. -/
theorem unitary_of_definition_2_123 (h : A.Pure n) (hd : Weil.Effective D)
    (hf : SpaceBundle.Flat.definition_2_123 (Neighborhood.ideal A (supportOf A D) 0).object
      (Line.onDivisor h hd 0) 1) :
    letI := h.charted
    let W := WeilFrames.choose A hd
    UnitaryOnSupport (X := TopCat.of (supportOf A D))
      (onSet (W.frames.bundle h) W.cover (supportOf A D)) := by
  let := h.charted
  let W := WeilFrames.choose A hd
  let L := W.frames.bundle h
  let Y := supportOf A D
  let hy := supportAnalytic A D
  let J := Neighborhood.ideal A Y 0
  let F := Line.ofLine h L
  let d := F.system J (F.covers_power hy (covers_support W) 0)
  let p : C(Y,J.object.space) := ⟨Neighborhood.pt hy 0, continuous_subtypeVal.subtype_mk _⟩
  obtain ⟨u⟩ := hf
  refine unitary_of_system (center_space hy) (Y := TopCat.of Y) p d (onSet L W.cover Y)
    (fun _ _ hx => hx) ?_ u
  intro i j x T hi hj hx
  let V := F.U i ⊓ F.U j
  have k : T ≤ J.pre V := fun _ hz => ⟨hi hz, hj hz⟩
  rw [onSet_eq L W.cover Y i j x (hi hx) (hj hx), Line.System.transition]
  exact ((value_res (R := J.object) k (J.restriction V (F.g i j)) ⟨p x,hx⟩).trans
    (center_value (A := A) (Y := Y) V (F.g i j) ⟨p x,k hx⟩)).symm

end DivisorNeighborhoods.Trace.RealClass
