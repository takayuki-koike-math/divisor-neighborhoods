module

public import Bridges.TwistRestriction
public import Bridges.LineDivisor

/-!
# The comparison invertible sheaf on (j+1)D

Use the pullback of the intrinsic Cartier class to the closed space,
retaining the nonreduced structure at every point.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open Set Filter TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

open Descent Descent.Frame RankDescent
open OrderedCech OrderedCech.Comparison
set_option backward.defeqAttrib.useBackward true


namespace Line
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {n : ℕ} {ι : Type} {D : Weil.Divisor A.object}


/-- The actual Cartier class in the Picard group of (j+1)D. -/
abbrev classThick (A : ComplexGeometry.Atlas X) (D : Weil.Divisor A.object) (j : ℕ) :=
  FramePullback.picMap (WeilFrames.inclusion (thick A D j))
    (Cartier.Twist.pic (Cartier.ofWeil A.manifold D))

variable (h : A.Pure n) (hd : Weil.Effective D)
    {V : ι → Set X} (hV : ∀ i, IsOpen (V i))
    (hv : supportOf A D ⊆ ⋃ i, V i) (b : Ueda.Flat.Cocycle V)

abbrev comparisonThick (j : ℕ) :=
  letI := h.charted
  let F := WeilFrames.choose A hd
  let p := divisorCommon h hd hV hv b
  let C := Flat.comparison (F.frames.bundle h) p Prod.snd (fun _ _ hi => hi.2)
  (ofLine h C).onThick hd p.covers j

abbrev unitaryThick (j : ℕ) :=
  let G := ofLine h (flatLine h hV b)
  G.system (thick A D j) (G.covers_thick hd hv j)

def unitaryThickClasses (j : ℕ) : Set (Pic (Frames.space (thick A D j))) :=
  {p | ∃ (J : Type) (U : J → Set X) (ho : ∀ i, IsOpen (U i)) (hc : supportOf A D ⊆ ⋃ i, U i)
    (t : Ueda.Flat.Cocycle U), p = (unitaryThick h hd ho hc t j).pic}

theorem thick_formula (j : ℕ) :
    let N := unitaryThick h hd hV hv b j
    let P := comparisonThick h hd hV hv b j
    let L := WeilFrames.inverseTwist (thick A D j) D
    Nonempty (P ≅ (Modules.tensor (Descent.inverseLine N.invertible)).obj L) ∧
      (classThick A D j = N.pic ↔ ∃ s : H0 P, Generates s) := by
  intro N P L
  let := h.charted
  let E := WeilFrames.choose A hd
  let T := E.frames.bundle h
  let p := divisorCommon h hd hV hv b
  let C := Flat.comparison T p Prod.snd (fun _ _ hi => hi.2)
  let F := ofLine h T
  let G := ofLine h (flatLine h hV b)
  let B := ofLine h C
  let r := Frames.ratio F G B (thick A D j) (F.covers_thick hd (covers_support E) j)
    (G.covers_thick hd hv j) (B.covers_thick hd p.covers j) Prod.snd Prod.fst
    (fun _ _ hi => hi.2) (fun _ _ hi => hi.1) (by
      intro i k x hi hk
      change (T.g i.2 k.2 x / ((leftMap V E.frames.W).pull _ _ b).toComplex _ i k x) *
        b.toComplex V i.1 k.1 x = T.g i.2 k.2 x
      rw [refine_apply b E.frames.W i k x hi hk,div_mul_cancel₀ _ (Flat.flat_ne b _ _ _)])
  obtain ⟨e⟩ := E.restricted_iso h (thick A D j)
  obtain ⟨u⟩ := r.tensor_inverse
  refine ⟨⟨u ≪≫ (Modules.tensor (Descent.inverseLine N.invertible)).mapIso e.symm⟩,?_⟩
  have he : classThick A D j = (E.restricted h (thick A D j)).pic :=
    E.restricted_class h (thick A D j)
  rw [he,System.pic_eq]
  exact r.trivial_iff.symm.trans trivial_iff

theorem classThick_mem_iff (j : ℕ) :
    classThick A D j ∈ unitaryThickClasses h hd j ↔
      ∃ (J : Type) (U : J → Set X) (ho : ∀ i, IsOpen (U i)) (hc : supportOf A D ⊆ ⋃ i, U i)
        (t : Ueda.Flat.Cocycle U) (s : H0 (comparisonThick h hd ho hc t j)), Generates s :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun ho => exists_congr fun hc =>
    exists_congr fun t => (thick_formula h hd ho hc t j).2

end Line
end DivisorNeighborhoods.Lecture
