module

public import Bridges.ThickOrders
public import Bridges.ThickAbove

/-!
# First missing generating sections on the two systems

The generating section at order zero is kept fixed. The later generators
are quantified separately at each order.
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


open WeilOrder
variable (h : A.Pure n) (hd : Weil.Effective D)
    {V : ι → Set X} (ho : ∀ i, IsOpen (V i)) (hc : supportOf A D ⊆ ⋃ i, V i)
    (b : Ueda.Flat.Cocycle V) {d : ℕ}

abbrev restrictThick (j : ℕ) (s : H0 (comparisonThick h hd ho hc b j)) :
    H0 (comparisonModule h hd ho hc b 0) :=
  Frames.toPower hd (hF := (divisorCommon h hd ho hc b).covers) (Nat.zero_le _) s

/-- The two extension predicates record the sections and their reduction. -/
def onReducedPower (z : H0 (comparisonModule h hd ho hc b 0)) (k : ℕ) : Prop :=
  ∃ s : H0 (comparisonModule h hd ho hc b k),
    Generates s ∧ VersionSeven.restrictComparison h hd ho hc b k s = z

def onDivisorPower (z : H0 (comparisonModule h hd ho hc b 0)) (j : ℕ) : Prop :=
  ∃ s : H0 (comparisonThick h hd ho hc b j), Generates s ∧ restrictThick h hd ho hc b j s = z

theorem paired_sections (hY : IsCompact (supportOf A D))
    (hf : classThick A D d ∉ unitaryThickClasses h hd d)
    (z : H0 (comparisonModule h hd ho hc b 0)) (hz : Generates z) :
    ∃! e : ℕ × ℕ, 1 ≤ e.1 ∧ FailurePair (onReducedPower h hd ho hc b z)
      (onDivisorPower h hd ho hc b z) (mMax D hY) d e := by
  let := h.charted
  let := h.complex ∞
  let p := divisorCommon h hd ho hc b
  let F := WeilFrames.choose A hd
  let C := Flat.comparison (F.frames.bundle h) p Prod.snd (fun _ _ hi => hi.2)
  let B := ofLine h C
  let P := onReducedPower h hd ho hc b z
  let Q := onDivisorPower h hd ho hc b z
  have he (k : ℕ) : extendsTo h hd ho hc b z k ↔ P k :=
    generating_lift (hy := supportAnalytic A D) (hF := p.covers) h hz k
  have h₀ : P 0 := by
    have hp := firstFailure_pos (h := h) (hy := supportAnalytic A D) (L := C) (hc := p.covers) hz
    apply (he 0).mp
    exact (lifts_below (h := h) (hy := supportAnalytic A D) (L := C)
      (hc := p.covers) hz 0).mpr (by simpa using hp)
  have hp : ∀ {j k}, j ≤ k → P k → P j := by
    rintro j k a ⟨s,hs,hs'⟩
    exact ⟨Frames.down (hy := supportAnalytic A D) (hc := p.covers) a s,
      Frames.down_generates a hs,(Frames.down_comp (Nat.zero_le j) a s).trans hs'⟩
  have hq : ∀ {j k}, j ≤ k → Q k → Q j :=
    fun {_ _} a => Frames.liftsOnThick_mono hd (F := B) (hc := p.covers) (z := z) a
  have h₁ : ∀ {j k}, mMax D hY * (j+1) ≤ k+1 → P k → Q j :=
    fun {_ k} a hh => Frames.of_lift hd (F := B) (hF := p.covers) h hY a hz ((he k).mpr hh)
  have h₂ : ∀ j, Q j → P j :=
    fun j hh => (he j).mp (Frames.of_thick hd (F := B) (hF := p.covers) hh)
  have hq' : ¬ Q d := by
    rintro ⟨s,hs,_⟩
    exact hf ((classThick_mem_iff h hd d).mpr ⟨ι,V,ho,hc,b,s,hs⟩)
  obtain ⟨e,he',hu⟩ := paired_orders hp hq h₁ h₂ hq'
  exact ⟨e,⟨he'.2.2.2.2.1 h₀,he'⟩,fun f hh => hu f hh.2⟩

end Line
end DivisorNeighborhoods.Lecture
