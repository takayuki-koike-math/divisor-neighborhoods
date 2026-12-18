module

public import Bridges.LineRatio
public import Bridges.LineObstruction

/-!
# Arbitrary unitary flat bundles on neighborhoods of the support

We compare the two line modules on their original covers. The product
refinement is needed only in the proof. It preserves the prescribed
unitary transitions on the entire overlap.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open Set Filter TopologicalSpace Ueda CategoryTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

namespace Line
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {n : ℕ} {ι : Type} {W : ι → Set X}



variable {κ : Type} {V : κ → Set X} {Y : Set X}

def centerMap (V : κ → Set X) (Y : Set X) :
    Ueda.Flat.Refinement V (fun i => (Subtype.val : Y → X) ⁻¹' V i) :=
  ⟨Subtype.val,continuous_subtypeVal,id,fun _ _ h => h⟩

def reduce (Y : Set X) (b : Ueda.Flat.Cocycle V) :
    Ueda.Flat.Cocycle (fun i => (Subtype.val : Y → X) ⁻¹' V i) :=
  (centerMap V Y).pull _ _ b

def both (V : κ → Set X) (W : ι → Set X) : κ × ι → Set X :=
  fun j => V j.1 ∩ W j.2

def leftMap (V : κ → Set X) (W : ι → Set X) : Ueda.Flat.Refinement V (both V W) :=
  ⟨id,continuous_id,Prod.fst,fun _ _ h => h.1⟩

theorem refine_apply (b : Ueda.Flat.Cocycle V) (W : ι → Set X)
    (i j : κ × ι) (x : X) (hi : x ∈ both V W i) (hj : x ∈ both V W j) :
    ((leftMap V W).pull _ _ b).toComplex (both V W) i j x =
      b.toComplex V i.1 j.1 x := by
  rw [Ueda.Flat.Cocycle.toComplex_on _ _ _ _ _ hi hj,
    Ueda.Flat.Cocycle.toComplex_on _ _ _ _ _ hi.1 hj.1]
  rfl

def common (hV : ∀ i, IsOpen (V i)) (hv : Y ⊆ ⋃ i, V i)
    (hW : ∀ i, IsOpen (W i)) (hw : Y ⊆ ⋃ i, W i) (b : Ueda.Flat.Cocycle V) :
    Ueda.Flat.NeighborhoodCocycleExtension Y V (reduce Y b) (κ × ι) where
  domain := both V W
  isOpen i := (hV i.1).inter (hW i.2)
  source := Prod.fst
  subordinate _ _ hx := hx.1
  covers x hx := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hv hx)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hw hx)
    exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  transition := (leftMap V W).pull _ _ b
  agrees i j x hi hj := by
    rw [refine_apply b W i j x.val hi hj, b.toComplex_on _ _ _ _ hi.1 hj.1,
      (reduce Y b).toComplex_on _ _ _ _ hi.1 hj.1]
    rfl

variable [T2Space X] (h : A.Pure n)

def flatLine (hV : ∀ i, IsOpen (V i)) (b : Ueda.Flat.Cocycle V) : letI := h.charted
    Flat.LineCocycle (E := H n) V :=
  letI := h.charted
  ⟨hV,b.toComplex V,Flat.flat_holomorphic hV b,fun i j x _ => Flat.flat_ne b i j x,
    b.toComplex_law V⟩

variable (hy : AnalyticSubset A.object Y)

abbrev onFlat (hV : ∀ i, IsOpen (V i)) (hv : Y ⊆ ⋃ i, V i)
    (b : Ueda.Flat.Cocycle V) (k : ℕ) :=
  onY h hy (flatLine h hV b) hv k


/-- Descent is compatible with tensoring by the inverse of the
restricted flat bundle, on the actual nonreduced space. -/
theorem comparison_formula (hw : Y ⊆ ⋃ i, W i) (k : ℕ) :
    letI := h.charted
    ∀ (L : Flat.LineCocycle (E := H n) W)
      (hV : ∀ i, IsOpen (V i)) (hv : Y ⊆ ⋃ i, V i) (b : Ueda.Flat.Cocycle V),
      let p := common hV hv L.isOpen hw b
      let C := Flat.comparison L p Prod.snd (fun _ _ hi => hi.2)
      let N := onFlat h hy hV hv b k
      let P := onY h hy C p.covers k
      ∃ hi : Modules.Invertible N,
        Nonempty (P ≅ (Modules.tensor (Descent.inverseLine hi)).obj (onY h hy L hw k)) ∧
        (Nonempty (Structure _ ≅ P) ↔ Nonempty (onY h hy L hw k ≅ N)) := by
  let := h.charted
  intro L hV hv b p C N P
  let J := Neighborhood.ideal A Y k
  let F := ofLine h L
  let G := ofLine h (flatLine h hV b)
  let B := ofLine h C
  let r := Frames.ratio F G B J (F.covers_power hy hw k) (G.covers_power hy hv k)
    (B.covers_power hy p.covers k) Prod.snd Prod.fst (fun _ _ hi => hi.2)
    (fun _ _ hi => hi.1) (by
      intro i j x hi hj
      change (L.g i.2 j.2 x / ((leftMap V W).pull _ _ b).toComplex _ i j x) *
        b.toComplex V i.1 j.1 x = L.g i.2 j.2 x
      rw [refine_apply b W i j x hi hj,div_mul_cancel₀ _ (Flat.flat_ne b _ _ _)])
  exact ⟨G.onPower_invertible hy hv k,r.tensor_inverse,r.trivial_iff⟩

/-- No fixed choice of generator is needed for this equivalence. -/
theorem iso_iff (hw : Y ⊆ ⋃ i, W i) (k : ℕ) :
    letI := h.charted
    letI := h.complex ∞
    ∀ (L : Flat.LineCocycle (E := H n) W)
      (hV : ∀ i, IsOpen (V i)) (hv : Y ⊆ ⋃ i, V i) (b : Ueda.Flat.Cocycle V),
      let p := common hV hv L.isOpen hw b
      let C := Flat.comparison L p Prod.snd (fun _ _ hi => hi.2)
      Nonempty (onY h hy L hw k ≅ onFlat h hy hV hv b k) ↔
        ∃ τ : Flat.CenterGenerator Y C, Nonempty (Assembly.Extension τ k) := by
  let := h.charted
  let := h.complex ∞
  intro L hV hv b p C
  obtain ⟨_,_,he⟩ := comparison_formula h hy hw k L hV hv b
  exact he.symm.trans (trivial_iff_extension h hy p.covers k C)

end Line
end DivisorNeighborhoods.Lecture
