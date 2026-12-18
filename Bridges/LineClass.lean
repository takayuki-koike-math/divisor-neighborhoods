module

public import Bridges.LineComparison
public import Bridges.LineDivisor

/-!
# The divisor line and the comparison module on Y_k

The divisor line uses the cocycle of actual equations for D. The
unitary flat bundle can be given on any cover of an ambient neighborhood.
We retain the entire closed-space module, including nilpotents.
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
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X}
    {n : ℕ} {ι : Type} {D : Weil.Divisor A.object}

variable (h : A.Pure n) (hd : Weil.Effective D) {V : ι → Set X} (hV : ∀ i, IsOpen (V i))
    (hv : supportOf A D ⊆ ⋃ i, V i) (b : Ueda.Flat.Cocycle V)

theorem covers_support (F : WeilFrames A D) : supportOf A D ⊆ ⋃ i, F.frames.W i :=
  fun x _ => mem_iUnion.mpr (F.cover x)

abbrev onDivisor (k : ℕ) :=
  letI := h.charted
  let F := WeilFrames.choose A hd
  onY h (supportAnalytic A D) (F.frames.bundle h) (covers_support F) k

theorem divisor_invertible (k : ℕ) : Modules.Invertible (onDivisor h hd k) :=
  Frames.onPower_invertible _ (supportAnalytic A D) (covers_support (WeilFrames.choose A hd)) k

abbrev divisorCommon :=
  letI := h.charted
  let F := WeilFrames.choose A hd
  common hV hv (F.frames.bundle h).isOpen (covers_support F) b

abbrev comparisonModule (k : ℕ) :=
  letI := h.charted
  let F := WeilFrames.choose A hd
  let L := F.frames.bundle h
  let p := divisorCommon h hd hV hv b
  let C := Flat.comparison L p Prod.snd (fun _ _ hi => hi.2)
  onY h (supportAnalytic A D) C p.covers k

theorem comparison_invertible (k : ℕ) :
    Modules.Invertible (comparisonModule h hd hV hv b k) :=
  Frames.onPower_invertible _ (supportAnalytic A D)
    (divisorCommon h hd hV hv b).covers k

theorem divisor_formula (k : ℕ) :
    let N := onFlat h (supportAnalytic A D) hV hv b k
    let P := comparisonModule h hd hV hv b k
    ∃ hi : Modules.Invertible N,
      Nonempty (P ≅ (Modules.tensor (Descent.inverseLine hi)).obj (onDivisor h hd k)) ∧
      (Nonempty (Structure _ ≅ P) ↔ Nonempty (onDivisor h hd k ≅ N)) :=
  comparison_formula h (supportAnalytic A D) (covers_support (WeilFrames.choose A hd)) k
    ((WeilFrames.choose A hd).frames.bundle h) hV hv b

theorem isomorphic_iff (k : ℕ) :
    Nonempty (onDivisor h hd k ≅ onFlat h (supportAnalytic A D) hV hv b k) ↔
      ∃ z : H0 (comparisonModule h hd hV hv b k), Generates z := by
  obtain ⟨_,_,he⟩ := divisor_formula h hd hV hv b k
  exact he.symm.trans trivial_iff

/-- Restriction of a unitary flat bundle defined near Y, with no
chosen presentation of the isomorphism on the infinitesimal space. -/
def FlatNear {Y : Set X} (hy : AnalyticSubset A.object Y) (k : ℕ)
    (M : Modules.Mod (Frames.space (Neighborhood.ideal A Y k))) : Prop :=
  ∃ (J : Type) (U : J → Set X) (ho : ∀ i, IsOpen (U i)) (hc : Y ⊆ ⋃ i, U i)
    (t : Ueda.Flat.Cocycle U), Nonempty (M ≅ onFlat h hy ho hc t k)

theorem flatNear_iff (k : ℕ) :
    FlatNear h (supportAnalytic A D) k (onDivisor h hd k) ↔
      ∃ (J : Type) (U : J → Set X) (ho : ∀ i, IsOpen (U i)) (hc : supportOf A D ⊆ ⋃ i, U i)
        (t : Ueda.Flat.Cocycle U) (z : H0 (comparisonModule h hd ho hc t k)), Generates z := by
  unfold FlatNear
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => isomorphic_iff h hd _ _ _ k

abbrev extendsTo (z : H0 (comparisonModule h hd hV hv b 0)) (k : ℕ) :=
  Lifts (hy := supportAnalytic A D) (hF := (divisorCommon h hd hV hv b).covers) z k

theorem flat_iff_center (k : ℕ) :
    Nonempty (onDivisor h hd k ≅ onFlat h (supportAnalytic A D) hV hv b k) ↔
      ∃ z : H0 (comparisonModule h hd hV hv b 0), Generates z ∧ extendsTo h hd hV hv b z k := by
  rw [isomorphic_iff]
  constructor
  · rintro ⟨s,hs⟩
    have hc := (divisorCommon h hd hV hv b).covers
    exact ⟨Frames.down (hy := supportAnalytic A D) (hc := hc) (Nat.zero_le k) s,
      Frames.down_generates _ hs,⟨s,rfl⟩⟩
  rintro ⟨z,hz,he⟩
  obtain ⟨s,hs,_⟩ := (generating_lift (hy := supportAnalytic A D) (hF := (divisorCommon h hd hV hv b).covers) h hz k).mp he
  exact ⟨s,hs⟩

theorem flatNear_mono {j k : ℕ} (a : j ≤ k)
    (e : FlatNear h (supportAnalytic A D) k (onDivisor h hd k)) :
    FlatNear h (supportAnalytic A D) j (onDivisor h hd j) := by
  rw [flatNear_iff] at e ⊢
  obtain ⟨K,U,ho,hc,t,s,hs⟩ := e
  exact ⟨K,U,ho,hc,t,
    Frames.down (hy := supportAnalytic A D) (hc := (divisorCommon h hd ho hc t).covers) a s,
    Frames.down_generates a hs⟩

include hV hv in
/-- The flat structure only on the support already supplies the
order-zero comparison on an ambient neighborhood. -/
theorem flatNear_of_ident (hY : IsCompact (supportOf A D))
    {t : Ueda.Flat.Cocycle (fun i => (Subtype.val : supportOf A D → X) ⁻¹' V i)} :
    letI := h.charted
    let F := WeilFrames.choose A hd
    Flat.Identification (supportOf A D) V t (F.frames.bundle h) →
      FlatNear h (supportAnalytic A D) 0 (onDivisor h hd 0) := by
  let := h.charted
  let := h.complex ∞
  intro F ident
  let Y := supportOf A D
  let L := F.frames.bundle h
  obtain ⟨R,_,p,_,_,_,_⟩ := Flat.exists_comparison L hY hV hv (covers_support F) ident
  let r := common p.isOpen p.covers L.isOpen (covers_support F) p.transition
  let ext : Ueda.Flat.NeighborhoodCocycleExtension Y V t (R × X) :=
    { domain := r.domain
      isOpen := r.isOpen
      source i := p.source i.1
      subordinate i x hx := p.subordinate i.1 hx.1
      covers := r.covers
      transition := r.transition
      agrees i j x hi hj := (refine_apply p.transition _ i j x.val hi hj).trans
        (p.agrees _ _ x hi.1 hj.1) }
  let gen := Flat.centerGenerator L ext Prod.snd (fun _ _ hi => hi.2) ident
  refine ⟨R,p.domain,p.isOpen,p.covers,p.transition,?_⟩
  apply (iso_iff h (supportAnalytic A D) (covers_support F) 0 L p.isOpen p.covers
    p.transition).mpr
  exact ⟨gen,⟨Assembly.Extension.zero gen⟩⟩

/-- The coordinate formulation on the reduced space alone. -/
def FlatOnSupport : Prop :=
  letI := h.charted
  let Y := supportOf A D
  let F := WeilFrames.choose A hd
  ∃ (J : Type) (U : J → Set X), (∀ i, IsOpen (U i)) ∧ Y ⊆ ⋃ i, U i ∧
    ∃ t : Ueda.Flat.Cocycle (fun i => (Subtype.val : Y → X) ⁻¹' U i),
      Nonempty (Flat.Identification Y U t (F.frames.bundle h))

theorem flatNear_zero (hY : IsCompact (supportOf A D)) :
    FlatNear h (supportAnalytic A D) 0 (onDivisor h hd 0) ↔ FlatOnSupport h hd := by
  let := h.charted
  let := h.complex ∞
  let Y := supportOf A D
  let F := WeilFrames.choose A hd
  let L := F.frames.bundle h
  constructor
  · rintro ⟨K,U,ho,hc,u,he⟩
    obtain ⟨τ,_⟩ := (iso_iff h (supportAnalytic A D) (covers_support F) 0 L ho hc u).mp he
    let p := common ho hc L.isOpen (covers_support F) u
    refine ⟨K,U,ho,hc,reduce Y u,⟨⟨fun i j => τ.a (i,j),
      fun i j => τ.hol (i,j),fun i j => τ.ne (i,j),?_⟩⟩⟩
    intro i i' j j' x hx hy
    have eq := τ.equation (i,j) (i',j') x hx hy
    change τ.a _ x = L.g j j' x / p.transition.toComplex _ (i,j) (i',j') x * τ.a _ x at eq
    rw [div_mul_eq_mul_div,eq_div_iff (Flat.flat_ne p.transition _ _ _),
      p.agrees (i,j) (i',j') x hx hy] at eq
    exact eq
  rintro ⟨K,U,ho,hc,u,⟨ident⟩⟩
  exact flatNear_of_ident h hd ho hc hY ident

end Line
end DivisorNeighborhoods.Lecture
