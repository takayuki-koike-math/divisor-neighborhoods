module

public import Bridges.LineClass

/-!
# The pullback of a flat structure in v7, lines 288–295

Use the continuous retraction supplied by a deformation retraction. The
homotopy is not needed. Pull back only the locally constant transitions.
The open sets cover the whole chosen neighborhood, and their slices are
the original opens on the center.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture.Line.Unitary
open Set TopologicalSpace
open scoped Topology

variable {X : Type} [TopologicalSpace X] {Y : Set X} {I : Type}

/-- The endpoint map of the deformation retraction used in v7. -/
structure Retraction (Y : Set X) where
  domain : Opens X
  inside : Y ⊆ domain
  map : domain → Y
  cont : Continuous map
  fixed : ∀ y : Y, map ⟨y.val,inside y.property⟩ = y

namespace Retraction

variable (r : Retraction Y) (U : I → Opens Y)

def patch (i : I) : Set X :=
  (Subtype.val : r.domain → X) '' (r.map ⁻¹' (U i : Set Y))

theorem opened (i : I) : IsOpen (r.patch U i) :=
  r.domain.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ ((U i).isOpen.preimage r.cont)

theorem member {x : X} {i : I} (hx : x ∈ r.patch U i) : x ∈ r.domain := by
  obtain ⟨p,_,rfl⟩ := hx
  exact p.property

theorem image_mem {x : X} {i : I} (hx : x ∈ r.patch U i) :
    r.map ⟨x,r.member U hx⟩ ∈ U i := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact hp

theorem slice (i : I) (y : Y) : y.val ∈ r.patch U i ↔ y ∈ U i := by
  constructor
  · intro h
    exact (r.fixed y) ▸ (show r.map ⟨y.val,r.inside y.property⟩ ∈ U i from r.image_mem U h)
  intro h
  exact ⟨⟨y.val,r.inside y.property⟩,show r.map _ ∈ U i from (r.fixed y).symm ▸ h,rfl⟩

theorem union (hc : iSup U = ⊤) : (⋃ i, r.patch U i) = (r.domain : Set X) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact r.member U hi
  intro hx
  let p : r.domain := ⟨x,hx⟩
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show r.map p ∈ iSup U by rw [hc]; trivial)
  exact ⟨i,p,hi,rfl⟩

theorem covers (hc : iSup U = ⊤) : Y ⊆ ⋃ i, r.patch U i := by
  rw [r.union U hc]
  exact r.inside

variable (b : Ueda.Flat.Cocycle (fun i => (U i : Set Y)))

/-- Continuous pullback preserves local constancy even when an overlap
or its trace on the singular support has several components. -/
def pull : Ueda.Flat.Cocycle (r.patch U) :=
  ⟨fun i j => LocallyConstant.comap
    ⟨fun p => ⟨r.map ⟨p.val,r.member U p.property.1⟩,
      r.image_mem U p.property.1,r.image_mem U p.property.2⟩,
      (r.cont.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _⟩
    (b.val i j), by
      intro i j k x hi hj hk
      exact b.law _ i j k _ (r.image_mem U hi) (r.image_mem U hj) (r.image_mem U hk)⟩

theorem pull_apply (i j : I) (x : X) (hi : x ∈ r.patch U i) (hj : x ∈ r.patch U j) :
    (r.pull U b).toComplex _ i j x =
      b.toComplex _ i j (r.map ⟨x,r.member U hi⟩) := by
  rw [Ueda.Flat.Cocycle.toComplex_on _ _ i j x hi hj,
    b.toComplex_on _ i j _ (r.image_mem U hi) (r.image_mem U hj)]
  rfl

theorem agrees (i j : I) (y : Y) (hi : y.val ∈ r.patch U i) (hj : y.val ∈ r.patch U j) :
    (r.pull U b).toComplex _ i j y.val = b.toComplex _ i j y := by
  exact (r.pull_apply U b i j y.val hi hj).trans (congrArg (b.toComplex _ i j) (r.fixed y))

end Retraction
end DivisorNeighborhoods.Lecture.Line.Unitary
