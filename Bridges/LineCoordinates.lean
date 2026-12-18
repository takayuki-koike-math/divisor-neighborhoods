module

public import Bridges.LineGenerator

/-!
# Working in the frames of a descended invertible sheaf

The section of the sheaf of modules over the whole space is recovered
from its local coordinates. All coordinate identities are identities
in the rings of sections, including any nilpotents.
-/

@[expose] public section
noncomputable section
open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

namespace DivisorNeighborhoods.Lecture.Line
open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison Descent Descent.Frame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

variable {X : RingedSpace.{0}} {T D : Opens X}

namespace System
variable (c : System X)

def coord (s : H0 c.sheaf) (i : c.I) : R X (c.U i) :=
  coefficient c.atlas.framed s i

theorem generates (s : H0 c.sheaf) :
    Generates s ↔ ∀ i, IsUnit (c.coord s i) :=
  generates_iff c.atlas.framed s

def Compatible (v : ∀ i, R X (c.U i)) : Prop :=
  ∀ (i j : c.I) {T : Opens X} (hi : T ≤ c.U i) (hj : T ≤ c.U j),
    resR hi (v i) = (c.unit i j hi hj).val * resR hj (v j)

theorem compatible (s : H0 c.sheaf) : c.Compatible (c.coord s) := by
  intro i j T hi hj
  refine (coefficient_res c.atlas.framed s i hi).trans ?_
  refine (Framing.val_change (c.atlas.basis i) (c.atlas.basis j) hi hj
    (resM le_top s)).trans ?_
  exact congrArg₂ (· * ·) ((c.atlas.coeff_g i j hi hj).trans (c.transition i j hi hj))
    (coefficient_res c.atlas.framed s j hj).symm

theorem coord_ext {s t : H0 c.sheaf} (h : ∀ i, c.coord s i = c.coord t i) : s = t := by
  apply sec_ext c.cover
  intro i
  let a : (⊤ : Opens X) ⊓ c.U i ≤ c.U i := inf_le_right
  apply (Framing.coord (c.atlas.basis i) a).injective
  have e := congrArg (resR a) (h i)
  exact (coefficient_res c.atlas.framed s i a).symm.trans
    (e.trans (coefficient_res c.atlas.framed t i a))

def assemble (v : ∀ i, R X (c.U i)) (hv : c.Compatible v) : H0 c.sheaf := by
  change c.atlas.tuples ⊤
  refine ⟨fun i => resR inf_le_right (v i),?_⟩
  intro i j T ht hi hj
  rw [Descent.Atlas.compR,Descent.Atlas.compR,c.transition]
  exact hv i j hi hj

theorem coord_assemble (v : ∀ i, R X (c.U i)) (hv : c.Compatible v) (i : c.I) :
    c.coord (c.assemble v hv) i = v i := by
  let T := c.U i
  let a : T ≤ T ⊓ c.U i := le_inf le_rfl le_rfl
  let b : T ⊓ c.U i ≤ ⊤ ⊓ c.U i := inf_le_inf le_top le_rfl
  let d : (⊤ : Opens X) ⊓ c.U i ≤ c.U i := inf_le_right
  change resR a (resR b (resR d (v i))) = v i
  rw [Descent.Atlas.compR,Descent.Atlas.compR,Descent.Atlas.idR]

theorem assemble_coord (s : H0 c.sheaf) : c.assemble (c.coord s) (c.compatible s) = s :=
  c.coord_ext (c.coord_assemble _ _)

def coordinates : H0 c.sheaf ≃ {v : ∀ i, R X (c.U i) // c.Compatible v} where
  toFun s := ⟨c.coord s,c.compatible s⟩
  invFun v := c.assemble v.val v.property
  left_inv := c.assemble_coord
  right_inv v := Subtype.ext (funext (c.coord_assemble v.val v.property))

end System

theorem trivial_iff {M : Modules.Mod X} :
    Nonempty (Structure X ≅ M) ↔ ∃ s : H0 M, Generates s := by
  constructor
  · rintro ⟨e⟩
    exact ⟨_,e,rfl⟩
  rintro ⟨_,e,_⟩
  exact ⟨e⟩

end DivisorNeighborhoods.Lecture.Line
