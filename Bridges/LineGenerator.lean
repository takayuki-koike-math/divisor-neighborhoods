module

public import Bridges.LineDescent
public import ANNS.ChapterII.RingedClassification

/-!
# A generating section in the actual module of global sections

We use an isomorphism from the unit sheaf taking 1 to s. For any framing
this is equivalent to invertibility of each coordinate of s.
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
variable {M : Modules.Mod X}

/-- Sections over the entire space. -/
abbrev H0 (M : Modules.Mod X) := ↥(sec M ⊤)

abbrev Structure (X : RingedSpace.{0}) : Modules.Mod X := SheafOfModules.unit (Modules.ring X)

/-- A global trivialization taking 1 to the prescribed global section. -/
def Generates (s : H0 M) : Prop :=
  ∃ e : Structure X ≅ M, e.hom.val.app (op ⊤) (1 : R X ⊤) = s

def coefficient (b : Framing M) (s : H0 M) (i : b.I) : R X (b.family i) :=
  val (b.frame i) le_rfl (resM le_top s)

theorem coefficient_res (b : Framing M) (s : H0 M) (i : b.I) (hi : T ≤ b.family i) :
    resR hi (coefficient b s i) = val (b.frame i) hi (resM le_top s) := by
  rw [coefficient,← val_res,res_comp]

def multiplication (b : Framing M) (s : H0 M) :
    LocalMap (Structure X) M b.family where
  map _ T _ := LinearMap.toSpanSingleton (R X T) (sec M T) (resM le_top s)
  natural := by
    intro i D T h k a
    exact (res_smul k (show R X T from a) (M := M) (resM le_top s)).trans
      (congrArg (fun x : sec M D => resR k a • x)
        (res_comp k le_top s))
  agree := fun _ _ _ _ _ _ => rfl

theorem local_formula (b : Framing M) (s : H0 M) (i : b.I) (hi : T ≤ b.family i)
    (a : R X T) :
    val (b.frame i) hi ((multiplication b s).map i hi a) = a * resR hi (coefficient b s i) := by
  change val (b.frame i) hi (a • resM le_top s) = _
  rw [map_smul,coefficient_res,smul_eq_mul]

theorem bijective (b : Framing M) (s : H0 M) (hs : ∀ i, IsUnit (coefficient b s i)) :
    (multiplication b s).Bijective := by
  intro i T hi
  let e := Framing.coord (b.frame i) hi
  have hu : IsUnit (resR hi (coefficient b s i)) := (hs i).map _
  constructor
  · intro a d ha
    have h := congrArg (val (b.frame i) hi) ha
    rw [local_formula,local_formula] at h
    exact hu.mul_left_inj.mp h
  intro z
  obtain ⟨v,hv⟩ := hu
  refine ⟨e z * v.inv,e.injective ?_⟩
  change val (b.frame i) hi ((multiplication b s).map i hi _) = e z
  rw [local_formula,← hv,mul_assoc,v.inv_val,mul_one]

theorem of_coefficients (b : Framing M) (s : H0 M) (hs : ∀ i, IsUnit (coefficient b s i)) :
    Generates s := by
  let f := multiplication b s
  refine ⟨f.iso b.total (bijective b s hs),?_⟩
  change f.app b.total (T := ⊤) (1 : R X ⊤) = s
  apply sec_ext b.total
  intro i
  rw [f.formula b.total _ i _ inf_le_right]
  change resR (inf_le_left : (⊤ : Opens X) ⊓ b.family i ≤ ⊤) (1 : R X ⊤) • (resM le_top s : sec M (⊤ ⊓ b.family i)) = _
  rw [map_one,one_smul]

theorem coeff_of_generator (b : Framing M) (s : H0 M) (hs : Generates s) (i : b.I) :
    IsUnit (coefficient b s i) := by
  obtain ⟨e,rfl⟩ := hs
  let U := b.family i
  let r : R X U := e.inv.val.app (op U) (vec (b.frame i) le_rfl 1)
  have he : e.hom.val.app (op U) r = vec (b.frame i) le_rfl 1 :=
    congrArg (fun f : M ⟶ M => f.val.app (op U) (vec (b.frame i) le_rfl 1)) e.inv_hom_id
  have hr : resM (le_top : U ≤ ⊤) (M := M) (e.hom.val.app (op ⊤) (1 : R X ⊤)) =
      e.hom.val.app (op U) (1 : R X U) := by
    have hh := PresheafOfModules.naturality_apply e.hom.val
      (homOfLE (le_top : U ≤ ⊤)).op (1 : R X ⊤)
    exact hh.symm.trans (congrArg (fun z : R X U => e.hom.val.app (op U) z)
      (map_one (resR (le_top : U ≤ ⊤))))
  apply isUnit_iff_exists_inv.mpr
  refine ⟨r,?_⟩
  rw [coefficient,hr,mul_comm,← smul_eq_mul,← map_smul]
  have he' : r • e.hom.val.app (op U) (1 : R X U) = vec (b.frame i) le_rfl 1 := by
    rw [← map_smul]
    exact (congrArg (fun z : R X U => e.hom.val.app (op U) z) (mul_one r)).trans he
  rw [he',val_vec]

theorem generates_iff (b : Framing M) (s : H0 M) :
    Generates s ↔ ∀ i, IsUnit (coefficient b s i) :=
  ⟨coeff_of_generator b s,of_coefficients b s⟩

end DivisorNeighborhoods.Lecture.Line
