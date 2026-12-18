module

public import ANNS.ChapterII.RingedEffective
public import ANNS.ChapterII.RingedTransition

/-!
# Invertible modules from multiplicative transition functions

ANNS II.3 uses additive notation for the Čech complex of units. We
start with the usual multiplicative cocycle law over arbitrary subopens
and recover the actual sheaf of modules with its given frames.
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

/-- Multiplicative descent with its values on subopens. -/
structure System (X : RingedSpace.{0}) where
  I : Type
  U : I → Opens X
  cover : iSup U = ⊤
  unit : ∀ i j, ∀ {T : Opens X}, T ≤ U i → T ≤ U j → (R X T)ˣ
  res : ∀ i j, ∀ {T D : Opens X} (hi : T ≤ U i) (hj : T ≤ U j) (a : D ≤ T),
    resR a (unit i j hi hj).val = (unit i j (a.trans hi) (a.trans hj)).val
  law : ∀ i j k, ∀ {T : Opens X} (hi : T ≤ U i) (hj : T ≤ U j) (hk : T ≤ U k),
    unit i j hi hj * unit j k hj hk = unit i k hi hk

namespace System
variable (c : System X)

def cochain : A (units X) c.U 1 := fun t =>
  Additive.ofMul (c.unit (t 0) (t 1) (T := meet c.U t) (fun _ hx => hx 0) (fun _ hx => hx 1))

theorem cochain_edge (i j : c.I) (hi : T ≤ c.U i) (hj : T ≤ c.U j) :
    edge (units X).obj c.U c.cochain i j hi hj = Additive.ofMul (c.unit i j hi hj) := by
  apply (unitSection X T).injective
  apply Additive.toMul.injective
  apply Units.ext
  exact c.res i j (T := meet c.U ![i,j]) (fun _ hx => hx 0) (fun _ hx => hx 1)
    (fun _ hx b => by fin_cases b <;> first | exact hi hx | exact hj hx)

theorem closed : d (units X) c.U 1 c.cochain = 0 := by
  funext t
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, t = ![i,j,k] :=
    ⟨t 0,t 1,t 2,by funext l; fin_cases l <;> rfl⟩
  let Z := meet c.U ![i,j,k]
  have hi : Z ≤ c.U i := fun _ hx => hx 0
  have hj : Z ≤ c.U j := fun _ hx => hx 1
  have hk : Z ≤ c.U k := fun _ hx => hx 2
  have e := delta_one (units X).obj c.U c.cochain i j k hi hj hk
  unfold part at e
  rw [res_id,cochain_edge,cochain_edge,cochain_edge] at e
  refine e.trans ?_
  have h' : Additive.ofMul (c.unit i j hi hj) + Additive.ofMul (c.unit j k hj hk) =
      Additive.ofMul (c.unit i k hi hk) := congrArg Additive.ofMul (c.law i j k hi hj hk)
  rw [← h']
  change _ = (0 : Additive (R X Z)ˣ)
  abel

def atlas : Descent.Atlas X := ⟨c.I,c.U,c.cover,c.cochain,c.closed⟩

theorem transition (i j : c.I) (hi : T ≤ c.U i) (hj : T ≤ c.U j) :
    c.atlas.g i j hi hj = (c.unit i j hi hj).val :=
  congrArg (fun a => (unitSection X T a).toMul.val) (c.cochain_edge i j hi hj)

abbrev sheaf : Modules.Mod X := c.atlas.moduleSheaf

theorem invertible : Modules.Invertible c.sheaf := c.atlas.invertible

end System

end DivisorNeighborhoods.Lecture.Line
