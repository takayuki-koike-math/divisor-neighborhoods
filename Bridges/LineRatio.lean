module

public import Bridges.LinePicard
public import Bridges.LineNeighborhood

/-!
# Comparison of restricted line bundles

Pointwise equations for the **ambient** holomorphic transitions imply
the corresponding identities on every closed subspace. This includes
all nilpotent directions, even if the reduced set is singular.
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


namespace Frames

/-- Simultaneous refinement of the two atlases with a quotient
transition function in the ambient space. -/
def ratio {κ σ : Type} (F : Frames A ι) (G : Frames A κ) (C : Frames A σ)
    (J : DefiningIdeal A.object) (hF : F.Covers J) (hG : G.Covers J) (hC : C.Covers J)
    (r : σ → ι) (s : σ → κ) (hr : ∀ i, C.U i ≤ F.U (r i)) (hs : ∀ i, C.U i ≤ G.U (s i))
    (hm : ∀ i j (x : X) (hi : x ∈ C.U i) (hj : x ∈ C.U j),
      (C.g i j).val ⟨x,hi,hj⟩ * (G.g (s i) (s j)).val ⟨x,hs i hi,hs j hj⟩ =
        (F.g (r i) (r j)).val ⟨x,hr i hi,hr j hj⟩) :
    System.Ratio (F.system J hF) (G.system J hG) (C.system J hC) := by
  refine ⟨r,s,fun i _ hx => hr i hx,fun i _ hx => hs i hx,?_⟩
  intro i j T hi hj
  let V := C.U i ⊓ C.U j
  let a : V ≤ G.U (s i) ⊓ G.U (s j) := inf_le_inf (hs _) (hs _)
  let b : V ≤ F.U (r i) ⊓ F.U (r j) := inf_le_inf (hr _) (hr _)
  have eq : (show Sections A.object.space V from C.g i j) * cut (R := A.object) a (G.g (s i) (s j)) =
      cut (R := A.object) b (F.g (r i) (r j)) := by
    apply Subtype.ext
    funext p
    change (C.g i j).val p *
      (show A.Ring V from cut (R := A.object) a (G.g (s i) (s j))).val p =
      (show A.Ring V from cut (R := A.object) b (F.g (r i) (r j))).val p
    rw [LocalToJet.cut_apply,LocalToJet.cut_apply]
    exact hm i j p.val p.property.1 p.property.2
  apply Subtype.ext
  funext p
  let x : J.base := p.val
  have hx : x.val ∈ V := ⟨hi p.property,hj p.property⟩
  have he := congrArg (J.proj (R := A.object) (U := V) x hx) eq
  rw [map_mul] at he
  exact (congrArg (C.transition J i j x hx.1 hx.2 * ·)
    (J.proj_res (R := A.object) (homOfLE a) x hx (G.g (s i) (s j))).symm).trans
      (he.trans (J.proj_res (R := A.object) (homOfLE b) x hx (F.g (r i) (r j))))

end Frames
end Line
end DivisorNeighborhoods.Lecture
