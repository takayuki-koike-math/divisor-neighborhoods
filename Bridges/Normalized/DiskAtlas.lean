module

public import Bridges.Normalized.FamilyApplication

/-!
# Closed disk coordinates over the parameter circle in §3

Use the product of the elliptic curve and the parameter circle as the
base. The interior in each fiber is specified by the strict inequality
for the normalized length.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open Set Bundle

abbrev Base := Square × Circle

variable {K : Type} [TopologicalSpace K]

/-- A disk coordinate and its inverse over an open subset of the base. -/
def trivialize (b : K → Base) (hb : Continuous b) (V : Set Base) (ho : IsOpen V)
    (c : K → ClosedDisk) (d : Base × ClosedDisk → K)
    (hc : ContinuousOn c (b ⁻¹' V)) (hd : ContinuousOn d (V ×ˢ (univ : Set ClosedDisk)))
    (hl : ∀ x, b x ∈ V → d (b x,c x) = x)
    (hr : ∀ p : Base × ClosedDisk, p.1 ∈ V → (b (d p),c (d p)) = p) :
    Trivialization ClosedDisk b where
  toFun x := (b x,c x)
  invFun := d
  source := b ⁻¹' V
  target := V ×ˢ univ
  map_source' _ h := ⟨h,trivial⟩
  map_target' p h := by
    change b (d p) ∈ V
    rw [show b (d p) = p.1 from congrArg Prod.fst (hr p h.1)]
    exact h.1
  left_inv' x h := hl x h
  right_inv' p h := hr p h.1
  open_source := ho.preimage hb
  open_target := ho.prod isOpen_univ
  continuousOn_toFun := hb.continuousOn.prodMk hc
  continuousOn_invFun := hd
  baseSet := V
  open_baseSet := ho
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

abbrev interiorFiber (b : K → Base) (l : K → ℝ) (z : Circle) :=
  {x : K // (b x).2 = z ∧ l x < 1}

/-- Restrict to the interiors of the closed tubes, keeping their common
ambient space for the compactness argument. -/
def family (b : K → Base) (l : K → ℝ)
    (e : ∀ _ : Base, Trivialization ClosedDisk b)
    (hm : ∀ p, p ∈ (e p).baseSet)
    (hl : ∀ p x, x ∈ (e p).source → ‖((e p x).2 : ℂ)‖ = l x) :
    FamilyTube (interiorFiber b l) K where
  base := b
  chart := e
  mem := hm
  length := l
  coord := hl
  incl _ := Subtype.val
  embedding _ := Topology.IsEmbedding.subtypeVal
  interior _ := Set.ext fun x => ⟨by rintro ⟨y,rfl⟩; exact y.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩

end DivisorNeighborhoods.Gamma.Family.Tubes
