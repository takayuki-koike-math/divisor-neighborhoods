module

public import Bridges.Cartier

/-!
# From Cartier equations to the stalk data of Lemma 4.1

The analytic Nullstellensatz and ANNS III.1.33, transported back through
the manifold chart, give both products. The common exponent was obtained
from compactness and orders on parallel lines.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Filter Set Ueda
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y : Set M} {x z : M} {m : ℕ}

variable {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}

namespace Equations
variable (D : Equations Y L)

structure Factors (D : Equations Y L) (m : ℕ) (y : Y) where
  ideal : Ideal (Jet.HolGerm (E := E) y.val)
  indices : Finset ℕ
  component : ℕ → Ideal (Jet.HolGerm (E := E) y.val)
  mult : ℕ → ℕ
  bounds : ∀ i ∈ indices, 1 ≤ mult i ∧ mult i ≤ m
  reduced : centerStalkIdeal 𝓘(ℂ,E) Y y.val = ∏ i ∈ indices, component i
  weighted : ideal = ∏ i ∈ indices, component i ^ mult i
  ideal_eq : ∀ (j : J) (hj : y.val ∈ W j), ideal = Ideal.span {D.germ j y.val hj}

theorem factors (y : Y) (hy : D.BoundedAt m y.val) : Nonempty (D.Factors m y) := by
  obtain ⟨z,i,hz,hi,ha,hn,hk⟩ := hy
  let c := chartAt E z
  let S := c.symm ⁻¹' Y
  let p : S := ⟨c y.val,by
    change c.symm (c y.val) ∈ Y
    rw [c.left_inv hz]
    exact y.property⟩
  have hs : ∀ᶠ v in 𝓝 p.val, v ∈ S ↔ D.expr z i v = 0 := by
    filter_upwards [(ChartStalk.tendsto hz).eventually ((L.isOpen i).eventually_mem hi)]
      with v hv
    exact D.support i _ hv
  let e : Comparison.Equation p m := ⟨D.expr z i,ha,hs,hn,hk⟩
  let T := ChartStalk.transport hz
  refine ⟨⟨T e.ideal,Comparison.indices e.factors,fun j => T (e.component j),
    e.mult,e.bounds,?_,?_,?_⟩⟩
  · change centerStalkIdeal 𝓘(ℂ,E) Y y.val = ∏ j ∈ Comparison.indices e.factors, T (e.component j)
    rw [ChartStalk.center_eq hz Y,← map_prod]
    exact congrArg T e.reduced
  · rw [e.weighted,map_prod]
    exact Finset.prod_congr rfl fun j _ => map_pow T _ _
  · intro j hj
    rw [D.germ_span hj hi,e.ideal_eq]
    unfold T ChartStalk.transport
    rw [Ideal.mapHom_apply,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun a => Ideal.span {a})
      (ChartStalk.pull_rep hz (D.germ i y.val hi) (D.w i) rfl ha)

/-- The ideal on the right is independent of the adapted chart used
for the multiplicity estimate on the left. -/
theorem divisor_data (hY : IsCompact Y) (hc : Y ⊆ ⋃ i, W i) :
    ∃ (m : ℕ) (A : Jet.DivisorData (E := E) Y m),
      ∀ (j : J) (y : Y) (hj : y.val ∈ W j),
        A.ideal y = Ideal.span {D.germ j y.val hj} := by
  obtain ⟨k,hk,he⟩ := D.uniform_bound hY hc
  let a := fun y : Y => (D.factors y (he y.val y.property)).some
  exact ⟨k,⟨hk,fun y => (a y).ideal,fun y => (a y).indices,fun y => (a y).component,
    fun y => (a y).mult,fun y => (a y).bounds,fun y => (a y).reduced,fun y => (a y).weighted⟩,
    fun j y => (a y).ideal_eq j⟩

end Equations
end DivisorNeighborhoods
