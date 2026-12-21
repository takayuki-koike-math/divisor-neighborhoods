module

public import Bridges.Normalized.GammaExample
public import Mathlib.Algebra.AlgebraicCard

/-!
# Choosing the parameter of the example in §3

Keep all the open tube conditions of v7. Impose the additional open
conditions around the roots of unity and avoid the countably many
algebraic parameters in the same Baire argument.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open Set

/-- Every point of the parameter circle is approached by other points,
using the two dense sets in the proof of Lemma 3.1. -/
private theorem away_dense (x : ℂ) : Dense {z : Circle | (z : ℂ) ≠ x} := by
  by_cases hx : ∃ a : Circle, RootParameter a ∧ (a : ℂ) = x
  · obtain ⟨a,ha,rfl⟩ := hx
    refine dense_nonroots.mono ?_
    intro z hz he
    exact hz ((Subtype.ext he : z = a).symm ▸ ha)
  · exact dense_rootParameters.mono fun z hz he => hx ⟨z,hz,he⟩

theorem choose_cycle_parameter (G S : ℕ → Set Circle)
    (ho : ∀ j, IsOpen (G j)) (hr : ∀ j z, RootParameter z → z ∈ G j)
    (so : ∀ j, IsOpen (S j)) (sr : ∀ j z, RootParameter z → z ∈ S j) :
    ∃ z : Circle, (∀ j, z ∈ G j) ∧ (∀ j, z ∈ S j) ∧
      ¬ RootParameter z ∧ Transcendental ℚ (z : ℂ) := by
  let P := {x : ℂ | IsAlgebraic ℚ x}
  let : Countable P := (Algebraic.countable ℚ ℂ).to_subtype
  let D (j : ℕ) := (G j ∩ S j) ∩ {z : Circle | z ^ (j+1) ≠ 1}
  have op (j : ℕ) : IsOpen (D j) :=
    ((ho j).inter (so j)).inter (isOpen_ne_fun (continuous_id.pow (j+1)) continuous_const)
  have hd : Dense {z : Circle | (∀ j, z ∈ G j ∩ S j) ∧ ¬ RootParameter z} :=
    dense_goodParameters (fun j => G j ∩ S j)
      (fun j => (ho j).inter (so j)) (fun j z hz => ⟨hr j z hz,sr j z hz⟩)
  have dd (j : ℕ) : Dense (D j) :=
    hd.mono (by
      intro z h
      exact ⟨h.1 j,fun he => h.2 ⟨j+1,j.succ_pos,he⟩⟩)
  let A (i : ℕ × P) := D i.1 ∩ {z : Circle | (z : ℂ) ≠ i.2.val}
  have hA (i : ℕ × P) : IsOpen (A i) :=
    (op i.1).inter (isOpen_ne_fun continuous_subtypeVal continuous_const)
  have dA (i : ℕ × P) : Dense (A i) :=
    (dd i.1).inter_of_isOpen_left (away_dense _) (op i.1)
  obtain ⟨z,hz⟩ := (dense_iInter_of_isOpen hA dA).nonempty
  have h := mem_iInter.mp hz
  have hd' (j : ℕ) : z ∈ D j := (h (j,⟨0,isAlgebraic_zero⟩)).1
  refine ⟨z,fun j => (hd' j).1.1,fun j => (hd' j).1.2,?_,?_⟩
  · rintro ⟨_ | j,hj,he⟩
    · exact (lt_irrefl 0) hj
    · exact (hd' j).2 he
  · intro e
    exact (h (0,⟨z,e⟩)).2 rfl

end DivisorNeighborhoods.Gamma.Family.Tubes
