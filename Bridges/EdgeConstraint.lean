module

public import Bridges.EdgeChain

/-!
# Testing two exterior equations by the truncations in v7

The algebraic criterion uses no positivity. Semipositivity is used
only in the further interpretation in terms of complex tangents.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Kahler
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable {n : ℕ} {a d : Piece (H n) 2} {A : Mat n}


open Coefficients
open scoped Topology ContDiff
variable {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X] {u : X → ℝ} {x : X}

/-- Two equations, including the square condition at critical points. -/
def LeviConstraint (n : ℕ) [ChartedSpace (H n) X] (u : X → ℝ) (x : X) : Prop :=
  ddcu n u x ^ 2 = 0 ∧ radial11 n u x * ddcu n u x = 0

theorem LeviConstraint.comp (he : LeviConstraint n u x)
    (hu : SmoothAt (H n) u x) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ddcu n (φ ∘ u) x ^ 2 = 0 := by
  rw [square_reparam hu hφ,he.1,he.2,smul_zero,smul_zero,add_zero]

theorem constraint_iff_truncations (hu : SmoothAt (H n) u x) :
    LeviConstraint n u x ↔ ∀ c : ℝ, ddcu n (Cutoff.truncate c ∘ u) x ^ 2 = 0 := by
  refine ⟨fun he c => he.comp hu (Cutoff.smooth_truncate c),?_⟩
  intro ht
  have hs : ddcu n u x ^ 2 = 0 := by
    let c := u x - 2
    have hl : c + 1 < u x := by unfold c; linarith
    have h := ht c
    rw [ddcu_form,← hessian_covariant (hu.comp (Cutoff.smooth_truncate c)),hu.truncate_eq hl,
      hessian_covariant hu,← ddcu_form] at h
    exact h
  refine ⟨hs,?_⟩
  obtain ⟨c,_,h₁,h₂⟩ := active_truncation (u x)
  have he := ht c
  rw [square_reparam hu (Cutoff.smooth_truncate c),hs,smul_zero,zero_add] at he
  exact (smul_eq_zero.mp he).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr h₁.ne'))
      (Complex.ofReal_ne_zero.mpr h₂.ne'))

theorem constraint_iff_compositions (hu : SmoothAt (H n) u x) :
    LeviConstraint n u x ↔ ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (complexHessian n (φ ∘ u) x).rank ≤ 1 := by
  constructor
  · intro he φ hφ
    exact Nat.lt_succ_iff.mp ((ddcu_power_iff _ _ 2).mp (he.comp hu hφ))
  intro hr
  exact (constraint_iff_truncations hu).mpr fun c =>
    (ddcu_power_iff _ _ 2).mpr (Nat.lt_succ_iff.mpr (hr _ (Cutoff.smooth_truncate c)))

theorem constraint_low (hu : SmoothAt (H n) u x) (hn : n ≤ 1) : LeviConstraint n u x := by
  exact (constraint_iff_compositions hu).mpr fun _ _ =>
    ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin n)).trans hn

theorem constraint_iff_flat (hu : SmoothAt (H n) u x)
    (hp : ∀ v, 0 ≤ thetaEntry (levi (H n) u x) v) :
    LeviConstraint n u x ↔ (complexHessian n u x).rank ≤ 1 ∧ RegularFlat (H n) u x := by
  constructor
  · intro he
    have ht := (constraint_iff_compositions hu).mp he
    have hr (c : ℝ) : (hu.comp (Cutoff.smooth_truncate c)).leviRank ≤ 1 := by
      have h := ht _ (Cutoff.smooth_truncate c)
      have hv := hu.comp (Cutoff.smooth_truncate c)
      rwa [hessian_rank hv,hv.complexRank_eq] at h
    refine ⟨Nat.lt_succ_iff.mp ((ddcu_power_iff _ _ _).mp he.1),?_⟩
    obtain ⟨c,_,h₁,h₂⟩ := active_truncation (u x)
    exact hu.tangent hp h₁ h₂ (hr c)
  rintro ⟨hr,hf⟩
  exact ⟨(ddcu_power_iff _ _ _).mpr (Nat.lt_succ_iff.mpr hr),radial_wedge_of_flat hu hp hf⟩

end DivisorNeighborhoods.Lecture
