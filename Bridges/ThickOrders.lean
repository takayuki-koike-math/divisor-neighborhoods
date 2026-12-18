module

public import Bridges.ThickRestrict

/-!
# Comparing the first failures along Y_k and (j+1)D

Indices start at zero for both filtrations. A prescribed generator on Y
could fail to extend even to D. The two indices coincide for mMax = 1.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open Set Filter TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

open Descent Descent.Frame RankDescent
open OrderedCech OrderedCech.Comparison
set_option backward.defeqAttrib.useBackward true


namespace Line
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {n : ℕ} {ι : Type} {D : Weil.Divisor A.object}


private theorem first_gap {P : ℕ → Prop} {K : ℕ}
    (hp : ∀ {j k}, j ≤ k → P k → P j) (hK : ¬ P K) :
    ∃! l : ℕ, l ≤ K ∧ ∀ k, P k ↔ k < l := by
  classical
  have he : ∃ k, ¬ P k := ⟨K,hK⟩
  have ha : ∀ k, P k ↔ k < Nat.find he := fun k =>
    ⟨fun e => lt_of_not_ge fun hle => Nat.find_spec he (hp hle e),
      fun hlt => of_not_not (Nat.find_min he hlt)⟩
  refine ⟨Nat.find he,⟨Nat.find_min' he hK,ha⟩,?_⟩
  rintro l ⟨_,hl⟩
  exact le_antisymm (le_of_not_gt fun hlt => Nat.find_spec he ((hl _).mpr hlt))
    (le_of_not_gt fun hlt => (lt_irrefl l) ((hl l).mp ((ha _).mpr hlt)))

/-- The first failure pair is ordered as (reduced ideal, divisor ideal). -/
def FailurePair (P Q : ℕ → Prop) (m d : ℕ) (e : ℕ × ℕ) : Prop :=
  e.2 ≤ d ∧ e.2 ≤ e.1 ∧ e.1 ≤ m * (e.2 + 1) - 1 ∧
    (m = 1 → e.1 = e.2) ∧ (P 0 → 1 ≤ e.1) ∧
    (∀ k, P k ↔ k < e.1) ∧ (∀ j, Q j ↔ j < e.2)

theorem paired_orders {P Q : ℕ → Prop} {m d : ℕ}
    (hp : ∀ {j k}, j ≤ k → P k → P j)
    (hq : ∀ {j k}, j ≤ k → Q k → Q j)
    (h₁ : ∀ {j k}, m * (j+1) ≤ k+1 → P k → Q j)
    (h₂ : ∀ j, Q j → P j) (hd : ¬ Q d) :
    ∃! e, FailurePair P Q m d e := by
  obtain ⟨r,⟨hr,hr'⟩,hur⟩ := first_gap hq hd
  have hnr : ¬ Q r := fun he => lt_irrefl _ ((hr' r).mp he)
  have hnl : ¬ P (m * (r+1) - 1) :=
    fun he => hnr (h₁ (by omega) he)
  obtain ⟨l,⟨hl,hl'⟩,hul⟩ := first_gap hp hnl
  have hrl : r ≤ l := le_of_not_gt fun he =>
    lt_irrefl _ ((hl' l).mp (h₂ l ((hr' l).mpr he)))
  refine ⟨(l,r),⟨hr,hrl,hl,?_,(hl' 0).mp,hl',hr'⟩,?_⟩
  · intro hm
    change l = r
    rw [hm,one_mul] at hl
    omega
  rintro ⟨l',r'⟩ ⟨hr'',_,hl'',_,_,h,h'⟩
  have : r' = r := hur r' ⟨hr'',h'⟩
  subst r'
  exact Prod.ext (hul l' ⟨hl'',h⟩) rfl

open WeilOrder
variable (h : A.Pure n) (hd : Weil.Effective D)
    (hY : IsCompact (supportOf A D)) {d : ℕ}

theorem paired_classes (hf : classThick A D d ∉ unitaryThickClasses h hd d) :
    ∃! e, FailurePair
      (fun k => classOn A D k ∈ unitaryClasses h (supportAnalytic A D) k)
      (fun j => classThick A D j ∈ unitaryThickClasses h hd j) (mMax D hY) d e := by
  refine paired_orders ?_ (thick_mono h hd) (to_thick h hd hY) (fun _ => from_thick h hd le_rfl) hf
  exact fun {_ k} a he => (classOn_mem_iff h hd _).mpr
    (flatNear_mono h hd a ((classOn_mem_iff h hd k).mp he))

end Line
end DivisorNeighborhoods.Lecture
