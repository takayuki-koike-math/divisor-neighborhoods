module

public import Bridges.Rotate

/-!
# Closedness of the generators under both graph operations
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Forms ANNS ANNS.ChartTangentMaps Set Filter
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E X A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [TopologicalSpace X] [ChartedSpace (BoxFormStokes.Model n) X]
    {c : A → OpenPartialHomeomorph X (BoxFormStokes.Model n)}
    (C : OrientedAtlasIntegral.OrientedCover c)

open ANNS.BoxFormStokes
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] {p : X → M}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
    {j : ℕ}


omit [FiniteDimensional ℂ E]
namespace PointFrames
variable (L : PointFrames n X E)

theorem closed_two {a : X → Piece E 2} (ha : ∀ x, Real11 (a x))
    (hd : L.Derivative c (put ∘ a) 0) : (L.pair C).Closed (put ∘ a) 0 0 0 := by
  exact (L.rule C).closed_fixed grade_invol (turn X E) turn_inj turn_grade scale scale_ne
    (grade_two a) (turn_two ha) hd

theorem closed_scalar {f : X → ℝ} {g : X → E →L[ℝ] ℝ} {t : X → Piece E 2}
    (hr : ∀ x, Real11 (t x))
    (hd : L.Derivative c (fun x => put (scalar (f x : ℂ))) (fun x => put (first (g x))))
    (ht : L.Derivative c (fun x => put (conjugateDiff (g x))) (put ∘ t)) :
    (L.pair C).Closed (fun x => put (scalar (f x : ℂ)))
      (fun x => put (first (g x))) (fun x => put (conjugateDiff (g x))) (put ∘ t) := by
  let a : X → Total E := fun x => put (scalar (f x : ℂ))
  let u : X → Total E := fun x => put (first (g x))
  let v : X → Total E := fun x => put (conjugateDiff (g x))
  let w := put ∘ t
  have h₁ : L.Derivative c u 0 := L.square (t := fun x => first (g x)) hd
  have h₂ : L.Derivative c w 0 := L.square ht
  have ha : turn X E a = a := by
    funext x
    change pull _ (put (scalar _)) = _
    rw [pull_put]
    rfl
  have hu : turn X E u = (-scale) • v := by
    funext x
    change pull _ (put (first _)) = (-scale) • put (conjugateDiff _)
    rw [pull_put,pull_first,map_smul]
  have hv : scale • turn X E v = u := by
    funext x
    change scale • pull _ (put (conjugateDiff _)) = put (first _)
    rw [pull_put,← map_smul,pull_dc]
  have hw : turn X E w = w := turn_two hr
  exact (L.rule C).closed_generator grade_invol (turn X E) turn_inj turn_grade scale scale_ne
    (fun h z => L.smul h z) (a := a) (u := u) (v := v) (w := w)
    hd h₁ ht h₂ (grade_zero (fun x => scalar (f x : ℂ)))
    (grade_one (fun x => first (g x))) (grade_one (fun x => conjugateDiff (g x)))
    (grade_two t) ha hu hv hw

end PointFrames
end DivisorNeighborhoods.Kahler
