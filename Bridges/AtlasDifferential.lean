module

public import Bridges.GermDerivative
public import Bridges.Subcalculus
public import Bridges.Stokes

/-!
# The graph of the exterior derivative in real charts

A field is given by its values in point frames. At every point in an
ANNS chart we require the local germ and its derivative to agree with
those values after pullback. No smooth trivialization of the tangent
bundle is used.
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


abbrev PointFrames (n : ℕ) (X E : Type) [TopologicalSpace X]
    [ChartedSpace (BoxFormStokes.Model n) X] [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∀ x : X, TangentSpace 𝓘(ℝ,BoxFormStokes.Model n) x ≃L[ℝ] E

/-- Choosing the ring first keeps the function and direct sum instances
aligned when the parity operator is passed to the graph constructor. -/
abbrev Endo (R : Type) [Ring R] := R →+* R
def grade (X E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Endo (X → Total E) where
  toFun a x := sign E (a x)
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' a b := funext fun x => map_mul (sign E) (a x) (b x)

omit [TopologicalSpace X] in
theorem grade_invol (a : X → Total E) : grade X E (grade X E a) = a := by
  funext x
  change sign E (sign E (a x)) = _
  rw [sign,pull_comp,show (-(ContinuousLinearMap.id ℝ E)).comp
    (-(ContinuousLinearMap.id ℝ E)) = ContinuousLinearMap.id ℝ E by ext; simp,pull_id]

namespace PointFrames
variable (L : PointFrames n X E)

def tangent (d : OpenPartialHomeomorph X (BoxFormStokes.Model n)) (y : BoxFormStokes.Model n) :
    BoxFormStokes.Model n →L[ℝ] E :=
  (L (d.symm y)).toContinuousLinearMap.comp (inverseTangent d y)

def coord (L : PointFrames n X E) (d : OpenPartialHomeomorph X (BoxFormStokes.Model n)) :
    (X → Total E) →ₐ[ℂ] (BoxFormStokes.Model n → Total (BoxFormStokes.Model n)) where
  toFun a y := pull (L.tangent d y) (a (d.symm y))
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' a b := funext fun y => map_mul (pull (L.tangent d y)) (a (d.symm y)) (b (d.symm y))
  commutes' z := funext fun y => (pull (L.tangent d y)).commutes z

theorem coord_grade (d : OpenPartialHomeomorph X (BoxFormStokes.Model n)) (a : X → Total E)
    (y : BoxFormStokes.Model n) :
    L.coord d (grade X E a) y = sign _ (L.coord d a y) :=
  (sign_pull _ _).symm

def Derivative (L : PointFrames n X E) (c : A → OpenPartialHomeomorph X (BoxFormStokes.Model n))
    (a b : X → Total E) : Prop :=
  ∀ i y, y ∈ (c i).target → GermD y (L.coord (c i) a) (L.coord (c i) b y)

include C in
theorem coord_inj (i : A) {y : BoxFormStokes.Model n} (hy : y ∈ (c i).target)
    {a b : X → Total E} (he : L.coord (c i) a y = L.coord (c i) b y) :
    a ((c i).symm y) = b ((c i).symm y) := by
  let T := (inverseTangentEquiv (c i) (C.smooth i) hy).trans (L ((c i).symm y))
  apply pull_injective (L.tangent (c i) y) T.symm.toContinuousLinearMap _ he
  apply ContinuousLinearMap.ext
  intro v
  exact T.apply_symm_apply v

include C in
theorem unique {a b d : X → Total E} (h : L.Derivative c a b) (g : L.Derivative c a d) :
    b = d := by
  funext x
  obtain ⟨i,hi⟩ := C.covers x
  have hy := (c i).map_source hi
  have he := L.coord_inj C i hy ((h i _ hy).unique (g i _ hy))
  rwa [(c i).left_inv hi] at he

def rule (L : PointFrames n X E) (C : OrientedAtlasIntegral.OrientedCover c) : Rule (R := X → Total E) (grade X E) where
  graph := L.Derivative c
  unique := L.unique C
  zero := by
    intro i y _
    rw [map_zero,Pi.zero_apply]
    exact GermD.zero
  one := by
    intro i y _
    have hu : L.coord (c i) 1 = 1 := funext fun t => map_one (pull (L.tangent (c i) t))
    rw [hu,map_zero,Pi.zero_apply]
    exact GermD.one
  add := by
    intro a b x y ha hb i t ht
    rw [map_add,map_add,Pi.add_apply]
    exact (ha i t ht).sum (hb i t ht)
  neg := by
    intro a x ha i t ht
    rw [map_neg,map_neg,Pi.neg_apply]
    exact (ha i t ht).neg
  mul := by
    intro a b x y ha hb i t ht
    rw [map_mul,map_add,map_mul,map_mul,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,coord_grade]
    exact (ha i t ht).mul (hb i t ht)

theorem smul {a b : X → Total E} (ha : L.Derivative c a b) (r : ℂ) :
    L.Derivative c (r • a) (r • b) := by
  intro i y hy
  rw [map_smul,map_smul,Pi.smul_apply]
  exact (ha i y hy).smul r

def support (a : X → Total E) : Set X := closure {x | a x ≠ 0}

include C L in
theorem support_derivative {a b : X → Total E} (h : L.Derivative c a b) :
    support b ⊆ support a := by
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  by_contra he
  obtain ⟨i,hi⟩ := C.covers x
  have hy := (c i).map_source hi
  have hd := (c i).continuousAt_symm hy
  have hN : ∀ᶠ t in 𝓝 (c i x), (c i).symm t ∉ support a := by
    apply hd.eventually (p := fun z => z ∉ support a)
    rw [(c i).left_inv hi]
    exact isClosed_closure.isOpen_compl.mem_nhds he
  have hz : L.coord (c i) a =ᶠ[𝓝 (c i x)] 0 := by
    filter_upwards [hN] with t ht
    have heq : a ((c i).symm t) = 0 := by
      by_contra hne
      exact ht (subset_closure hne)
    change pull _ (a _) = 0
    rw [heq,map_zero]
  have heq : L.coord (c i) b (c i x) = L.coord (c i) 0 (c i x) := by
    rw [map_zero,Pi.zero_apply]
    exact ((h i _ hy).localize hz).unique GermD.zero
  have hh := L.coord_inj C i hy heq
  rw [(c i).left_inv hi] at hh
  exact hx hh

end PointFrames
end DivisorNeighborhoods.Kahler
