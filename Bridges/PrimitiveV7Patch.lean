module

public import Bridges.PrimitiveV7Choice
public import Bridges.PrimitiveV7Cutoff

/-!
# Patching the connection near Y as actual smooth one-forms

Each point of the support admits the same formulas for every available
adapted frame. The cutoff is applied only after the germs have been glued.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gluing.Partition
open Filter Set Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000


open ANNS ManifoldExteriorDerivative Primitive Connection

variable {M E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {W : J → Set M} {Y : Set M} {L : Flat.LineCocycle (E := E) W}
    {m q : ℕ} {D : Jet.DivisorData (E := E) Y m} {A : Assembly.Adapted L D q}
    (R : Partition A)
variable {F : Type} {V : M → Type} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [FiberBundle F V]
    {h : ContinuousMetric F V} {σ : ∀ y, V y} (P : Presentation D L h σ)


variable {η ξ : Section (E := E) (M := M) 1}

/-- Realization on the tangent bundle, independent of choices of frames
near the compact set. -/
def Represents (η ξ : Section (E := E) (M := M) 1) : Prop :=
  ∀ (y : Y) (i : Y), y.val ∈ A.U i →
    let e := chartAt E y.val
    coordinate e η =ᶠ[𝓝 (e y)] eta (R.potential i ∘ e.symm) ∧
    coordinate e ξ =ᶠ[𝓝 (e y)] etaBar (R.potential i ∘ e.symm)

omit [NormedAddCommGroup F] [FiberBundle F V] in
include P in
theorem part_near (hq : 0 < q) (hz : ∀ y : Y, σ y = 0) :
    R.Represents (part E R.selected) (bar E R.selected) := by
  intro y i hi e
  have hh := R.select_near P hq y (hz y) hi
  have ht := e.open_target.eventually_mem (e.map_source (mem_chart_source E y.val))
  constructor
  · filter_upwards [ht,hh] with z hz' hs
    exact (coordinate_part R.selected y hz' hs.1).1.trans hs.2.1
  · filter_upwards [ht,hh] with z hz' hs
    exact (coordinate_part R.selected y hz' hs.1).2.trans hs.2.2

omit [NormedAddCommGroup F] [FiberBundle F V] in
include P in
theorem regular_near (hq : 0 < q) (hz : ∀ y : Y, σ y = 0) (h : R.Represents η ξ) :
    ∀ y ∈ Y, ∀ᶠ x in 𝓝 y, Regular η x ∧ Regular ξ x := by
  intro y hy
  let e := chartAt E y
  let t : Y := ⟨y,hy⟩
  obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp (A.cover hy)
  obtain ⟨h₁,h₂⟩ := h t i hi
  have ht := e.continuousAt (mem_chart_source E y)
  filter_upwards [e.open_source.eventually_mem (mem_chart_source E y),
    ht.eventually (R.smooth_potential P hq t (hz t) hi),
    ht.eventually (eventually_eventually_nhds.mpr h₁),
    ht.eventually (eventually_eventually_nhds.mpr h₂)] with x hx hs ha hb
  obtain ⟨ha',hb'⟩ := smooth_eta hs
  exact ⟨⟨y,hx,ha'.congr_of_eventuallyEq ha⟩,⟨y,hx,hb'.congr_of_eventuallyEq hb⟩⟩

omit [FiniteDimensional ℂ E] in
theorem Represents.scale {r : M → ℝ} (h : R.Represents η ξ)
    (hr : ∀ y ∈ Y, ∀ᶠ x in 𝓝 y, r x = 1) :
    R.Represents (fun x => r x • η x) (fun x => r x • ξ x) := by
  intro y i hi e
  obtain ⟨h₁,h₂⟩ := h y i hi
  have ht := Coordinates.pull_eventually E y.val (hr _ y.property)
  constructor
  · filter_upwards [ht,h₁] with z hz he
    rw [scale_coordinate,hz,← he]
    apply ContinuousAlternatingMap.ext
    intro v
    exact one_smul ℝ (coordinate e η z v)
  · filter_upwards [ht,h₂] with z hz he
    rw [scale_coordinate,hz,← he]
    apply ContinuousAlternatingMap.ext
    intro v
    exact one_smul ℝ (coordinate e ξ z v)

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] {O : Set M}

omit [NormedAddCommGroup F] [FiberBundle F V] in
include P in
theorem glue (hq : 0 < q) (hY : IsCompact Y) (hz : ∀ y : Y, σ y = 0)
    (hO : IsOpen O) (ho : Y ⊆ O) :
    ∃ η ξ : Section (E := E) (M := M) 1, Smooth η ∧ Smooth ξ ∧
      (∀ x v, ξ x v = conj (η x v)) ∧
      (∃ K : Set M, IsCompact K ∧ K ⊆ O ∧ ∀ x ∉ K, η x = 0) ∧ R.Represents η ξ := by
  have hp := R.part_near P hq hz
  obtain ⟨r,_,hK,hsub,h₁,hη,hξ⟩ := cutoff_pair hY hO ho (R.regular_near P hq hz hp)
  refine ⟨_,_,hη,hξ,?_,⟨tsupport r,hK,hsub,?_⟩,Represents.scale R hp h₁⟩
  · intro x v
    change r x • bar E R.selected x v = conj (r x • part E R.selected x v)
    rw [bar_apply, Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal]
  · intro x hx
    have hr : r x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
    apply ContinuousAlternatingMap.ext
    intro v
    change r x • part E R.selected x v = 0
    rw [hr,zero_smul]

end DivisorNeighborhoods.Gluing.Partition
