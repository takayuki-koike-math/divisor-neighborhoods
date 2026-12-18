module

public import Bridges.ProofV7Statement
public import Bridges.DistanceV7
public import DivisorNeighborhoods.Order

/-!
# Theorem 1.3 (2) of version 7

Use the same flat extension, generator and infinitesimal neighborhoods as
in part (1). Strict positivity on a complex surface supplies the rank
hypothesis in that theorem. For finite type the two cited theorems of Ueda
are the analytic inputs.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000


open Asymptotics

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure 2)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0))

/-- The failure at order m in the definition preceding Theorem 1.3. -/
def liftFails (m : ℕ) : Prop :=
  ¬ ∃ τ : Line.H0 (Line.comparisonModule h hd ho hc b m),
    Line.Generates τ ∧ restrictComparison h hd ho hc b m τ = τ₀

open Classical in
/-- The first failed order, or infinity. For a smooth reduced curve we
use the identification with Ueda type cited in v7, lines 319–324. -/
def comparisonType : ℝ≥0∞ :=
  if ex : ∃ m, liftFails h hd ho hc b τ₀ m then (Nat.find ex : ℝ≥0∞) else ⊤

theorem comparisonType_eq_top :
    comparisonType h hd ho hc b τ₀ = ⊤ ↔ InfiniteComparison h hd ho hc b τ₀ := by
  classical
  unfold comparisonType
  split
  · rename_i ex
    exact iff_of_false (ENNReal.natCast_ne_top _)
      (fun hi => (Nat.find_spec ex) (hi (Nat.find ex)))
  · rename_i none
    exact ⟨fun _ m => Classical.byContradiction (fun hf => none ⟨m,hf⟩),fun _ => rfl⟩

/-- Smooth and strictly plurisubharmonic on some punctured neighborhood.
Only the restriction to the open submanifold is tested. -/
def strictNear (Y : Set X) (hY : IsClosed Y) (Φ : X → ℝ) : Prop :=
  ∃ U : Set X, ∃ hU : IsOpen U, Y ⊆ U ∧
    let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY⟩
    letI := (Atlas.open_pure h P).charted
    ContMDiff 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ (Φ ∘ (Subtype.val : P → X)) ∧
      ∀ x : P, (complexHessian 2 (Φ ∘ Subtype.val) x).PosDef

/-- The infinite-type step of (2), using (1) with exactly its geometric inputs. -/
theorem surface_criterion_v7 (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    (hτ : Line.Generates τ₀) :
    letI := h.charted
    let F := WeilFrames.choose A hd
    ∀ H₀ : Reference (F.frames.bundle h),
    Order.FiniteTypeCriterion (punctured (supportOf A D))
      (H₀.radius F.cover (F.frames.equations h))
      (strictNear h (supportOf A D) hY.isClosed) (comparisonType h hd ho hc b τ₀) := by
  let := h.charted
  let := h.complex ∞
  intro F H₀ β hβ Φ hΦ ht hg hinf
  obtain ⟨U,hU,hu,hs,hpos⟩ := hΦ
  let Y := supportOf A D
  let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY.isClosed⟩
  let g := Atlas.open_pure h P
  let := g.charted
  let p := (Subtype.val : P → X)
  let near := comap p (𝓝ˢ Y)
  have hm : map p near = punctured Y := map_approach hY.isClosed hU hu
  have hp : Plurisubharmonic g (Φ ∘ p) univ := by
    have hpsh : SmoothPsh (H 2) (Φ ∘ p) univ :=
      (psh_iff isOpen_univ).mpr ⟨hs.contMDiffOn,fun x _ => (hpos x).posSemidef⟩
    intro S hS γ hdγ hγ
    exact ((smooth_psh_iff g isOpen_univ).mp hpsh).2 hS γ hdγ hγ
  have hr : ∀ x : P, 2 ≤ (complexHessian 2 (Φ ∘ p) x).rank := by
    intro x
    rw [Matrix.rank_of_isUnit _ (hpos x).isUnit, Fintype.card_fin]
  have ht' : Tendsto (Φ ∘ p) near atTop := by rw [← tendsto_map'_iff,hm]; exact ht
  obtain ⟨B,hB,hO⟩ := hg.exists_pos
  let r := H₀.radius F.cover (F.frames.equations h)
  have bound : ∀ᶠ x in punctured Y, Φ x ≤ B * r x ^ (-β) := by
    filter_upwards [hO.bound] with x hx
    have hx' : 0 ≤ r x := (H₀.metric F.cover).metricNorm_nonneg x _
    change ‖Φ x‖ ≤ B * ‖r x ^ (-β)‖ at hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx' _)] at hx
    exact (le_abs_self _).trans hx
  rw [← hm,eventually_map] at bound
  obtain ⟨m,_,hf⟩ := theorem_1_3_1_v7 h hd le_rfl hne hk hY hcY hU hu ho hc b τ₀ hτ
    H₀ (Φ ∘ p) hs hp ht' hr hβ ⟨B,hB,bound⟩
  exact hf (((comparisonType_eq_top h hd ho hc b τ₀).mp hinf) m)

/-- The set in the displayed formula of (2), with each potential
defined just on its own punctured neighborhood. -/
def curveExponents (Y : Set X) (hY : IsClosed Y) (r : X → ℝ) : Set ℝ≥0∞ :=
  ENNReal.ofReal '' {β : ℝ | 0 < β ∧
    ∃ U : Set X, ∃ hU : IsOpen U, Y ⊆ U ∧
      let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY⟩
      letI := (Atlas.open_pure h P).charted
      let p := (Subtype.val : P → X)
      let near := comap p (𝓝ˢ Y)
      ∃ Φ : P → ℝ, ContMDiff 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ Φ ∧
        (∀ x, (complexHessian 2 Φ x).PosDef) ∧ Tendsto Φ near atTop ∧
        Φ =O[near] (fun x => r (p x) ^ (-β))}

omit [T2Space X] [SecondCountableTopology X] in
/-- Arbitrary values outside the punctured domain do not affect the
admissible exponents or impose an extension hypothesis on the potential. -/
theorem curveExponents_eq (Y : Set X) (hY : IsClosed Y) (r : X → ℝ) :
    curveExponents h Y hY r = Order.exponents (punctured Y) r (strictNear h Y hY) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨β,⟨hβ,U,hU,hu,Φ,hs,hp,ht,hg⟩,rfl⟩
    let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY⟩
    let p := (Subtype.val : P → X)
    let f := Function.extend p Φ (fun _ => 0)
    have hf : f ∘ p = Φ := Function.extend_comp Subtype.val_injective _ _
    have hm : map p (comap p (𝓝ˢ Y)) = punctured Y := map_approach hY hU hu
    refine ⟨β,⟨hβ,f,⟨U,hU,hu,?_⟩,?_,?_⟩,rfl⟩
    · let := (Atlas.open_pure h P).charted
      change ContMDiff 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ (f ∘ p) ∧
        ∀ x : P, (complexHessian 2 (f ∘ p) x).PosDef
      rw [hf]
      exact ⟨hs,hp⟩
    · rwa [← hm,tendsto_map'_iff,hf]
    · rw [← hm,isBigO_map,hf]
      exact hg
  · rintro _ ⟨β,⟨hβ,Φ,⟨U,hU,hu,hs,hp⟩,ht,hg⟩,rfl⟩
    let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY⟩
    let p := (Subtype.val : P → X)
    have hm : map p (comap p (𝓝ˢ Y)) = punctured Y := map_approach hY hU hu
    rw [← hm,tendsto_map'_iff] at ht
    rw [← hm,isBigO_map] at hg
    exact ⟨β,⟨hβ,U,hU,hu,Φ ∘ p,hs,hp,ht,hg⟩,rfl⟩

/-- In the infinite-type case (1) excludes every admissible exponent. -/
theorem curveExponents_empty (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    (hτ : Line.Generates τ₀) (hi : InfiniteComparison h hd ho hc b τ₀) :
    letI := h.charted
    let F := WeilFrames.choose A hd
    ∀ H₀ : Reference (F.frames.bundle h),
    curveExponents h (supportOf A D) hY.isClosed
      (H₀.radius F.cover (F.frames.equations h)) = ∅ := by
  let := h.charted
  intro F H₀
  rw [curveExponents_eq]
  exact Order.exponents_empty_of_infinite_type
    (surface_criterion_v7 h hd ho hc b τ₀ hne hk hY hcY hτ H₀)
    ((comparisonType_eq_top h hd ho hc b τ₀).mpr hi)

end DivisorNeighborhoods.VersionSeven

namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilFrames Kahler Filter Set Asymptotics
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

variable {X : Type} [MetricSpace X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure 2)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)

/-- Version 7, Theorem 1.3 (2). The only growth theorems supplied here
are Ueda's Theorems 1 and 2 in the finite case. The adapted charts encode
smoothness of the reduced curve and the choice of ambient distance. -/
theorem theorem_1_3_2_v7 (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0)) (hτ : Line.Generates τ₀) :
    letI := h.charted
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    let d := fun p => Metric.infDist p Y
    let ℓ := comparisonType h hd ho hc b τ₀
    let Strict := strictNear h Y hY.isClosed
    ∀ H₀ : Reference (F.frames.bundle h),
    (F.frames.equations h).DistanceCharts →
    (ℓ ≠ ⊤ → Order.UedaExistence (punctured Y) d Strict ℓ.toReal) →
    (ℓ ≠ ⊤ → Order.UedaConstancy (punctured Y) d Strict ℓ.toReal) →
    ℓ = sInf (curveExponents h Y hY.isClosed (H₀.radius F.cover (F.frames.equations h))) := by
  let := h.charted
  let := h.complex ∞
  intro F Y d ℓ Strict H₀ hcharts hupper hlower
  have : (punctured Y).NeBot := by
    apply punctured_nontrivial.mpr
    intro hO
    obtain ⟨x,hx,hx'⟩ := (F.frames.equations h).puncture_nonempty F.cover
      hcY.nonempty hO (Subset.refl Y)
    exact hx' hx
  obtain ⟨hr,ht,h₁,h₂⟩ := distance_comparison F.cover (F.frames.equations h)
    H₀ hY hcY.nonempty hcharts
  rw [curveExponents_eq]
  exact Order.growth_formula_of_comparable ℓ hr ht h₁ h₂ hupper hlower
    (surface_criterion_v7 h hd ho hc b τ₀ hne hk hY hcY hτ H₀)

end DivisorNeighborhoods.VersionSeven
