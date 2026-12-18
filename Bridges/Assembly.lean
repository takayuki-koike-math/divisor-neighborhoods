module

public import Bridges.Flat
public import Bridges.Metric
public import Bridges.Stokes

/-!
# Adapted frames and the local chart estimates of §4
-/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace Ueda Bundle MeasureTheory Asymptotics
open ANNS.HermitianMetric
open scoped Topology Manifold ContDiff ENNReal
namespace DivisorNeighborhoods.Assembly
open DivisorNeighborhoods.Flat.CenterGenerator Jet.Generator

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {M E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {W : J → Set M} {Y : Set M} {L : Flat.LineCocycle (E := E) W}
  {m μ k : ℕ}

/-- An extension of τ in fixed local frames of the comparison bundle. -/
structure Extension (τ : Flat.CenterGenerator Y L) (k : ℕ) where
  coeff : ∀ i, Formal.Section (E := E) Y k (chart Y L i)
  unit : ∀ i, IsUnit (coeff i)
  reduces : ∀ i, Formal.truncate Y (Nat.zero_le _) (chart Y L i) (coeff i) = τ.coeff i
  overlaps : ∀ i j (x : Y) (hi : x ∈ chart Y L i) (hj : x ∈ chart Y L j),
    (coeff i).val ⟨x, hi⟩ =
      Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ,E) Y (x : M) ^ (k + 1))
        (transitionUnit Y L i j x hi hj).val * (coeff j).val ⟨x, hj⟩

variable {τ : Flat.CenterGenerator Y L}

def Extension.jet (T : Extension τ k) (hc : Y ⊆ ⋃ i, W i) :
    Jet.Generator (E := E) Y k J where
  chart := chart Y L
  covers := (τ.toJet hc).covers
  coeff := T.coeff
  unit := T.unit
  transition := transitionUnit Y L
  equation := T.overlaps

/-- Local holomorphic changes of frame with a finite subcover. Only
their overlap discrepancies modulo the divisor ideal power are prescribed. -/
structure Adapted (L : Flat.LineCocycle (E := E) W) (D : Jet.DivisorData (E := E) Y m)
    (q : ℕ) where
  active : Finset Y
  index : Y → J
  U : Y → Set M
  isOpen : ∀ i, IsOpen (U i)
  sub : ∀ i, U i ⊆ W (index i)
  cover : Y ⊆ ⋃ i ∈ active, U i
  f : Y → M → ℂ
  hol : ∀ i, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (f i) (U i)
  nz : ∀ i, ∀ x ∈ U i, f i x ≠ 0
  error : ∀ i j (x : Y) (hi : (x : M) ∈ U i) (hj : (x : M) ∈ U j),
    (transitionUnit Y L (index i) (index j) x (sub i hi) (sub j hj)).val *
      Main.scalarPointGerm (U j) (isOpen j) (f j) (hol j) x hj -
      Main.scalarPointGerm (U i) (isOpen i) (f i) (hol i) x hi ∈ D.ideal x ^ q

theorem adapted_of_extension (D : Jet.DivisorData (E := E) Y m)
    (hc : Y ⊆ ⋃ i, W i) (hY : IsCompact Y)
    (T : Extension τ (Ideals.orderFor m μ)) : Nonempty (Adapted L D (2 * μ + 1)) := by
  obtain ⟨A,s,hs⟩ := (T.jet hc).finite_lifts hY
  refine ⟨{
    active := s
    index := fun i => (A i).index
    U := fun i => (A i).lift.domain ∩ W (A i).index
    isOpen := fun i => (A i).lift.isOpen.inter (L.isOpen _)
    sub := fun _ => inter_subset_right
    cover := ?_
    f := fun i => (A i).lift.func
    hol := fun i => (A i).lift.holomorphic.mono inter_subset_left
    nz := fun i x hx => (A i).lift.nonzero x hx.1
    error := ?_
  }⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr ⟨i, hi, hxi, (A i).lift.trace_subset x ⟨hx,hxi⟩⟩
  · intro i j x hi hj
    exact discrepancy_mem D (A i) (A j) x hi.1 hj.1

/-- The geometric part left after choosing adapted frames. The volume
compatibility, differential calculus, compact supports and pointwise bounds
remain explicit. Stokes and the integral estimates are derived. -/
structure ChartEstimates {X F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] [TopologicalSpace X] [MeasurableSpace X]
    {n : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model n) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {A : Type} {c : A → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model n)}
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)
    (σ : ∀ y, V y) (p : X → M) (ν : Measure X) (u : X → ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (H : X → ι → ℝ) (μ : ℕ) where
  g : ContinuousMetric F V
  B : Type
  [ringB : Ring B]
  calcData : Forms.Calculus B
  realization : Atlas.Representation calcData C
  volume : Transfer.Volume realization.integration ν u
  χ : ℝ → ℝ
  cutoff : Mass.Cutoff χ
  a : ℝ
  ha : 0 ≤ a
  levels : ∀ᶠ s in atTop, ∃ q : Transfer.Level volume (Metric.logWeight g σ p) χ s,
    q.Bounds (Growth.density ∘ H) a μ

end DivisorNeighborhoods.Assembly
