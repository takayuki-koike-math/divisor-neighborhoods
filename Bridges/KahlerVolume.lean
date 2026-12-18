module

public import Bridges.MetricMass
public import Bridges.TangentWedge
public import Bridges.OrientedDomain
public import Bridges.Punctured

/-!
# The volume in the statement of Lemma 4.2

Volume is specified by the integration formula for compactly supported
continuous functions in an oriented real atlas. The square coefficient
is the real coefficient in the actual tangent-space identity.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients Forms Transfer Filter Set MeasureTheory Gluing
open Bundle ANNS.HermitianMetric
open scoped Manifold Topology ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

open ANNS ANNS.OrientedAtlasIntegral
open scoped TangentNorm
variable {E M X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    [TopologicalSpace X] [MeasurableSpace X] {p : X → M} {ν : Measure X}
    {u : M → ℝ} {x : M}

namespace Form
variable (Ω : Form E M)

/-- The measure is represented by ωⁿ/n! in a smooth real atlas. -/
def IsVolume (p : X → M) (ν : Measure X) : Prop :=
  IsFiniteMeasure ν ∧ ν.IsOpenPosMeasure ∧
  ∃ n : ℕ, 2 * Module.finrank ℂ E = n+1 ∧
    ∃ (A : Type) (_ : ChartedSpace (BoxFormStokes.Model n) X)
      (_ : IsManifold 𝓘(ℝ,BoxFormStokes.Model n) ∞ X)
      (c : A → OpenPartialHomeomorph X (BoxFormStokes.Model n))
      (C : OrientedCover c) (U : Domain E c p), U.HasVolume C Ω.toBackground ν

open Classical in
def squareCoefficient (u : M → ℝ) (x : M) : ℝ :=
  if h : SmoothAt E u x then
    (↑(Module.finrank ℂ E - 2).factorial : ℝ) * Trace.wedgeCoefficient (Ω.eigenvalues h)
  else 0

theorem coefficient_spec (hu : SmoothAt E u x) :
    Ω.squareCoefficient u x =
      (↑(Module.finrank ℂ E - 2).factorial : ℝ) * Trace.wedgeCoefficient (Ω.eigenvalues hu) := by
  rw [squareCoefficient,dite_eq_left hu]

theorem square_eq (hn : 2 ≤ Module.finrank ℂ E) (hu : SmoothAt E u x) :
    put (leviForm E u x) * (put (leviForm E u x) *
      put (Ω.sectionForm x) ^ (Module.finrank ℂ E - 2)) =
      (Ω.squareCoefficient u x : ℂ) • Ω.volumeAt x := by
  rw [Ω.coefficient_spec hu,Complex.ofReal_mul,Complex.ofReal_natCast,Ω.square_identity hn hu]

theorem coefficient_nonneg (hu : SmoothAt E u x)
    (hp : ∀ v, 0 ≤ thetaEntry (levi E u x) v) : 0 ≤ Ω.squareCoefficient u x := by
  rw [Ω.coefficient_spec hu]
  have he := hu.real.values_nonneg (Ω.frameAt x) hp
  exact mul_nonneg (Nat.cast_nonneg _) (pair_nonneg he he)

theorem exists_volume [Nonempty X] [BorelSpace X]
    (hn : 1 ≤ Module.finrank ℂ E) (hp : Topology.IsOpenEmbedding p)
    {K : Set M} (hK : IsCompact K) (hi : ∀ x, p x ∈ K) :
    ∃ ν : Measure X, Ω.IsVolume p ν := by
  let b := (Module.finBasis ℂ E).equivFun
  let n := 2 * Module.finrank ℂ E - 1
  have hd : 2 * Fintype.card (Fin (Module.finrank ℂ E)) = n+1 := by
    rw [Fintype.card_fin]; dsimp [n]; omega
  obtain ⟨A,_,cs,im,c,C,U,μ,hμ,hμp,hv⟩ := oriented_domain b hd hp Ω.isKahler hK hi
  exact ⟨μ,hμ,hμp,n,by simpa using hd,A,cs,im,c,C,U,hv⟩

/-- Pointwise vanishing packages the nonnegative integral and the ordinary
real integral, with the integrability assertion included explicitly. -/
structure ZeroMass (p : X → M) (u : M → ℝ) (ν : Measure X) : Prop where
  nonnegative : (∫⁻ x, ENNReal.ofReal (Ω.squareCoefficient u (p x)) ∂ν) = 0
  integrable : Integrable (Ω.squareCoefficient u ∘ p) ν
  integral : (∫ x, Ω.squareCoefficient u (p x) ∂ν) = 0
  coeff_zero : ∀ x, Ω.squareCoefficient u (p x) = 0
  wedge_zero : ∀ x, put (leviForm E u (p x)) * (put (leviForm E u (p x)) *
      put (Ω.sectionForm (p x)) ^ (Module.finrank ℂ E - 2)) = 0
  rank : ∀ x, complexRank E u (p x) ≤ 1

variable [T2Space M] [SigmaCompactSpace M] [BorelSpace X]
    {F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    [FiberBundle F V] [VectorBundle ℂ F V]
    {σ : ∀ y, V y} {h g : ContinuousMetric F V} {K : Set M} {μ : ℕ} {β : ℝ}
open Asymptotics

theorem zero_mass (hn : 2 ≤ Module.finrank ℂ E) (hv : Ω.IsVolume p ν)
    (r : Region σ p K) (hY : IsCompact {y | σ y = 0})
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hlog : Regular E p (potential g σ)) (hs : SmallMetric Ω.toBackground g h σ p μ)
    (hu : Regular E p u) (hp : ∀ x v, 0 ≤ thetaEntry (levi E u (p x)) v)
    (hl : ∃ T : Set M, IsCompact T ∧ T ⊆ {y | σ y = 0} ∪ range p ∧
      ∀ x, p x ∉ T → levi E u (p x) = 0)
    (h₀ : ∀ᶠ x in Metric.nearZeros σ p, 0 ≤ u (p x)) (hb : 0 < β)
    (hg : (u ∘ p) =O[Metric.nearZeros σ p] Order.power (Metric.radius h σ p) β)
    (hμ : β + 1 < (μ : ℝ)) : Ω.ZeroMass p u ν := by
  obtain ⟨hν,hνp,n,hd,A,cs,im,c,C,U,hv'⟩ := hv
  have he := r.open_embedding hY
  have : T2Space X := he.isEmbedding.t2Space
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have : SecondCountableTopology X := he.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : LocallyCompactSpace X := he.locallyCompactSpace
  have : SigmaCompactSpace X := inferInstance
  let b := (Module.finBasis ℂ E).equivFun
  have hc : 2 * Fintype.card (Fin (Module.finrank ℂ E)) = n+1 := by simpa using hd
  have hn' : 2 ≤ Fintype.card (Fin (Module.finrank ℂ E)) := by simpa using hn
  let model := U.model (b := b) C he.continuous Ω.isKahler hc hv'
  have hm := mass_zero_of_small model hn' r hY hσ hlog hs hu hp hl h₀ hb hg hμ
  have hc' := model.continuous_squareDensity u
  have hh : model.squareDensity u = (fun x => ENNReal.ofReal (Ω.squareCoefficient u (p x))) := by
    rw [model.squareDensity_eq hn' hu]
    funext x
    rw [Ω.coefficient_spec (hu x)]
    simp only [Function.comp_apply,Growth.density,Fintype.card_fin]
    rfl
  have ha := (lintegral_eq_zero_iff hc'.measurable).mp hm
  have hz (x : X) : Ω.squareCoefficient u (p x) = 0 := by
    have h0 := congrFun (Measure.eq_of_ae_eq ha hc' continuous_const) x
    rw [hh] at h0
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp h0) (Ω.coefficient_nonneg (hu x) (hp x))
  have hw (x : X) : put (leviForm E u (p x)) * (put (leviForm E u (p x)) *
      put (Ω.sectionForm (p x)) ^ (Module.finrank ℂ E - 2)) = 0 := by
    rw [Ω.square_eq hn (hu x),hz,Complex.ofReal_zero,zero_smul]
  refine ⟨hh ▸ hm,?_,?_,hz,hw,fun x => (Ω.square_zero_iff hn (hu x) (hp x)).mp (hw x)⟩
  · have heq : Ω.squareCoefficient u ∘ p = (fun _ => (0 : ℝ)) := funext hz
    rw [heq]
    exact integrable_zero _ _ _
  · simp [hz]

end Form
end DivisorNeighborhoods.Kahler
