module

public import Bridges.TraceDirichletLemmaV7
public import Bridges.TracePLSurfaceV7
public import Bridges.TraceFrontierSmoothV7

/-!
# Theorem 1.1 using Poincaré on the connected ambient manifold
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter Kahler
open scoped Topology InnerProductSpace Manifold ContDiff NNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000

open MeasureTheory ANNS.ChapterIII ComplexTangent ComplexGeometry
open Hypersurface Defining Atlas.Pure LeviLeaf Exterior

variable {n : ℕ} {X : Type} [TopologicalSpace X]
    (Ω : TopologicalSpace.Opens X)

variable [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X]
    [SigmaCompactSpace X] [ConnectedSpace X]

variable {I : Type} {U : I → Set Ω} {Y : Set Ω}

local notation "hΩ" => (OnOpen.pure n Ω)

/-- The Poincaré estimate of Lemma 2.1 follows by zero extension. Only
singular components in dimension n ≥ 3 need integration sources in (2.8).
For Lemma 2.3 we use only local smooth extensions at the frontier of each sublevel.
The zero boundary value follows from membership in the Dirichlet graph. -/
theorem theorem_1_1_of_frontier_smoothness {kX : Kahler.Background (H n) X}
    (hkX : kX.IsKahler) (hn : 2 ≤ n) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (hk : IsCompact Y) (hy : IsConnected Y) (cover : ∀ x : Ω, ∃ i, x ∈ U i)
    (hp : LocallyPseudoconvex n Ω) :
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    let hd : 2 * Fintype.card (Fin n) = 2*n-1+1 := by rw [Fintype.card_fin]; omega
    let G := (Ambient.realize hkX hd).some
    letI := G.charts
    letI := G.smooth
    let μ := G.μ
    letI := G.finite
    let mX := G.domain.model (b := LinearEquiv.refl ℂ (H n)) G.cover continuous_id hkX hd G.volume
    letI := (hΩ).charted
    letI := (hΩ).complex ∞
    letI : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
    letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
    letI : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
    let ν := μ.comap (Subtype.val : Ω → X)
    letI : IsFiniteMeasure ν := finite_volume μ Ω hkΩ
    let hne : Nonempty Ω := nonempty_coe_sort.mpr hc.nonempty
    let C := OnOpen.oriented hne G.cover
    ∃ κ : Kahler.Form (H n) Ω, Tensor.Restriction kX κ ∧
    (OnOpen.restrict_domain hne G.domain).HasVolume C κ.toBackground ν ∧
    ∀ {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U} (e : Equations Y L),
    ∃ R : Tensor.Reader κ, R.regular ν ∧
    ∃ F : MetricFrame mX (MetricFrame.Tangent n),
    ∃ _hF : ∀ x, Function.Bijective (F.frame x),
    ∃ s : SteinCover n Ω,
    ∃ P : ∀ j, SteinPotential n ((Ω : Set X) ∩ (s.V j : Set X)),
    let Q := F.operators s
    let T := Tensor.trace μ n
    ∃ m : Kahler.Model C (id : Ω → Ω) ν κ.toBackground (LinearEquiv.refl ℂ (H n)),
    (∀ v : (((OnOpen.restrict_domain hne G.domain).frames C).pair C).forms,
      ∃ w : m.B, (∀ x, m.ev x w = v.val x) ∧
        ∀ x, m.ev x (m.D.d w) = ((((OnOpen.restrict_domain hne G.domain).frames C).pair C).calculus.d v).val x) ∧
    ∃ (g : Reference L) (K : Set Ω) (a : Tensor.Space μ n) (R₀ : m.B),
    IsCompact K ∧ Y ⊆ interior K ∧ (∀ x ∉ K, g.radius cover e x ^ 2 = 1 ∧ g.curvature cover x = 0) ∧
    a.val = R.field μ ⟨g.curvature cover,Tensor.curvature_mem cover g⟩ ∧
    (∀ x, m.ev x R₀ = put (g.curvature cover x)) ∧ m.D.d R₀ = 0 ∧
    SmoothRepresentative μ Ω hΩ (T a) (curvatureTrace κ.toBackground (g.curvature cover)) ∧
    ∀ _hdiv : 3 ≤ n → ∀ i, (PL.frame hΩ e i).SingularSources,
    ∃ TD : m.B →+ ℝ, (∀ i, Nonempty (PL.IntegrationData m TD (PL.frame hΩ e i))) ∧
    (∃ t : m.B →+ ℝ, (∀ z, t z = ∫ x, metricLog cover e g x * m.coeff z x ∂ν) ∧
      ∀ v, IsCompact (m.rep.support v) →
        TD v - m.rep.functional (R₀ * v) = t (m.D.ddc v)) ∧
    ((∀ u, WeakPoisson (dirichletGraph μ F.grad Ω) ((2 : ℝ) • T ((2 * Real.pi) • a)) u →
      ∀ j, Tensor.FrontierSmoothness μ F.grad (P j)
        ((Q j).rhs ((2 : ℝ) • T ((2 * Real.pi) • a)) u)) →
    let q := TD (R₀ * m.Ω ^ (n-2)) / (n-2).factorial
    q ≤ 0 ∧ (q = 0 ↔ Nonempty (UnitaryFrames L)) ∧
      (q = 0 → (𝓝ˢ Y).HasBasis (fun O : Set Ω => IsOpen O ∧ IsConnected O ∧ Y ⊆ O ∧
        IsCompact (closure O) ∧ IsCompact (frontier O) ∧
        SmoothHypersurface (OnOpen.complexAtlas n Ω) (frontier O) ∧
        LeviLeaf.Flat (OnOpen.complexAtlas n Ω) (frontier O)) id) ∧
      (q = 0 → ∃ g' : Reference L, ∀ x, g'.curvature cover x = 0) ∧
      (∀ g' : Reference L, (∀ x, g'.curvature cover x = 0) →
        ExtendedPSH hΩ (sectionLog cover e g') ∧
        LocallyIntegrable (metricLog cover e g') ν ∧
        (∀ᵐ x ∂ν, sectionLog cover e g' x = ↑(metricLog cover e g' x)) ∧
        (∀ z, IsCompact (m.rep.support z) →
          (∫ x, metricLog cover e g' x * m.coeff (m.D.ddc z) x ∂ν) = TD z) ∧
        (∀ x, sectionLog cover e g' x = ⊥ ↔ x ∈ Y) ∧
        ∀ x ∉ Y, ∃ F : H n → ℂ, AnalyticAt ℂ F (chartAt (H n) x x) ∧
          ∀ᶠ y in 𝓝 x, sectionLog cover e g' y = ↑(F (chartAt (H n) x y)).re)) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  intro hd G
  let := G.charts
  let := G.smooth
  intro μ
  let := G.finite
  intro mX
  have hpc := Poincare.energy_poincare G.domain G.cover hkX hd G.volume (by omega)
  have hold := theorem_1_1_of_kahler_form Ω hkX hn hc hkΩ he hk hy cover hp hpc
  let := (hΩ).charted
  let := (hΩ).complex ∞
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  intro ν
  let : IsFiniteMeasure ν := finite_volume μ Ω hkΩ
  intro hne C
  obtain ⟨κ,hω,hv,hκ⟩ := hold
  refine ⟨κ,hω,hv,?_⟩
  intro L e
  obtain ⟨R,hR,F,hF,s,P,h⟩ := hκ e
  refine ⟨R,hR,F,hF,s,P,?_⟩
  intro Q T
  obtain ⟨m,hforms,g,K,a,R₀,hK,hY,hg,ha,hR₀,hdR,hT,hs⟩ := h
  refine ⟨m,hforms,g,K,a,R₀,hK,hY,hg,ha,hR₀,hdR,hT,?_⟩
  intro hdiv
  obtain ⟨TD,hTD,ht,hfinal⟩ := hs
    (fun i => (PL.frame hΩ e i).sources_of_dimension hn (fun h => hdiv h i))
  refine ⟨TD,hTD,ht,fun hb => hfinal ?_⟩
  let : μ.IsOpenPosMeasure := PL.Patch.positive_volume kX G.cover G.domain hkX
    (by simpa using hd) G.volume
  have hcharts (W : TopologicalSpace.Opens X) (hW : IsCompact (closure (W : Set X))) :
      LocalEllipticCharts μ W (OnOpen.pure n W) mX := by
    let : IsFiniteMeasure (μ.comap (Subtype.val : W → X)) := finite_volume μ W hW
    exact LocalOperatorCharts.elliptic μ W (OnOpen.pure n W) mX
      (OnOpen.operator_charts mX G.domain hkX hd G.volume
        (Divergence.coordinate_divergence G.domain G.cover hkX hd G.volume (by omega) W))
  have reg := LocalInteriorRegularity.global μ Ω hΩ
    (LocalEllipticCharts.regularity μ Ω hΩ F (hcharts Ω hkΩ))
  intro u hu j
  have hload : ∃ f, SmoothRepresentative μ Ω hΩ ((2 : ℝ) • T ((2 * Real.pi) • a)) f := by
    rw [map_smul]
    exact ⟨_,(hT.smul μ Ω hΩ (2 * Real.pi)).smul μ Ω hΩ 2⟩
  obtain ⟨f,hf⟩ := reg _ hload u hu
  exact Tensor.BoundarySmoothness.regularity F hcharts
    (Tensor.FrontierSmoothness.smooth F s j hcharts (by omega) hkX hu hf (hb u hu j))

end DivisorNeighborhoods.Trace
