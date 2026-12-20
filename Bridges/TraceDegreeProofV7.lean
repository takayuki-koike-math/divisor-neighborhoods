module

public import Bridges.TracePoincareProofV7
public import Bridges.TraceDegreeIdentificationV7

/-!
# Theorem 1.1 with the degree defined on X

The conclusion is stated for every ambient reference metric. The
equality with the compact pairing on Ω and independence of the metric
are obtained before the appeal to boundary regularity.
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

variable {I : Type} {U : I → Set X} {Y : Set X}
    {Lₓ : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}

local notation "hΩ" => (OnOpen.pure n Ω)

omit [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X] in
theorem inside_connected (hi : Y ⊆ Ω) (hy : IsConnected Y) :
    IsConnected (Shrink.inside Ω Y) := by
  let := isConnected_iff_connectedSpace.mp hy
  let f : Y → Ω := fun y => ⟨y.val,hi y.property⟩
  have hf : Continuous f := continuous_subtypeVal.subtype_mk _
  have he : Set.range f = Shrink.inside Ω Y := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property
    intro h
    exact ⟨⟨y.val,h⟩,rfl⟩
  rw [← he]
  exact isConnected_range hf

/-- The degree from the introduction is the one used in (2.9).
All metrics on the ambient divisor line give the same value. -/
theorem theorem_1_1_degree_v7 {kX : Kahler.Background (H n) X}
    (hkX : kX.IsKahler) (hn : 2 ≤ n) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (hk : IsCompact Y) (hy : IsConnected Y) (hi : Y ⊆ Ω)
    (coverX : ∀ x : X, ∃ i, x ∈ U i) (eX : Equations Y Lₓ)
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
    let L := OnOpen.restrictLine Ω Lₓ
    let e := OnOpen.restrictEquations Ω eX
    let cover := OnOpen.restrictCover Ω coverX
    let Z := Shrink.inside Ω Y
    ∃ κ : Kahler.Form (H n) Ω, Tensor.Restriction kX κ ∧
    ∃ F : MetricFrame mX (MetricFrame.Tangent n),
    ∃ s : SteinCover n Ω,
    ∃ P : ∀ j, SteinPotential n ((Ω : Set X) ∩ (s.V j : Set X)),
    let Q := F.operators s
    let T := Tensor.trace μ n
    ∃ m : Kahler.Model C (id : Ω → Ω) ν κ.toBackground (LinearEquiv.refl ℂ (H n)),
    ∃ (g : Reference L) (K : Set Ω) (a : Tensor.Space μ n) (R₀ : m.B),
    IsCompact K ∧ Z ⊆ interior K ∧ (∀ x ∉ K, g.radius cover e x ^ 2 = 1 ∧ g.curvature cover x = 0) ∧
    (∀ x, m.ev x R₀ = put (g.curvature cover x)) ∧ m.D.d R₀ = 0 ∧
    SmoothRepresentative μ Ω hΩ (T a) (curvatureTrace κ.toBackground (g.curvature cover)) ∧
    ∀ _hdiv : 3 ≤ n → ∀ i, (PL.frame hΩ e i).SingularSources,
    ∃ TD : m.B →+ ℝ, (∀ i, Nonempty (PL.IntegrationData m TD (PL.frame hΩ e i))) ∧
    (∃ t : m.B →+ ℝ, (∀ z, t z = ∫ x, metricLog cover e g x * m.coeff z x ∂ν) ∧
      ∀ v, IsCompact (m.rep.support v) →
        TD v - m.rep.functional (R₀ * v) = t (m.D.ddc v)) ∧
    ∃ TX : mX.B →+ ℝ, DivisorPush G.domain G.cover hkX hd G.volume hne m Y TD TX ∧
    (∀ v, TX (mX.D.d v) = 0) ∧ Nonempty (Reference Lₓ) ∧
    let q := qOmega G.domain G.cover hkX hd G.volume coverX TX
    (∀ h, q h = TD (R₀ * m.Ω ^ (n-2)) / (n-2).factorial) ∧
    (∀ h h', q h = q h') ∧
    ((∀ u, WeakPoisson (dirichletGraph μ F.grad Ω) ((2 : ℝ) • T ((2 * Real.pi) • a)) u →
      ∀ j, Tensor.FrontierSmoothness μ F.grad (P j)
        ((Q j).rhs ((2 : ℝ) • T ((2 * Real.pi) • a)) u)) →
    ∀ h : Reference Lₓ,
    q h ≤ 0 ∧ (q h = 0 ↔ Nonempty (UnitaryFrames L)) ∧
      (q h = 0 → (𝓝ˢ Z).HasBasis (fun O : Set Ω => IsOpen O ∧ IsConnected O ∧ Z ⊆ O ∧
        IsCompact (closure O) ∧ IsCompact (frontier O) ∧
        SmoothHypersurface (OnOpen.complexAtlas n Ω) (frontier O) ∧
        LeviLeaf.Flat (OnOpen.complexAtlas n Ω) (frontier O)) id) ∧
      (q h = 0 → ∃ g' : Reference L, ∀ x, g'.curvature cover x = 0) ∧
      (∀ g' : Reference L, (∀ x, g'.curvature cover x = 0) →
        ExtendedPSH hΩ (sectionLog cover e g') ∧
        LocallyIntegrable (metricLog cover e g') ν ∧
        (∀ᵐ x ∂ν, sectionLog cover e g' x = ↑(metricLog cover e g' x)) ∧
        (∀ z, IsCompact (m.rep.support z) →
          (∫ x, metricLog cover e g' x * m.coeff (m.D.ddc z) x ∂ν) = TD z) ∧
        (∀ x, sectionLog cover e g' x = ⊥ ↔ x ∈ Z) ∧
        ∀ x ∉ Z, ∃ F : H n → ℂ, AnalyticAt ℂ F (chartAt (H n) x x) ∧
          ∀ᶠ y in 𝓝 x, sectionLog cover e g' y = ↑(F (chartAt (H n) x y)).re)) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  intro hd G
  let := G.charts
  let := G.smooth
  intro μ
  let := G.finite
  intro mX
  have hk' := Shrink.compact hi hk
  have hold := theorem_1_1_of_frontier_smoothness Ω hkX hn hc hkΩ he hk'
    (inside_connected Ω hi hy) (OnOpen.restrictCover Ω coverX) hp
  let := (hΩ).charted
  let := (hΩ).complex ∞
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  intro ν
  let : IsFiniteMeasure ν := finite_volume μ Ω hkΩ
  intro hne C L e cover Z
  obtain ⟨κ,hω,hv,hκ⟩ := hold
  obtain ⟨_,_,F,_,s,P,h⟩ := hκ e
  refine ⟨κ,hω,F,s,P,?_⟩
  intro Q T
  obtain ⟨m,hforms,g,K,a,R₀,hK,hY,hg,_,hR₀,hdR,hT,hs⟩ := h
  refine ⟨m,g,K,a,R₀,hK,hY,hg,hR₀,hdR,hT,?_⟩
  intro hdiv
  obtain ⟨TD,hTD,⟨t,htLog,ht⟩,hfinal⟩ := hs hdiv
  have pl : LocalPL m TD e := PL.localPL cover e (OnOpen.restrict_domain hne G.domain)
    κ.isKahler hv (fun i => ⟨_,hTD i⟩)
  obtain ⟨TX,hpush⟩ := ambient_divisor G.domain G.cover hkX hd G.volume hne m
    coverX eX hk' (fun v => (hforms v).imp (fun _ hw => hw.1)) TD pl
  have hcl : ∀ v, TX (mX.D.d v) = 0 := by
    apply DivisorPush.closed G.domain G.cover hkX hd G.volume hne m hpush hk'
      (divisor_closed m TD t R₀ hdR (fun x => ⟨_,hR₀ x⟩) ht)
    intro v
    obtain ⟨w,_,hw⟩ := hforms (OnOpen.restrictForm hne G.domain G.cover v)
    exact ⟨w,fun x => (hw x).trans (OnOpen.restrictForm_d hne G.domain G.cover v x)⟩
  have hq := qOmega_eq G.domain G.cover hkX hd G.volume hne m coverX hω hk' g hK
    (fun x hx => (hg x hx).2) TD t R₀ hR₀ hdR ht TX hpush
  refine ⟨TD,hTD,⟨t,htLog,ht⟩,TX,hpush,hcl,Lₓ.exists_reference coverX,hq,
    qOmega_independent G.domain G.cover hkX hd G.volume coverX TX hcl,?_⟩
  intro hb h'
  rw [hq h']
  exact hfinal hb

end DivisorNeighborhoods.Trace
