module

public import Bridges.TraceResolutionProofV7
public import Bridges.TraceGTSublevelV7

/-!
# Theorem 1.1 with boundary regularity proved
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter Kahler
open scoped Topology InnerProductSpace Manifold ContDiff NNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 240000

open MeasureTheory ANNS.ChapterIII ComplexTangent ComplexGeometry
open Hypersurface Defining Atlas.Pure LeviLeaf Exterior

open AnalyticGeometry
set_option maxRecDepth 6000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] {A : ComplexGeometry.Atlas X} (p : A.Pure n)
    (D : Weil.Divisor A.object) (Ω : TopologicalSpace.Opens X)

local notation "hΩ" => (OnOpen.pure n Ω)

/-- The conclusion without a regularity implication. The auxiliary
Stein cover and sublevel problems are internal to the proof. -/
def DegreeAndNeighborhoods (hn : 2 ≤ n) (hdD : Weil.Effective D)
    (hc : IsConnected (Ω : Set X)) : Prop :=
    letI := p.charted
    letI := p.complex ∞
    letI : LocallyCompactSpace X := A.locallyCompact
    letI : SigmaCompactSpace X := inferInstance
    ∀ {kX : Kahler.Background (H n) X} (hkX : kX.IsKahler),
    LocallyPseudoconvex n Ω →
    let W := Lecture.WeilFrames.choose A hdD
    let Lₓ := W.frames.bundle p
    let Y := Lecture.supportOf A D
    let coverX := W.cover
    let eX := W.frames.equations p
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
    let hne : Nonempty Ω := nonempty_coe_sort.mpr hc.nonempty
    let C := OnOpen.oriented hne G.cover
    let L := OnOpen.restrictLine Ω Lₓ
    let e := OnOpen.restrictEquations Ω eX
    let cover := OnOpen.restrictCover Ω coverX
    let Z := Shrink.inside Ω Y
    ∃ κ : Kahler.Form (H n) Ω, Tensor.Restriction kX κ ∧
    let T := Tensor.trace μ n
    ∃ m : Kahler.Model C (id : Ω → Ω) ν κ.toBackground (LinearEquiv.refl ℂ (H n)),
    ∃ (g : Reference L) (K : Set Ω) (a : Tensor.Space μ n) (R₀ : m.B),
    IsCompact K ∧ Z ⊆ interior K ∧ (∀ x ∉ K, g.radius cover e x ^ 2 = 1 ∧ g.curvature cover x = 0) ∧
    (∀ x, m.ev x R₀ = put (g.curvature cover x)) ∧ m.D.d R₀ = 0 ∧
    SmoothRepresentative μ Ω hΩ (T a) (curvatureTrace κ.toBackground (g.curvature cover)) ∧
    ∃ TD : m.B →+ ℝ, (∀ i, Nonempty (PL.IntegrationData m TD (PL.frame hΩ e i))) ∧
    (∃ t : m.B →+ ℝ, (∀ z, t z = ∫ x, metricLog cover e g x * m.coeff z x ∂ν) ∧
      ∀ v, IsCompact (m.rep.support v) →
        TD v - m.rep.functional (R₀ * v) = t (m.D.ddc v)) ∧
    ∃ TX : mX.B →+ ℝ, DivisorPush G.domain G.cover hkX hd G.volume hne m Y TD TX ∧
    (∀ (TD' : m.B →+ ℝ) (TX' : mX.B →+ ℝ),
      (∀ i, Nonempty (PL.IntegrationData m TD' (PL.frame hΩ e i))) →
      DivisorPush G.domain G.cover hkX hd G.volume hne m Y TD' TX' → TX = TX') ∧
    (∀ v, TX (mX.D.d v) = 0) ∧ Nonempty (Reference Lₓ) ∧
    let q := qOmega (L := Lₓ) G.domain G.cover hkX hd G.volume coverX TX
    (∀ h : Reference Lₓ, q h = TD (R₀ * m.Ω ^ (n-2)) / (n-2).factorial) ∧
    (∀ h h' : Reference Lₓ, q h = q h') ∧
    (∀ h : Reference Lₓ,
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
          ∀ᶠ y in 𝓝 x, sectionLog cover e g' y = ↑(F (chartAt (H n) x y)).re))

/-- Apply the estimates on the positive half of the adapted charts of
Lemma 2.3 to the actual solutions in the proof of Theorem 1.1. -/
theorem theorem_1_1_v7_complete (hn : 2 ≤ n) (hdD : Weil.Effective D)
    (hk : IsCompact (Lecture.supportOf A D)) (hy : IsConnected (Lecture.supportOf A D))
    (hi : Lecture.supportOf A D ⊆ Ω) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty) :
    DegreeAndNeighborhoods p D Ω hn hdD hc := by
  unfold DegreeAndNeighborhoods
  let := p.charted
  let := p.complex ∞
  let : LocallyCompactSpace X := A.locallyCompact
  intro kX hkX hp W Lₓ Y coverX eX
  have H := theorem_1_1_direct_v7 p D Ω hn hdD hk hy hi hc hkΩ he hkX hp
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  intro hd G
  let := G.charts
  let := G.smooth
  intro μ
  let := G.finite
  intro mX
  let := (hΩ).charted
  let := (hΩ).complex ∞
  let : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  intro ν
  let : IsFiniteMeasure ν := finite_volume μ Ω hkΩ
  intro hne C L e cover Z
  obtain ⟨κ,hω,F,s,P,h⟩ := H
  refine ⟨κ,hω,?_⟩
  intro T
  obtain ⟨m,g,K,a,R₀,hK,hZ,hg,hR₀,hcl,hT,TD,hTD,ht,TX,hpush,hu,hc',hm,hq,hi',hfinal⟩ := h
  refine ⟨m,g,K,a,R₀,hK,hZ,hg,hR₀,hcl,hT,TD,hTD,ht,TX,hpush,hu,hc',hm,hq,hi',hfinal ?_⟩
  intro u _ j
  exact Tensor.frontier_smoothness_v7 F G.domain G.cover hkX hd G.volume (by omega) (P j) _

end DivisorNeighborhoods.Trace
