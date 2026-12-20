module

public import Bridges.TraceDegreeProofV7
public import Bridges.TraceResolvedIntegralV7
public import Bridges.LectureGrowth

/-!
# Theorem 1.1 for the given effective Weil divisor

Start with D on X. Apply the direct ANNS formula to its local equations
in (2.8). The ambient current is independent of the local integration
data and compact test decompositions.
The boundary input is used only after the degree comparison.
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

/-- The statement from the Kähler and pseudoconvexity hypotheses onward.
The current and its integration data are constructed before the conditional
application of boundary regularity to the sign and equality assertions. -/
def ResolvedConclusion (hn : 2 ≤ n) (hdD : Weil.Effective D)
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
          ∀ᶠ y in 𝓝 x, sectionLog cover e g' y = ↑(F (chartAt (H n) x y)).re))

/-- Theorem 1.1 with (2.8) constructed directly on the regular parts of
the components. Only the boundary regularity step uses GT 8.13. -/
theorem theorem_1_1_direct_v7 (hn : 2 ≤ n) (hdD : Weil.Effective D)
    (hk : IsCompact (Lecture.supportOf A D)) (hy : IsConnected (Lecture.supportOf A D))
    (hi : Lecture.supportOf A D ⊆ Ω) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty) :
    ResolvedConclusion p D Ω hn hdD hc := by
  unfold ResolvedConclusion
  let := p.charted
  let := p.complex ∞
  let : LocallyCompactSpace X := A.locallyCompact
  intro kX hkX hp W Lₓ Y coverX eX
  have H := theorem_1_1_degree_v7 Ω hkX hn hc hkΩ he hk hy hi W.cover (W.frames.equations p) hp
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
  refine H.elim fun κ hκ => ?_
  have hω := hκ.1
  refine hκ.2.elim fun F hF => hF.elim fun s hs => hs.elim fun P h => ?_
  refine ⟨κ,hω,F,s,P,?_⟩
  intro Q T
  obtain ⟨m,g,K,a,R₀,hK,hZ,hg,hR₀,hcl,hT,hs⟩ := h
  obtain ⟨TD,hTD,ht,TX,hpush,hfinal⟩ := hs
  refine ⟨m,g,K,a,R₀,hK,hZ,hg,hR₀,hcl,hT,TD,hTD,ht,TX,hpush,?_,hfinal⟩
  intro TD' TX' hTD' hpush'
  ext v
  obtain ⟨w,hw,heq⟩ := hpush.test v
  exact (hpush.action v w hw heq).trans
    ((PL.unique_of_integration cover hTD hTD' w hw).trans (hpush'.action v w hw heq).symm)

/-- Compatibility with the earlier statement allowing resolution data. -/
theorem theorem_1_1_resolved_v7 (hn : 2 ≤ n) (hdD : Weil.Effective D)
    (hk : IsCompact (Lecture.supportOf A D)) (hy : IsConnected (Lecture.supportOf A D))
    (hi : Lecture.supportOf A D ⊆ Ω) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (_resolve : 3 ≤ n → PL.SingularResolution (n-1)) :
    ResolvedConclusion p D Ω hn hdD hc :=
  theorem_1_1_direct_v7 p D Ω hn hdD hk hy hi hc hkΩ he

/-- Compatibility with the earlier statement for the ANNS resolution input. -/
theorem theorem_1_1_of_anns_resolution (hn : 3 ≤ n) (hdD : Weil.Effective D)
    (hk : IsCompact (Lecture.supportOf A D)) (hy : IsConnected (Lecture.supportOf A D))
    (hi : Lecture.supportOf A D ⊆ Ω) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (input : Resolution.DesingularizationInput) :
    ResolvedConclusion p D Ω (by omega) hdD hc :=
  theorem_1_1_resolved_v7 p D Ω (by omega) hdD hk hy hi hc hkΩ he
    (fun _ => PL.SingularResolution.of_anns (n-1) input)

end DivisorNeighborhoods.Trace
