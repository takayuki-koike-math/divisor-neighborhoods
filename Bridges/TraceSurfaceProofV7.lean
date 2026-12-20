module

public import Bridges.TraceDegreeProofV7
public import Bridges.TraceSurfaceIdentificationV7

/-!
# Theorem 1.1 on a surface, with the classical intersection number

Use the local equations of the given effective Weil cycle. The equality
of the two numbers is obtained before using boundary regularity.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter Kahler
open scoped Topology InnerProductSpace Manifold ContDiff NNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 430000

open MeasureTheory ANNS.ChapterIII ComplexTangent ComplexGeometry
open Hypersurface Defining Atlas.Pure LeviLeaf Exterior

open AnalyticGeometry
set_option maxRecDepth 6000

variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    {A : ComplexGeometry.Atlas X} (p : A.Pure 2) (D : Intersection.Cycle A.object)
    (Ω : TopologicalSpace.Opens X)
local notation "hΩ" => (OnOpen.pure 2 Ω)

theorem theorem_1_1_surface_v7 (hdD : Weil.Effective D.val)
    (hy : IsConnected (Lecture.supportOf A D.val)) (hi : Lecture.supportOf A D.val ⊆ Ω)
    (hc : IsConnected (Ω : Set X)) (hkΩ : IsCompact (closure (Ω : Set X)))
    (he : (closure (Ω : Set X))ᶜ.Nonempty) :
    letI := p.charted
    letI := p.complex ∞
    letI : LocallyCompactSpace X := A.locallyCompact
    letI : SigmaCompactSpace X := inferInstance
    ∀ {kX : Kahler.Background (H 2) X} (hkX : kX.IsKahler),
    LocallyPseudoconvex 2 Ω →
    let W := Lecture.WeilFrames.choose A hdD
    let Lₓ := W.frames.bundle p
    let Y := Lecture.supportOf A D.val
    let coverX := W.cover
    let eX := W.frames.equations p
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    let hd : 2 * Fintype.card (Fin 2) = 2*2-1+1 := by decide
    let G := (Ambient.realize hkX hd).some
    letI := G.charts
    letI := G.smooth
    let μ := G.μ
    letI := G.finite
    let mX := G.domain.model (b := LinearEquiv.refl ℂ (H 2)) G.cover continuous_id hkX hd G.volume
    letI := (hΩ).charted
    letI := (hΩ).complex ∞
    letI : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H 2) X
    letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H 2) X
    letI : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
    let ν := μ.comap (Subtype.val : Ω → X)
    letI : IsFiniteMeasure ν := finite_volume μ Ω hkΩ
    let hne : Nonempty Ω := nonempty_coe_sort.mpr hc.nonempty
    let C := OnOpen.oriented hne G.cover
    let L := OnOpen.restrictLine Ω Lₓ
    let e := OnOpen.restrictEquations Ω eX
    let cover := OnOpen.restrictCover Ω coverX
    let Z := Shrink.inside Ω Y
    ∃ κ : Kahler.Form (H 2) Ω, Tensor.Restriction kX κ ∧
    ∃ F : MetricFrame mX (MetricFrame.Tangent 2),
    ∃ s : SteinCover 2 Ω,
    ∃ P : ∀ j, SteinPotential 2 ((Ω : Set X) ∩ (s.V j : Set X)),
    let Q := F.operators s
    let T := Tensor.trace μ 2
    ∃ m : Kahler.Model C (id : Ω → Ω) ν κ.toBackground (LinearEquiv.refl ℂ (H 2)),
    ∃ (g : Reference L) (K : Set Ω) (a : Tensor.Space μ 2) (R₀ : m.B),
    IsCompact K ∧ Z ⊆ interior K ∧ (∀ x ∉ K, g.curvature cover x = 0) ∧
    (∀ x, m.ev x R₀ = put (g.curvature cover x)) ∧ m.D.d R₀ = 0 ∧
    SmoothRepresentative μ Ω hΩ (T a) (curvatureTrace κ.toBackground (g.curvature cover)) ∧
    ∃ TD : m.B →+ ℝ, (∀ i, Nonempty (PL.IntegrationData m TD (PL.frame hΩ e i))) ∧
    ∃ TX : mX.B →+ ℝ, DivisorPush G.domain G.cover hkX hd G.volume hne m Y TD TX ∧
    (∀ v, TX (mX.D.d v) = 0) ∧ Nonempty (Reference Lₓ) ∧
    let q := Surface.selfIntersection p D
    (∀ h : Reference Lₓ, qOmega G.domain G.cover hkX hd G.volume coverX TX h = (q : ℝ)) ∧
    ((∀ u, WeakPoisson (dirichletGraph μ F.grad Ω) ((2 : ℝ) • T ((2 * Real.pi) • a)) u →
      ∀ j, Tensor.FrontierSmoothness μ F.grad (P j)
        ((Q j).rhs ((2 : ℝ) • T ((2 * Real.pi) • a)) u)) →
    q ≤ 0 ∧ (q = 0 ↔ Nonempty (UnitaryFrames L))) := by
  let := p.charted
  let := p.complex ∞
  let : LocallyCompactSpace X := A.locallyCompact
  intro kX hkX hp W Lₓ Y coverX eX
  have H := theorem_1_1_degree_v7 Ω hkX (by decide) hc hkΩ he D.compact hy hi W.cover (W.frames.equations p) hp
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
  obtain ⟨TD,hTD,⟨t,_,ht⟩,TX,hpush,hclosed,hmetric,_,_,hfinal⟩ :=
    hs (fun hn => False.elim ((by decide : ¬ 3 ≤ 2) hn))
  have hq := Surface.qOmega_selfIntersection p D W G.cover hne hi G.domain hkX hd
    G.volume m hω g TD t R₀ hR₀ hcl ht TX hpush hclosed
  refine ⟨m,g,K,a,R₀,hK,hZ,fun x hx => (hg x hx).2,hR₀,hcl,hT,TD,hTD,TX,hpush,hclosed,hmetric,hq,?_⟩
  intro hb
  have hres := hfinal hb hmetric.some
  rw [hq] at hres
  simpa only [Int.cast_nonpos,Int.cast_eq_zero] using And.intro hres.1 hres.2.1

end DivisorNeighborhoods.Trace
