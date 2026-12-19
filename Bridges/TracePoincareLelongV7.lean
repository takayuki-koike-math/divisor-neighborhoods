module

public import Bridges.TraceLogMeasureV7
public import ANNS.ChapterIII.LelongPoincare

/-!
# The local Poincaré–Lelong step in (2.8)

ANNS III.2.99 applies to the principal Weil divisor on a trivializing
open, with all multiplicities. We use its chart action on a horizontal
test, then pass from Lebesgue measure to the volume used in Section 2.
The only test identifications below concern smooth forms.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

namespace PL
open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry Integration Source
open Lelong DivisorCurrent Plurisubharmonic.Representation
open scoped Classical

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {ν : Measure X}

/-- A trivializing open viewed as an ANNS complex manifold. -/
structure Patch (n : ℕ) (X : Type) [TopologicalSpace X] where
  R : LocRingSpC
  h : IsComplexManifold R
  a : h.chart.atlas.Pure n
  C : Centers h a
  K : CompactExhaustion R.space
  j : R.space → X
  emb : Topology.IsOpenEmbedding j

variable {P : Patch n X}

/-- The volume density in a chart is independent of the divisor. -/
structure Chart (P : Patch n X) (ν : Measure X) where
  q : P.R.space
  coord : X → H n
  left : ∀ z ∈ (P.a.coord q).target, coord (P.j ((P.a.coord q).symm z)) = z
  measurable : MeasurableEmbedding (fun z : Lelong.domain P.h P.a q =>
    P.j ((P.a.coord q).symm z))
  jac : X → ℝ≥0
  meas : Measurable jac
  volume_eq : ν.withDensity (fun x => (jac x : ℝ≥0∞)) =
    Measure.map (fun z : Lelong.domain P.h P.a q => P.j ((P.a.coord q).symm z))
      (Measure.comap Subtype.val (volume : Measure (H n)))

/-- A scalar coefficient multiplying the pullback of the real base volume
of a linear projection, as in the chart tests for III.2.99. -/
structure Row (P : Patch n X) (ν : Measure X) extends Chart P ν where
  β : H n ≃L[ℂ] ℂ × H (n-1)
  φ : Bidegree.Test (Lelong.domain P.h P.a q)

namespace Row
variable (r : Row P ν)

def test : Test P.h P.a P.C P.K ((n-1)*2) :=
  (horizontal_exists P.h P.a P.C P.K r.q (proj r.β) (split_proj r.β)
    r.φ r.φ.contDiff r.φ.tsupport_subset r.φ.hasCompactSupport).choose

theorem horizontal : Horizontal P.h P.a P.C P.K r.q (proj r.β) r.φ r.test :=
  (horizontal_exists P.h P.a P.C P.K r.q (proj r.β) (split_proj r.β)
    r.φ r.φ.contDiff r.φ.tsupport_subset r.φ.hasCompactSupport).choose_spec

/-- Real top coefficient of the horizontal test after applying dd^c.
The projection Jacobian comes from ANNS's complex line decomposition. -/
def top (z : H n) : ℝ :=
  ((factor r.β : ℝ) / Real.pi) * (contractTest (dir r.β) r.φ z).re

def density (x : X) : ℝ := (r.jac x : ℝ) * r.top (r.coord x)

theorem transport (u : X → ℝ) (F : H n → ℝ)
    (hu : ∀ z ∈ (P.a.coord r.q).target, u (P.j ((P.a.coord r.q).symm z)) = F z)
    (hi : Integrable (fun z => F z * r.top z) volume) :
    Integrable (fun x => u x * r.density x) ν ∧
      (∫ x, u x * r.density x ∂ν) = ∫ z, F z * r.top z := by
  let V := Lelong.domain P.h P.a r.q
  let g := fun x => u x * r.top (r.coord x)
  have eq : (fun x => u x * r.density x) = fun x => r.jac x • g x := by
    funext x
    simp only [density,g,NNReal.smul_def,smul_eq_mul]
    ring
  have val : (g ∘ fun z : V => P.j ((P.a.coord r.q).symm z)) =
      (fun z : H n => F z * r.top z) ∘ (Subtype.val : V → H n) := by
    funext z
    simp only [Function.comp_apply,g,r.left z z.property,hu z z.property]
  rw [eq,← integrable_withDensity_iff_integrable_smul r.meas,
    ← integral_withDensity_eq_integral_smul r.meas,r.volume_eq,
    r.measurable.integrable_map_iff,r.measurable.integral_map,val]
  constructor
  · exact (integrableOn_iff_comap_subtypeVal V.isOpen.measurableSet).mp hi.integrableOn
  · change (∫ z : V, (g ∘ fun z : V => P.j ((P.a.coord r.q).symm z)) z ∂(Measure.comap Subtype.val volume)) = _
    rw [val]
    refine (integral_subtype V.isOpen.measurableSet (fun z => F z * r.top z)).trans ?_
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have h0 : contractTest (dir r.β) r.φ z = 0 :=
      of_not_not fun h => hz ((contractTest (dir r.β) r.φ).tsupport_subset (subset_tsupport _ h))
    simp [top,h0]

variable {f : Sections P.R.space ⊤} {hf : Lelong.Regular f}
  {T : StrongDual ℂ (Test P.h P.a P.C P.K ((n-1)*2))}

/-- Apply III.2.99 to the integration current of the principal divisor.
The factor 2 in the horizontal pairing cancels the 2 in i/(2π). -/
theorem chart_integral (ht : IsDivisorIntegral P.h P.a P.C P.K (Lelong.div P.h f hf) T) :
    let F := realLog (localValue P.h P.a r.q f)
    Integrable (fun z => F z * r.top z) volume ∧
      (T r.test).re = ∫ z, F z * r.top z := by
  have pl := Lelong.of_divisor ht
  have h := (pl.chart r.q).action r.β r.φ r.test r.horizontal
  obtain ⟨b⟩ := projection_exists r.β
  let F := realLog (localValue P.h P.a r.q f)
  let ψ := contractTest (dir r.β) r.φ
  have hi : LocallyIntegrableOn (Hypersurface.lift F) (Lelong.domain P.h P.a r.q) volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp (pl.log r.q).1
  have hi' : Integrable (fun z => (F z : ℂ) * ψ z) volume :=
    Bidegree.regular_integrable volume hi ψ
  rw [Lelong.ddc,ddc_current,rowAction_smul,rowAction_matrix r.β b,entry_value,
    logDistribution,Bidegree.regular_apply volume hi] at h
  let c := (factor r.β : ℝ) / Real.pi
  have he : T r.test = (c : ℂ) * ∫ z, (F z : ℂ) * ψ z := by
    rw [h]
    change 2 * ((2 * (Real.pi : ℂ))⁻¹ * (((factor r.β : ℝ) : ℂ) *
      ∫ z, (F z : ℂ) * ψ z)) = _ * _
    rw [show (c : ℂ) = ((factor r.β : ℝ) : ℂ) / Real.pi by simp [c]]
    have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  let G := fun z => (F z : ℂ) * ψ z
  have eq : (fun z => F z * r.top z) = fun z => c * (G z).re := by
    funext z
    simp only [top,G,ψ,c,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    ring
  change Integrable (fun z => F z * r.top z) volume ∧ (T r.test).re = ∫ z, F z * r.top z
  rw [eq,he,integral_const_mul]
  refine ⟨hi'.re.const_mul _,?_⟩
  have hr : (∫ z, (G z).re) = (∫ z, G z).re := integral_re hi'
  rw [hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem integral (ht : IsDivisorIntegral P.h P.a P.C P.K (Lelong.div P.h f hf) T)
    (w : X → ℂ) (hw : ∀ y, Lelong.value f y = w (P.j y)) :
    Integrable (fun x => Real.log (‖w x‖ ^ 2) * r.density x) ν ∧
      (T r.test).re = ∫ x, Real.log (‖w x‖ ^ 2) * r.density x ∂ν := by
  obtain ⟨hi,he⟩ := r.chart_integral ht
  obtain ⟨h₁,h₂⟩ := r.transport (fun x => Real.log (‖w x‖ ^ 2)) _
    (fun z _ => by simp only [realLog,localValue,Function.comp_apply,hw]) hi
  exact ⟨h₁,he.trans h₂.symm⟩

end Row

variable {s : ℕ} [T2Space X] [OpensMeasurableSpace X] [SigmaCompactSpace X]
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    [ChartedSpace (ANNS.BoxFormStokes.Model s) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model s) ∞ X]
    [IsFiniteMeasure ν]
    {J : Type} {c : J → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model s)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H n) X} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    (m : Kahler.Model C (id : X → X) ν k b)
    {I : Type} {U : I → Set X} {Y : Set X}
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
    (e : Equations Y L)

/-- The smooth test identification is independent of the divisor. -/
structure Display (P : Patch n X) where
  size : m.B → ℕ
  row : ∀ v, Fin (size v) → Row P ν
  top : ∀ v, IsCompact (m.rep.support v) → m.rep.support v ⊆ Set.range P.j →
    ∀ᵐ x ∂ν, m.coeff (m.D.ddc v) x = ∑ a, (row v a).density x

/-- Identify the local equation with the ANNS holomorphic section. -/
structure Frame (i : I) where
  patch : Patch n X
  range : Set.range patch.j = U i
  f : Sections patch.R.space ⊤
  value : ∀ y, Lelong.value f y = e.w i (patch.j y)

variable {e} {i : I} (F : Frame e i)

omit [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X] [OpensMeasurableSpace X] [SigmaCompactSpace X] [MeasurableSpace X]
    [ChartedSpace (ANNS.BoxFormStokes.Model s) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model s) ∞ X] in
theorem Frame.regular : Lelong.Regular F.f := by
  intro x
  by_contra! he
  have h0 : ∀ᶠ y in 𝓝 (F.patch.j x), e.w i y = 0 := by
    filter_upwards [F.patch.emb.image_mem_nhds.mpr (Principal.component_mem F.patch.h x)]
      with y hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact (F.value z).symm.trans (he z hz)
  have hx : F.patch.j x ∈ U i := F.range ▸ Set.mem_range_self x
  exact e.nonzero i _ hx ((e.support i _ hx).mpr h0.self_of_nhds) h0

/-- Identify the integration current on the principal Weil divisor.
No distributional derivative or logarithm occurs in the input. -/
structure IntegrationData (TD : m.B →+ ℝ) (F : Frame e i) where
  display : Display m F.patch
  T : StrongDual ℂ (Test F.patch.h F.patch.a F.patch.C F.patch.K ((n-1)*2))
  divisor : IsDivisorIntegral F.patch.h F.patch.a F.patch.C F.patch.K
    (Lelong.div F.patch.h F.f F.regular) T
  action : ∀ v, IsCompact (m.rep.support v) → m.rep.support v ⊆ U i →
    TD v = ∑ a, (T (display.row v a).test).re

variable {m} {TD : m.B →+ ℝ} {F}

omit [IsManifold 𝓘(ℂ,H n) ∞ X] [OpensMeasurableSpace X] [IsFiniteMeasure ν] in
theorem IntegrationData.formula (D : IntegrationData m TD F)
    (v : m.B) (hc : IsCompact (m.rep.support v)) (hs : m.rep.support v ⊆ U i) :
    TD v = ∫ x, Real.log (‖e.w i x‖ ^ 2) * m.coeff (m.D.ddc v) x ∂ν := by
  have h (a : Fin (D.display.size v)) :=
    (D.display.row v a).integral D.divisor (e.w i) F.value
  rw [D.action v hc hs]
  calc
    _ = ∑ a, ∫ x, Real.log (‖e.w i x‖ ^ 2) * (D.display.row v a).density x ∂ν :=
      Finset.sum_congr rfl (fun a _ => (h a).2)
    _ = _ := by
      rw [← integral_finsetSum _ (fun a _ => (h a).1)]
      apply integral_congr_ae
      filter_upwards [D.display.top v hc (F.range.symm ▸ hs)] with x hx
      rw [hx,Finset.mul_sum]

/-- The remaining inputs are the smooth test and divisor identifications
on each trivialization. The Kähler volume fixes the measure on X. -/
theorem localPL (cover : ∀ x : X, ∃ i, x ∈ U i) (e : Equations Y L)
    (N : Kahler.Domain (H n) c (id : X → X)) (hk : k.IsKahler) (hv : N.HasVolume C k ν)
    (hd : ∀ i, ∃ F : Frame e i, Nonempty (IntegrationData m TD F)) :
    LocalPL m TD e := by
  obtain ⟨hy,hl⟩ := log_measure cover e N C hk hv
  refine ⟨hy,hl,?_⟩
  intro i
  obtain ⟨F,⟨D⟩⟩ := hd i
  exact D.formula

end PL

end DivisorNeighborhoods.Trace
