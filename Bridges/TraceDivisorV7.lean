module

public import Bridges.TracePoincareLelongV7

/-!
# The divisor action in (2.8)

Use the ANNS atlas and structure sheaf on the trivializing opens.
For each component of nonzero multiplicity we still require an integration
source as in ANNS III.2.99. We also require the smooth horizontal test
decomposition of the top coefficient of dd^c. The overlap compatibility
of the resulting actions follows from the smooth weight calculation.
The choice of extension to forms without compact support is immaterial
for the compact tests in Section 2.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.PL
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set MeasureTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry Integration Source
open Lelong DivisorCurrent Plurisubharmonic.Representation
open scoped Topology Manifold ContDiff NNReal ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    {A : Atlas X} {I : Type} {U : I → Set X} {Y : Set X}

/-- Restrict the given atlas to an open set by the ANNS lift. -/
def openPatch (h : A.Pure n) (V : Opens X) : Patch n X := by
  let := h.charted
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let j := V.isOpen.isOpenEmbedding_subtypeVal
  let B := Atlas.Lift.atlas A j.isLocalHomeomorph
  let g : IsComplexManifold B.object := B.manifold
  have hp : B.Pure n := Atlas.Lift.pure A j.isLocalHomeomorph h
  have a : g.chart.atlas.Pure n := (ComplexGeometry.pure_iff g.chart).mp ((Atlas.pure_iff B).mpr hp)
  exact ⟨B.object,g,a,Source.centers g a,Source.exhaustion g a,Subtype.val,j⟩

/-- The actual equation on the trivializing open, interpreted as a
section of the ANNS structure sheaf. -/
def frame (h : A.Pure n) :
    letI := h.charted
    ∀ {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U} (e : Equations Y L)
      (i : I), Frame e i := by
  let := h.charted
  let := h.complex ∞
  intro L e i
  let V : Opens X := ⟨U i,L.isOpen i⟩
  let j := V.isOpen.isOpenEmbedding_subtypeVal
  let B := Atlas.Lift.atlas A j.isLocalHomeomorph
  have hw (x : V) : A.Good (e.w i) x.val :=
    (Atlas.good_iff (h.admitted _) (h.mem _)).mpr (Coordinates.analytic_pull
      ((e.hol i).contMDiffAt ((L.isOpen i).mem_nhds x.property)))
  let f : B.Ring ⊤ := B.ofGood ⊤ (e.w i ∘ Subtype.val)
    (fun x _ => (hw x).comp (Atlas.Lift.projection A j.isLocalHomeomorph x))
  refine ⟨openPatch h V,?_,f,?_⟩
  · exact Subtype.range_coe
  · intro y
    exact Atlas.value f (⟨y,trivial⟩ : (⊤ : Opens V))

variable [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν]
    {s : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model s) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model s) ∞ X]
    {J : Type} {c : J → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model s)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}

section Local
variable [ChartedSpace (H n) X] {k : Kahler.Background (H n) X}
    (m : Kahler.Model C (id : X → X) ν k b)
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U} {e : Equations Y L}
    {i : I} (F : Frame e i)

/-- The remaining inputs are a decomposition of smooth tests and ANNS
integration sources only for components with nonzero multiplicity. -/
structure LocalData where
  display : Display m F.patch
  sources : ∀ P : Weil.Component F.patch.R,
    (Lelong.div F.patch.h F.f F.regular).val P ≠ 0 → Nonempty (Source F.patch.R P.val)

variable {m F} {TD : m.B →+ ℝ}

/-- ANNS III.2.99 constructs the current on each open. Its action on the
given test decomposition agrees with the local logarithm integral. -/
def LocalData.identify (D : LocalData m F)
    (h : ∀ v, IsCompact (m.rep.support v) → m.rep.support v ⊆ U i →
      TD v = ∫ x, Real.log (‖e.w i x‖ ^ 2) * m.coeff (m.D.ddc v) x ∂ν) :
    IntegrationData m TD F := by
  let P := F.patch
  have ht := (Lelong.of_sources P.h P.a P.C P.K F.f F.regular D.sources).exists
  let T := ht.choose
  have hT := ht.choose_spec.divisor
  refine ⟨D.display,T,hT,?_⟩
  intro v hc hs
  have hr (a : Fin (D.display.size v)) :=
    (D.display.row v a).integral hT (e.w i) F.value
  rw [h v hc hs]
  symm
  calc
    _ = ∑ a, ∫ x, Real.log (‖e.w i x‖ ^ 2) * (D.display.row v a).density x ∂ν :=
      Finset.sum_congr rfl (fun a _ => (hr a).2)
    _ = _ := by
      rw [← integral_finsetSum _ (fun a _ => (hr a).1)]
      apply integral_congr_ae
      filter_upwards [D.display.top v hc (F.range.symm ▸ hs)] with x hx
      rw [hx,Finset.mul_sum]

/-- The component sources are already contained in the ANNS definition
of a divisor integral. -/
def IntegrationData.localData (D : IntegrationData m TD F) : LocalData m F where
  display := D.display
  sources P hp := by
    obtain ⟨_,h,_⟩ := D.divisor
    obtain ⟨s,_⟩ := (h.integral P hp).formula
    exact ⟨s⟩

variable [IsManifold 𝓘(ℂ,H n) ∞ X]

omit [OpensMeasurableSpace X] [IsFiniteMeasure ν] in
/-- The values on compact tests are determined by the local integrals. -/
theorem unique_on_compact (cover : ∀ x : X, ∃ i, x ∈ U i)
    {T' : m.B →+ ℝ} (h : LocalPL m TD e) (h' : LocalPL m T' e)
    (v : m.B) (hv : IsCompact (m.rep.support v)) : TD v = T' v := by
  obtain ⟨s,a,he,ha⟩ := localize_test cover m L.isOpen v hv
  rw [← he,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (h.formula i.val (a i) (ha i).1 (ha i).2).trans
      (h'.formula i.val (a i) (ha i).1 (ha i).2).symm

end Local

/-- Glue the local actions in (2.8) using the reference metric.
The smooth weight contribution is computed by Stokes on each compact
test. The resulting additive map realizes the ANNS divisor integral on
every trivializing open. -/
theorem divisor (h : A.Pure n) (cover : ∀ x : X, ∃ i, x ∈ U i) :
    letI := h.charted
    ∀ {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U} (e : Equations Y L)
      (g : Reference L) {k : Kahler.Background (H n) X}
      (m : Kahler.Model C (id : X → X) ν k b) (N : Kahler.Domain (H n) c (id : X → X)),
    k.IsKahler → N.HasVolume C k ν →
    ∀ (R₀ : m.B), (∀ x, m.ev x R₀ = Exterior.put (g.curvature cover x)) →
    ∀ {K : Set X}, IsCompact K → (∀ x ∉ K, g.radius cover e x ^ 2 = 1) →
    (∀ i, Nonempty (LocalData m (frame h e i))) →
    ∃ TD : m.B →+ ℝ, (∀ i, Nonempty (IntegrationData m TD (frame h e i))) ∧
      LocalPL m TD e := by
  let := h.charted
  let := h.complex ∞
  intro L e g k m N hk hv R₀ hR K hK hout hd
  obtain ⟨hy,hl⟩ := log_measure cover e N C hk hv
  have ht := metricLog_local cover e g hy hl
  have hc := (metricLog_support cover e g hK hout).2
  let t := logCurrent cover e g m ht hc
  let TD : m.B →+ ℝ :=
    { toFun := fun v => t (m.D.ddc v) + m.rep.functional (R₀ * v)
      map_zero' := by simp [Forms.Calculus.ddc]
      map_add' := by
        intro v w
        simp only [Forms.Calculus.ddc,map_add,mul_add]
        abel }
  have hdiv (i : I) : Nonempty (IntegrationData m TD (frame h e i)) := by
    refine ⟨(hd i).some.identify ?_⟩
    intro v hv hs
    exact (sub_eq_iff_eq_add.mp
      (equation_2_8_frame_integral cover e g m hy R₀ hR ht v hv hs)).symm
  exact ⟨TD,hdiv,localPL cover e N hk hv (fun i => ⟨_,hdiv i⟩)⟩

end DivisorNeighborhoods.Trace.PL
