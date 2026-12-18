module

public import Bridges.CollarV7Domain

/-!
# Reading the common domain with a variable test function

Before the inequalities, all reference radii on the open manifold, all
metrics and all smooth cutoffs are available. No positivity of the Levi
form enters the signed identities.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic FlatNear onDivisor FlatOnSupport)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}

open MeasureTheory Exterior
variable {u : X → ℝ} {Y : Set X} {μ : ℕ}

variable {O : TopologicalSpace.Opens X} {V : Set O} {v : O → ℝ}

/-- Consequences for a specified function, with no choice of atlas as input. -/
def FixedForms (w : Fundamental.PositiveForm (Atlas.open_pure h O))
    (V : Set O) (ho : IsOpen V) (hY : IsCompact (supportOf A D)) (hO : supportOf A D ⊆ O)
    (v : O → ℝ) : Prop :=
  let g := Atlas.open_pure h O
  letI := g.charted
  letI := g.complex ∞
  let P := (lineOver A D O).data
  letI := Native.group P
  letI := Native.normed P
  let Y := Shrink.inside O (supportOf A D)
  let Z := ↥(V \ Y)
  letI : MeasurableSpace Z := borel Z
  letI : BorelSpace Z := ⟨rfl⟩
  letI : SigmaCompactSpace Z := domain_sigma_ANNS g (ho.sdiff (Shrink.compact hO hY).isClosed)
  let p : Z → O := Subtype.val
  ∀ Ω : Kahler.Form (H n) O, Ω.sectionForm = toSection w →
    ∀ ν : Measure Z, VolumeLaw (p := p) w.metric ν →
      ∀ m : P.Metric, let f := weightOver O hd m
      let C := fun x => matrix11 (chernAt g m x)
      (∀ m₀ : P.Metric, RadiusBands (f ∘ p) (radiusOver O hd m₀ ∘ p)) ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → Mass.Cutoff χ →
        HasLocalForms Ω p ν v (overMetric O m) (sectionOver hd O) χ ∧
        (∀ s : ℝ, IsCompact (Mass.band (f ∘ p) s) →
          MatrixIntegrations ν (v ∘ p) (f ∘ p) χ s (w.metric.val ∘ p)
            (hessianMatrix n v ∘ p) (C ∘ p) (gradientMatrix n f ∘ p)) ∧
        ∀ (m₀ : P.Metric) (μ : ℕ) (β : ℝ),
          smallOver h hd w.metric m₀ m μ → Plurisubharmonic g v (V \ Y) →
          0 ≤ β → (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y,
            0 ≤ v x ∧ v x ≤ B * radiusOver O hd m₀ x ^ (-β)) →
            UniformBands ν (v ∘ p) (f ∘ p) χ μ β (w.metric.val ∘ p)
              (hessianMatrix n v ∘ p) (C ∘ p) (gradientMatrix n f ∘ p)

theorem CommonDomain.read {hO : supportOf A D ⊆ O}
    {w : Fundamental.PositiveForm (Atlas.open_pure h O)}
    {hY : IsCompact (supportOf A D)} {ho : IsOpen V}
    (d : CommonDomain h hd w V ho hY hO) (hi : Shrink.inside O (supportOf A D) ⊆ V)
    (hK : IsCompact (closure V)) :
    let g := Atlas.open_pure h O
    letI := g.charted
    let Y := Shrink.inside O (supportOf A D)
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ v (V \ Y) →
    (∃ T : Set O, IsCompact T ∧ T ⊆ V ∧ ∀ x ∈ V \ Y, x ∉ T → levi (H n) v x = 0) →
    FixedForms h hd w V ho hY hO v := by
  intro g
  let := g.charted
  let := g.complex ∞
  let P := (lineOver A D O).data
  let := Native.group P
  let := Native.normed P
  obtain ⟨b,hb⟩ := Native.bundle P
  intro Y hv hT
  let Z := ↥(V \ Y)
  let p := (Subtype.val : Z → O)
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  have hY' := Shrink.compact hO hY
  have : SigmaCompactSpace Z := domain_sigma_ANNS g (ho.sdiff hY'.isClosed)
  have r := pullback_region hd ho hi hK
  have hσ := over_continuous h O hd
  have hr : Regular (H n) p v := fun x =>
    Coordinates.smooth_pull (hv.contMDiffAt ((ho.sdiff hY'.isClosed).mem_nhds x.property))
  have ht : SupportedLevi (H n) (sectionOver hd O) p v := by
    obtain ⟨T,hT,hsub,hh⟩ := hT
    refine ⟨T,hT,?_,fun x => hh _ x.property⟩
    rw [← over_zero O hd,show range p = V \ Y from Subtype.range_val,union_sdiff_self,
      union_eq_self_of_subset_left hi]
    exact hsub
  unfold FixedForms
  dsimp only
  intro Ω hΩ ν hν m
  have hΩ' : Ω.sectionForm = toSection w.metric.form :=
    hΩ.trans (congrArg toSection ((Fundamental.remark_2_6 g).apply_symm_apply w).symm)
  have Hm := d.2.2 Ω hΩ ν hν
  have : IsFiniteMeasure ν := Hm.choose
  let f := weightOver O hd m
  let C := fun x => matrix11 (chernAt g m x)
  have hf : Regular (H n) p (potential (overMetric O m) (sectionOver hd O)) :=
    fun x => smooth_over h O hd m x.property.2
  have he : hessianMatrix n f ∘ p = C ∘ p := by
    funext x
    change hessianMatrix n (weightOver O hd m) (p x) = matrix11 (chernAt g m (p x))
    rw [chern_over h O hd m x.property.2,ddcu,levi_matrix]
    rfl
  have ew : matrixField Ω.toBackground p = w.metric.val ∘ p :=
    funext fun x => metric_covariant w.metric (p x) Ω hΩ'
  refine ⟨fun m₀ => Hm.radii m (overMetric O m₀) r hσ,?_⟩
  intro χ hc hχ
  obtain ⟨hlocal,hint⟩ := Hm.realize m hr ht hc hχ
  refine ⟨hlocal,?_,?_⟩
  · rw [← ew,← he]
    exact hint
  intro m₀ μ β hs hp hβ hg
  have he' := (smallOver_iff h O hd m w.metric m₀ hY hO).mp hs
  have hk := ((estimates_iff w.metric Ω hΩ' (fun _ hx => smooth_over h O hd m hx)).mp he').bounds
  have hsm : SmallMetric Ω.toBackground (overMetric O m) (overMetric O m₀) (sectionOver hd O) p μ := by
    apply (centered_iff Ω.toBackground r hf).mpr
    rw [← over_zero O hd]
    exact hk
  have hps := (smooth_psh_iff g (ho.sdiff hY'.isClosed)).mpr ⟨hv,hp⟩
  obtain ⟨B,hB,hg'⟩ := hg
  have hm := r.map_nearZeros
  rw [← over_zero O hd] at hm
  rw [← hm,eventually_map] at hg'
  rw [← ew,← he]
  exact hlocal.uniform r hσ hc hχ hsm (fun x => hps.semipos _ x.property) hβ ⟨B,hB,hg'⟩

end DivisorNeighborhoods.VersionSeven
