module

public import Bridges.EdgeCanonical

/-!
# Local forms for an arbitrary Hermitian bundle

The integration atlas, orientations, volume, levels, Stokes identities
and matrix values are produced from the Kähler form.  This version also
applies to pullback bundles and sections of higher rank.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Kahler Filter Set Bundle ANNS.HermitianMetric VersionSeven
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {U : Set X}


open MeasureTheory Exterior Forms Transfer Coefficients
variable {u : X → ℝ} {Y : Set X} {μ : ℕ}


variable {F : Type} {V : X → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    [FiberBundle F V] [VectorBundle ℂ F V]

theorem geometric_localForms (w : Fundamental.PositiveForm h) (hw : w.Kahler)
    (hn : 2 ≤ n) (hY : IsCompact Y) (hU : IsOpen U) (hy : Y ⊆ U)
    (hK : IsCompact (closure U)) (hne : (U \ Y).Nonempty) (σ : ∀ y, V y)
    (hσ : Continuous (fun x => (⟨x,σ x⟩ : TotalSpace F V))) (hD : Y = {x | σ x = 0}) :
    letI := h.charted
    letI := h.complex ∞
    (∀ y ∈ U \ Y, SmoothAt (H n) u y) →
    (∃ T : Set X, IsCompact T ∧ T ⊆ U ∧ ∀ x ∈ U \ Y, x ∉ T → levi (H n) u x = 0) →
    let Z := ↥(U \ Y)
    letI : MeasurableSpace Z := borel Z
    letI : SigmaCompactSpace Z := domain_sigma_ANNS h (hU.sdiff hY.isClosed)
    let p : Z → X := Subtype.val
    (∃! ν : Measure Z, VolumeLaw (p := p) w.metric ν) ∧
    ∀ ν : Measure Z, VolumeLaw (p := p) w.metric ν →
      ∃ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection w ∧
        ∀ g : ContinuousMetric F V, (∀ y ∉ Y, SmoothAt (H n) (potential g σ) y) →
        ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → Mass.Cutoff χ →
          let f := potential g σ
          HasLocalForms Ω p ν u g σ χ ∧
          (∀ᶠ s in atTop, MatrixIntegrations ν (u ∘ p) (f ∘ p) χ s (w.metric.val ∘ p)
            (hessianMatrix n u ∘ p) (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p)) ∧
          ∀ (g₀ : ContinuousMetric F V) (μ : ℕ) (β : ℝ),
            let ρ := Metric.radius g₀ σ id
            estimates w.metric Y f ρ μ →
            (∀ x ∈ U \ Y, ∀ v, 0 ≤ thetaEntry (levi (H n) u x) v) →
            0 ≤ β → (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y, 0 ≤ u x ∧ u x ≤ B * ρ x ^ (-β)) →
              RadiusBands (f ∘ p) (ρ ∘ p) ∧
              UniformBands ν (u ∘ p) (f ∘ p) χ μ β (w.metric.val ∘ p)
                (hessianMatrix n u ∘ p) (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p) := by
  let := h.charted
  let := h.complex ∞
  intro hu hT
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let Z := ↥(U \ Y)
  let p : Z → X := Subtype.val
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  have : SigmaCompactSpace Z := domain_sigma_ANNS h (hU.sdiff hY.isClosed)
  have : Nonempty Z := hne.to_subtype
  have he' : {x | σ x = 0} ∪ range p = U := by
    rw [← hD,show range p = U \ Y from Subtype.range_val,union_sdiff_self,
      union_eq_self_of_subset_left hy]
  have r : Region σ p (closure U) := by
    refine ⟨Topology.IsEmbedding.subtypeVal,?_,he'.symm ▸ hU,hK,fun x => subset_closure x.property.1⟩
    intro x hx
    exact x.property.2 (by change p x ∈ Y; rw [hD]; exact hx)
  have hY' : IsCompact {x | σ x = 0} := hD ▸ hY
  have ho : Topology.IsOpenEmbedding p := r.open_embedding hY'
  have : LocallyCompactSpace Z := ho.locallyCompactSpace
  have ha := w.kahler_iff.mp hw
  obtain ⟨Ω,he⟩ := ((Lecture.kahler_iff w.metric).mp ha).realize
  have hvol (ν : Measure Z) : VolumeLaw (p := p) w.metric ν ↔ Ω.IsVolume p ν :=
    (volume_iff_law ho w.metric ha (by omega) hK r.inside).symm.trans (volume_iff w.metric Ω he)
  have hw' : w.metric.form = w := (Fundamental.remark_2_6 h).apply_symm_apply _
  constructor
  · obtain ⟨ν,hν,hunique⟩ := Ω.exists_unique_volume (by rw [dimension]; omega) ho hK r.inside
    exact ⟨ν,(hvol ν).mpr hν,fun η hη => hunique η ((hvol η).mp hη)⟩
  intro ν hν
  refine ⟨Ω,he.trans (congrArg toSection hw'),?_⟩
  intro g hg χ hc hχ f
  have hr : Regular (H n) p u := fun x => hu _ x.property
  have hf : Regular (H n) p (potential g σ) := fun x => hg _ x.property.2
  have ht : ∃ T : Set X, IsCompact T ∧ T ⊆ {x | σ x = 0} ∪ range p ∧
      ∀ x, p x ∉ T → levi (H n) u (p x) = 0 := by
    obtain ⟨T,h₁,h₂,h₃⟩ := hT
    exact ⟨T,h₁,he'.symm ▸ h₂,fun x => h₃ _ x.property⟩
  have hv := (hvol ν).mp hν
  have d := localForms_of_volume Ω hn hv r hY' hσ hf hr ht hc hχ
  have e : matrixField Ω.toBackground p = w.metric.val ∘ p := funext fun x =>
    metric_covariant w.metric (p x) Ω he
  refine ⟨d,?_,?_⟩
  · rw [← e]
    exact d.integrations
  intro g₀ μ β ρ hμ hp hβ hgg
  have hs := ((estimates_iff w.metric Ω he hg).mp hμ).bounds
  have hsm : SmallMetric Ω.toBackground g g₀ σ p μ := by
    apply (centered_iff Ω.toBackground r hf).mpr
    rw [← hD]
    exact hs
  obtain ⟨L,hL,hg'⟩ := hgg
  have hez := r.map_nearZeros
  rw [← hD] at hez
  rw [← hez,eventually_map] at hg'
  obtain ⟨hb,hall⟩ := uniform_of_volume Ω hn hv r hY' hσ hf hsm hr
    (fun x => hp _ x.property) ht hβ ⟨L,hL,hg'⟩
  rw [← e]
  exact ⟨hb,(hall χ hc hχ).2⟩

end DivisorNeighborhoods.Lecture
