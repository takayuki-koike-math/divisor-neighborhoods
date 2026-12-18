module

public import Bridges.BandConstruction
public import Bridges.LectureWeil
public import Bridges.SmoothReference
public import Bridges.LectureCutoff

/-!
# From a Kähler form and a divisor to LocalForms

Choose a smaller domain and a truncation first. A single volume measure
works for every smooth Hermitian metric and every smooth cutoff. At
this stage there is no Levi rank, growth or flatness assumption.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven

open Lecture Filter Set Kahler MeasureTheory Ueda
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open scoped Topology ContDiff Manifold ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    {A : ComplexGeometry.Atlas M} {h : A.Pure n}
    {U Y : Set M} {u Φ : M → ℝ} {J : Type} {W : J → Set M}

/-- All the local fields on a prescribed domain for the ANNS volume. -/
theorem localForms_on_domain [SigmaCompactSpace M] (a : Fundamental.Metric h)
    (ha : a.Kahler) (hn : 2 ≤ n) (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hy : Y ⊆ U) (hK : IsCompact (closure U)) (hz : OuterZero u U Y) :
    letI := h.charted
    letI := h.complex ∞
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (U \ Y) →
    ∀ {L : Flat.LineCocycle (E := H n) W} (cover : ∀ x : M, ∃ i, x ∈ W i)
      (D : Equations Y L),
      let X := ↥(U \ Y)
      letI : MeasurableSpace X := borel X
      letI : SigmaCompactSpace X := domain_sigma (H n) (hU.sdiff hY.isClosed)
      let p : X → M := Subtype.val
      (∃! ν : Measure X, VolumeLaw (p := p) a ν) ∧
      ∀ ν : Measure X, VolumeLaw (p := p) a ν →
        ∃ Ω : Kahler.Form (H n) M, Ω.sectionForm = toSection a.form ∧
          ∀ (Hμ : Reference L) (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → Mass.Cutoff χ →
            HasLocalForms Ω p ν u (Hμ.metric cover) (D.sectionD cover) χ ∧
            let f := Hμ.weight cover D
            ∀ᶠ s in atTop, MatrixIntegrations ν (u ∘ p) (f ∘ p) χ s (a.val ∘ p)
              (hessianMatrix n u ∘ p) (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p) := by
  let := h.charted
  let := h.complex ∞
  intro hu L cover D
  let X := ↥(U \ Y)
  let p : X → M := Subtype.val
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : Nonempty X := (D.puncture_nonempty cover hne hU hy).to_subtype
  have hD := D.zero_set cover
  have hset : {z | D.sectionD cover z = 0} ∪ range p = U := by
    rw [← hD,show range p = U \ Y from Subtype.range_val,union_sdiff_self,union_eq_self_of_subset_left hy]
  have r : Region (D.sectionD cover) p (closure U) := by
    refine ⟨Topology.IsEmbedding.subtypeVal,?_,hset.symm ▸ hU,hK,fun x => subset_closure x.property.1⟩
    intro x hx
    exact x.property.2 (by change p x ∈ Y; rw [hD]; exact hx)
  have hY' : IsCompact {z | D.sectionD cover z = 0} := hD ▸ hY
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H n) M
  have : LocallyCompactSpace X := (r.open_embedding hY').locallyCompactSpace
  have : SigmaCompactSpace X := domain_sigma (H n) (hU.sdiff hY.isClosed)
  obtain ⟨Ω,he⟩ := ((Lecture.kahler_iff a).mp ha).realize
  have ho := r.open_embedding hY'
  have hvol (ν : Measure X) : VolumeLaw (p := p) a ν ↔ Ω.IsVolume p ν :=
    (volume_iff_law ho a ha (by omega) hK r.inside).symm.trans (volume_iff a Ω he)
  constructor
  · obtain ⟨ν,hν,hunique⟩ := Ω.exists_unique_volume (by rw [dimension]; omega) ho hK r.inside
    exact ⟨ν,(hvol ν).mpr hν,fun η hη => hunique η ((hvol η).mp hη)⟩
  intro ν hν
  refine ⟨Ω,he,?_⟩
  intro Hμ χ hc hχ
  have hr : Regular (H n) p u := fun x => Coordinates.smooth_pull
    (hu.contMDiffAt ((hU.sdiff hY.isClosed).mem_nhds x.property))
  obtain ⟨T,hT,hsub,ht⟩ := hz.compact (E := H n) hY.isClosed hU hK
  have d := localForms_of_volume Ω hn ((hvol ν).mp hν) r hY' (D.section_continuous cover)
    (g := Hμ.metric cover) (fun x => Hμ.smooth_potential cover D x.property.2)
    hr ⟨T,hT,hset.symm ▸ hsub,fun x => ht _ x.property⟩ hc hχ
  have e : matrixField Ω.toBackground p = a.val ∘ p := funext fun x =>
    metric_covariant a (p x) Ω he
  refine ⟨d,?_⟩
  rw [← e]
  exact d.integrations

end DivisorNeighborhoods.VersionSeven
