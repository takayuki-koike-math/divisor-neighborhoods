module

public import Bridges.UniqueVolume
public import Bridges.KahlerVolume
public import Bridges.Reference

/-!
# Lemma 4.2 of version 7

The input metrics on the divisor line bundle are given by smooth positive
coefficients on the same holomorphic cover as the divisor. The arbitrary
nonnegative smooth psh function u only has to vanish near the outer boundary
and satisfy the one-sided power estimate. The boundary need not be smooth.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Filter Set Ueda
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y : Set M} {x z : M} {m : ℕ}

variable {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}

open Bundle
open scoped Bundle
variable (cover : ∀ x : M, ∃ i, x ∈ W i)

omit [IsManifold 𝓘(ℂ,E) ∞ M] in
include cover in
theorem Equations.puncture_nonempty {U : Set M} (D : Equations Y L)
    (hne : Y.Nonempty) (hU : IsOpen U) (hy : Y ⊆ U) : (U \ Y).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi⟩ := cover x
  by_contra he
  apply D.nonzero i x hi hx
  filter_upwards [hU.eventually_mem (hy hx),(L.isOpen i).eventually_mem hi] with z hz' hzi
  exact (D.support i z hzi).mp (by_contra fun h => he ⟨z,hz',h⟩)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

open Kahler MeasureTheory Asymptotics

namespace Reference

/-- Smooth logarithmic norm on the complement of the divisor. -/
theorem smooth_potential (H : Reference L) (D : Equations Y L) (hx : x ∉ Y) :
    SmoothAt E (Kahler.potential (H.metric cover) (D.sectionD cover)) x := by
  let : IsManifold 𝓘(ℝ,E) ∞ M := Gluing.real_manifold E M
  obtain ⟨i,hi⟩ := cover x
  have hr := (H.smooth i).contMDiffAt ((L.isOpen i).mem_nhds hi)
  have hw := Patching.real_smooth ((D.hol i).contMDiffAt ((L.isOpen i).mem_nhds hi))
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) (D.w i x) := contDiffAt_id.norm_sq ℂ
  let f : M → ℝ := fun y => H.radius cover D y ^ 2
  have hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ f x := by
    apply (hr.mul (hn.contMDiffAt.comp x hw)).congr_of_eventuallyEq
    filter_upwards [(L.isOpen i).eventually_mem hi] with y hy
    exact H.radius_sq cover D hy
  have hp : 0 < f x := by
    rw [show f x = _ from H.radius_sq cover D hi]
    exact mul_pos (H.pos _ _ hi) (pow_pos (norm_pos_iff.mpr (mt (D.support i x hi).mpr hx)) _)
  have hl : ContDiffAt ℝ ∞ Real.log (f x) := Real.contDiffAt_log.mpr hp.ne'
  exact Coordinates.smooth_pull ((hl.contMDiffAt.comp x hf).neg)

end Reference

variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M]
    {u : M → ℝ} {U : Set M} {β : ℝ} {μ : ℕ}

namespace VersionSeven

theorem lemma_4_2 (Ω : Kahler.Form E M) (D : Equations Y L) (H Hμ : Reference L)
    (hn : 2 ≤ Module.finrank ℂ E) (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hy : Y ⊆ U) (hK : IsCompact (closure U))
    (hu : SmoothPsh E u (U \ Y)) (h₀ : ∀ z ∈ U \ Y, 0 ≤ u z) (hz : OuterZero u U Y)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      u y ≤ B * H.radius cover D y ^ (-β))
    (hμ : β + 1 < (μ : ℝ))
    (hs : SmallMetric Ω.toBackground (Hμ.metric cover) (H.metric cover) (D.sectionD cover)
      (Subtype.val : ↥(U \ Y) → M) μ) :
    let X := ↥(U \ Y)
    letI : MeasurableSpace X := borel X
    (∃! ν : Measure X, Ω.IsVolume Subtype.val ν) ∧
    ∀ ν : Measure X, Ω.IsVolume Subtype.val ν → Ω.ZeroMass Subtype.val u ν := by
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
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have : LocallyCompactSpace X := (r.open_embedding hY').locallyCompactSpace
  have : SecondCountableTopology X := r.embedding.secondCountableTopology
  have : SigmaCompactSpace X := inferInstance
  refine ⟨Ω.exists_unique_volume (by omega) (r.open_embedding hY') hK r.inside,?_⟩
  intro ν hv
  have ho := hU.sdiff hY.isClosed
  have hg' : (u ∘ p) =O[Metric.nearZeros (D.sectionD cover) p]
      Order.power (Metric.radius (H.metric cover) (D.sectionD cover) p) β := by
    obtain ⟨B,_,hB⟩ := hg
    have he := r.map_nearZeros
    rw [← hD] at he
    rw [← he,eventually_map] at hB
    refine isBigO_iff.mpr ⟨B,?_⟩
    filter_upwards [hB] with x hx
    have ht := Real.rpow_pos_of_pos (Metric.radius_pos (H.metric cover) (D.sectionD cover)
      p r.nonzero x) (-β)
    rw [Real.norm_of_nonneg (show 0 ≤ (u ∘ p) x from h₀ _ x.property),Order.power,Real.norm_of_nonneg ht.le]
    exact hx
  refine Ω.zero_mass hn hv r hY' (D.section_continuous cover)
    (fun x => Hμ.smooth_potential cover D x.property.2) hs
    (fun x => hu.at_point ho x.property) (fun x => hu.semipos _ x.property) ?_
    (Eventually.of_forall fun x => h₀ _ x.property) hb hg' hμ
  obtain ⟨T,hT,hsub,ht⟩ := hz.compact (E := E) hY.isClosed hU hK
  exact ⟨T,hT,hset.symm ▸ hsub,fun x => ht _ x.property⟩

end VersionSeven
end DivisorNeighborhoods
