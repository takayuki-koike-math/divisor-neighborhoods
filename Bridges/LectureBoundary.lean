module

public import Bridges.LecturePieces
public import Bridges.Equation43
public import Bridges.LectureLevels

/-!
# Equation (4.3) at positive regular levels, in the lecture atlas

The left side is the oriented boundary integral, independent of the
auxiliary real atlas. The right side is a finite sum of integrals on
complex coordinate images of disjoint parts of the strict sublevel.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Lecture Kahler Filter Set MeasureTheory
open scoped Topology ContDiff Manifold ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {h : A.Pure n} (a : Fundamental.Metric h) {u : X → ℝ}

namespace Lecture

variable {P : Type} [TopologicalSpace P] [T2Space P] [SigmaCompactSpace P]
    {p : P → X} {t : ℝ} {F : ℂ}

/-- Only the boundary integral enters the definition. -/
def HasFlux (p : P → X) (u : X → ℝ) (t : ℝ) (F : ℂ) : Prop :=
  letI := h.charted
  letI := h.complex ∞
  ∃ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form ∧ Ω.HasDNFS p u t F

theorem flux_iff :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      (HasFlux a p u t F ↔ Ω.HasDNFS p u t F) := by
  let := h.charted
  let := h.complex ∞
  intro Ω he
  refine ⟨?_,fun hv => ⟨Ω,he,hv⟩⟩
  rintro ⟨Θ,hΘ,hv⟩
  unfold Form.HasDNFS at hv ⊢
  rwa [same_background a Θ Ω hΘ he] at hv

end Lecture

namespace VersionSeven

variable [T2Space X] [SigmaCompactSpace X] {Y U : Set X}

/-- Every finite chart subdivision of the sublevel gives the same
number. Neither formal extension nor a growth bound is needed. -/
theorem equation_4_3_ANNS (ha : a.Kahler) (hn : 2 ≤ n) (hY : IsClosed Y)
    (hU : IsOpen U) (hne : (U \ Y).Nonempty) (hK : IsCompact (closure U)) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (U \ Y) →
    (∀ x ∈ U \ Y, (complexHessian n u x).PosSemidef) →
    OuterZero u U Y → Tendsto u (punctured Y) atTop →
    ∀ t : ℝ, 0 < t → RegularValue (H n) u (U \ Y) t →
      let P := ↥(U \ Y)
      letI : SigmaCompactSpace P := domain_sigma (H n) (hU.sdiff hY)
      letI : MeasurableSpace P := borel P
      let p := (Subtype.val : P → X)
      let s := {x | u (p x) < t}
      (∃! F, HasFlux a p u t F) ∧ Nonempty (Pieces A p n s) ∧
        ∀ F, HasFlux a p u t F → 0 ≤ F.re ∧
          (F = 0 → ∀ x ∈ levelSet u (U \ Y) t, TangentialZero (H n) u x) ∧
          ∀ R : Pieces A p n s, R.IntegrablePieces a u ∧
            F = Complex.ofReal (R.integralSum a u) ∧ ENNReal.ofReal F.re = R.positiveSum a u := by
  let := h.charted
  let := h.complex ∞
  intro hs hps hz ht t hpt hreg
  let P := ↥(U \ Y)
  let : SigmaCompactSpace P := domain_sigma (H n) (hU.sdiff hY)
  let : MeasurableSpace P := borel P
  let p := (Subtype.val : P → X)
  let s := {x | u (p x) < t}
  have : BorelSpace P := ⟨rfl⟩
  have : Nonempty P := hne.to_subtype
  have ho : Topology.IsOpenEmbedding p := (hU.sdiff hY).isOpenEmbedding_subtypeVal
  have hi : ∀ x, p x ∈ closure U := fun x => subset_closure x.property.1
  have hu := (psh_iff (hU.sdiff hY)).mpr ⟨hs,hps⟩
  have hr : Regular (H n) p u := fun x => hu.at_point (hU.sdiff hY) x.property
  have hc : Continuous (u ∘ p) := hs.continuousOn.comp_continuous ho.continuous fun x => x.property
  have hm : MeasurableSet s := (isOpen_lt hc continuous_const).measurableSet
  obtain ⟨Ω,he⟩ := ((Lecture.kahler_iff a).mp ha).realize
  have hn' : 2 ≤ Module.finrank ℂ (H n) := by rw [dimension]; exact hn
  obtain ⟨⟨ν,hv,_⟩,hh⟩ := equation_4_3 Ω hn' hY hU hne hK hu hz ht
  have hν := volume_law ho a (by omega) ((volume_iff a Ω he).mpr hv)
  obtain ⟨hex,hfin,hflux⟩ := hh ν hv t hpt hreg
  refine ⟨?_,pieces_exist (h := h) ho.continuous hK hi hm,?_⟩
  · obtain ⟨F,hF,huniq⟩ := hex
    exact ⟨F,(flux_iff a Ω he).mpr hF,fun G hG => huniq G ((flux_iff a Ω he).mp hG)⟩
  intro F hF
  obtain ⟨heq,hpos,hsub,hzero⟩ := hflux F ((flux_iff a Ω he).mp hF)
  refine ⟨hpos,hzero,?_⟩
  intro R
  have eq : Ω.squareCoefficient u ∘ p = squareRatio a u ∘ p :=
    funext fun x => (square_ratio a hn Ω he (hr x)).symm
  have hfin' : IntegrableOn (squareRatio a u ∘ p) s ν := eq ▸ hfin
  obtain ⟨hl,hiff,hreal⟩ := R.assemble ho a ha hn hK hi hν hr
  refine ⟨hiff.mp hfin',heq.trans (congrArg Complex.ofReal ?_),hsub.trans ?_⟩
  · change (∫ x in s, (Ω.squareCoefficient u ∘ p) x ∂ν) = _
    rw [eq]
    exact hreal hfin'
  · change (∫⁻ x in s, ENNReal.ofReal ((Ω.squareCoefficient u ∘ p) x) ∂ν) = _
    rw [eq]
    exact hl

end VersionSeven
end DivisorNeighborhoods
