module

public import Bridges.TraceEqualityV7
public import Bridges.LectureDisc
public import ANNS.ChapterI.SubharmonicLog

/-!
# The extended logarithm in Theorem 1.1

At zeros of the canonical section the value is minus infinity. In a
unit length holomorphic frame the logarithm on a disc is the ANNS
logarithm of the squared modulus of a holomorphic function. This also
covers discs whose image lies entirely in the support.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.OneVariable
open Filter Set Kahler
open scoped Manifold Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X J : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {Y : Set X} {W : J → Set X}

/-- Disc test for a function that may take the value −∞. -/
def ExtendedPSH (h : A.Pure n) (u : X → WithBot ℝ) : Prop :=
  letI := h.charted
  ∀ {B : Set ℂ}, IsOpen B → ∀ γ : ℂ → X,
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ,H n) γ B → SubharmonicOn (u ∘ γ) B

section Local
variable [ChartedSpace (H n) X] {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) W}
    (cover : ∀ x : X, ∃ i, x ∈ W i) (D : Equations Y L) (g : Reference L)

open Classical in
/-- The function v of Theorem 1.1, with its prescribed values on Y. -/
def sectionLog (x : X) : WithBot ℝ :=
  if x ∈ Y then ⊥ else ↑(Real.log (g.radius cover D x ^ 2))

theorem sectionLog_poles (x : X) : sectionLog cover D g x = ⊥ ↔ x ∈ Y := by
  classical
  by_cases hx : x ∈ Y
  · rw [sectionLog,ite_eq_left hx]
    exact iff_of_true rfl hx
  · rw [sectionLog,ite_eq_right hx]
    exact iff_of_false WithBot.coe_ne_bot hx

/-- A local equation in a unit length frame. Its zero set and its
squared modulus are both identified, including at zeros. -/
theorem unit_equation [IsManifold 𝓘(ℂ,H n) ∞ X]
    (hz : ∀ x, g.curvature cover x = 0) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ a : X → ℂ,
      ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ) ∞ a U ∧
      ∀ y ∈ U, (a y = 0 ↔ y ∈ Y) ∧ ‖a y‖ ^ 2 = g.radius cover D y ^ 2 := by
  obtain ⟨i,hi⟩ := cover x
  obtain ⟨U,ho,hx,hW,u,hu,hu'⟩ := local_unit_frame cover g hz hi
  have hn (y : X) (hy : y ∈ U) : u y ≠ 0 := by
    intro he
    simpa [he] using hu' y hy
  refine ⟨U,ho,hx,fun y => D.w i y / u y,?_,?_⟩
  · simp only [div_eq_mul_inv]
    exact ((D.hol i).mono hW).mul (hu.inv₀ hn)
  · intro y hy
    have hp := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn y hy))
    refine ⟨by simp [div_eq_zero_iff,hn y hy,D.support i y (hW hy)],?_⟩
    rw [norm_div,div_pow,g.radius_sq cover D (hW hy),div_eq_iff hp,
      mul_right_comm,hu' y hy,one_mul]

end Local

private theorem local_log_subharmonic {B : Set ℂ} (ho : IsOpen B) (u : ℂ → WithBot ℝ)
    (hl : ∀ z ∈ B, ∃ a : ℂ → ℂ, AnalyticAt ℂ a z ∧ u =ᶠ[𝓝 z] logSq a) :
    SubharmonicOn u B := by
  apply of_harmonic_locus ho
  · intro z hz t ht
    obtain ⟨a,ha,he⟩ := hl z hz
    rw [he.self_of_nhds] at ht
    cases t with
    | bot => exact (not_lt_bot ht).elim
    | coe b =>
      have hc := ha.continuousAt.norm.pow 2
      apply Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [he,hc.eventually (gt_mem_nhds ((logSq_lt b).mp ht))] with w hw hw'
      exact hw.symm ▸ (logSq_lt b).mpr hw'
  · intro z hz hn
    obtain ⟨a,ha,he⟩ := hl z hz
    have hp : a z ≠ 0 := fun h => hn (he.self_of_nhds.trans (logSq_zero h))
    refine ⟨_,logSq_harmonic ha hp,?_⟩
    filter_upwards [he,ha.continuousAt.eventually_ne hp] with w hw hw'
    exact hw.trans (ite_eq_right hw')

/-- The plurisubharmonicity assertion in Theorem 1.1 on all of Ω. -/
theorem sectionLog_psh (h : A.Pure n) (cover : ∀ x : X, ∃ i, x ∈ W i) :
    letI := h.charted
    ∀ {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) W} (D : Equations Y L)
      (g : Reference L), (∀ x, g.curvature cover x = 0) →
      ExtendedPSH h (sectionLog cover D g) := by
  let := h.charted
  let := h.complex ∞
  intro L D g hzero B ho γ hγ
  apply local_log_subharmonic ho
  intro z hz
  obtain ⟨U,hU,hx,a,ha,he⟩ := unit_equation cover D g hzero (γ z)
  let V := B ∩ γ ⁻¹' U
  have hV : IsOpen V := hγ.continuousOn.isOpen_inter_preimage ho hU
  have hz' : z ∈ V := ⟨hz,hx⟩
  have hd : DifferentiableOn ℂ (a ∘ γ) V := mdifferentiableOn_iff_differentiableOn.mp
    ((ha.mdifferentiableOn (by simp)).comp (hγ.mono inter_subset_left) inter_subset_right)
  refine ⟨a ∘ γ,hd.analyticAt (hV.mem_nhds hz'),?_⟩
  filter_upwards [hV.eventually_mem hz'] with y hy
  obtain ⟨h₁,h₂⟩ := he (γ y) hy.2
  simp only [Function.comp_apply,sectionLog,logSq,h₂]
  by_cases hmem : γ y ∈ Y
  · rw [ite_eq_left hmem,ite_eq_left (h₁.mpr hmem)]
  · rw [ite_eq_right hmem,ite_eq_right (mt h₁.mp hmem)]


/-- Off the support the same extended logarithm is locally the real
part of a holomorphic function in the chosen coordinates. -/
theorem sectionLog_pluriharmonic [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) W}
    (cover : ∀ x : X, ∃ i, x ∈ W i) (D : Equations Y L) (g : Reference L)
    (hz : ∀ x, g.curvature cover x = 0) (x : X) (hx : x ∉ Y) :
    ∃ F : H n → ℂ, AnalyticAt ℂ F (chartAt (H n) x x) ∧
      ∀ᶠ y in 𝓝 x, sectionLog cover D g y = ↑(F (chartAt (H n) x y)).re := by
  obtain ⟨U,ho,hxU,a,ha,he⟩ := unit_equation cover D g hz x
  let e := chartAt (H n) x
  have hx' : x ∈ e.source := mem_chart_source _ _
  have hs := ha.contMDiffAt (ho.mem_nhds hxU)
  have hn := mt (he _ hxU).1.mp hx
  have hne : (a ∘ e.symm) (e x) ≠ 0 := by simpa only [Function.comp_apply,e.left_inv hx']
  obtain ⟨G,hG,hg⟩ := Connection.exists_log_weight (Coordinates.analytic_pull hs) hne
  refine ⟨fun z => G z + G z,hG.add hG,?_⟩
  filter_upwards [ho.eventually_mem hxU,e.open_source.eventually_mem hx',
    hs.continuousAt.eventually_ne hn, (e.continuousAt hx').eventually hg] with y hy hy' hny hgy
  have hyY := mt (he _ hy).1.mpr hny
  change (G (e y)).re = Real.log ‖a (e.symm (e y))‖ at hgy
  rw [e.left_inv hy'] at hgy
  rw [sectionLog,ite_eq_right hyY,← (he _ hy).2,Complex.add_re,hgy,Real.log_pow]
  norm_num [two_mul]

end DivisorNeighborhoods.Trace
