module

public import Bridges.Normalized.Transverse
public import Bridges.ProofV7Puncture
public import Bridges.CurveGrowthV7
public import ANNSUedaBridge.LittleO

/-!
# The constancy step of Theorem 1.3 (2)

Use the local form of ANNS V.4.6 (ii). At each point, a coordinate from
the finite-type system is among the transverse equations tested in the
growth bound. Disc tests pass through the open inclusion and the change
of coordinates from pairs to functions on Fin 2.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry Set Filter Asymptotics
open ANNS.ChapterIV.SmoothCurve Gamma.SurfaceModel
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4600

attribute [local instance] Gamma.SurfaceModel.paired Gamma.SurfaceModel.manifold

variable {X : Type} [TopologicalSpace X] {A : Atlas X} (h : A.Pure 2) {Y : Set X}

private theorem psh_in_pairs {u : X → ℝ} {W : Set X} (ho : IsOpen W) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ u W → Lecture.Plurisubharmonic h u W →
    ANNS.ChapterV.Psh W u := by
  let := h.charted
  intro hs hp
  constructor
  · intro x hx t ht
    cases t with
    | bot => exact (not_lt_bot ht).elim
    | coe t =>
      have hlt : u x < t := WithBot.coe_lt_coe.mp ht
      have he := (hs.continuousOn.continuousAt (ho.mem_nhds hx)).tendsto.eventually_lt_const hlt
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with y hy
      exact WithBot.coe_lt_coe.mpr hy
  · intro D hD γ hg hm
    have hd : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,H 2) ∞ γ D := by
      intro z hz
      exact ((ofPair (γ z)).comp z (hg.contMDiffAt (hD.mem_nhds hz))).contMDiffWithinAt
    exact hp hD γ (hd.mdifferentiableOn (by simp)) hm

variable [T2Space X]

/-- Use the local little-o tests to obtain a single constant germ. -/
theorem lower_of_anns (hY : IsClosed Y) (m : ℕ) (hc : IsConnected Y) (hk : IsCompact Y) :
    letI := h.charted
    letI := h.complex ∞
    Smooth Y → FiniteType Y m → UedaLowerTransverse h hY m := by
  let := h.charted
  let := h.complex ∞
  intro hs hf c hpos hcm U hU hi P p Φ hΦ hp hg
  let := (Atlas.open_pure h P).charted
  let u := Function.extend p Φ (fun _ => 0)
  have hu : u ∘ p = Φ := Function.extend_comp Subtype.val_injective _ _
  obtain ⟨⟨hs',hp'⟩,_⟩ := psh_descend h (u := u) Φ hu hΦ hp
  have hpsh : ANNS.ChapterV.PshGerm Y u :=
    ⟨U,hU,hi,psh_in_pairs h (hU.sdiff hY) hs' hp'⟩
  have hsmall : ANNS.ChapterV.LocalBelow Y c u := by
    obtain ⟨J,Ω,S,_⟩ := hf.2.1
    intro y
    obtain ⟨j,hj⟩ := mem_iUnion.mp (S.covers y.property)
    refine ⟨ANNS.ChapterV.equation S.toCover j y hj,?_⟩
    intro ε hε
    have he := isLittleO_iff.mp (hg y.val y.property (transverse hs S j) hj) hε
    have hmap : map p (comap p (𝓝 y.val)) = 𝓝[Yᶜ] y.val := by
      have hr : range p = U ∩ Yᶜ := Subtype.range_val
      have hle : 𝓝 y.val ≤ 𝓟 U := le_principal_iff.mpr (hU.mem_nhds (hi y.property))
      rw [map_comap,hr,← inf_principal,← inf_assoc,inf_eq_left.mpr hle]
      rfl
    rw [← hmap,eventually_map]
    filter_upwards [he] with x hx
    change ‖Φ x‖ ≤ ε * ‖‖S.coord j (p x)‖ ^ (-c)‖ at hx
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hx
    change |u (p x)| ≤ ε * ‖S.coord j (p x)‖ ^ (-c)
    rwa [show u (p x) = Φ x from congrFun hu x]
  obtain ⟨V,d,hV,hYV,hd⟩ := ANNS.ChapterV.theorem_4_6_local hs hk hc hf hpos hcm hpsh hsmall
  obtain ⟨y,hy⟩ := hc.nonempty
  refine ⟨y,hy,d,?_⟩
  filter_upwards [(tendsto_comap : Tendsto p (comap p (𝓝 y)) (𝓝 y)).eventually
    (hV.eventually_mem (hYV hy))] with x hx
  exact (congrFun hu x).symm.trans (hd (p x) ⟨hx,x.property.2⟩)

end DivisorNeighborhoods.VersionSeven
