module

public import Bridges.Normalized.StripTest

/-!
# Pulling the psh function back to the marked ANNS suspension
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600


attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

/-- Use the same identification of neighborhoods as in the type
calculation. Every point of the curve lifts to the zero section. -/
theorem strip_test {X : Type} [TopologicalSpace X] {A : Atlas X} (k : A.Pure 2)
    {z : Circle} {V C : Set X} (ho : IsOpen V) (hv : C ⊆ V)
    {Φ : X → WithTop ℝ} (hc : ContinuousOn Φ V) (hp : pshRestriction k (V \ C) Φ) :
    letI := k.charted
    MarkedFiber.Matches C z →
    ∃ T : StripTest z, ∀ x ∈ C, ∃ a ∈ (MarkedFiber.model z).strip, T.g (a,0) = Φ x := by
  let := k.charted
  let := k.complex ∞
  rintro ⟨e,_,hi,hC,hD,heq⟩
  obtain ⟨f,hf,he⟩ := hp
  let S := MarkedFiber.model z
  let y := e.symm ∘ S.point
  let U := S.window ∩ S.point ⁻¹' (e.target ∩ e.symm ⁻¹' V)
  have op : IsOpen U := S.continuous_point.isOpen_inter_preimage S.open_window
    (e.symm.isOpen_inter_preimage ho)
  have hy : ContinuousOn y U := e.symm.continuousOn.comp
    (S.continuous_point.mono inter_subset_left) (fun _ h => h.2.1)
  have hm : MapsTo y U V := fun _ h => h.2.2
  have hiff (p : ℂ × ℂ) (h : p ∈ S.window) (ht : S.point p ∈ e.target) :
      y p ∈ C ↔ p.2 = 0 := by
    change e.symm (S.point p) ∈ C ↔ _
    rw [heq _ (e.map_target ht),e.right_inv ht,S.point_center h]
  have off {p : ℂ × ℂ} (h : p ∈ U) (hn : p.2 ≠ 0) : y p ∈ V \ C :=
    ⟨hm h,mt (hiff p h.1 h.2.1).mp hn⟩
  refine ⟨⟨U,Φ ∘ y,f ∘ y,op,inter_subset_left,?_,?_,hc.comp hy hm,
    fun p h hn => he _ (off h hn),?_⟩,?_⟩
  · intro a ha
    have hw := S.middle ha
    have ht := hD ((S.point_center hw).mpr rfl)
    exact ⟨hw,ht,hv ((hiff _ hw ht).mpr rfl)⟩
  · intro p q h hq hr
    have h' := (S.point_eq h.1 hq).mpr hr
    have htarget : S.point q ∈ e.target ∩ e.symm ⁻¹' V := h' ▸
      (show S.point p ∈ e.target ∩ e.symm ⁻¹' V from h.2)
    have hy' : y p = y q := congrArg e.symm h'
    exact ⟨⟨hq,htarget⟩,congrArg Φ hy',congrArg f hy'⟩
  · intro D hD γ hγ hd
    apply hf hD (y ∘ γ) _ (fun t ht => off (hd t ht).1 (hd t ht).2)
    intro t ht
    have hu := (hd t ht).1
    have he' := hi.contMDiffAt (e.open_target.mem_nhds hu.2.1)
    have hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ γ t :=
      (hγ t ht).contDiffAt.contMDiffAt
    have hh := he'.comp t ((S.point_hol hu.1).comp t hg)
    exact (((SurfaceModel.ofPair (y (γ t))).comp t hh).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt
  · intro x hx
    obtain ⟨⟨a,w⟩,h,he'⟩ := S.point_onto (mem_univ (e x))
    have hzero := (S.point_center h).mp
      (he'.symm ▸ (heq x (hC hx)).mp hx)
    change w = 0 at hzero
    subst w
    refine ⟨a,h.1,congrArg Φ ?_⟩
    exact (congrArg e.symm he').trans (e.left_inv (hC hx))

end DivisorNeighborhoods.Gamma.Family.Tubes
