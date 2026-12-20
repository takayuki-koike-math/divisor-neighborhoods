module

public import Bridges.Normalized.StripTest
public import Bridges.Normalized.PuncturedDisc

/-!
# Propagation of finiteness along the zero section

For the strip of the square suspension, apply Koike–Ogawa §5's
transverse maximum estimate on a family of discs with common radius.
Their boundary circles have a uniform finite bound. Thus the finite
locus on the strip is relatively closed as well as open.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.ChapterIV.Suspension Filter _root_.Metric Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private theorem transverse_bound {z : Circle} (T : StripTest z) {a : ℂ}
    (ha : a ∈ (MarkedFiber.model z).strip) :
    ∃ M : ℝ, ∀ᶠ b in 𝓝 a, T.g (b,0) ≠ ⊤ → T.g (b,0) ≤ ↑M := by
  obtain ⟨r,hr,hU⟩ := nhds_basis_closedBall.mem_iff.mp (T.op.mem_nhds (T.mid a ha))
  have hdisc {b w : ℂ} (hb : b ∈ closedBall a r) (hw : w ∈ closedBall 0 r) :
      (b,w) ∈ T.U := by
    apply hU
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (mem_closedBall.mp hb) (mem_closedBall.mp hw)
  let K : Set (ℂ × ℂ) := closedBall a r ×ˢ sphere 0 r
  have hK : IsCompact K := (isCompact_closedBall a r).prod (isCompact_sphere 0 r)
  have hsub : K ⊆ T.U := fun _ hp => hdisc hp.1 (sphere_subset_closedBall hp.2)
  have hnonzero {w : ℂ} (hw : w ∈ sphere 0 r) : w ≠ 0 := by
    intro h
    exact hr.ne (by simpa [h] using mem_sphere.mp hw)
  have hf : ContinuousOn T.f K := by
    apply WithTop.isEmbedding_coe.isInducing.continuousOn_iff.mpr
    exact (T.cont.mono hsub).congr fun p hp =>
      (T.agrees p (hsub hp) (hnonzero hp.2)).symm
  obtain ⟨M,hM⟩ := hK.bddAbove_image hf
  refine ⟨M,?_⟩
  filter_upwards [closedBall_mem_nhds a hr] with b hb
  intro hfin
  let γ : ℂ → ℂ × ℂ := fun w => (b,w)
  have hγ : MapsTo γ (closedBall 0 r) T.U := fun _ hw => hdisc hb hw
  refine punctured_bound (g := T.g ∘ γ) (f := T.f ∘ γ) hr
    (T.cont.comp (by unfold γ; fun_prop) hγ) hfin
    (fun w hw hn => T.agrees _ (hγ hw) hn) ?_ ?_
  · exact T.disc (isOpen_ball.sdiff isClosed_singleton) γ (by
      intro w _
      unfold γ
      fun_prop) fun _ hw => ⟨hγ (ball_subset_closedBall hw.1),hw.2⟩
  · intro w hw
    rw [Function.comp_apply,T.agrees _ (hγ (sphere_subset_closedBall hw)) (hnonzero hw)]
    exact WithTop.coe_le_coe.mpr (hM (mem_image_of_mem _ (show γ w ∈ K from ⟨hb,hw⟩)))

/-- A single finite value suffices on the zero section of the suspension. -/
theorem finite_strip {z : Circle} (T : StripTest z) (h0 : T.g (0,0) ≠ ⊤) :
    ∀ a ∈ (MarkedFiber.model z).strip, T.g (a,0) ≠ ⊤ := by
  let S := (MarkedFiber.model z).strip
  have hs : IsOpen S := (MarkedFiber.model z).open_strip
  have hzero : (0 : ℂ) ∈ S := by norm_num [S,Data.strip,MarkedFiber.periods]
  have hcon : IsPreconnected S := by
    have he : S = Complex.imCLM.toLinearMap ⁻¹' Ioo (-(1 : ℝ)/4) (5/4) := by
      ext w
      simp [S,Data.strip,MarkedFiber.periods]
    rw [he]
    exact ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  let G : ℂ → WithTop ℝ := fun b => T.g (b,0)
  have hc : ContinuousOn G S := T.cont.comp
    (show ContinuousOn (fun b : ℂ => (b,(0 : ℂ))) S by fun_prop) (fun _ h => T.mid _ h)
  have ho : IsOpen (S ∩ G ⁻¹' {x | x ≠ ⊤}) := hc.isOpen_inter_preimage hs isOpen_ne
  suffices S ⊆ S ∩ G ⁻¹' {x | x ≠ ⊤} from fun _ h => (this h).2
  refine hcon.subset_of_closure_inter_subset ho ⟨0,hzero,hzero,h0⟩ ?_
  rintro a ⟨hcl,ha⟩
  refine ⟨ha,?_⟩
  change G a ≠ ⊤
  intro he
  obtain ⟨M,hM⟩ := transverse_bound T ha
  have hgt : (M : WithTop ℝ) < G a := he ▸ WithTop.coe_lt_top M
  have hl := (hc.continuousAt (hs.mem_nhds ha)).eventually (lt_mem_nhds hgt)
  obtain ⟨b,⟨hb,hb'⟩,_,hf⟩ := mem_closure_iff_nhds.mp hcl _ (inter_mem hM hl)
  exact (not_le.mpr hb') (hb hf)

end DivisorNeighborhoods.Gamma.Family.Tubes
