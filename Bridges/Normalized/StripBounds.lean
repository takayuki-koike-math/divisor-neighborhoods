module

public import Bridges.Normalized.StripTest
public import Bridges.Normalized.StripIndices

/-!
# Uniform transverse radius and bounds on the end circles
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


namespace StripTest

variable {z : Circle} (T : StripTest z)

private def cell : Set ℂ := {a | a.re ∈ Icc (0 : ℝ) 1 ∧ a.im ∈ Icc (0 : ℝ) 1}

private theorem cell_compact : IsCompact cell :=
  Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

private def reduce (a : ℂ) : ℂ := a - (⌊a.re⌋ : ℂ)

private theorem in_cell {a : ℂ} (ha : a.im ∈ Icc (0 : ℝ) 1) : reduce a ∈ cell := by
  unfold cell reduce
  simp only [mem_ofPred_eq,Complex.sub_re,Complex.sub_im,Complex.intCast_re,
    Complex.intCast_im,sub_zero]
  exact ⟨⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one a.re]⟩,ha⟩

private theorem in_strip {a : ℂ} (ha : a.im ∈ Icc (0 : ℝ) 1) :
    a ∈ (MarkedFiber.model z).strip :=
  (MarkedFiber.model z).contains ha.1 (by simpa [MarkedFiber.periods] using ha.2)

private theorem translate {a w : ℂ} (ha : a.im ∈ Icc (0 : ℝ) 1)
    (h : (reduce a,w) ∈ T.U) : (a,w) ∈ T.U ∧ T.f (a,w) = T.f (reduce a,w) := by
  let S := MarkedFiber.model z
  have hk := T.sub h
  have hw : (a,w) ∈ S.window := ⟨in_strip ha,hk.2⟩
  have he := (S.point_eq hw hk).mpr (shift_rel z a w ⌊a.re⌋)
  obtain ⟨hu,_,hf⟩ := T.sat h hw ((S.point_eq hk hw).mp he.symm)
  exact ⟨hu,hf.symm⟩

/-- First choose the tube over the closed fundamental square. Translate
by the first generator to treat every turn of the leaf at once. -/
theorem radius :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℂ, a.im ∈ Icc (0 : ℝ) 1 →
      ∀ w : ℂ, ‖w‖ ≤ ε → (a,w) ∈ T.U := by
  have h : cell ×ˢ ({0} : Set ℂ) ⊆ T.U := by
    rintro ⟨a,w⟩ ⟨ha,hw⟩
    change w = 0 at hw
    subst w
    exact T.mid a (in_strip ha.2)
  obtain ⟨u,v,_,ho,hu,hv,hs⟩ := generalized_tube_lemma cell_compact isCompact_singleton T.op h
  obtain ⟨ε,he,hε⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ho.mem_nhds (hv (mem_singleton (0 : ℂ))))
  refine ⟨ε,he,fun a ha w hw => (T.translate ha (hs ⟨hu (in_cell ha),hε ?_⟩)).1⟩
  simpa using hw

/-- Compactness away from the curve bounds both boundary circles,
independently of the length of the orbit segment. -/
theorem end_bound {ε δ : ℝ} (hδ : 0 < δ)
    (hu : ∀ a : ℂ, a.im ∈ Icc (0 : ℝ) 1 → ∀ w : ℂ, ‖w‖ ≤ ε → (a,w) ∈ T.U) :
    ∃ M : ℝ, ∀ w : ℂ, δ ≤ ‖w‖ → ‖w‖ ≤ ε → ∀ a : ℂ, a.im = 0 → T.f (a,w) ≤ M := by
  let K := cell ×ˢ (Metric.closedBall (0 : ℂ) ε \ Metric.ball 0 δ)
  have hk : IsCompact K := cell_compact.prod ((isCompact_closedBall _ _).diff Metric.isOpen_ball)
  have hsub : K ⊆ T.U := fun p h => hu _ h.1.2 _ (by simpa using h.2.1)
  have he : EqOn (WithTop.some ∘ T.f) T.g K := by
    intro p hp
    apply (T.agrees _ (hsub hp) _).symm
    intro e
    exact hp.2.2 (e.symm ▸ Metric.mem_ball_self hδ)
  have hc : ContinuousOn T.f K :=
    WithTop.isEmbedding_coe.continuousOn_iff.mpr ((T.cont.mono hsub).congr he)
  obtain ⟨M,hM⟩ := (hk.image_of_continuousOn hc).bddAbove
  refine ⟨M,?_⟩
  intro w hw he' a ha
  have hi : a.im ∈ Icc (0 : ℝ) 1 := by simp [ha]
  have h : (reduce a,w) ∈ K := ⟨in_cell hi,by simpa using he',by simpa using hw⟩
  rw [(T.translate hi (hsub h)).2]
  exact hM (mem_image_of_mem _ h)

end StripTest

end DivisorNeighborhoods.Gamma.Family.Tubes
