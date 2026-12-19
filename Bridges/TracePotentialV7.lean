module

public import Bridges.TraceEllipticV7
public import Bridges.TraceVolumeV7

/-!
# The Stein exhaustion used in Lemma 2.3 of v7

For the implication of Demailly I (6.18) used at lines 659–662, pull the
squared Euclidean norm back along Oka's proper holomorphic embedding.
Recover a left inverse locally by extending Stein coordinates. ANNS III.2
computes the positive complex Hessian of this pullback.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Kahler Exterior Coefficients Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 260000

namespace SteinPotential
open Plurisubharmonic Plurisubharmonic.Strict
variable {n d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [IsManifold 𝓘(ℂ,H n) ∞ X] {U : TopologicalSpace.Opens X}

/-- Extend the Stein chart functions through the embedding. Their extensions,
followed by the inverse of the Stein chart, recover the source locally. -/
theorem embedding_derivative (hs : Oka.Stein.SteinManifold (H n) U n)
    {f : X → H d} (hf : ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ,H d) ∞ f U)
    (ext : ∀ g : X → ℂ, ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ) ∞ g U →
      ∃ u : H d → ℂ, AnalyticOnNhd ℂ u univ ∧ EqOn (u ∘ f) g U)
    {x : X} (hx : x ∈ U) :
    let c := chartAt (H n) x
    AnalyticAt ℂ (f ∘ c.symm) (c x) ∧
      Function.Injective (fderiv ℂ (f ∘ c.symm) (c x)) := by
  intro c
  have hc : x ∈ c.source := mem_chart_source _ _
  have hF : AnalyticAt ℂ (f ∘ c.symm) (c x) := by
    apply (analyticAt_pi_iff (f := fun i z => f (c.symm z) i)).mpr
    intro i
    apply ChartStalk.analytic hc (g := fun x => f x i)
    filter_upwards [U.isOpen.eventually_mem hx] with y hy
    exact (contMDiffOn_pi_module_iff.mp hf i).contMDiffAt (U.isOpen.mem_nhds hy)
  refine ⟨hF,?_⟩
  obtain ⟨e,he,ha,hi⟩ := hs.charts ⟨x,hx⟩
  change x ∈ e.source at he
  choose u hu heq using fun i : Fin n => ext _ (contMDiffOn_pi_module_iff.mp ha i)
  let g := fun z : H d => fun i => u i z
  have hg : AnalyticAt ℂ g (f x) := (analyticAt_pi_iff (f := u)).mpr fun i => hu i _ trivial
  have hgf (y : X) (hy : y ∈ U) : g (f y) = e y := funext fun i => heq i hy
  let F := f ∘ c.symm
  let G := (c ∘ e.symm) ∘ g
  have hG : DifferentiableAt ℂ G (F (c x)) := by
    have h₁ : ContMDiffAt 𝓘(ℂ,H n) 𝓘(ℂ,H n) ∞ c (e.symm (e x)) := by
      rw [e.left_inv he]
      exact contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hc)
    have h₂ := hi.contMDiffAt (e.open_target.mem_nhds (e.map_source he))
    have h₃ : DifferentiableAt ℂ (c ∘ e.symm) (g (f x)) := by
      rw [hgf x hx]
      exact (h₁.comp _ h₂).contDiffAt.differentiableAt (by simp)
    change DifferentiableAt ℂ G (f (c.symm (c x)))
    rw [c.left_inv hc]
    exact h₃.comp _ hg.differentiableAt
  have hid : G ∘ F =ᶠ[𝓝 (c x)] id := by
    filter_upwards [c.open_target.eventually_mem (c.map_source hc),
      (ChartStalk.tendsto hc).eventually (U.isOpen.eventually_mem hx),
      (ChartStalk.tendsto hc).eventually (e.open_source.eventually_mem he)] with y hy hy' hy''
    change c (e.symm (g (f (c.symm y)))) = y
    rw [hgf (c.symm y) hy',e.left_inv (show c.symm y ∈ e.source from hy''),c.right_inv hy]
  have hd := hid.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hG hF.differentiableAt,fderiv_id] at hd
  have hl (v : H n) : fderiv ℂ G (F (c x)) (fderiv ℂ F (c x) v) = v :=
    DFunLike.congr_fun hd v
  exact Function.LeftInverse.injective hl

/-- The sublevel of the Euclidean square is compact, also for negative levels. -/
theorem square_compact (d : ℕ) (a : ℝ) : IsCompact {z : H d | Strict.square z ≤ a} := by
  refine (isCompact_closedBall (0 : H d) (Real.sqrt a)).of_isClosed_subset
    (isClosed_le smooth_square.continuous continuous_const) ?_
  intro z hz
  rw [_root_.Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg a)]
  intro i
  exact Real.le_sqrt_of_sq_le (le_trans (Finset.single_le_sum (f := fun j => ‖z j‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hz)

/-- ANNS III.2.83 and III.2.85 in the normalization of Section 2. -/
theorem strict_pull {F : H n → H d} {z : H n} (ha : AnalyticAt ℂ F z)
    (hi : Function.Injective (fderiv ℂ F z)) (v : H n) (hv : v ≠ 0) :
    0 < thetaEntry (Connection.ddc (Strict.square ∘ F) z) v := by
  have h₂ : ContDiffAt ℝ 2 (Strict.square ∘ F) z :=
    square_c2.contDiffAt.comp _ (ha.contDiffAt.restrict_scalars ℝ)
  have hp : 0 < OneOne.h (Strict.matrix (Strict.square ∘ F) z) v v := by
    rw [Strict.matrix,pull_levi square_c2.contDiffAt ha]
    exact OneOne.h_positive (square_positive _) _ (fun h => hv (hi (h.trans (map_zero _).symm)))
  rw [Strict.matrix,← Levi.levi_matrix (Hypersurface.smooth_lift h₂)] at hp
  have hh := (Complex.pos_iff.mp hp).1
  change 0 < (Hypersurface.form (Strict.square ∘ F) z v v).re at hh
  rw [Lecture.levi_diagonal h₂] at hh
  exact pos_of_mul_pos_right hh Real.pi_pos.le

/-- The smooth strictly plurisubharmonic exhaustion used for the regular
sublevels in v7. Only the Stein hypothesis of Lemma 2.3 is needed. -/
theorem of_stein [T2Space X] [SigmaCompactSpace X] (hs : Oka.Stein.SteinManifold (H n) U n) :
    Nonempty (SteinPotential n (U : Set X)) := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : LocallyCompactSpace U := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  obtain ⟨f,hf,hc,_,ext⟩ := hs.embedding
  refine ⟨U.isOpen,Strict.square ∘ f,?_,?_,?_⟩
  · intro x hx
    have h := hf.contMDiffAt (U.isOpen.mem_nhds hx)
    have hr : ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ,H (6*n+3)) ∞ f x :=
      contMDiffAt_iff.mpr ⟨h.continuousAt,(contMDiffAt_iff.mp h).2.restrict_scalars ℝ⟩
    exact (smooth_square.contDiffAt.contMDiffAt.comp x hr).contMDiffWithinAt
  · intro a
    have h := (hc.isCompact_preimage (square_compact _ a)).image
      (continuous_subtypeVal : Continuous (Subtype.val : U → X))
    rw [show (U : Set X) ∩ {x | (Strict.square ∘ f) x ≤ a} =
        Subtype.val '' ((fun x : U => f x) ⁻¹' {z | Strict.square z ≤ a}) from by
      ext x
      exact ⟨fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩⟩]
    exact h
  · intro x hx
    obtain ⟨ha,hi⟩ := embedding_derivative hs hf ext hx
    exact strict_pull ha hi

end SteinPotential
end DivisorNeighborhoods.Trace
