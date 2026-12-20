module

public import ANNS.ChapterIII.CompactDivisorFrame
public import Bridges.TraceSurfaceMetricV7
public import Bridges.ChartLevi
public import Bridges.LectureGrowth

/-!
# The adapted divisor metric with curvature supported inside Ω

Use the cutoff construction of ANNS III.2.146 in the prescribed open
neighborhood. Where the divisor section has unit norm it provides a
holomorphic unit frame, so the curvature of the reference metric vanishes.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Surface
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open DivisorMetric DivisorMetric.CompactSupport Kahler
open TopologicalSpace Set Filter Lecture
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 5400

variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {D : Weil.Divisor A.object}
    (a : A.Pure 2) (F : WeilFrames A D)

theorem curvature_of_unit (g : (divisorBundle D).data.Metric) {x : X}
    (hx : x ∉ Weil.support D) (hu : ∀ᶠ y in 𝓝 x, size D g y = 1) :
    letI := a.charted
    (reference a F g).curvature F.cover x = 0 := by
  let := a.charted
  let d := divisorDisplay F x (a.admitted x)
  let R := reference a F g
  have hi : x ∈ F.frames.W x := F.mem x
  have hd : x ∈ d.base := ⟨a.mem x,hi⟩
  have hs := (R.smooth x).contMDiffAt ((F.base x).isOpen.mem_nhds hi)
  have hc := coord_good D d hd hx
  have hf : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ (coordinate D d) x :=
    contMDiffAt_iff.mpr ⟨hc.continuousAt,((Atlas.good_iff (a.admitted x)
      (a.mem x)).mp hc).contDiffAt.contDiffWithinAt⟩
  have he : ∀ᶠ y in 𝓝 x, 1 = R.r x y * ‖coordinate D d y‖ ^ 2 := by
    filter_upwards [hu,d.base.isOpen.eventually_mem hd] with y hy hy'
    exact hy.symm.trans ((size_formula D g d hy').trans (mul_comm _ _))
  have h := levi_log_mul (b := fun _ => 1) hs (R.pos x x hi) hf (coord_ne D d hd hx) he
  rw [R.curvature_frame F.cover hi]
  unfold Reference.frameWeight
  rw [← h]
  apply ext₂
  intro v w
  change Connection.ddc (fun _ : H 2 => -Real.log 1) (a.coord x x) ![v,w] = 0
  rw [ddc_eval contDiffAt_const]
  simp

/-- The ANNS metric is adapted on X, and its curvature is supported in Ω. -/
theorem adapted_inside (hY : IsCompact (supportOf A D)) (Ω : Opens X)
    (hi : (supportOf A D) ⊆ Ω) :
    letI := a.charted
    ∃ g : (divisorBundle D).data.Metric, Adapted D g ∧
      ∃ K : Set X, IsCompact K ∧ K ⊆ Ω ∧ ∀ x ∉ K, (reference a F g).curvature F.cover x = 0 := by
  let := a.charted
  let := a.real ∞
  let := A.locallyCompact
  obtain ⟨K,hK,hsub,hΩ⟩ := exists_compact_between hY Ω.isOpen hi
  obtain ⟨f,hf,hs,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,H 2) (n := ⊤) hY.isClosed hsub
  have hχ : A.RealCOn ∞ f univ := a.realCOn_iff.mpr f.contMDiff
  have hc : ∀ x ∈ (supportOf A D), f =ᶠ[𝓝 x] (1 : X → ℝ) :=
    fun _ hx => hf.filter_mono (nhds_le_nhdsSet hx)
  have hts : tsupport f ⊆ K :=
    closure_minimal (fun x hx => by_contra fun he => hx (hs x he)) hK.isClosed
  obtain ⟨g⟩ := (divisorBundle D).data.metric_exists_countable
  refine ⟨_,adapted_adjust D g hχ (HasCompactSupport.intro hK hs) hc,K,hK,hΩ,?_⟩
  intro x hx
  apply curvature_of_unit a F _ (fun hy => hx (interior_subset (hsub hy)))
  filter_upwards [hK.isClosed.isOpen_compl.eventually_mem hx] with y hy
  exact unit_outside D g hχ hc (fun ht => hy (hts ht))

end DivisorNeighborhoods.Trace.Surface
