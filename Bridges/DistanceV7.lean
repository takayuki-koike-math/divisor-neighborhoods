module
public import Bridges.LocalPower
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The comparison with distance in Theorem 1.3 (2)

In adapted coordinates the equation of the reduced curve is the
second coordinate. Projecting to the curve and taking a nearest point
give the two local inequalities. Use the reference metric in each
frame and compactness of the curve to make them uniform.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Set Filter Kahler
open scoped Topology Manifold ContDiff NNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {X : Type} [MetricSpace X] {Y : Set X} {x : X}

private theorem distance_tendsto (hY : IsCompact Y) (hne : Y.Nonempty) :
    Tendsto (fun p => Metric.infDist p Y) (punctured Y) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    simp only [punctured, eventually_inf_principal, eventually_nhdsSet_iff_forall]
    intro y hy
    filter_upwards [Metric.ball_mem_nhds y hε] with p hp
    intro _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact (Metric.infDist_le_dist_of_mem hy).trans_lt (Metric.mem_ball.mp hp)
  · filter_upwards [eventually_punctured (Y := Y) isOpen_univ (subset_univ _)] with p hp
    exact (hY.isClosed.notMem_iff_infDist_pos hne).mp hp.2

/-- Apply the compactness argument for local bounds with the first power. -/
private theorem uniform_linear {f g : X → ℝ} (hY : IsCompact Y) (hg : ∀ p, 0 ≤ g p)
    (h : ∀ x ∈ Y, ∃ C : ℝ, ∀ᶠ p in 𝓝 x, f p ≤ C * g p) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ p in punctured Y, a * f p ≤ g p := by
  have hb : ∀ x ∈ Y, PowerBoundAt Y f g (-1) x := by
    intro y hy
    obtain ⟨C,hC⟩ := h y hy
    refine ⟨max 1 C,lt_max_of_lt_left zero_lt_one,?_⟩
    filter_upwards [hC] with p hp
    intro _
    rw [neg_neg,Real.rpow_one]
    exact hp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg p))
  obtain ⟨C,hC,he⟩ := (uniform_power_iff hY hg).mpr hb
  refine ⟨C⁻¹,inv_pos.mpr hC,?_⟩
  filter_upwards [he] with p hp
  rw [neg_neg,Real.rpow_one] at hp
  exact (inv_mul_le_iff₀ hC).mpr hp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    {J : Type} {W : J → Set X} {L : Flat.LineCocycle (E := E) W}

/-- Adapted surface coordinates for the reduced smooth curve and the
ambient distance used in Ueda's estimates. The metric comparison is
required only between the ambient chart and its coordinate domain.
Both can be shrunk around each center separately. -/
def Equations.DistanceCharts (D : Equations Y L) : Prop :=
  ∀ x ∈ Y, ∃ i, ∃ e : OpenPartialHomeomorph X (ℂ × ℂ),
    x ∈ e.source ∧ e.source ⊆ W i ∧
    ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ e.symm e.target ∧
    (∀ p ∈ e.source, (e p).2 = D.w i p) ∧
    ∃ K K' : ℝ≥0, LipschitzOnWith K e e.source ∧ LipschitzOnWith K' e.symm e.target

namespace VersionSeven
variable (D : Equations Y L)

/-- Near a point of the curve the projection to the first coordinate
and a closest point of the curve both stay in the same chart. -/
private theorem equation_dist (hY : IsCompact Y) (hx : x ∈ Y)
    {i : J} {e : OpenPartialHomeomorph X (ℂ × ℂ)} (he : x ∈ e.source)
    (hs : e.source ⊆ W i) (hw : ∀ p ∈ e.source, (e p).2 = D.w i p)
    {K K' : ℝ≥0} (hK : LipschitzOnWith K e e.source)
    (hK' : LipschitzOnWith K' e.symm e.target) :
    ∀ᶠ p in 𝓝 x, Metric.infDist p Y ≤ (K' : ℝ) * ‖D.w i p‖ ∧
      ‖D.w i p‖ ≤ (K : ℝ) * Metric.infDist p Y := by
  have hzero : (e x).2 = 0 := (hw x he).trans ((D.support i x (hs he)).mp hx)
  have hpj : ∀ᶠ p in 𝓝 x, ((e p).1, (0 : ℂ)) ∈ e.target := by
    have ht : Tendsto (fun p => ((e p).1, (0 : ℂ))) (𝓝 x) (𝓝 (e x)) := by
      have h := (e.continuousAt he).fst.tendsto.prodMk_nhds (tendsto_const_nhds (x := (0 : ℂ)))
      have hpc : ((e x).1,(0 : ℂ)) = e x := by rw [← hzero, Prod.mk.eta]
      rwa [hpc] at h
    exact ht.eventually (e.open_target.eventually_mem (e.map_source he))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds he)
  filter_upwards [e.open_source.eventually_mem he,hpj,
    Metric.ball_mem_nhds x (half_pos hδ)] with p hp hpj' hnear
  constructor
  · let q : ℂ × ℂ := ((e p).1,0)
    have hq : q ∈ e.target := hpj'
    have hqY : e.symm q ∈ Y := by
      apply (D.support i _ (hs (e.map_target hq))).mpr
      rw [← hw _ (e.map_target hq),e.right_inv hq]
    have hh := hK'.dist_le_mul (e p) (e.map_source hp) q hq
    rw [e.left_inv hp] at hh
    have hdist : dist (e p) q = ‖D.w i p‖ := by
      simp only [q,Prod.dist_eq,dist_self,dist_zero_right,hw p hp,max_eq_right (norm_nonneg _)]
    rw [hdist] at hh
    exact (Metric.infDist_le_dist_of_mem hqY).trans hh
  · obtain ⟨y,hy,hd⟩ := hY.exists_infDist_eq_dist ⟨x,hx⟩ p
    have hy' : y ∈ e.source := by
      apply hball
      rw [Metric.mem_ball]
      apply lt_of_le_of_lt (dist_triangle y p x)
      rw [dist_comm y p, ← hd]
      have hpx := Metric.mem_ball.mp hnear
      have hle : Metric.infDist p Y ≤ dist p x := Metric.infDist_le_dist_of_mem hx
      linarith
    have hy₀ := (D.support i y (hs hy')).mp hy
    have hdist : dist (e p).2 (e y).2 ≤ dist (e p) (e y) := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    rw [hw p hp,hw y hy',hy₀,dist_zero_right] at hdist
    rw [hd]
    exact hdist.trans (hK.dist_le_mul p hp y hy')

variable [NormedSpace ℝ E]
    (cover : ∀ y : X, ∃ i, y ∈ W i) (H : Reference L)

private theorem frame_dist (hY : IsCompact Y) (hc : D.DistanceCharts) (hx : x ∈ Y) :
    ∃ A B : ℝ, ∀ᶠ p in 𝓝 x, Metric.infDist p Y ≤ A * H.radius cover D p ∧
      H.radius cover D p ≤ B * Metric.infDist p Y := by
  obtain ⟨i,e,he,hs,_,_,hw,K,K',hK,hK'⟩ := hc x hx
  have hp : 0 < √(H.r i x) := Real.sqrt_pos.mpr (H.pos i x (hs he))
  have ht := ((H.smooth i).continuousOn.continuousAt ((L.isOpen i).mem_nhds (hs he))).sqrt
  let a : ℝ := √(H.r i x) / 2
  have ha : 0 < a := half_pos hp
  have hl : ∀ᶠ p in 𝓝 x, a < √(H.r i p) :=
    ht.tendsto.eventually_const_lt (half_lt_self hp)
  have hu : ∀ᶠ p in 𝓝 x, √(H.r i p) < √(H.r i x) + 1 :=
    ht.tendsto.eventually_lt_const (lt_add_one _)
  refine ⟨(K' : ℝ) * a⁻¹,(√(H.r i x) + 1) * (K : ℝ),?_⟩
  filter_upwards [equation_dist D hY hx he hs hw hK hK',hl,hu,e.open_source.eventually_mem he]
    with p hd hpl hpu hpe
  rw [H.radius_formula cover D (hs hpe),mul_assoc,mul_assoc]
  constructor
  · refine hd.1.trans (mul_le_mul_of_nonneg_left ?_ K'.coe_nonneg)
    exact (le_inv_mul_iff₀ ha).mpr (mul_le_mul_of_nonneg_right hpl.le (norm_nonneg _))
  · exact mul_le_mul hpu.le hd.2 (norm_nonneg _) (by positivity)

/-- Version 7, line 1400. The radius of the canonical section for any
smooth reference metric is comparable with the distance to the curve.
The constants are uniform on a punctured neighborhood of the support. -/
theorem distance_comparison (cover : ∀ y : X, ∃ i, y ∈ W i) (D : Equations Y L)
    (H : Reference L) (hY : IsCompact Y) (hne : Y.Nonempty) (hc : D.DistanceCharts) :
    (∀ᶠ p in punctured Y, 0 < H.radius cover D p) ∧
    Tendsto (fun p => Metric.infDist p Y) (punctured Y) (𝓝[>] 0) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ᶠ p in punctured Y, a * Metric.infDist p Y ≤ H.radius cover D p) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ᶠ p in punctured Y, a * H.radius cover D p ≤ Metric.infDist p Y) := by
  have hr : ∀ p, 0 ≤ H.radius cover D p :=
    fun p => (H.metric cover).metricNorm_nonneg p (D.sectionD cover p)
  have hd : ∀ p, 0 ≤ Metric.infDist p Y := fun _ => Metric.infDist_nonneg
  refine ⟨?_,distance_tendsto hY hne,uniform_linear hY hr ?_,uniform_linear hY hd ?_⟩
  · filter_upwards [eventually_punctured (Y := Y) isOpen_univ (subset_univ _)] with p hp
    obtain ⟨i,hi⟩ := cover p
    rw [H.radius_formula cover D hi]
    exact mul_pos (Real.sqrt_pos.mpr (H.pos i p hi))
      (norm_pos_iff.mpr (mt (D.support i p hi).mpr hp.2))
  · intro y hy
    obtain ⟨A,B,h⟩ := frame_dist D cover H hY hc hy
    exact ⟨A,h.mono fun _ hp => hp.1⟩
  · intro y hy
    obtain ⟨A,B,h⟩ := frame_dist D cover H hY hc hy
    exact ⟨B,h.mono fun _ hp => hp.2⟩

end VersionSeven
end DivisorNeighborhoods
