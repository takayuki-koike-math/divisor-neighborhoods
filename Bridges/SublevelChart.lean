module

public import Bridges.HalfChart

/-!
# Charts for the closed sublevel set

At the boundary the specified coordinate is exactly t − u. Interior and
exterior charts avoid the level strictly.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler.Boundary
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

variable {m n : ℕ}

def Side (t r : ℝ) (y : Model n) : DomainChartKind n → Prop
  | .outside => t < r
  | .inside => r < t
  | .boundary i => y i = t - r

theorem Side.sublevel {t r : ℝ} {y : Model n} {s : DomainChartKind n} (h : Side t r y s) :
    y ∈ s.region ↔ r ≤ t := by
  cases s with
  | outside => exact iff_of_false (notMem_empty _) (lt_iff_not_ge.mp h)
  | inside => exact iff_of_true (mem_univ _) (le_of_lt h)
  | boundary i =>
    change 0 ≤ y i ↔ _
    rw [show y i = t-r from h,sub_nonneg]

structure Rechart (V : Set (Model n)) (f : Model n → ℝ) (t : ℝ) where
  e : OpenPartialHomeomorph (Model n) (Model n)
  sub : e.source ⊆ V
  smooth : ContDiffOn ℝ ∞ e e.source
  inverse : ContDiffOn ℝ ∞ e.symm e.target
  pos : ∀ y ∈ e.source, 0 < (fderiv ℝ e y).det
  kind : DomainChartKind n
  side : ∀ y ∈ e.target, Side t (f (e.symm y)) y kind

namespace Rechart
variable {f : Model n → ℝ} {V : Set (Model n)} {a : Model n} {t : ℝ}

theorem inverse_pos (R : Rechart V f t) {y : Model n} (hy : y ∈ R.e.target) :
    0 < (fderiv ℝ R.e.symm y).det := by
  have hf := (R.smooth.contDiffAt (R.e.open_source.mem_nhds
    (R.e.map_target hy))).differentiableAt (by simp)
  have hg := (R.inverse.contDiffAt (R.e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have he : R.e ∘ R.e.symm =ᶠ[𝓝 y] id :=
    (R.e.open_target.eventually_mem hy).mono fun _ hz => R.e.right_inv hz
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y hf hg,fderiv_id] at hd
  have hm : (fderiv ℝ R.e (R.e.symm y)).det * (fderiv ℝ R.e.symm y).det = 1 := by
    change LinearMap.det _ * LinearMap.det _ = _
    rw [← LinearMap.det_comp,← LinearMap.det_id (A := ℝ) (M := Model n)]
    exact congrArg (fun L : Model n →L[ℝ] Model n => LinearMap.det L.toLinearMap) hd
  exact pos_of_mul_pos_right (by rw [hm]; exact zero_lt_one) (R.pos _ (R.e.map_target hy)).le

theorem of_side (ho : IsOpen V) (ha : a ∈ V) (s : DomainChartKind n)
    (hh : ∀ᶠ y in 𝓝 a, Side t (f y) y s) :
    ∃ R : Rechart V f t, a ∈ R.e.source := by
  obtain ⟨U,hs,hu,hx⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds ha) hh)
  let e := OpenPartialHomeomorph.ofSet U hu
  have hd (y : Model n) : 0 < (fderiv ℝ e y).det := by
    change 0 < (fderiv ℝ id y).det
    rw [fderiv_id]
    change 0 < LinearMap.det (LinearMap.id : Model n →ₗ[ℝ] Model n)
    rw [LinearMap.det_id]
    exact zero_lt_one
  exact ⟨⟨e,fun _ hy => (hs hy).1,contDiffOn_id,contDiffOn_id,fun y _ => hd y,s,
    fun _ hy => (hs hy).2⟩,hx⟩

theorem exists_at (hd : 2*m = n+1) (ho : IsOpen V) (ha : a ∈ V) (hf : ContDiffOn ℝ ∞ f V)
    (hr : f a = t → fderiv ℝ f a ≠ 0) :
    ∃ R : Rechart V f t, a ∈ R.e.source := by
  have hc := hf.continuousOn.continuousAt (ho.mem_nhds ha)
  rcases lt_trichotomy (f a) t with h|h|h
  · exact of_side ho ha .inside (hc.eventually (gt_mem_nhds h))
  · obtain ⟨i,e,hx,hsub,hfwd,hback,hp,he⟩ := half_chart (t := t) hd ho ha hf (hr h)
    refine ⟨⟨e,hsub,hfwd,hback,hp,.boundary i,?_⟩,hx⟩
    intro y hy
    change y i = _
    exact (congrArg (fun z : Model n => z i) (e.right_inv hy)).symm.trans (he _)
  · exact of_side ho ha .outside (hc.eventually (lt_mem_nhds h))

end Rechart
end DivisorNeighborhoods.Kahler.Boundary
