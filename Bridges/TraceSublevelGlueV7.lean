module

public import Bridges.TraceZeroTraceV7

/-!
# Local smooth representatives on the sublevels of Lemma 2.3

Agreement almost everywhere in the open sublevel implies agreement
on its closure wherever two local extensions are defined. Compactness
makes a finite family of exceptional null sets sufficient.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open Set Filter MeasureTheory ANNS.ChapterIII ComplexTangent
open scoped Topology Manifold ContDiff

/-- Near a point of the closed sublevel the solution agrees almost
everywhere on the interior with a smooth function on a neighborhood. -/
def LocalRepresentative (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [MeasurableSpace X] (μ : Measure X) (S : Set X) (b : Lp ℝ 2 μ) (x : X) : Prop :=
  ∃ (V : Set X) (g : X → ℝ), IsOpen V ∧ x ∈ V ∧ ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g V ∧
    ∀ᵐ y ∂μ, y ∈ V ∩ S → b y = g y

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure]

theorem glue_local {S : Set X} (ho : IsOpen S) (hk : IsCompact (closure S))
    {b : Lp ℝ 2 μ} (h : ∀ x ∈ closure S, LocalRepresentative n μ S b x) :
    ∃ f : X → ℝ, SmoothUpTo n (closure S) f ∧ ∀ᵐ x ∂μ, x ∈ S → b x = f x := by
  classical
  have h' : ∀ x : closure S, LocalRepresentative n μ S b x.val := fun x => h _ x.property
  unfold LocalRepresentative at h'
  choose V g hV hx hg he using h'
  have agree (i j : closure S) (y : X) (hy : y ∈ closure S)
      (hi : y ∈ V i) (hj : y ∈ V j) : g i y = g j y := by
    by_contra hne
    have ci := (hg i).continuousOn.continuousAt ((hV i).mem_nhds hi)
    have cj := (hg j).continuousOn.continuousAt ((hV j).mem_nhds hj)
    have hn : ∀ᶠ z in 𝓝 y, g i z - g j z ≠ 0 :=
      (ci.sub cj).eventually_ne (sub_ne_zero.mpr hne)
    obtain ⟨U,hU,hu,hyU⟩ := mem_nhds_iff.mp
      (inter_mem (inter_mem ((hV i).mem_nhds hi) ((hV j).mem_nhds hj)) hn)
    have hp := (hu.inter ho).measure_pos μ (mem_closure_iff.mp hy U hu hyU)
    have hz : ∀ᵐ z ∂μ, z ∉ U ∩ S := by
      filter_upwards [he i,he j] with z hi' hj'
      rintro ⟨hzU,hzS⟩
      obtain ⟨⟨hzi,hzj⟩,hzd⟩ := hU hzU
      exact hzd (sub_eq_zero.mpr ((hi' ⟨hzi,hzS⟩).symm.trans (hj' ⟨hzj,hzS⟩)))
    exact hp.ne' (by simpa using ae_iff.mp hz)
  let f : X → ℝ := fun y => if hy : y ∈ closure S then g ⟨y,hy⟩ y else 0
  have eq (i : closure S) : EqOn (g i) f (V i ∩ closure S) := by
    intro y hy
    rw [show f y = g ⟨y,hy.2⟩ y by simp [f,hy.2]]
    exact agree i ⟨y,hy.2⟩ y hy.2 hy.1 (hx _)
  refine ⟨f,?_,?_⟩
  · intro y hy
    rw [closure_closure] at hy
    let i : closure S := ⟨y,hy⟩
    exact ⟨V i,g i,hV i,hx i,hg i,eq i⟩
  · obtain ⟨t,ht⟩ := hk.elim_finite_subcover V hV
      (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx _⟩)
    have ha : ∀ᵐ y ∂μ, ∀ i : ↥t, y ∈ V i.val ∩ S → b y = g i.val y :=
      ae_all_iff.mpr fun i => he i.val
    filter_upwards [ha] with y hya
    intro hy
    obtain ⟨i,hit,hyi⟩ := mem_iUnion₂.mp (ht (subset_closure hy))
    exact (hya ⟨i,hit⟩ ⟨hyi,hy⟩).trans (eq i ⟨hyi,subset_closure hy⟩)

end DivisorNeighborhoods.Trace.Tensor
