module

public import Bridges.TraceKahlerV7
public import Oka.SteinManifolds

/-!
# Local pseudoconvexity and the cover of Lemma 2.2

We use the holomorphic hull and the Stein manifold conditions of the Oka
project. A boundary neighborhood is first cut down by a coordinate polydisc.
Both hull bounds are needed for compactness on the intersection.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Set Filter _root_.Metric Oka.Stein
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {Ω U V : TopologicalSpace.Opens X}

/-- The boundary condition in the introduction of v7. -/
def LocallyPseudoconvex (n : ℕ) [ChartedSpace (H n) X] (Ω : TopologicalSpace.Opens X) : Prop :=
  ∀ x ∈ frontier (Ω : Set X), ∃ U : TopologicalSpace.Opens X, x ∈ U ∧
    SteinManifold (H n) (Ω ⊓ U) n

private theorem compact_hull (K : Set U) {L : Set X} (hc : IsCompact L)
    (hin : L ⊆ U) (h : ∀ x ∈ HolomorphicHull (H n) U K, x.val ∈ L) :
    IsCompact (HolomorphicHull (H n) U K) := by
  have hk : IsCompact ((Subtype.val : U → X) ⁻¹' L) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_val])]
  apply hk.of_isClosed_subset _ h
  rw [← hull_eq]
  exact (manifold (H n) U).hull_closed _

private theorem hull_inclusion (h : V ≤ U) (K : Set V) (hk : IsCompact K)
    (hs : SteinManifold (H n) U n) :
    ∃ L : Set X, IsCompact L ∧ L ⊆ U ∧ ∀ x ∈ HolomorphicHull (H n) V K, x.val ∈ L := by
  let i : V → U := Set.inclusion h
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  refine ⟨Subtype.val '' HolomorphicHull (H n) U (i '' K),
    (hs.convex _ (hk.image hi)).image continuous_subtypeVal,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · intro x hx
    refine ⟨i x,?_,rfl⟩
    intro f hf r hr
    exact hx f (hf.mono h) r (fun y hy => hr _ (mem_image_of_mem i hy))

theorem stein_inter [T2Space X] (hu : SteinManifold (H n) U n)
    (hv : SteinManifold (H n) V n) : SteinManifold (H n) (U ⊓ V) n := by
  refine ⟨?_,?_,?_⟩
  · intro K hk
    obtain ⟨L,hL,h₁,h₂⟩ := hull_inclusion inf_le_left K hk hu
    obtain ⟨T,hT,h₃,h₄⟩ := hull_inclusion inf_le_right K hk hv
    exact compact_hull K (hL.inter_right hT.isClosed) (inter_subset_inter h₁ h₃)
      (fun x hx => ⟨h₂ x hx,h₄ x hx⟩)
  · intro x y hxy
    obtain ⟨f,hf,he⟩ := hu.separate ⟨x.val,x.property.1⟩ ⟨y.val,y.property.1⟩
      (fun h => hxy (Subtype.ext (congrArg (Subtype.val : U → X) h)))
    exact ⟨f,hf.mono inter_subset_left,he⟩
  · intro x
    obtain ⟨e,hx,he,hi⟩ := hu.charts ⟨x.val,x.property.1⟩
    exact ⟨e,hx,he.mono inter_subset_left,hi⟩

variable [T2Space X] [IsManifold 𝓘(ℂ,H n) ∞ X]

/-- In chart coordinates the compact hull is bounded by a smaller
closed polydisc. The coordinate functions separate the points. -/
theorem stein_coordinate (x : X) (hx : x ∈ U) :
    ∃ V : TopologicalSpace.Opens X, x ∈ V ∧ V ≤ U ∧ IsCompact (closure (V : Set X)) ∧
      (V : Set X) ⊆ (chartAt (H n) x).source ∧ SteinManifold (H n) V n := by
  let e := chartAt (H n) x
  have h : x ∈ e.source := mem_chart_source _ _
  have hn : e x ∈ e.target ∩ e.symm ⁻¹' (U : Set X) :=
    ⟨e.map_source h,by rw [mem_preimage,e.left_inv h]; exact hx⟩
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((e.symm.isOpen_inter_preimage U.isOpen).mem_nhds hn)
  let V : TopologicalSpace.Opens X :=
    ⟨e.source ∩ e ⁻¹' ball (e x) r,e.isOpen_inter_preimage isOpen_ball⟩
  let D := fun t => e.symm '' closedBall (e x) t
  have hd (t : ℝ) (ht : t ≤ r) : IsCompact (D t) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono (fun _ hz => (hsub (closedBall_subset_closedBall ht hz)).1))
  have hV (y : V) : e y ∈ ball (e x) r := y.property.2
  have he : ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ,H n) ∞ e V :=
    contMDiffOn_chart.mono inter_subset_left
  have hi (i : Fin n) := contMDiffOn_pi_module_iff.mp he i
  refine ⟨V,⟨h,mem_ball_self hr⟩,?_,?_,inter_subset_left,?_,?_,?_⟩
  · intro y hy
    have hy' := (hsub (ball_subset_closedBall (hV ⟨y,hy⟩))).2
    rwa [mem_preimage,e.left_inv hy.1] at hy'
  · apply (hd r le_rfl).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (hd r le_rfl).isClosed
    exact fun y hy => ⟨e y,ball_subset_closedBall (hV ⟨y,hy⟩),e.left_inv hy.1⟩
  · intro K hk
    obtain ⟨t,ht,htr,hb⟩ : ∃ t : ℝ, 0 ≤ t ∧ t < r ∧ ∀ y ∈ K, dist (e y) (e x) ≤ t := by
      rcases K.eq_empty_or_nonempty with hK|hK
      · exact ⟨0,le_rfl,hr,by simp [hK]⟩
      have hc : Continuous (fun y : V => dist (e y) (e x)) :=
        (he.continuousOn.comp_continuous continuous_subtypeVal
          (fun y : V => y.property)).dist continuous_const
      obtain ⟨y,hy,hm⟩ := hk.exists_isMaxOn hK hc.continuousOn
      exact ⟨_,dist_nonneg,mem_ball.mp (hV y),fun _ hz => hm hz⟩
    apply compact_hull K (hd t htr.le)
    · rintro _ ⟨z,hz,rfl⟩
      have hz' := (hsub (closedBall_subset_closedBall htr.le hz)).1
      exact ⟨e.map_target hz',by rw [mem_preimage,e.right_inv hz']; exact closedBall_subset_ball htr hz⟩
    · intro y hy
      refine ⟨e y,?_,e.left_inv y.property.1⟩
      rw [mem_closedBall,dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg ht).mpr
      intro i
      apply hy (fun z => e z i - e x i) ((hi i).sub contMDiffOn_const) t
      intro z hz
      exact (norm_le_pi_norm (e z - e x) i).trans (by rw [← dist_eq_norm]; exact hb z hz)
  · intro y z hyz
    obtain ⟨i,hne⟩ := Function.ne_iff.mp (show e y ≠ e z from fun h' =>
      hyz (Subtype.ext (e.injOn y.property.1 z.property.1 h')))
    exact ⟨_,hi i,hne⟩
  · exact fun y => ⟨e,y.property.1,he,contMDiffOn_chart_symm⟩

theorem stein_at_closure (hp : LocallyPseudoconvex n Ω)
    (x : X) (hx : x ∈ closure (Ω : Set X)) :
    ∃ V : TopologicalSpace.Opens X, x ∈ V ∧ IsCompact (closure (V : Set X)) ∧
      (V : Set X) ⊆ (chartAt (H n) x).source ∧ SteinManifold (H n) V n ∧
      SteinManifold (H n) (Ω ⊓ V) n := by
  by_cases h : x ∈ Ω
  · obtain ⟨V,hx',hi,hc,he,hv⟩ := stein_coordinate (n := n) x h
    exact ⟨V,hx',hc,he,hv,by rwa [inf_eq_right.mpr hi]⟩
  · obtain ⟨U,hU,hs⟩ := hp x (by rw [Ω.isOpen.frontier_eq]; exact ⟨hx,h⟩)
    obtain ⟨V,hx',hi,hc,he,hv⟩ := stein_coordinate (n := n) x hU
    have h' := stein_inter hs hv
    rw [inf_assoc,inf_eq_right.mpr hi] at h'
    exact ⟨V,hx',hc,he,hv,h'⟩

/-- The finite cover and the two different kinds of functions used in
Lemmas 2.2 and 2.3. Each χ equals one near the full support of its φ. -/
structure SteinCover (n : ℕ) [ChartedSpace (H n) X] (Ω : TopologicalSpace.Opens X) where
  ι : Type
  [finite : Fintype ι]
  first : ι
  V : ι → TopologicalSpace.Opens X
  covered : closure (Ω : Set X) ⊆ ⋃ j, (V j : Set X)
  compact : ∀ j, IsCompact (closure (V j : Set X))
  chart : ∀ j, ∃ x ∈ V j, (V j : Set X) ⊆ (chartAt (H n) x).source
  stein : ∀ j, SteinManifold (H n) (V j) n
  localStein : ∀ j, SteinManifold (H n) (Ω ⊓ V j) n
  weights : LocalWeights n Ω (fun j => (V j : Set X))
  χ : ι → X → ℝ
  smooth : ∀ j, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (χ j)
  support : ∀ j, IsCompact (tsupport (χ j)) ∧ tsupport (χ j) ⊆ V j
  one : ∀ j, ∀ x ∈ tsupport (weights.φ j), ∀ᶠ y in 𝓝 x, χ j y = 1
  bound : ∀ j x, χ j x ∈ Icc 0 1

attribute [instance] SteinCover.finite

theorem stein_cover [SigmaCompactSpace X] (hp : LocallyPseudoconvex n Ω)
    (hc : IsCompact (closure (Ω : Set X))) (hne : (Ω : Set X).Nonempty) :
    Nonempty (SteinCover n Ω) := by
  classical
  let K := closure (Ω : Set X)
  choose V hx hk hi hs ht using fun x : K => stein_at_closure hp x.val x.property
  have hV : K ⊆ ⋃ x : K, (V x : Set X) :=
    fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩
  obtain ⟨J,hJ⟩ := hc.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) hV
  let W := fun j : J => (V j.val : Set X)
  have hw : K ⊆ ⋃ j, W j := by
    intro x h
    obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hJ h)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hy'⟩
  obtain ⟨z,hz⟩ := hne
  obtain ⟨j₀,_⟩ := mem_iUnion.mp (hw (subset_closure hz))
  obtain ⟨w⟩ := local_weights (n := n) (V := W) (Ω := Ω)
    (fun j => (V j.val).isOpen) (fun j => hk j.val) hw
  choose χ smooth compact incl one bound using fun j : J =>
    Primitive.cutoff_inside (E := H n) (w.compact j) (V j.val).isOpen (w.supported j)
  exact ⟨⟨↥J,j₀,fun j => V j.val,hw,fun j => hk j.val,
    fun j => ⟨j.val.val,hx j.val,hi j.val⟩,fun j => hs j.val,fun j => ht j.val,
    w,χ,smooth,fun j => ⟨compact j,incl j⟩,one,bound⟩⟩

end DivisorNeighborhoods.Trace
