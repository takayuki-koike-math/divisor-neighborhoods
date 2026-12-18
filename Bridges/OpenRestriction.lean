module

public import Bridges.ScaledMetric
public import Bridges.Tangential

/-!
# Shrinking the ambient manifold to an open neighborhood

The inclusion carries the punctured filter onto the original filter.
The two jets of a function in a restricted chart agree with the original
ones. No extension of the Kähler form to the ambient manifold is used.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Shrink
open Filter Set Kahler
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable {M : Type} [TopologicalSpace M] {O : TopologicalSpace.Opens M}
    {U Y : Set M}

/-- The same support viewed in the smaller ambient space. -/
abbrev inside (O : TopologicalSpace.Opens M) (Y : Set M) : Set O :=
  (Subtype.val : O → M) ⁻¹' Y

theorem image_inside (h : Y ⊆ O) : Subtype.val '' inside O Y = Y :=
  image_preimage_eq_of_subset (by rwa [Subtype.range_val])

theorem compact (h : Y ⊆ O) (hc : IsCompact Y) : IsCompact (inside O Y) := by
  rwa [O.isOpenEmbedding'.isEmbedding.isCompact_iff,image_inside h]

theorem nonempty (h : Y ⊆ O) (hne : Y.Nonempty) : (inside O Y).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  exact ⟨⟨x,h hx⟩,hx⟩

theorem map_punctured (h : Y ⊆ O) :
    map Subtype.val (punctured (inside O Y)) = punctured Y := by
  have he : map (Subtype.val : O → M) (𝓝ˢ (inside O Y)) = 𝓝ˢ Y := by
    ext s
    rw [Filter.mem_map,mem_nhdsSet_iff_forall,mem_nhdsSet_iff_forall]
    constructor
    · intro hs x hx
      rw [← O.isOpenEmbedding'.map_nhds_eq ⟨x,h hx⟩]
      exact hs _ hx
    · intro hs x hx
      rw [← Filter.mem_map,O.isOpenEmbedding'.map_nhds_eq]
      exact hs _ hx
  unfold punctured
  rw [show (inside O Y)ᶜ = (Subtype.val : O → M) ⁻¹' Yᶜ by rfl,
    map_inf_principal_preimage,he]

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    {x y : O} {f : M → ℝ}

omit [NormedSpace ℝ E] in
theorem germ (f : M → ℝ) (hy : x.val ∈ (chartAt E y.val).source) :
    localFn E (f ∘ Subtype.val : O → ℝ) y =ᶠ[𝓝 (chartAt E y x)] localFn E f y.val := by
  let d := chartAt E y
  let c := chartAt E y.val
  have ht : d x ∈ d.target := d.map_source ⟨trivial,hy⟩
  filter_upwards [d.open_target.eventually_mem ht] with z hz
  have hz' : (d.symm z).val ∈ c.source := (d.map_target hz).2
  have he : c (d.symm z).val = z := d.right_inv hz
  exact congrArg f ((c.left_inv hz').symm.trans (congrArg c.symm he))

theorem differential (f : M → ℝ) (x : O) :
    diff E (f ∘ Subtype.val) x = diff E f x.val :=
  (germ E (x := x) (y := x) f (mem_chart_source E _)).fderiv_eq

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

theorem form (f : M → ℝ) (x : O) :
    levi E (f ∘ Subtype.val) x = levi E f x.val :=
  Connection.ddc_congr (germ E (x := x) (y := x) f (mem_chart_source E _))

omit [IsScalarTower ℝ ℂ E] in
theorem rank [FiniteDimensional ℂ E] (f : M → ℝ) (x : O) :
    complexRank E (f ∘ Subtype.val) x = complexRank E f x.val := by
  unfold complexRank leviMatrix
  rw [form]

omit [IsScalarTower ℝ ℂ E] in
theorem tangential (f : M → ℝ) (x : O) :
    TangentialZero E (f ∘ Subtype.val) x ↔ TangentialZero E f x.val := by
  unfold TangentialZero
  rw [form,differential]

omit [IsScalarTower ℝ ℂ E] in
theorem psh (O : TopologicalSpace.Opens M) (hp : SmoothPsh E f (U \ Y)) :
    SmoothPsh E (f ∘ Subtype.val) (inside O U \ inside O Y) := by
  refine ⟨hp.smooth.comp contMDiff_subtypeVal.contMDiffOn Subset.rfl,?_⟩
  intro z hz
  rw [form]
  exact hp.semipos z.val hz

end DivisorNeighborhoods.Shrink
