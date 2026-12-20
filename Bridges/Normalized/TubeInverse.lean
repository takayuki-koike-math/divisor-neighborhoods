module

public import Bridges.Normalized.SuspensionType

/-!
# Inverting tubular coordinates near the compact curve

Pointwise inverses of the map to the normal line bundle suffice. The
restriction to the zero section is injective, so the compactness lemma
for locally injective maps gives one neighborhood on which to invert it.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Tube
open Set Filter
open scoped Topology

/-- Invert the local coordinates on one open neighborhood of the center. -/
theorem inverse_near {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [Nonempty X] [T2Space Z] {C : Set X} (hc : IsCompact C) (f : X → Z)
    (hinj : InjOn f C) (hl : ∀ x ∈ C, ∃ e : OpenPartialHomeomorph X Z,
      x ∈ e.source ∧ ∀ᶠ y in 𝓝 x, f y = e y) :
    ∃ e : OpenPartialHomeomorph X Z, C ⊆ e.source ∧ EqOn f e e.source := by
  let V := {x | ∃ e : OpenPartialHomeomorph X Z, x ∈ e.source ∧ ∀ᶠ y in 𝓝 x, f y = e y}
  have hv : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨e,hx,he⟩
    filter_upwards [e.open_source.mem_nhds hx,he.eventually_nhds] with y hy h
    exact ⟨e,hy,h⟩
  have hcV (x : X) (hx : x ∈ V) : ContinuousAt f x := by
    obtain ⟨e,hx,he⟩ := hx
    exact (e.continuousAt hx).congr_of_eventuallyEq he
  have hlocal (x : X) (hx : x ∈ C) : ∃ u ∈ 𝓝 x, InjOn f u := by
    obtain ⟨e,hx,he⟩ := hl x hx
    refine ⟨e.source ∩ {y | f y = e y},inter_mem (e.open_source.mem_nhds hx) he,?_⟩
    intro y hy z hz h
    exact e.injOn hy.1 hz.1 (hy.2.symm.trans (h.trans hz.2))
  obtain ⟨W,hw,hCW,hf⟩ := hinj.exists_isOpen_superset hc (fun x hx => hcV x (hl x hx)) hlocal
  let U := W ∩ V
  have hu : IsOpen U := hw.inter hv
  have hi : InjOn f U := hf.mono inter_subset_left
  have hcont : ContinuousOn f U := fun x hx => (hcV x hx.2).continuousWithinAt
  have hopen : IsOpenMap (U.domRestrict f) := by
    intro s hs
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨e,hxe,he⟩ := x.property.2
    have hmem := (hu.isOpenMap_subtypeVal s hs).mem_nhds (mem_image_of_mem Subtype.val hx)
    change U.domRestrict f '' s ∈ 𝓝 (f x.val)
    rw [he.self_of_nhds]
    refine mem_of_superset (e.image_mem_nhds hxe (inter_mem hmem he)) ?_
    rintro _ ⟨y,⟨⟨z,hz,rfl⟩,hy⟩,rfl⟩
    exact ⟨z,hz,hy⟩
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict hi.toPartialEquiv hcont hopen hu,
    fun x hx => ⟨hCW hx,hl x hx⟩,fun _ _ => rfl⟩

end DivisorNeighborhoods.Gamma.Tube
