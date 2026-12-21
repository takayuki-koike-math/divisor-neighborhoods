module

public import Bridges.Normalized.TubeInverse

/-!
# Inverse coordinates throughout a tube

Shrink the neighborhood of injectivity to the open locus of the local
coordinate formulas. The inverse then agrees locally, also away from
the zero section, with the given smooth coordinate inverses.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Tube
open ANNS.ChapterIII ComplexTangent Set Filter
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

theorem inverse_in_charts {X Z B : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [ChartedSpace (H 2) X] [Nonempty X] [T2Space Z] {C : Set X}
    (hc : IsCompact C) (f : X → Z) (hinj : InjOn f C)
    (d : B → OpenPartialHomeomorph Z (ℂ × ℂ))
    (hl : ∀ x ∈ C, ∃ b : B, ∃ e : OpenPartialHomeomorph X (ℂ × ℂ),
      x ∈ e.source ∧ (∀ᶠ y in 𝓝 x, f y ∈ (d b).source ∧ e y = d b (f y)) ∧
      ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,H 2) ∞ e.symm z) :
    ∃ P : OpenPartialHomeomorph X Z, C ⊆ P.source ∧ EqOn f P P.source ∧
      ∀ z ∈ P.target, ∃ b : B, ∃ e : OpenPartialHomeomorph X (ℂ × ℂ),
        z ∈ (d b).source ∧ d b z ∈ e.target ∧
        (∀ᶠ y in 𝓝 z, P.symm y = e.symm (d b y)) ∧
        ∀ v ∈ e.target, ContMDiffAt 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,H 2) ∞ e.symm v := by
  let U := {x | ∃ b : B, ∃ e : OpenPartialHomeomorph X (ℂ × ℂ),
    x ∈ e.source ∧ (∀ᶠ y in 𝓝 x, f y ∈ (d b).source ∧ e y = d b (f y)) ∧
    ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,H 2) ∞ e.symm z}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨b,e,hx,he,hs⟩
    filter_upwards [e.open_source.mem_nhds hx,he.eventually_nhds] with y hy h
    exact ⟨b,e,hy,h,hs⟩
  have hloc (x : X) (hx : x ∈ C) : ∃ e : OpenPartialHomeomorph X Z,
      x ∈ e.source ∧ ∀ᶠ y in 𝓝 x, f y = e y := by
    obtain ⟨b,e,hxe,he,_⟩ := hl x hx
    obtain ⟨hd,h⟩ := he.self_of_nhds
    refine ⟨e.trans (d b).symm,⟨hxe,?_⟩,?_⟩
    · change e x ∈ (d b).target
      rw [h]
      exact (d b).map_source hd
    · filter_upwards [he] with y hy
      change f y = (d b).symm (e y)
      rw [hy.2,(d b).left_inv hy.1]
  obtain ⟨Q,hC,hQ⟩ := inverse_near hc f hinj hloc
  let P := Q.restrOpen U ho
  have hp : EqOn f P P.source := fun _ hx => hQ hx.1
  refine ⟨P,fun x hx => ⟨hC hx,hl x hx⟩,hp,?_⟩
  intro z hz
  have hx : P.symm z ∈ U := (P.map_target hz).2
  obtain ⟨b,e,hxe,he,hs⟩ := hx
  have hf : f (P.symm z) = z := (hp (P.map_target hz)).trans (P.right_inv hz)
  obtain ⟨hd,h⟩ := he.self_of_nhds
  rw [hf] at hd h
  refine ⟨b,e,hd,h ▸ e.map_source hxe,?_,hs⟩
  have ht := (P.continuousAt_symm hz).tendsto
  filter_upwards [P.open_target.mem_nhds hz,ht.eventually he,
    ht (e.open_source.mem_nhds hxe)] with y hy hv hy'
  have heq := hv.2
  rw [hp (P.map_target hy),P.right_inv hy] at heq
  rw [← heq,e.left_inv hy']

end DivisorNeighborhoods.Gamma.Tube
