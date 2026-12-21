module

public import Bridges.Normalized.SuspensionType

/-!
# A smooth local inverse in a surface chart

Work on the common open neighborhood where the map is smooth and
the derivative is invertible. The inverse is then smooth at every
point of the restricted target.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Tube
open ANNS.ChapterIII ComplexTangent Filter Set
open scoped Manifold Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem local_inverse {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    [IsManifold 𝓘(ℝ,H 2) ∞ X] {x : X} (f : X → ℂ × ℂ)
    (hs : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,ℂ × ℂ) ∞ f y)
    (hd : ∃ T : H 2 ≃L[ℝ] (ℂ × ℂ), HasFDerivAt (f ∘ (chartAt (H 2) x).symm)
      (T : H 2 →L[ℝ] ℂ × ℂ) (chartAt (H 2) x x)) :
    ∃ e : OpenPartialHomeomorph X (ℂ × ℂ), x ∈ e.source ∧
      (∀ᶠ y in 𝓝 x, e y = f y) ∧
      ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,H 2) ∞ e.symm z := by
  let c := chartAt (H 2) x
  let a := c x
  let g := f ∘ c.symm
  have hx : x ∈ c.source := mem_chart_source _ _
  have ha : a ∈ c.target := c.map_source hx
  have hi : ContMDiffOn 𝓘(ℝ,H 2) 𝓘(ℝ,H 2) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hg : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ g y := by
    filter_upwards [c.open_target.eventually_mem ha,(c.tendsto_symm hx).eventually hs] with y hy hf
    exact (hf.comp y (hi.contMDiffAt (c.open_target.mem_nhds hy))).contDiffAt
  obtain ⟨T,hT⟩ := hd
  have hga := hg.self_of_nhds
  let d := hga.toOpenPartialHomeomorph g hT (by simp)
  have hd : a ∈ d.source := hga.mem_toOpenPartialHomeomorph_source hT (by simp)
  have hreg : ∀ᶠ y in 𝓝 a, (fderiv ℝ g y).IsInvertible :=
    (hga.continuousAt_fderiv (by simp)).eventually
      (ContinuousLinearMap.IsInvertible.eventually_nhds ⟨T,hT.fderiv.symm⟩)
  obtain ⟨U,hsub,hopen,ha'⟩ := mem_nhds_iff.mp (hg.and hreg)
  let r := d.restrOpen U hopen
  refine ⟨c.trans r,⟨hx,hd,ha'⟩,?_,?_⟩
  · filter_upwards [c.open_source.eventually_mem hx] with y hy
    exact congrArg f (c.left_inv hy)
  · intro z hz
    have hr := r.map_target hz.1
    have hgz : ContDiffAt ℝ ∞ g (r.symm z) := (hsub hr.2).1
    obtain ⟨S,hS⟩ := (hsub hr.2).2
    have hdz : HasFDerivAt r (S : H 2 →L[ℝ] ℂ × ℂ) (r.symm z) := by
      rw [hS]
      exact (hgz.differentiableAt (by simp)).hasFDerivAt
    have hs' := r.contDiffAt_symm hz.1 hdz hgz
    exact (hi.contMDiffAt (c.open_target.mem_nhds hz.2)).comp z hs'.contMDiffAt

end DivisorNeighborhoods.Gamma.Tube
