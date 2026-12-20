module

public import Bridges.Normalized.TubeLocal
public import Bridges.Normalized.TubePair

/-!
# Local smooth tubular coordinates in the suspension

Pair the local coordinate of the projection with the patched normal
coordinate. The inverse function theorem applies along the curve since
the normal coordinate agrees to first order with the defining equation.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Tube
open ANNS.ChapterIII ComplexTangent Set Filter
open scoped ContDiff Topology Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

theorem local_pair {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    [IsManifold 𝓘(ℂ,H 2) ∞ X] {C : Set X} [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
    (r : X → C) (hr : ContMDiff 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ r)
    (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,H 2) ∞ (Subtype.val : C → X))
    (hf : ∀ q : C, r q.val = q) (b : C) (u w : X → ℂ)
    (hu : ∀ᶠ x in 𝓝 b.val, ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ u x)
    (hz : ∀ᶠ q : C in 𝓝 b, u q.val = 0)
    (hd : fderiv ℂ (u ∘ (chartAt (H 2) b.val).symm) (chartAt (H 2) b.val b.val) ≠ 0)
    (hw : ∃ g : X → ℂ, (∀ᶠ x in 𝓝 b.val, ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,ℂ) ∞ g x) ∧
      g b.val = 1 ∧ ∀ᶠ y in 𝓝 b.val, w y = u y * g y) :
    ∃ e : OpenPartialHomeomorph X (ℂ × ℂ), b.val ∈ e.source ∧
      (∀ᶠ y in 𝓝 b.val, e y = (chartAt ℂ b (r y),w y)) ∧
      ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,H 2) ∞ e.symm z := by
  let := Gluing.real_manifold (H 2) X
  obtain ⟨g,hg,hg1,he⟩ := hw
  refine local_inverse (fun x => (chartAt ℂ b (r x),w x)) ?_
    (pair_derivative r hr hi hf b u w hu.self_of_nhds hz hd
      ⟨g,hg.self_of_nhds,hg1,he⟩)
  let c := chartAt ℂ b
  have hb : r b.val ∈ c.source := by rw [hf]; exact mem_chart_source _ _
  have hc : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ c c.source := contMDiffOn_chart
  filter_upwards [hu,hg,he.eventually_nhds,
    (hr b.val).continuousAt.eventually (c.open_source.eventually_mem hb)] with x hx hg' he' h
  have hp := Patching.real_smooth ((hc.contMDiffAt (c.open_source.mem_nhds h)).comp x (hr x))
  have hm : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) := contDiff_fst.mul contDiff_snd
  have hwd : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,ℂ) ∞ w x :=
    (hm.contDiffAt.comp_contMDiffAt ((Patching.real_smooth hx).prodMk_space hg')).congr_of_eventuallyEq he'
  exact hp.prodMk_space hwd

end DivisorNeighborhoods.Gamma.Tube
