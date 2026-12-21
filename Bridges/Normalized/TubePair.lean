module

public import Bridges.Normalized.TubeDerivative

/-!
# The projection and the smooth normal coordinate along the curve

In the charts centered at a point of the section, the projection and
the inclusion split each other. The normal coordinate has the same
differential there as the transverse defining function, since the
smooth multiplier restricts to one.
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

theorem pair_derivative {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    [IsManifold 𝓘(ℂ,H 2) ∞ X] {C : Set X} [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
    (r : X → C) (hr : ContMDiff 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ r)
    (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,H 2) ∞ (Subtype.val : C → X))
    (hf : ∀ q : C, r q.val = q) (b : C) (u w : X → ℂ)
    (hu : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ u b.val)
    (hz : ∀ᶠ q : C in 𝓝 b, u q.val = 0)
    (hd : fderiv ℂ (u ∘ (chartAt (H 2) b.val).symm) (chartAt (H 2) b.val b.val) ≠ 0)
    (hw : ∃ g : X → ℂ, ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,ℂ) ∞ g b.val ∧ g b.val = 1 ∧
      ∀ᶠ y in 𝓝 b.val, w y = u y * g y) :
    ∃ T : H 2 ≃L[ℝ] (ℂ × ℂ),
      HasFDerivAt ((fun x => (chartAt ℂ b (r x),w x)) ∘ (chartAt (H 2) b.val).symm)
        (T : H 2 →L[ℝ] ℂ × ℂ) (chartAt (H 2) b.val b.val) := by
  let c := chartAt (H 2) b.val
  let d := chartAt ℂ b
  let a := c b.val
  let p := d ∘ r ∘ c.symm
  let s := c ∘ (Subtype.val : C → X) ∘ d.symm
  have hc : b.val ∈ c.source := mem_chart_source _ _
  have hb : b ∈ d.source := mem_chart_source _ _
  have hpa : p a = d b := by simp only [p,a,Function.comp_apply,c.left_inv hc,hf]
  have hp : ContDiffAt ℂ ∞ p a := by
    have h := (contMDiffAt_iff.mp (hr b.val)).2
    rw [hf] at h
    simp only [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at h
    exact h
  have hs : ContDiffAt ℂ ∞ s (p a) := by
    rw [hpa]
    have h := (contMDiffAt_iff.mp (hi b)).2
    simp only [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at h
    exact h
  have hsa : s (p a) = a := by
    rw [hpa]
    simp only [s,Function.comp_apply,d.left_inv hb,a]
  have hsource : ∀ᶠ z in 𝓝 (d b), (d.symm z).val ∈ c.source :=
    (d.tendsto_symm hb).eventually (continuous_subtypeVal.continuousAt.eventually
      (c.open_source.eventually_mem hc))
  have hps : p ∘ s =ᶠ[𝓝 (p a)] id := by
    rw [hpa]
    filter_upwards [hsource,d.open_target.eventually_mem (d.map_source hb)] with z h h'
    change d (r (c.symm (c (d.symm z).val))) = z
    rw [c.left_inv h,hf,d.right_inv h']
  have hus : (u ∘ c.symm) ∘ s =ᶠ[𝓝 (p a)] (fun _ => 0) := by
    rw [hpa]
    filter_upwards [hsource,(d.tendsto_symm hb).eventually hz] with z h h'
    change u (c.symm (c (d.symm z).val)) = 0
    rw [c.left_inv h,h']
  apply invertible hp (Coordinates.scalar_pull hu) hs hsa hps hus hd
  obtain ⟨g,hg,hg1,hgu⟩ := hw
  have hg' : ContDiffAt ℝ ∞ (g ∘ c.symm) a := by
    rw [contMDiffAt_iff] at hg
    simp only [extChartAt_model_space_eq_id,modelWithCornersSelf_coe,range_id,
      contDiffWithinAt_univ] at hg
    exact hg.2
  have hpull : w ∘ c.symm =ᶠ[𝓝 a] (u ∘ c.symm) * (g ∘ c.symm) :=
    (c.tendsto_symm hc).eventually hgu
  have hdu : HasFDerivAt (u ∘ c.symm) ((fderiv ℂ (u ∘ c.symm) a).restrictScalars ℝ) a :=
    ((Coordinates.scalar_pull hu).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have hprod := hdu.mul (hg'.differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt (w ∘ c.symm) _ a
  apply HasFDerivAt.congr_of_eventuallyEq _ hpull
  rw [show (u ∘ c.symm) a = 0 from (congrArg u (c.left_inv hc)).trans hz.self_of_nhds,
    show (g ∘ c.symm) a = 1 from (congrArg g (c.left_inv hc)).trans hg1] at hprod
  convert hprod using 1
  ext v
  simp [c]

end DivisorNeighborhoods.Gamma.Tube
