module

public import Bridges.VolumeWindow
public import Bridges.Domain

/-!
# Real charts on an open submanifold of the complex manifold

Pull back each small coordinate neighborhood through the open embedding.
The derivative of the patch has a left inverse coming from the reverse
change of coordinates.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior ANNS Set Filter
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {k : Background E M}

variable {X : Type} [TopologicalSpace X] [Nonempty X] {p : X → M}
    (hp : Topology.IsOpenEmbedding p) {m : ℕ} {z z' : M}

open ANNS.BoxFormStokes

namespace Window
variable (W : Window k m n z)

def chart (W : Window k m n z) (hp : Topology.IsOpenEmbedding p) :
    OpenPartialHomeomorph X (BoxFormStokes.Model n) :=
  (hp.toOpenPartialHomeomorph p).trans
    (((chartAt E z).restrOpen W.region W.open_region).trans
      W.T.symm.toHomeomorph.toOpenPartialHomeomorph)

section
omit [FiniteDimensional ℂ E] [IsScalarTower ℝ ℂ E]

theorem source {x : X} : x ∈ (W.chart hp).source ↔ p x ∈ W.region := by
  rw [chart,OpenPartialHomeomorph.trans_source,hp.toOpenPartialHomeomorph_source,
    univ_inter,mem_preimage,OpenPartialHomeomorph.trans_source]
  change p x ∈ ((chartAt E z).source ∩ W.region) ∩ _ ↔ _
  exact ⟨fun h => h.1.2,fun h => ⟨⟨W.inside h,h⟩,mem_univ _⟩⟩

theorem image {y : BoxFormStokes.Model n} (hy : y ∈ (W.chart hp).target) :
    p ((W.chart hp).symm y) ∈ W.region :=
  (W.source hp).mp ((W.chart hp).map_target hy)

theorem chart_apply (x : X) : W.chart hp x = W.T.symm (chartAt E z (p x)) := rfl

theorem center_patch {y : BoxFormStokes.Model n} (hy : y ∈ (W.chart hp).target) :
    W.T y = chartAt E z (p ((W.chart hp).symm y)) := by
  have he := (W.chart hp).right_inv hy
  rw [W.chart_apply hp] at he
  exact congrArg W.T he.symm |>.trans (W.T.apply_symm_apply _)

theorem fixed_derivative {y : BoxFormStokes.Model n} (hy : y ∈ (W.chart hp).target) :
    fderiv ℝ (patch E p (W.chart hp) z) y = W.T.toContinuousLinearMap := by
  have he : patch E p (W.chart hp) z =ᶠ[𝓝 y] W.T := by
    filter_upwards [(W.chart hp).open_target.mem_nhds hy] with u hu
    exact (W.center_patch hp hu).symm
  exact he.fderiv_eq.trans W.T.hasFDerivAt.fderiv

end

variable [IsManifold 𝓘(ℂ,E) ∞ M]

theorem smooth_patch {y : BoxFormStokes.Model n} (hy : y ∈ (W.chart hp).target)
    {w : M} (hw : p ((W.chart hp).symm y) ∈ (chartAt E w).source) :
    ContDiffAt ℝ ∞ (patch E p (W.chart hp) w) y := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let r := chartAt E w ∘ (chartAt E z).symm
  have hr : AnalyticAt ℂ r (W.T y) := by
    rw [W.center_patch hp hy]
    exact Gluing.analytic_change (W.inside (W.image hp hy)) hw
  have hd : ContDiffAt ℝ ∞ r (W.T y) := hr.restrictScalars.contDiffAt
  apply (hd.comp y W.T.contDiff.contDiffAt).congr_of_eventuallyEq
  filter_upwards [(W.chart hp).open_target.mem_nhds hy] with u hu
  change chartAt E w (p ((W.chart hp).symm u)) = chartAt E w ((chartAt E z).symm (W.T u))
  rw [W.center_patch hp hu,(chartAt E z).left_inv (W.inside (W.image hp hu))]

theorem transition (W' : Window k m n z') :
    ContDiffOn ℝ ∞ ((W.chart hp).symm.trans (W'.chart hp))
      ((W.chart hp).symm.trans (W'.chart hp)).source := by
  intro y hy
  have hz : p ((W.chart hp).symm y) ∈ W'.region := (W'.source hp).mp hy.2
  exact (W'.T.symm.contDiff.contDiffAt.comp y (W.smooth_patch hp hy.1
    (W'.inside hz))).contDiffWithinAt

theorem factor {y : BoxFormStokes.Model n} (hy : y ∈ (W.chart hp).target) :
    W.T.toContinuousLinearMap =
      (change E (p ((W.chart hp).symm y)) z).comp
        (fderiv ℝ (patch E p (W.chart hp) (p ((W.chart hp).symm y))) y) := by
  rw [← W.fixed_derivative hp hy]
  exact Domain.patch_change (c := fun _ : Unit => W.chart hp) hp.continuous () hy
    (W.smooth_patch hp hy (mem_chart_source E _)) (W.inside (W.image hp hy))

theorem regular {y : BoxFormStokes.Model n} (hy : y ∈ (W.chart hp).target) :
    Function.Bijective (fderiv ℝ (patch E p (W.chart hp) (p ((W.chart hp).symm y))) y) := by
  let F := fderiv ℝ (patch E p (W.chart hp) (p ((W.chart hp).symm y))) y
  have hi : Function.Injective F := by
    intro u v he
    apply W.T.injective
    change W.T.toContinuousLinearMap u = W.T.toContinuousLinearMap v
    rw [W.factor hp hy,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := F.toLinearMap) W.T.toLinearEquiv.finrank_eq).mp hi⟩

end Window
end DivisorNeighborhoods.Kahler
