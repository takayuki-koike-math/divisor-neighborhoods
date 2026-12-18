module

public import Bridges.LectureOrientation
public import Bridges.LectureCharts
public import Bridges.UniqueVolume

/-!
# Complex charts on the domain of integration

Pull every admitted chart back to the open submanifold, and express
it in ordered real coordinates. This gives an atlas of regular real
charts for the Stokes argument.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS ANNS.ChapterIII ComplexTangent ComplexGeometry
open ANNS.ManifoldExteriorDerivative Atlas.Pure
open Exterior Kahler Filter Set Complex
open scoped ContDiff Manifold ComplexOrder Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {n k : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P] [Nonempty P]
    {p : P → X} (hp : Topology.IsOpenEmbedding p) {A : ComplexGeometry.Atlas X}
    (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n}
    (T : Box k ≃L[ℝ] H n) {y : Box k}

def onDomain (c : OpenPartialHomeomorph X (H n)) : OpenPartialHomeomorph P (H n) :=
  (hp.toOpenPartialHomeomorph p).trans c

theorem onDomain_source {x : P} : x ∈ (onDomain hp c).source ↔ p x ∈ c.source := by
  rw [onDomain,OpenPartialHomeomorph.trans_source,hp.toOpenPartialHomeomorph_source,
    univ_inter]
  rfl

theorem onDomain_symm (hz : z ∈ (onDomain hp c).target) :
    p ((onDomain hp c).symm z) = c.symm z :=
  (hp.toOpenPartialHomeomorph p).right_inv hz.2

namespace RealChart

def chart (c : OpenPartialHomeomorph X (H n)) : OpenPartialHomeomorph P (Box k) :=
  (onDomain hp c).trans T.symm.toHomeomorph.toOpenPartialHomeomorph

theorem target (c : OpenPartialHomeomorph X (H n)) :
    (chart hp T c).target = T ⁻¹' (onDomain hp c).target := by
  rw [chart,OpenPartialHomeomorph.trans_target]
  exact univ_inter _

theorem source (c : OpenPartialHomeomorph X (H n)) :
    (chart hp T c).source = (onDomain hp c).source := by
  rw [chart,OpenPartialHomeomorph.trans_source]
  exact inter_univ _

theorem source_iff {x : P} : x ∈ (chart hp T c).source ↔ p x ∈ c.source := by
  rw [source,onDomain_source]

theorem point (hy : y ∈ (chart hp T c).target) :
    p ((chart hp T c).symm y) = c.symm (T y) :=
  onDomain_symm hp ((show T y ∈ (onDomain hp c).target from hy.2))

theorem visible (hy : y ∈ (chart hp T c).target) : T y ∈ c.target :=
  hy.2.1

theorem same_transition (hy : y ∈ (chart hp T c).target) (d : OpenPartialHomeomorph X (H n)) :
    (d ∘ p ∘ (chart hp T c).symm) =ᶠ[𝓝 y] between c d ∘ T := by
  filter_upwards [(chart hp T c).open_target.eventually_mem hy] with l hl
  exact congrArg d (point hp T hl)

theorem smooth_change (hc : A.Admits ⟨n,c⟩) (hd : A.Admits ⟨n,d⟩)
    (hy : y ∈ (chart hp T c).target) (hx : p ((chart hp T c).symm y) ∈ d.source) :
    ContDiffAt ℝ ∞ (d ∘ p ∘ (chart hp T c).symm) y := by
  rw [point hp T hy] at hx
  have ht : T y ∈ (between c d).source := ⟨visible hp T hy,hx⟩
  have hs : ContDiffAt ℝ ∞ (between c d) (T y) :=
    ((Atlas.Pure.transition hc hd).forward _ ht).restrictScalars.contDiffAt
  exact (hs.comp y T.contDiff.contDiffAt).congr_of_eventuallyEq (same_transition hp T hy d)

theorem smooth_transition (hc : A.Admits ⟨n,c⟩) (hd : A.Admits ⟨n,d⟩) :
    ContDiffOn ℝ ∞ ((chart hp T c).symm.trans (chart hp T d))
      ((chart hp T c).symm.trans (chart hp T d)).source := by
  intro y hy
  have hx := (source_iff hp T (c := d)).mp hy.2
  exact (T.symm.contDiff.contDiffAt.comp y
    (smooth_change hp T hc hd hy.1 hx)).contDiffWithinAt

theorem transition_injective (hc : A.Admits ⟨n,c⟩) (hd : A.Admits ⟨n,d⟩)
    (hz : z ∈ (between c d).source) :
    Function.Injective (fderiv ℝ (between c d) z) := by
  let f := between c d
  have hf : AnalyticAt ℝ f z := ((Atlas.Pure.transition hc hd).forward _ hz).restrictScalars
  have hg : AnalyticAt ℝ f.symm (f z) :=
    ((Atlas.Pure.transition hd hc).forward _ (f.map_source hz)).restrictScalars
  have he : f.symm ∘ f =ᶠ[𝓝 z] id :=
    (f.open_source.eventually_mem hz).mono fun _ hy => f.left_inv hy
  have hder : (fderiv ℝ f.symm (f z)).comp (fderiv ℝ f z) =
      ContinuousLinearMap.id ℝ (H n) := by
    rw [← fderiv_comp z hg.differentiableAt hf.differentiableAt,he.fderiv_eq,fderiv_id]
  apply Function.Injective.of_comp (f := fderiv ℝ f.symm (f z))
  exact (show Function.Injective ((fderiv ℝ f.symm (f z)).comp (fderiv ℝ f z)) by
    rw [hder]; exact Function.injective_id)

theorem patch_derivative (hc : A.Admits ⟨n,c⟩) (hy : y ∈ (chart hp T c).target) :
    letI := h.charted
    let x := p ((chart hp T c).symm y)
    fderiv ℝ (patch (H n) p (chart hp T c) x) y =
      (fderiv ℝ (between c (h.coord x)) (T y)).comp T.toContinuousLinearMap := by
  let := h.charted
  intro x
  have ht : T y ∈ (between c (h.coord x)).source := by
    refine ⟨visible hp T hy,?_⟩
    change c.symm (T y) ∈ (h.coord x).source
    rw [← point hp T hy]
    exact h.mem x
  have hf : DifferentiableAt ℝ (between c (h.coord x)) (T y) :=
    ((Atlas.Pure.transition hc (h.admitted x)).forward _ ht).restrictScalars.differentiableAt
  exact (same_transition hp T hy (h.coord x)).fderiv_eq.trans
    (by rw [fderiv_comp y hf T.differentiableAt,T.hasFDerivAt.fderiv])

abbrev Index (A : ComplexGeometry.Atlas X) (n : ℕ) :=
  {c : OpenPartialHomeomorph X (H n) // A.Admits ⟨n,c⟩}

def family (i : Index A n) := chart hp T i.val

include h in
theorem covers (x : P) : ∃ i : Index A n, x ∈ (family hp T i).source :=
  ⟨⟨h.coord (p x),h.admitted _⟩,(source_iff hp T).mpr (h.mem _)⟩

theorem domain :
    letI := h.charted
    Domain (H n) (family (A := A) hp T) p := by
  let := h.charted
  constructor
  · intro i y hy
    exact smooth_change hp T i.property (h.admitted _) hy (h.mem _)
  · intro i y hy
    unfold family at hy ⊢
    rw [patch_derivative hp h T i.property hy]
    let x := p ((chart hp T i.val).symm y)
    have ht : T y ∈ (between i.val (h.coord x)).source := by
      refine ⟨visible hp T hy,?_⟩
      change i.val.symm (T y) ∈ (h.coord x).source
      rw [← point hp T hy]
      exact h.mem x
    have hi := transition_injective i.property (h.admitted x) ht
    have hb := (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (between i.val (h.coord x)) (T y)).toLinearMap)).mp hi
    exact (show Function.Bijective (fderiv ℝ (between i.val (h.coord x)) (T y)) from
      ⟨hi,hb⟩).comp T.bijective

end RealChart
end DivisorNeighborhoods.Lecture
