module

public import Bridges.TraceOperatorSmoothV7
public import Bridges.TraceOperatorVolumeV7
public import Bridges.TraceOperatorV7

/-!
# The real coordinate input to Lemma 2.1 on the restricted atlas

Only the coefficient matrix and the divergence formula are supplied
in the given real coordinates. The chart regularity, measurability,
density and change of variables follow from the ambient data.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.OnOpen
open Set Filter Kahler Exterior
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

open MeasureTheory ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped NNReal ENNReal Classical
local notation "Box" => ANNS.BoxFormStokes.Model
variable {r n : ℕ} {X : Type} [TopologicalSpace X] {I : Type}
    {c : I → OpenPartialHomeomorph X (Box r)} {Ω : TopologicalSpace.Opens X}

open ANNS.EllipticLocal MetricFrame
attribute [local instance] complexCharts complexStructure

variable [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
    [ChartedSpace (Box r) X] [IsManifold 𝓘(ℝ,Box r) ∞ X]
    {μ : Measure X} {C : OrientedCover c} {k : Kahler.Background (H n) X}
    (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n)))

/-- The coordinate expression of the Laplacian in the real atlas of X,
on the part of a chart lying in Ω. Its weight is fixed by ωⁿ/n!. -/
def CoordinateDivergence (Ω : TopologicalSpace.Opens X) : Prop :=
  ∀ x : Ω, ∃ i, x.val ∈ (c i).source ∧
    ∃ a : Fin (r+1) → Fin (r+1) → Box r → ℝ,
      (∀ j l, ContDiffOn ℝ ∞ (a j l) (opChart x (c i)).target) ∧
      (Matrix.of fun j l => a j l (c i x.val)).PosDef ∧
      ∀ v : smoothTests (H n) X, ∀ z ∈ (opChart x (c i)).target,
        Divergence.realOp a (v.val ∘ (c i).symm) z =
          (topIn id c (volumeField k id n) i z).re * laplacian m v ((c i).symm z)

-- The ANNS PDE chart is indexed by 2*n, the Stokes chart by r+1.
omit [BorelSpace X] in
private theorem assemble (x : Ω) {d : ℕ} (hd : d = 2*n)
    (e : OpenPartialHomeomorph X (Chart d)) (hx : x.val ∈ e.source)
    (hi : e.source ⊆ Ω) (hb : Measurable e.symm)
    (ha : ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ,Chart d) ∞ e e.source)
    (hf : ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ,Chart d) ∞
      (fun y : Ω => e y.val) (Subtype.val ⁻¹' e.source))
    (hg : ContMDiffOn 𝓘(ℝ,Chart d) 𝓘(ℝ,H n) ∞
      (fun z => if hz : z ∈ e.target then (⟨e.symm z,hi (e.map_target hz)⟩ : Ω) else x) e.target)
    (ρ : Chart d → ℝ≥0) (hs : ContDiffOn ℝ ∞ (fun z => (ρ z : ℝ)) e.target)
    (hp : 0 < ρ (e x.val))
    (hv : μ.restrict e.source = Measure.map e.symm
      ((volume.restrict e.target).withDensity (fun z => (ρ z : ℝ≥0∞))))
    (a : Fin d → Fin d → Chart d → ℝ) (hr : ∀ i j, ContDiffOn ℝ ∞ (a i j) e.target)
    (hpos : (Matrix.of fun i j => a i j (e x.val)).PosDef)
    (he : ∀ v : smoothTests (H n) X, ∀ z ∈ e.target,
      Divergence.realOp a (v.val ∘ e.symm) z = (ρ z : ℝ) * laplacian m v (e.symm z)) :
    Nonempty (OperatorChart μ Ω (OnOpen.pure n Ω) m x) := by
  subst d
  exact ⟨⟨e,hx,hi,hb,ha,hf,hg,ρ,hs,hp,hv,a,hr,hpos,he⟩⟩

variable (N : Kahler.Domain (H n) c (id : X → X))
    (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1)
    (hv : N.HasVolume C k μ)

include hk hd hv in
theorem operator_charts [IsFiniteMeasure (μ.comap (Subtype.val : Ω → X))]
    (h : CoordinateDivergence m Ω) : LocalOperatorCharts μ Ω (OnOpen.pure n Ω) m := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  have hd' : 2*n = r+1 := by simpa using hd
  have : μ.IsOpenPosMeasure := PL.Patch.positive_volume k C N hk hd' hv
  have hv' := N.charts C (by simpa [H] using hd) hv
  rw [show Module.finrank ℂ (H n) = n by simp [H]] at hv'
  intro x
  obtain ⟨i,hx,a,hr,hp,he⟩ := h x
  let e := opChart x (c i)
  let hΩ : Nonempty Ω := ⟨x⟩
  let D := restrict_domain hΩ N
  have hs : ContDiffOn ℝ ∞ (fun z => (density c k i z : ℝ)) e.target :=
    (density_smooth N C hk hd hv i).mono ((c i).subtypeRestr_target_subset hΩ)
  have hρ (z : Box r) (hz : z ∈ e.target) :
      ((density c k i z : ℝ) : ℂ) = topIn id c (volumeField k id n) i z :=
    (density_spec N C hk hd hv i hz.1).2
  refine assemble m x hd'.symm e ⟨hx,x.property⟩ inter_subset_right
    (measurable_subtypeVal.comp (measurable_back x (c i)))
    ((coord_smooth N i).mono inter_subset_left) ?_ ?_
    (density c k i) hs (density_spec N C hk hd hv i ((c i).map_source hx)).1
    (operator_volume x i hv' _ hs.continuousOn hρ) a hr hp ?_
  · apply (coord_smooth D i).mono
    intro y hy
    rw [realCharts,OpenPartialHomeomorph.subtypeRestr_source]
    exact hy.1
  · apply (inverse_smooth D i).congr
    intro z hz
    rw [dite_eq_left (show z ∈ e.target from hz)]
    exact Subtype.ext (congrArg Subtype.val (back_eq x (c i) hz))
  · intro v z hz
    have ht : EqOn (v.val ∘ e.symm) (v.val ∘ (c i).symm) e.target :=
      fun _ ht => congrArg v.val (back_val x (c i) ht)
    have hb : e.symm z = (c i).symm z := back_val x _ hz
    have hreal := congrArg Complex.re (hρ z hz)
    rw [Divergence.realOp_congr a e.open_target ht hz,he v z hz,hb]
    exact congrArg (fun u => u * laplacian m v ((c i).symm z)) hreal.symm

end DivisorNeighborhoods.Trace.OnOpen
