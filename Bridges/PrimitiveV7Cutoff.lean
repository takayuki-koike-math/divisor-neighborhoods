module

public import Bridges.PrimitiveV7Regular

/-!
# Smooth extension of a pair of local forms

One real cutoff works for both terms. It is one near the whole compact
center and has support in a prescribed open neighborhood.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Primitive
open Filter Set Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000


open ANNS ManifoldExteriorDerivative ManifoldSimplexCurrents Kahler Exterior

variable {M E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

attribute [local instance] realStructure

variable {p : ℕ} {η : Section (E := E) (M := M) p}

omit [IsManifold 𝓘(ℂ,E) ∞ M] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem scale_coordinate (r : M → ℝ) (η : Section (E := E) (M := M) p)
    (y : M) (z : E) :
    coordinate (chartAt E y) (fun x => r x • η x) z =
      r ((chartAt E y).symm z) • coordinate (chartAt E y) η z := rfl

theorem smooth_scale {r : M → ℝ} (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ r)
    (hr : ∀ x ∈ tsupport r, Regular η x) :
    Smooth (E := E) (M := M) (p := p) (fun x => r x • η x) := by
  intro y z hz
  let c := chartAt E y
  by_cases hx : c.symm z ∈ tsupport r
  · have h₁ : ContDiffAt ℝ ∞ (r ∘ c.symm) z :=
      ((hs (c.symm z)).comp z (contMDiffOn_chart_symm.contMDiffAt
        (c.open_target.mem_nhds hz))).contDiffAt
    exact h₁.smul ((hr _ hx).chart y hz)
  · apply (contDiffAt_const (c := (0 : E [⋀^Fin p]→L[ℝ] ℂ))).congr_of_eventuallyEq
    filter_upwards [(c.continuousAt_symm hz).eventually
      (notMem_tsupport_iff_eventuallyEq.mp hx)] with w hw
    rw [scale_coordinate,show r (c.symm w) = 0 from hw]
    apply ContinuousAlternatingMap.ext
    intro v
    exact zero_smul ℝ (coordinate (chartAt E y) η w v)

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    {Y O : Set M} {β : Section (E := E) (M := M) p}

theorem cutoff_inside (hY : IsCompact Y) (hO : IsOpen O) (ho : Y ⊆ O) :
    ∃ r : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ r ∧ IsCompact (tsupport r) ∧ tsupport r ⊆ O ∧
      (∀ y ∈ Y, ∀ᶠ x in 𝓝 y, r x = 1) ∧ ∀ x, r x ∈ Icc 0 1 := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨K,hK,hi,hsub⟩ := exists_compact_between hY hO ho
  obtain ⟨r,hz,h₁,hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,E)
    (n := ⊤) isOpen_interior.isClosed_compl hY.isClosed (subset_compl_iff_disjoint_left.mp
      (show Y ⊆ (interior K)ᶜᶜ by rwa [compl_compl]))
  have ht : tsupport r ⊆ K := by
    intro x hx
    by_contra hn
    have hx' : x ∈ (interior K)ᶜ := fun h => hn (interior_subset h)
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hz.filter_mono (nhds_le_nhdsSet hx'))) hx
  exact ⟨r,r.contMDiff,hK.of_isClosed_subset (isClosed_tsupport r) ht,ht.trans hsub,
    fun _ hy => h₁.filter_mono (nhds_le_nhdsSet hy),hb⟩

theorem cutoff_pair (hY : IsCompact Y) (hO : IsOpen O) (ho : Y ⊆ O)
    (hs : ∀ y ∈ Y, ∀ᶠ x in 𝓝 y, Regular η x ∧ Regular β x) :
    ∃ r : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ r ∧ IsCompact (tsupport r) ∧ tsupport r ⊆ O ∧
      (∀ y ∈ Y, ∀ᶠ x in 𝓝 y, r x = 1) ∧
      Smooth (E := E) (M := M) (p := p) (fun x => r x • η x) ∧
      Smooth (E := E) (M := M) (p := p) (fun x => r x • β x) := by
  let B := {x | Regular η x ∧ Regular β x}
  have hi : Y ⊆ interior B := fun y hy => mem_interior_iff_mem_nhds.mpr (hs y hy)
  obtain ⟨r,hr,hK,hsub,h₁,_⟩ := cutoff_inside (E := E) hY (hO.inter isOpen_interior)
    (subset_inter ho hi)
  have ha : ∀ x ∈ tsupport r, Regular η x ∧ Regular β x :=
    fun _ hx => interior_subset (hsub hx).2
  exact ⟨r,hr,hK,hsub.trans inter_subset_left,h₁,
    smooth_scale hr (fun _ hx => (ha _ hx).1),smooth_scale hr (fun _ hx => (ha _ hx).2)⟩

end DivisorNeighborhoods.Primitive
