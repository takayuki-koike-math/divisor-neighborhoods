module

public import Bridges.Normalized.UnitAtlas
public import Bridges.Normalized.NormalBundle

/-!
# The radial map in arbitrary normal coordinates in Lemma 3.1

On the intersection of two frames, the change in the normal coordinate
is multiplication by a locally constant unitary scalar.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Tube
open Bundle Set Filter
open scoped Bundle Manifold Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

local notation "B" => (Fin 3 → ℝ)

variable {X : Type} [TopologicalSpace X] {Y : Set X} [ChartedSpace ℂ Y]
    {J : Type} {U : J → Set Y}
    (ho : ∀ j, IsOpen (U j)) (i : Y → J) (hi : ∀ y, y ∈ U (i y))
    (t : Ueda.Flat.Cocycle U)

/-- A chart of the normal line bundle in a unitary frame. -/
def frameChart (b : Y) :
    OpenPartialHomeomorph (TotalSpace ℂ (normalBundle ho i hi t).Fiber) (ℂ × ℂ) :=
  ((normalFrames ho i hi t).chart b).toOpenPartialHomeomorph.trans
    ((chartAt ℂ b).prod (OpenPartialHomeomorph.refl ℂ))

variable [IsManifold 𝓘(ℝ,ℂ) ∞ Y]

/-- The signed radial map is smooth in every frame containing the point. -/
theorem ray_chart (b : Y) (a : ℝ) (u : UnitNormals (normalBundle ho i hi t).Fiber)
    (h : ray a u ∈ (frameChart ho i hi t b).source) :
    letI := unitAtlas (normalFrames ho i hi t)
    ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ,B)) 𝓘(ℝ,ℂ × ℂ) ∞
      (fun p : ℝ × UnitNormals (normalBundle ho i hi t).Fiber =>
        frameChart ho i hi t b (ray p.1 p.2)) (a,u) := by
  let e := normalFrames ho i hi t
  let := unitAtlas e
  let y := foot u
  let c := chartAt ℂ b
  have hu : y ∈ U (i b) := (e.chart b).mem_source.mp h.1
  have hy : y ∈ c.source := h.2.1
  have hsm := smooth_ray e a u
  have hsc : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ c c.source := contMDiffOn_chart
  have hs : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ,B)) 𝓘(ℝ,ℂ) ∞
      (fun p : ℝ × UnitNormals (normalBundle ho i hi t).Fiber => c (foot p.2)) (a,u) :=
    (hsc.contMDiffAt (c.open_source.mem_nhds hy)).comp (a,u) hsm.fst
  let m := t.toComplex U (i b) (i y)
  let W := U (i b) ∩ U (i y)
  have hw : y ∈ W := ⟨hu,hi y⟩
  have hop : IsOpen W := (ho _).inter (ho _)
  have hl : ∀ᶠ z in 𝓝 y, m z = m y := locally ho t _ _ y hu (hi y)
  have hc : Continuous (fun p : ℝ × UnitNormals (normalBundle ho i hi t).Fiber => foot p.2) :=
    e.continuous_foot.comp continuous_snd
  have hm' : ContDiff ℝ ∞ (fun z : ℂ => m y * z) := contDiff_const.mul contDiff_id
  apply (hs.prodMk_space (hm'.contDiffAt.comp_contMDiffAt hsm.snd)).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually hl,
    hc.continuousAt.eventually (hop.eventually_mem hw)] with p hp hp'
  have hm := normal_change ho i hi t (i b) (i y) (ray p.1 p.2) hp'.1 hp'.2
  change m (foot p.2) = m y at hp
  rw [show t.toComplex U (i b) (i y) (ray p.1 p.2).1 = m y from hp] at hm
  exact Prod.ext rfl hm

end DivisorNeighborhoods.Gamma.Tube
