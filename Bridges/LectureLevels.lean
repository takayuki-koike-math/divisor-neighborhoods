module

public import Bridges.LectureTangent
public import ANNS.ChapterIII.LeviLeaves
public import ANNS.ChapterIII.HypersurfacePull

/-!
# ANNS III.2.10 on the actual level set

Use all holomorphic charts admitted by the ANNS atlas. Local defining
functions transform by pullback. The involutivity conclusion quantifies
over every smooth local defining function in every such chart.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Hypersurface Defining Atlas.Pure LeviLeaf
open Kahler Filter Set
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X}
    {c d : OpenPartialHomeomorph X (H n)} {z : H n} {M : Set X} {ρ : H n → ℝ}

theorem defining_transition (hc : A.Admits ⟨n,c⟩) (hd : A.Admits ⟨n,d⟩)
    (hz : z ∈ (between c d).source)
    (hr : Defines (hypersurface d M) ⊤ ρ (between c d z))
    (hf : FlatAt ρ (between c d z)) :
    Defines (hypersurface c M) ⊤ (ρ ∘ between c d) z ∧ FlatAt (ρ ∘ between c d) z := by
  have h := Atlas.Pure.transition hc hd
  have h₂ := smooth_defines hr
  have hr' := defining_pull h₂ h hz
  have hz' : ∀ᶠ y in 𝓝 z, y ∈ hypersurface c M ↔ (ρ ∘ between c d) y = 0 := by
    filter_upwards [(between c d).open_source.eventually_mem hz,hr'.zeroSet] with y hy he
    rw [← he]
    change y ∈ c.target ∧ c.symm y ∈ M ↔ y ∈ (between c d).source ∧
      d (c.symm y) ∈ d.target ∧ d.symm (d (c.symm y)) ∈ M
    have hyc : y ∈ c.target := hy.1
    have hyd : c.symm y ∈ d.source := hy.2
    rw [d.left_inv hyd,and_iff_right hy,and_iff_right hyc,and_iff_right (d.map_source hyd)]
  have hs : Near ⊤ (ρ ∘ between c d) z := by
    filter_upwards [(between c d).open_source.eventually_mem hz,
      (h.forward z hz).continuousAt.eventually hr.regularity] with y hy hρ
    exact hρ.comp y ((h.forward y hy).contDiffAt.restrict_scalars ℝ)
  exact ⟨⟨hz'.self_of_nhds.mpr hr'.zero,hs,hz',hr'.regular⟩,
    (flatAt_pull (Filter.Eventually.self_of_nhds h₂.regularity) h hz).mpr hf⟩

variable (h : A.Pure n) {Φ : X → ℝ} {U : Set X} {s : ℝ}

theorem level_in_chart (ho : IsOpen U)
    (hs : letI := h.charted
          ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ U)
    (hl : letI := h.charted
          CompactLeviFlatLevel (H n) Φ U s)
    (b : Chart X) (hb : A.Admits b)
    (y : H b.dim) (hy : y ∈ hypersurface b.e (levelSet Φ U s)) :
    ∃ ρ, Defines (hypersurface b.e (levelSet Φ U s)) ⊤ ρ y ∧ FlatAt ρ y := by
  let := h.charted
  let := h.complex ∞
  obtain ⟨m,c⟩ := b
  have hh : m = n := (Atlas.dim_eq hb (c.map_target hy.1)).symm.trans (h _)
  subst m
  let x := c.symm y
  have hx : x ∈ levelSet Φ U s := hy.2
  have ht : y ∈ (between c (h.coord x)).source := ⟨hy.1,h.mem x⟩
  have hf : SmoothAt (H n) Φ x := Coordinates.smooth_pull (hs.contMDiffAt (ho.mem_nhds hx.1))
  exact ⟨_,defining_transition hb (h.admitted x) ht
    (defines_at_center ho hs hl.regular hx) (flatAt_equation hf (hl.zero x hx) s)⟩

theorem level_geometry (ho : IsOpen U)
    (hs : letI := h.charted
          ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ U)
    (hl : letI := h.charted
          CompactLeviFlatLevel (H n) Φ U s) :
    SmoothHypersurface A (levelSet Φ U s) ∧ LeviLeaf.Flat A (levelSet Φ U s) ∧
      Involutive A (levelSet Φ U s) := by
  have hm : SmoothHypersurface A (levelSet Φ U s) := by
    intro b hb y hy
    obtain ⟨ρ,hr,_⟩ := level_in_chart h ho hs hl b hb y hy
    exact ⟨ρ,hr⟩
  have hf : LeviLeaf.Flat A (levelSet Φ U s) := by
    intro b hb y hy
    obtain ⟨ρ,hr,hf⟩ := level_in_chart h ho hs hl b hb y hy
    exact ⟨ρ,smooth_defines hr,hf⟩
  exact ⟨hm,hf,(LeviLeaf.flat_iff hm).mp hf⟩

end DivisorNeighborhoods.Lecture
