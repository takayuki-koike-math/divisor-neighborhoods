module

public import Bridges.LectureDisc

/-!
# The line criterion in arbitrary holomorphic charts

We show the equivalence for all admitted charts without choosing a
basis of directions. The mean value limit on a single line recovers
the diagonal Levi form in that direction.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open ANNS.OneVariable Kahler Filter Set
open scoped Topology ContDiff Manifold ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    (h : A.Pure n) {u : X → ℝ} {U : Set X}

theorem admitted_inverse {c : OpenPartialHomeomorph X (H n)} (hc : A.Admits ⟨n,c⟩) :
    letI := h.charted
    MDifferentiableOn 𝓘(ℂ,H n) 𝓘(ℂ,H n) c.symm c.target := by
  let := h.charted
  let := h.complex ∞
  intro z hz
  let x := c.symm z
  let d := h.coord x
  let t := c.symm.trans d
  have ht : z ∈ t.source := ⟨hz,h.mem x⟩
  have ht' : AnalyticAt ℂ t z := (Atlas.Pure.transition hc (h.admitted x)).forward z ht
  have hd := (contMDiffOn_chart_symm (I := 𝓘(ℂ,H n)) (x := x) (n := ∞)).mdifferentiableOn
    (by simp)
  have hh : MDifferentiableAt 𝓘(ℂ,H n) 𝓘(ℂ,H n) d.symm (t z) :=
    hd.mdifferentiableAt (d.open_target.mem_nhds (d.map_source (h.mem x)))
  have he : c.symm =ᶠ[𝓝 z] d.symm ∘ t := by
    filter_upwards [t.open_source.eventually_mem ht] with y hy
    exact (d.left_inv (show c.symm y ∈ d.source from hy.2)).symm
  exact ((hh.comp z ht'.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq he).mdifferentiableWithinAt

theorem Plurisubharmonic.in_chart (hp : Plurisubharmonic h u U)
    {c : OpenPartialHomeomorph X (H n)} (hc : A.Admits ⟨n,c⟩) :
    Disc.OnDiscs (u ∘ c.symm) (chartPart c U) := by
  let := h.charted
  intro D hD γ hg hv
  have ht := admitted_inverse h hc
  exact hp hD (c.symm ∘ γ) (ht.comp hg.mdifferentiableOn fun _ hz => (hv hz).1)
    fun _ hz => (hv hz).2

theorem lines_in_charts (ho : IsOpen U) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) 2 u U →
    (Plurisubharmonic h u U ↔
      ∀ c : OpenPartialHomeomorph X (H n), A.Admits ⟨n,c⟩ →
        Disc.OnLines (u ∘ c.symm) (chartPart c U)) := by
  let := h.charted
  intro hs
  refine ⟨fun hp c hc => Disc.OnDiscs.lines (hp.in_chart h hc) (chartPart_open c ho),?_⟩
  intro hl
  apply (disc_iff h ho hs).mpr
  intro x hx
  let c := h.coord x
  have hd := smooth_in_chart h (h.admitted x) ho hs
  have ht : Disc.OnDiscs (u ∘ c.symm) (chartPart c U) :=
    (Disc.lines_iff_discs (chartPart_open c ho) hd).mp (hl c (h.admitted x))
  have he := (Disc.matrix_iff (chartPart_open c ho) hd).mp ht
  exact he (c x) ⟨c.map_source (h.mem x),
    show c.symm (c x) ∈ U by rwa [c.left_inv (h.mem x)]⟩

theorem line_average {c : OpenPartialHomeomorph X (H n)} (hc : A.Admits ⟨n,c⟩)
    (ho : IsOpen U) {z : H n} (hz : z ∈ chartPart c U) (v : H n) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) 2 u U →
    Tendsto (fun r : ℝ => (Real.circleAverage ((u ∘ c.symm) ∘ Disc.line z v) 0 r -
      u (c.symm z)) / r^2) (𝓝[>] 0)
      (𝓝 (Hypersurface.form (u ∘ c.symm) z v v).re) := by
  let := h.charted
  intro hs
  have hz' : Disc.line z v 0 = z := by simp [Disc.line]
  have hl : ContDiffAt ℝ 2 (u ∘ c.symm) (Disc.line z v 0) := by
    rw [hz']
    exact smooth_in_chart h hc ho hs z hz
  have ht := Disc.levi_as_average hl (Disc.line_analytic z v 0 trivial)
  rw [Disc.line_deriv,hz'] at ht
  exact ht

end DivisorNeighborhoods.Lecture
