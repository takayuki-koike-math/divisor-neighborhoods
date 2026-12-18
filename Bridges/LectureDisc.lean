module

public import Bridges.DiscTest
public import Bridges.LectureCharts

/-!
# Plurisubharmonicity on a complex manifold

The tests on holomorphic discs in the manifold and on complex lines in
admitted charts agree with positivity of the matrix of Wirtinger
derivatives. The proof needs only two continuous real derivatives
in the charts.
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

/-- A function into ℝ tested on arbitrary holomorphic discs, using
the extended-valued ANNS subharmonicity predicate on each disc. -/
def Plurisubharmonic (u : X → ℝ) (U : Set X) : Prop :=
  letI := h.charted
  ∀ {D : Set ℂ}, IsOpen D → ∀ γ : ℂ → X,
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ,H n) γ D → MapsTo γ D U →
      SubharmonicOn (Disc.finite (u ∘ γ)) D

def chartPart (c : OpenPartialHomeomorph X (H n)) (U : Set X) :=
  c.target ∩ c.symm ⁻¹' U

theorem chartPart_open (c : OpenPartialHomeomorph X (H n)) (ho : IsOpen U) :
    IsOpen (chartPart c U) := c.symm.isOpen_inter_preimage ho

theorem smooth_in_chart {c : OpenPartialHomeomorph X (H n)} (hc : A.Admits ⟨n,c⟩)
    (ho : IsOpen U) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) 2 u U →
    ∀ z ∈ chartPart c U, ContDiffAt ℝ 2 (u ∘ c.symm) z := by
  let := h.charted
  intro hs z hz
  let x := c.symm z
  let d := h.coord x
  let t := c.symm.trans d
  have ht : z ∈ t.source := ⟨hz.1,h.mem x⟩
  have ht' : AnalyticAt ℂ t z := (Atlas.Pure.transition hc (h.admitted x)).forward z ht
  have hf := hs.contMDiffAt (x := x) (ho.mem_nhds hz.2)
  rw [contMDiffAt_iff] at hf
  simp only [extChartAt_model_space_eq_id,modelWithCornersSelf_coe,range_id,
    contDiffWithinAt_univ] at hf
  have hg : ContDiffAt ℝ 2 (u ∘ d.symm) (t z) := hf.2
  have he : u ∘ c.symm =ᶠ[𝓝 z] (u ∘ d.symm) ∘ t := by
    filter_upwards [t.open_source.eventually_mem ht] with y hy
    change u (c.symm y) = u (d.symm (d (c.symm y)))
    rw [d.left_inv (show c.symm y ∈ d.source from hy.2)]
  exact (hg.comp z (ht'.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq he

theorem Plurisubharmonic.coord (hp : Plurisubharmonic h u U) (x : X) :
    Disc.OnDiscs (u ∘ (h.coord x).symm) (chartPart (h.coord x) U) := by
  let := h.charted
  let := h.complex ∞
  intro D hD γ hg hv
  have ht := (contMDiffOn_chart_symm (I := 𝓘(ℂ,H n)) (x := x) (n := ∞)).mdifferentiableOn
    (by simp)
  exact hp hD ((h.coord x).symm ∘ γ) (ht.comp hg.mdifferentiableOn fun _ hz => (hv hz).1)
    fun _ hz => (hv hz).2

/-- The test on holomorphic discs forces the sign of the complex Hessian. -/
theorem Plurisubharmonic.nonneg (ho : IsOpen U) (hp : Plurisubharmonic h u U) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) 2 u U → ∀ x ∈ U, (complexHessian n u x).PosSemidef := by
  let := h.charted
  intro hu x hx
  have hl := (Disc.matrix_iff (chartPart_open (h.coord x) ho)
    (smooth_in_chart h (h.admitted x) ho hu)).mp (hp.coord h x)
  exact hl (h.coord x x) ⟨(h.coord x).map_source (h.mem x),
    show (h.coord x).symm (h.coord x x) ∈ U by rwa [(h.coord x).left_inv (h.mem x)]⟩

/-- The local computation for an arbitrary disc in the manifold. -/
theorem disc_differential (ho : IsOpen U) {D : Set ℂ} (hD : IsOpen D) (γ : ℂ → X)
    (hv : MapsTo γ D U) {z : ℂ} (hz : z ∈ D) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) 2 u U →
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ,H n) γ D →
    ContDiffAt ℝ 2 (u ∘ γ) z ∧
    Disc.lap (u ∘ γ) z = 4 * (Hypersurface.form (u ∘ (h.coord (γ z)).symm)
      (h.coord (γ z) (γ z)) (fderiv ℂ (h.coord (γ z) ∘ γ) z 1)
        (fderiv ℂ (h.coord (γ z) ∘ γ) z 1)).re := by
  let := h.charted
  let := h.complex ∞
  intro hs hg
  let x := γ z
  let c := h.coord x
  let f := u ∘ c.symm
  let g := c ∘ γ
  have hl : c x ∈ chartPart c U :=
    ⟨c.map_source (h.mem x),show c.symm (c x) ∈ U by rw [c.left_inv (h.mem x)]; exact hv hz⟩
  have hf : ContDiffAt ℝ 2 f (g z) := smooth_in_chart h (h.admitted x) ho hs (c x) hl
  let B := D ∩ γ ⁻¹' c.source
  have hB : IsOpen B := hg.continuousOn.isOpen_inter_preimage hD c.open_source
  have hz' : z ∈ B := ⟨hz,h.mem x⟩
  have hc := (contMDiffOn_chart (I := 𝓘(ℂ,H n)) (x := x) (n := ∞)).mdifferentiableOn
    (by simp)
  have hg' : DifferentiableOn ℂ g B := mdifferentiableOn_iff_differentiableOn.mp
    (hc.comp (hg.mono inter_subset_left) inter_subset_right)
  have ha := hg'.analyticOnNhd hB z hz'
  have he : u ∘ γ =ᶠ[𝓝 z] f ∘ g := by
    filter_upwards [hB.eventually_mem hz'] with y hy
    change u (γ y) = u (c.symm (c (γ y)))
    rw [c.left_inv (show γ y ∈ c.source from hy.2)]
  refine ⟨(hf.comp z ha.harmonicAt.1).congr_of_eventuallyEq he,?_⟩
  have he' : Disc.lap (u ∘ γ) z = Disc.lap (f ∘ g) z := by
    unfold Disc.lap Disc.second
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]
  rw [he',Disc.disc_lap hf ha]
  change _ = 4 * (Hypersurface.form f (g z) (fderiv ℂ g z 1) (fderiv ℂ g z 1)).re
  rw [levi_diagonal hf,mul_assoc]

/-- The smooth disc criterion. -/
theorem disc_iff (ho : IsOpen U) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) 2 u U →
    (Plurisubharmonic h u U ↔ ∀ x ∈ U, (complexHessian n u x).PosSemidef) := by
  let := h.charted
  intro hs
  refine ⟨fun hp => hp.nonneg h ho hs,?_⟩
  intro hp D hD γ hg hv
  have hd (z : ℂ) (hz : z ∈ D) := disc_differential h ho hD γ hv hz hs hg
  apply (Disc.subharmonic_iff hD (fun z hz => (hd z hz).1)).mpr
  intro z hz
  rw [(hd z hz).2]
  let x := γ z
  let c := h.coord x
  have hl : c x ∈ chartPart c U :=
    ⟨c.map_source (h.mem x),show c.symm (c x) ∈ U by rw [c.left_inv (h.mem x)];exact hv hz⟩
  have hf := smooth_in_chart h (h.admitted x) ho hs (c x) hl
  rw [levi_diagonal hf]
  exact mul_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le
    ((semipositive_iff hf).mp (hp x (hv hz)) _))

/-- Smoothness and the disc condition recover the earlier intrinsic
formulation exactly. -/
theorem smooth_psh_iff (ho : IsOpen U) :
    letI := h.charted
    SmoothPsh (H n) u U ↔
      ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u U ∧ Plurisubharmonic h u U := by
  let := h.charted
  rw [psh_iff ho]
  exact and_congr_right fun hs => (disc_iff h ho (hs.of_le (by simp))).symm

end DivisorNeighborhoods.Lecture
