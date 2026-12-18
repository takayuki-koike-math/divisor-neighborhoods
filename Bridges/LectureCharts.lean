module

public import Bridges.LectureVolume
public import ANNS.ChapterIII.MatrixInertia
public import ANNS.ChapterIII.DensityInvariance

/-!
# Changing the complex chart in the coefficient formula

Use the holomorphic composition formula (127) and the actual
Jacobian law for the ANNS density. The metric determinant has the
same Jacobian factor, so the quotient has none.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry Bidegree OneOne
open Kahler Filter Set Complex
open Atlas.Pure
open scoped Manifold ContDiff ComplexOrder Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n) {u : X → ℝ}
    {c : OpenPartialHomeomorph X (H n)} {z : H n}

/-- The Hermitian matrix of Wirtinger derivatives is a covariant
(1,1)-tensor under every admitted holomorphic change of coordinates. -/
theorem hessian_in_chart (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    letI := h.charted
    SmoothAt (H n) u (c.symm z) →
      Levi.hessian (Hypersurface.lift (u ∘ c.symm)) z =
        h.matrixIn (complexHessian n u) c z := by
  let := h.charted
  intro hu
  let x := c.symm z
  let d := h.coord x
  let t := between c d
  let g := Hypersurface.lift (u ∘ d.symm)
  have ht : z ∈ t.source := ⟨hz,h.mem x⟩
  have ht' : AnalyticAt ℂ t z := (Atlas.Pure.transition hc (h.admitted x)).forward z ht
  have hg : ContDiffAt ℝ 2 g (t z) := Hypersurface.smooth_lift hu.two
  have he : Hypersurface.lift (u ∘ c.symm) =ᶠ[𝓝 z] g ∘ t := by
    filter_upwards [t.open_source.eventually_mem ht] with y hy
    have hd : c.symm y ∈ d.source := hy.2
    change (u (c.symm y) : ℂ) = (u (d.symm (d (c.symm y))) : ℂ)
    rw [d.left_inv hd]
  have he' : Levi.hessian (Hypersurface.lift (u ∘ c.symm)) z =
      Levi.hessian (g ∘ t) z := by
    ext i j
    exact Levi.levi_congr he (e i) (e j)
  rw [he',Levi.formula_127 hg ht']
  rfl

theorem hessian_tests (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    letI := h.charted
    SmoothAt (H n) u (c.symm z) →
      let T := Levi.hessian (Hypersurface.lift (u ∘ c.symm)) z
      (T.PosSemidef ↔ (complexHessian n u (c.symm z)).PosSemidef) ∧
        T.rank = complexRank (H n) u (c.symm z) := by
  let := h.charted
  intro hu
  have hj := h.toPoint_ne hc hz
  rw [hessian_in_chart h hc hz hu,Atlas.Pure.matrixIn]
  exact ⟨Sylvester.posSemidef_pull _ hj,(Sylvester.rank_pull _ hj).trans (hessian_rank hu)⟩

theorem ddcu_in_chart (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    letI := h.charted
    SmoothAt (H n) u (c.symm z) →
      h.exteriorIn (ddcu n u) c z = complexLevi (u ∘ c.symm) z := by
  let := h.charted
  intro hu
  rw [Atlas.Pure.exteriorIn,ddcu,complexLevi,map_smul,back_oneOne,complexLevi,
    hessian_in_chart h hc hz hu]
  rfl

variable {h} (a : Fundamental.Metric h)

/-- The local quantity in an arbitrary chart, with no normalization. -/
def chartSquare (u : X → ℝ) (c : OpenPartialHomeomorph X (H n)) (z : H n) : Alg n :=
  complexLevi (u ∘ c.symm) z ^ 2 * ppForm singleRow (h.matrixIn a.val c z) ^ (n-2)

theorem square_in_chart (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    letI := h.charted
    SmoothAt (H n) u (c.symm z) →
      h.exteriorIn (square a u) c z = chartSquare a u c z := by
  let := h.charted
  intro hu
  have hd := ddcu_in_chart h hc hz hu
  unfold Atlas.Pure.exteriorIn at hd ⊢
  rw [square,map_mul,map_pow,map_pow,hd,chartSquare]
  change _ * (back (h.toPoint c z) (ppForm singleRow _)) ^ _ = _
  rw [back_oneOne]
  rfl

theorem metric_det (c : OpenPartialHomeomorph X (H n)) (z : H n) :
    (h.matrixIn a.val c z).det =
      (normSq (h.toPoint c z).det : ℂ) * (a.val (c.symm z)).det := by
  rw [Atlas.Pure.matrixIn,OneOne.pull,Matrix.det_transpose,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_conjTranspose,Matrix.det_transpose,Complex.normSq_eq_conj_mul_self,Complex.star_def]
  ring

theorem chart_density (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    letI := h.charted
    SmoothAt (H n) u (c.symm z) →
      density n (chartSquare a u c z) =
        (normSq (h.toPoint c z).det : ℂ) * density n (square a u (c.symm z)) := by
  let := h.charted
  intro hu
  rw [← square_in_chart a hc hz hu,Atlas.Pure.exteriorIn,density_back]

theorem chart_ratio (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    letI := h.charted
    SmoothAt (H n) u (c.symm z) →
      density n (chartSquare a u c z) / (h.matrixIn a.val c z).det =
        density n (square a u (c.symm z)) / (a.val (c.symm z)).det := by
  let := h.charted
  intro hu
  rw [chart_density a hc hz hu,metric_det,mul_div_mul_left]
  rw [Complex.normSq_eq_norm_sq]
  exact ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (h.toPoint_ne hc hz)))

theorem chart_integrand (hn : 2 ≤ n) (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      SmoothAt (H n) u (c.symm z) →
      density n (chartSquare a u c z) / (h.matrixIn a.val c z).det =
        (Ω.squareCoefficient u (c.symm z) : ℂ) := by
  let := h.charted
  let := h.complex ∞
  intro Ω he hu
  exact (chart_ratio a hc hz hu).trans (square_relative a hn Ω he hu)

end DivisorNeighborhoods.Lecture
