module

public import Bridges.EdgeLog
public import Bridges.CanonMetric

/-!
# Curvature bound in the ANNS conventions

Use the actual Chern form at points of the divisor, and restrict the
background to the prescribed open manifold.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Ueda Kahler Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff ComplexOrder ComplexConjugate TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

open Coefficients ANNS.ManifoldExteriorDerivative
namespace WeilFrames
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {n : ℕ} {D : Weil.Divisor A.object}
    (F : WeilFrames A D)

variable (h : A.Pure n) (m₀ m : (line A D).data.Metric) {μ : ℕ}

theorem smallChern_iff (a : Fundamental.Metric h) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      (smallChern h F.effective a m₀ m μ ↔
        ((F.lineCharts h).reference m).smallCurvature F.cover Ω.toBackground (supportOf A D)
          (((F.lineCharts h).reference m₀).radius F.cover (F.frames.equations h)) μ) := by
  let := h.charted
  let := h.complex ∞
  intro Ω he
  have ht (x : X) (v : H n) :
      thetaEntry (Ω.toBackground.coeff x x) v = OneOne.g (a.val x) v v := by
    have hx := (h.coord x).map_source (h.mem x)
    change thetaEntry (coordinate (h.coord x) Ω.sectionForm (h.coord x x)) v = _
    rw [he,coordinate_section a (h.admitted x) hx,
      fundamental_length (a.in_frame (h.admitted x) hx).isHermitian,h.matrix_self]
  unfold smallChern Reference.smallCurvature chernBound
  rw [F.section_radius_reference h m₀]
  apply exists_congr
  intro B
  refine and_congr_right fun _ => eventually_congr (.of_forall fun x => forall_congr' fun v => ?_)
  rw [(F.lineCharts h).read_reference m x,ht]

variable {O : Opens X} (a : Fundamental.Metric (Atlas.open_pure h O))

def smallOn (h : A.Pure n) (hd : Weil.Effective D) {O : Opens X}
    (a : Fundamental.Metric (Atlas.open_pure h O)) (m₀ m : (line A D).data.Metric)
    (μ : ℕ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in 𝓝ˢ (Shrink.inside O (supportOf A D)),
    chernBound h m x.val (a.val x) (B * sectionRadius hd m₀ x.val ^ (2 * μ))

theorem open_curvature (x : O) :
    letI := h.charted
    let R := (F.lineCharts h).reference m
    (Shrink.reference O R).curvature (Shrink.covers O F.cover) x =
      realize11 (chernAt h m x.val) := by
  let := h.charted
  let := h.complex ∞
  intro R
  obtain ⟨i,hi⟩ := F.cover x.val
  have hi' : x ∈ Shrink.inside O (F.frames.W i) := hi
  rw [(F.lineCharts h).read_reference m x.val,
    (Shrink.reference O R).curvature_frame (Shrink.covers O F.cover) (i := i) hi']
  refine (Shrink.form (H n) (R.frameWeight i) x).trans ?_
  exact (R.curvature_frame F.cover hi).symm

theorem open_small_iff :
    letI := h.charted
    letI := h.complex ∞
    let R := (F.lineCharts h).reference m
    let R₀ := (F.lineCharts h).reference m₀
    let G := F.frames.equations h
    smallOn h F.effective a m₀ m μ ↔
      (Shrink.reference O R).smallCurvature (Shrink.covers O F.cover) (openBackground h a)
        (Shrink.inside O (supportOf A D))
        ((Shrink.reference O R₀).radius (Shrink.covers O F.cover) (Shrink.equations O G)) μ := by
  let := h.charted
  let := h.complex ∞
  intro R R₀ G
  have ht (x : O) (v : H n) :
      thetaEntry ((openBackground h a).coeff x x) v = OneOne.g (a.val x) v v := by
    change thetaEntry (coordinate (chartAt (H n) x) (openSection h a.form)
      (chartAt (H n) x x)) v = _
    rw [open_at_center h a,fundamental_length (a.property.1 x).isHermitian]
  unfold smallOn Reference.smallCurvature chernBound
  rw [F.section_radius_reference h m₀,Shrink.radius]
  apply exists_congr
  intro B
  refine and_congr_right fun _ => eventually_congr (.of_forall fun x => forall_congr' fun v => ?_)
  rw [F.open_curvature h m x,ht]
  rfl

/-- Equivalence with all three estimates, now in an open Kähler or
Hermitian neighborhood. -/
theorem smallOn_iff (hY : IsCompact (supportOf A D)) (hO : supportOf A D ⊆ O) :
    smallOn h F.effective a m₀ m μ ↔
      estimates a (Shrink.inside O (supportOf A D))
        (logNorm F.effective m ∘ Subtype.val) (sectionRadius F.effective m₀ ∘ Subtype.val) μ := by
  let := h.charted
  let := h.complex ∞
  let G := F.frames.equations h
  let R := (F.lineCharts h).reference m
  let R₀ := (F.lineCharts h).reference m₀
  have he := Reference.estimates_iff_curvature (μ := μ) (Shrink.covers O F.cover)
    (openBackground h a) (Shrink.equations O G) (Shrink.reference O R₀)
    (Shrink.reference O R) (Shrink.compact hO hY)
  refine (F.open_small_iff h m₀ m a).trans (he.symm.trans ?_)
  rw [F.log_reference h m,F.section_radius_reference h m₀,
    ← Shrink.weight O F.cover G R,← Shrink.radius O F.cover G R₀]
  exact (open_estimates h a fun _ hx => Reference.weight_smooth _ _ _ hx).symm

theorem smallOn_zero {hd : Weil.Effective D} (hμ : 0 < μ) (hO : supportOf A D ⊆ O)
    (hs : smallOn h hd a m₀ m μ) (x : X) (hx : x ∈ supportOf A D) :
    chernAt h m x = 0 := by
  let := h.charted
  let := h.complex ∞
  let G := choose A hd
  let y := (⟨x,hO hx⟩ : O)
  have hb := (G.open_small_iff h m₀ m a).mp hs
  have hz := (Reference.curvature_zero _ _ _ _ _ hb hμ (x := y) hx).1
  apply (realize11_zero_iff (chernAt_type h m x)).mp
  exact (G.open_curvature h m y).symm.trans hz

end WeilFrames
end DivisorNeighborhoods.Lecture
