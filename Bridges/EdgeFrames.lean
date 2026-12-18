module

public import ANNS.ChapterIII.BundleBaseChange
public import ANNS.ChapterIII.SmoothMetricExists
public import Bridges.EdgeChern

/-!
# Holomorphic frames of a genuine ANNS line bundle

Compare the given holomorphic cocycle with local coordinates on ANNS
fibers. The only pointwise compatibility is the change of scalar coordinates.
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

open Bundle
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H 1) V)]
  {P : HolBundle.Presentation A V 1} {n : ℕ} {h : A.Pure n}
variable {J : Type} {W : J → Set X}

structure LineCharts (h : A.Pure n) (P : HolBundle.Presentation A V 1)
    (L : letI := h.charted; Flat.LineCocycle (E := H n) W) where
  cover : ∀ x, ∃ i, x ∈ W i
  idx : J → P.I
  inside : ∀ i, W i ⊆ P.U (idx i)
  transition : letI := h.charted; ∀ i j (x : X), x ∈ W i ∩ W j → ∀ u : V x,
    P.read (idx i) x u 0 = L.g i j x * P.read (idx j) x u 0

namespace LineCharts

variable {L : letI := h.charted; Flat.LineCocycle (E := H n) W}
  (F : LineCharts h P L) (R : letI := h.charted; Reference L)
  {x : X} {i : J}

def display (i : J) (y : X) : P.Display :=
  P.display ⟨n,h.coord y⟩ (h.admitted y) (P.localFrame (F.idx i))

theorem base (hi : x ∈ W i) : x ∈ (F.display i x).base :=
  ⟨h.mem x,F.inside i hi⟩

theorem read (hi : x ∈ W i) (y : X) (u : V x) :
    (F.display i y).frame.read x u = P.read (F.idx i) x u :=
  P.read_localFrame (F.inside i hi) u

theorem read_basis (hi : x ∈ W i) (y : X) :
    P.read (F.idx i) x ((F.display i y).basisVector x 0) 0 = 1 := by
  rw [← F.read hi y, Display.basisVector,
    (F.display i y).frame.read_write (show x ∈ (F.display i y).T from F.inside i hi)]
  simp

theorem span (hi : x ∈ W i) (u : V x) :
    u = P.read (F.idx i) x u 0 • (F.display i x).basisVector x 0 := by
  rw [← F.read hi x]
  exact HolBundle.Presentation.Metric.frame_span _ (F.base hi) u

theorem read_ne (hi : x ∈ W i) {u : V x} (hu : u ≠ 0) : P.read (F.idx i) x u 0 ≠ 0 := by
  intro he
  have hs := F.span hi u
  rw [he,zero_smul] at hs
  exact hu hs

/-- In accordance with the ANNS convention the first argument is linear. -/
def pair (x : X) : V x →ₗ[ℂ] V x →ₗ⋆[ℂ] ℂ :=
  letI := h.charted
  let i := (F.cover x).choose
  let r := P.read (F.idx i) x
  { toFun := fun u => {
      toFun := fun v => r u 0 * conj (r v 0) * (R.r i x : ℂ)
      map_add' := by intros; simp only [map_add,Pi.add_apply]; ring
      map_smul' := by
        intros
        simp only [map_smul,Pi.smul_apply,smul_eq_mul,map_mul]
        ring }
    map_add' := by
      intros
      apply LinearMap.ext
      intro v
      simp only [map_add,Pi.add_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply]
      ring
    map_smul' := by
      intros
      apply LinearMap.ext
      intro v
      simp only [map_smul,Pi.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,
        smul_eq_mul, RingHom.id_apply]
      ring }

theorem pair_apply (hi : x ∈ W i) (u v : V x) :
    letI := h.charted
    F.pair R x u v =
      P.read (F.idx i) x u 0 * conj (P.read (F.idx i) x v 0) * (R.r i x : ℂ) := by
  let := h.charted
  let j := (F.cover x).choose
  have hj : x ∈ W j := (F.cover x).choose_spec
  change P.read (F.idx j) x u 0 * conj (P.read (F.idx j) x v 0) * (R.r j x : ℂ) = _
  rw [R.change i j x ⟨hi,hj⟩,F.transition i j x ⟨hi,hj⟩ u,F.transition i j x ⟨hi,hj⟩ v,
    map_mul, Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj']
  ring

theorem pair_diag (hi : x ∈ W i) (u : V x) :
    letI := h.charted
    F.pair R x u u = ((‖P.read (F.idx i) x u 0‖ ^ 2 * R.r i x : ℝ) : ℂ) := by
  let := h.charted
  rw [F.pair_apply R hi,Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow]

theorem symmetric (x : X) (u v : V x) : F.pair R x u v = conj (F.pair R x v u) := by
  let := h.charted
  obtain ⟨i,hi⟩ := F.cover x
  rw [F.pair_apply R hi,F.pair_apply R hi,map_mul,map_mul,Complex.conj_ofReal,
    starRingEnd_self_apply]
  ring

theorem positive (x : X) (u : V x) (hu : u ≠ 0) : 0 < F.pair R x u u := by
  let := h.charted
  obtain ⟨i,hi⟩ := F.cover x
  rw [F.pair_diag R hi]
  exact_mod_cast mul_pos (pow_pos (norm_pos_iff.mpr (F.read_ne hi hu)) 2) (R.pos i x hi)

end LineCharts
end DivisorNeighborhoods.Lecture
