module

public import Bridges.FiniteOrder
public import Bridges.FiniteCurve
public import Bridges.FiniteUpper
public import Bridges.FiniteLower

/-!
# Theorem 1.3 (2) from ANNS V.4.6

Identify the order of the transverse systems before applying existence
and constancy at the same positive finite type. The infimum argument
and the case of infinite type are those of the paper.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Ueda Set Filter
open Bundle Kahler Assembly CurveEquations
open ANNS.ChapterIV.SmoothCurve
open scoped Topology Manifold ContDiff ENat ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000

attribute [local instance] Gamma.SurfaceModel.paired Gamma.SurfaceModel.manifold

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X} (h : A.Pure 2)

section Orders
variable [T2Space X] {Y : Set X} (hY : IsCompact Y)
    (hs : IsSubmanifold A Y) (hne : Y.Nonempty)
    (hreg : letI := h.charted; Smooth Y) {m : ℕ}
include hY hs hne hreg

/-- Failure at order m+1 bounds every positive order in the supremum. -/
theorem intrinsicType_le_iff :
    letI := h.charted
    letI := h.complex ∞
    intrinsicType h Y ≤ (m : ℕ∞) ↔ ¬ HasOrder Y (m+1) := by
  let := h.charted
  let := h.complex ∞
  constructor
  · intro hle0 hnext
    have hle : ((m+1 : ℕ) : ℕ∞) ≤ intrinsicType h Y := by
      rw [Nat.cast_succ]
      exact le_iSup_of_le m (le_iSup_of_le (intrinsic_of_hasOrder h hY hreg hnext) le_rfl)
    have : m+1 ≤ m := by exact_mod_cast hle.trans hle0
    omega
  · intro hnot
    apply iSup_le
    intro n
    apply iSup_le
    intro hn
    have hnm : n+1 ≤ m := by
      by_contra! hgt
      exact hnot ((hasOrder_of_intrinsic h hY hs hne (Nat.succ_pos n) hn).mono hgt)
    exact_mod_cast hnm

/-- Exact finite value, with no shift of the order. -/
theorem finiteType_iff_intrinsic (hm : 0 < m) :
    letI := h.charted
    letI := h.complex ∞
    FiniteType Y m ↔ intrinsicType h Y = (m : ℕ∞) := by
  let := h.charted
  let := h.complex ∞
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  constructor
  · rintro ⟨_,ho,hno⟩
    refine le_antisymm ((intrinsicType_le_iff h hY hs hne hreg).mpr hno) ?_
    rw [Nat.cast_succ]
    exact le_iSup_of_le n (le_iSup_of_le (intrinsic_of_hasOrder h hY hreg ho) le_rfl)
  · intro he
    refine ⟨hm,?_,(intrinsicType_le_iff h hY hs hne hreg).mp he.le⟩
    by_contra hnot
    have hle := (intrinsicType_le_iff h hY hs hne hreg).mpr hnot
    rw [he] at hle
    have : n+1 ≤ n := by exact_mod_cast hle
    omega

end Orders

variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D)) (hY : IsCompact (supportOf A D))

include hd hred hs hY in
/-- Supply both finite-type implications for the intrinsic order of the curve. -/
theorem uedaGrowthAtType_of_anns (hcY : IsConnected (supportOf A D)) :
    UedaGrowthAtType h (supportOf A D) hY.isClosed := by
  let := h.charted
  let := h.complex ∞
  have hreg := smooth_curve_anns h hd hred hs hY
  intro k he
  have hf := (finiteType_iff_intrinsic h hY hs hcY.nonempty hreg (Nat.succ_pos k)).mpr he
  exact ⟨upper_of_anns h hY.isClosed (k+1) hcY hY hreg hf,
    lower_of_anns h hY.isClosed (k+1) hcY hY hreg hf⟩

include hred hs in
/-- Theorem 1.3 (2) for the unitary flat restricted divisor line, for every reference metric. -/
theorem theorem_1_3_2
    (hk : HasKahlerNeighborhood h (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {U : I → Set (supportOf A D)} (ho : ∀ i, IsOpen (U i))
    (hc : ∀ y : supportOf A D, ∃ i, y ∈ U i) :
    letI := h.charted
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    UnitaryOnCurve h hs (F.frames.bundle h) U →
    ∀ H₀ : Reference (F.frames.bundle h),
      (intrinsicType h Y : ℝ≥0∞) = sInf (curveExponents h Y hY.isClosed
        (H₀.radius F.cover (F.frames.equations h))) := by
  let := h.charted
  intro F Y u
  exact theorem_1_3_2_on_curve_v7 h hd hred hs hY hk hcY ho hc u
    (uedaGrowthAtType_of_anns h hd hred hs hY hcY)

include hred hs in
/-- The same formula for any fixed extension and initial generator, including the order comparison. -/
theorem theorem_1_3_2_fixed
    (hk : HasKahlerNeighborhood h (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0)) (hτ : Line.Generates τ₀) :
    letI := h.charted
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    comparisonType h hd ho hc b τ₀ = (intrinsicType h Y : ℝ≥0∞) ∧
    ∀ H₀ : Reference (F.frames.bundle h),
      (intrinsicType h Y : ℝ≥0∞) = sInf (curveExponents h Y hY.isClosed
        (H₀.radius F.cover (F.frames.equations h))) := by
  exact theorem_1_3_2_intrinsic_v7 h hd hred hs hY hk hcY ho hc b τ₀ hτ
    (uedaGrowthAtType_of_anns h hd hred hs hY hcY)

include hred hs in
/-- Theorem 1.3 (2) starting with unitary frames of the normal line. -/
theorem theorem_1_3_2_normal
    (hk : HasKahlerNeighborhood h (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {J : Type} :
    letI := h.charted
    letI := h.complex ∞
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    UnitaryNormal Y J →
    ∀ H₀ : Reference (F.frames.bundle h),
      (intrinsicType h Y : ℝ≥0∞) = sInf (curveExponents h Y hY.isClosed
        (H₀.radius F.cover (F.frames.equations h))) := by
  let := h.charted
  let := h.complex ∞
  intro F Y N
  exact theorem_1_3_2_normal_v7 h hd hred hs hY hk hcY N
    (uedaGrowthAtType_of_anns h hd hred hs hY hcY)

end DivisorNeighborhoods.VersionSeven
