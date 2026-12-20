module

public import Bridges.TraceLaplacianProofV7

/-!
# The scalar energy on a closed coordinate ball in Lemma 2.1

Use the positive definite matrix of the divergence formula. Compactness
on the unit sphere of covectors makes its lower bound uniform on the ball.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Poincare
open Set Filter Kahler Exterior MeasureTheory
open ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff InnerProductSpace NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000

local notation "Box" => ANNS.BoxFormStokes.Model
open MetricFrame Divergence

variable {r : ℕ}
local notation "Dual" => Box r →L[ℝ] ℝ
local notation "e" => Pi.basisFun ℝ (Fin (r+1))

def quadratic (A : Fin (r+1) → Fin (r+1) → Box r → ℝ) (z : Box r) (w : Dual) : ℝ :=
  ∑ i, w (e i) * ∑ j, A i j z * w (e j)

theorem lower_bound {K : Set (Box r)} (hK : IsCompact K)
    (A : Fin (r+1) → Fin (r+1) → Box r → ℝ)
    (hs : ∀ i j, ContinuousOn (A i j) K)
    (hp : ∀ z ∈ K, (Matrix.of fun i j => A i j z).PosDef) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ∀ w : Dual, ‖w‖ ^ 2 ≤ B * quadratic A z w := by
  let S := K ×ˢ Metric.sphere (0 : Dual) 1
  let Q : Box r × (Dual) → ℝ := fun p => quadratic A p.1 p.2
  have hc : ContinuousOn Q S := by
    unfold Q quadratic
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.mul (by fun_prop)
    apply continuousOn_finsetSum
    intro j _
    exact ((hs i j).comp (continuousOn_fst (s := S)) (fun _ h => h.1)).mul (by fun_prop)
  have pos (p) (h : p ∈ S) : 0 < Q p := by
    have hn : p.2 ≠ 0 := by
      have hh := h.2
      intro he
      simp [he] at hh
    have hx : (fun i => p.2 (e i)) ≠ 0 := by
      intro hzero
      apply hn
      ext x
      rw [← (e).sum_repr x,map_sum]
      simp only [map_smul,show ∀ i, p.2 (e i) = 0 from fun i => congrFun hzero i,
        smul_zero,Finset.sum_const_zero,zero_apply]
    simpa [Q,quadratic,Matrix.mulVec,dotProduct,star_trivial] using
      (hp _ h.1).dotProduct_mulVec_pos hx
  obtain ⟨δ,hδ,hl⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ S, δ ≤ Q p := by
    by_cases h : S.Nonempty
    · obtain ⟨p,hp',hm⟩ := (hK.prod (isCompact_sphere _ _)).exists_isMinOn h hc
      exact ⟨Q p,pos p hp',fun _ h => hm h⟩
    exact ⟨1,one_pos,fun p hp' => (h ⟨p,hp'⟩).elim⟩
  refine ⟨δ⁻¹,by positivity,fun z hz w => ?_⟩
  by_cases hw : w = 0
  · simp [hw,quadratic]
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h := hl (z,‖w‖⁻¹ • w) ⟨hz,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_mul_cancel₀ hw'.ne'⟩
  have he : Q (z,‖w‖⁻¹ • w) = (‖w‖ ^ 2)⁻¹ * quadratic A z w := by
    simp only [Q,quadratic,smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,le_inv_mul_iff₀ (by positivity),mul_comm] at h
  exact (le_inv_mul_iff₀ hδ).mpr h

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    (N : Kahler.Domain (H n) c (id : X → X))
    {k : Kahler.Background (H n) X} (l : I)

def energySq (k : Background (H n) X) (u : smoothTests (H n) X) (x : X) : ℝ :=
  ‖gradientField (initial k) u x‖ ^ 2

theorem chart_energy (u : smoothTests (H n) X) {z : Box r} (hz : z ∈ (c l).target) :
    quadratic (matrix N k l) z (fderiv ℝ (u.val ∘ (c l).symm) z) =
      weight (c := c) k l z * energySq k u ((c l).symm z) := by
  let g := gradientField (initial k) u ((c l).symm z)
  have h := congrArg (fun w => weight (c := c) k l z * ⟪w,g⟫_ℝ) (gradient_expand N k l u hz)
  change weight (c := c) k l z * ⟪g,g⟫_ℝ = _ at h
  rw [real_inner_self_eq_norm_sq,sum_inner,Finset.mul_sum] at h
  refine Eq.trans ?_ h.symm
  unfold quadratic
  apply Finset.sum_congr rfl
  intro i _
  erw [row N k l i u hz,real_inner_smul_left]
  rw [mul_left_comm]
  rfl

variable [IsManifold 𝓘(ℂ,H n) ∞ X] [ChartedSpace (Box r) X] [IsManifold 𝓘(ℝ,Box r) ∞ X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] (C : OrientedCover c)
    (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1) (hv : N.HasVolume C k μ)

local notation "modelX" => (N.model (b := LinearEquiv.refl ℂ (H n)) C continuous_id hk hd hv)
include hk hd hv in
theorem derivative_bound (hn : 1 ≤ n) {K : Set (Box r)} (hK : IsCompact K)
    (ht : K ⊆ (c l).target) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : smoothTests (H n) X, ∀ z ∈ K,
      ‖fderiv ℝ (u.val ∘ (c l).symm) z‖ ^ 2 ≤ B *
        (weight (c := c) k l z * energySq k u ((c l).symm z)) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have hp (z) (hz : z ∈ K) : 0 < weight (c := c) k l z := by
    have hh := N.volume_pos C (by simpa [H] using hd) continuous_id hk hv l z (ht hz)
    rwa [show Module.finrank ℂ (H n) = n by simp [H]] at hh
  obtain ⟨B,hB,h⟩ := lower_bound hK (matrix N k l)
    (fun i j => (matrix_smooth N l C hk hd hv hn i j).continuousOn.mono ht)
    (fun z hz => matrix_positive N k l (ht hz) (hp z hz))
  exact ⟨B,hB,fun u z hz => (h z hz _).trans_eq
    (congrArg (B * ·) (chart_energy N l u (k := k) (ht hz)))⟩

end DivisorNeighborhoods.Trace.Poincare
