module

public import Bridges.TraceFluxV7
public import Bridges.TraceOpenOperatorV7
public import Bridges.TraceTestMetricV7

/-!
# The divergence formula of Lemma 2.1

For the scalar test v read dᶜv ∧ ω^(n−1) in the real atlas. The ith
flux is the weighted pairing of dxᵢ with dv. Its exterior derivative
gives the Laplacian by (2.1), with the same factor 4π/(n−1)! throughout.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Divergence
open Set Filter Kahler Exterior MeasureTheory
open ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000

local notation "Box" => ANNS.BoxFormStokes.Model
open MetricFrame

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    (N : Kahler.Domain (H n) c (id : X → X))
    {k : Kahler.Background (H n) X} (l : I)
variable [IsManifold 𝓘(ℂ,H n) ∞ X] [ChartedSpace (Box r) X] [IsManifold 𝓘(ℝ,Box r) ∞ X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] (C : OrientedCover c)
    (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1) (hv : N.HasVolume C k μ)

local notation "modelX" => (N.model (b := LinearEquiv.refl ℂ (H n)) C continuous_id hk hd hv)
local notation "factor" => (4 * Real.pi / Nat.factorial (n-1))

def primitive (v : smoothTests (H n) X) : (modelX).B :=
  (modelX).D.dc ((modelX).lift v.val) * (modelX).Ω ^ (n-1)

def field (v : smoothTests (H n) X) (x : X) : Total (H n) :=
  (modelX).ev x (primitive N C hk hd hv v)

local notation "A" => field N C hk hd hv

theorem derivative (v : smoothTests (H n) X) :
    (N.frames C).Derivative c (A v)
      (fun x => (modelX).ev x ((modelX).D.ddc ((modelX).lift v.val) * (modelX).Ω ^ (n-1))) := by
  let m := modelX
  have he : m.D.d (primitive N C hk hd hv v) = m.D.ddc (m.lift v.val) * m.Ω ^ (n-1) := by
    change m.D.d (m.D.dc (m.lift v.val) * m.Ω ^ (n-1)) = _
    rw [m.D.d_mul,m.d_omega_power,mul_zero,add_zero]
    rfl
  rw [← he]
  exact ((N.frames C).pair C).d_spec (primitive N C hk hd hv v)

/-- Pair the primitive with the differential of a cutoff coordinate.
The sign is fixed by the ordered real frame in ANNS. -/
theorem flux_gradient (hn : 1 ≤ n) (i : Fin (r+1)) (v : smoothTests (H n) X)
    {y : Box r} (hy : y ∈ (c l).target) :
    weight (c := c) k l y * ⟪dual (chartAxes N k l hy) i,
        gradientField (initial k) v ((c l).symm y)⟫_ℝ =
      factor * flux N l C (A v) i y := by
  obtain ⟨u,hu⟩ := coordinate_test N l i hy
  have hreg : Regular (H n) (id : X → X) u.val := fun z => Coordinates.smooth_pull (u.val.contMDiff z)
  rw [← coordinate_gradient N k l i u hy hu,energy modelX hn u v,flux_pair N k l C hd _ i u hy hu]
  rw [Kahler.Model.coeff,map_mul,(modelX).d hreg,mul_left_comm]
  rfl

include hk hd hv in
/-- Each matrix entry is locally a signed coefficient of a smooth form.
This argument does not differentiate the pointwise unitary frames. -/
theorem matrix_smooth (hn : 1 ≤ n) (i j : Fin (r+1)) :
    ContDiffOn ℝ ∞ (matrix N k l i j) (c l).target := by
  intro y hy
  obtain ⟨u,hu⟩ := coordinate_test N l j hy
  have hs : ContDiffAt ℝ ∞ (fun z => factor * flux N l C (A u) i z) y :=
    contDiffAt_const.mul ((flux_smooth N l C (derivative N C hk hd hv u) i).contDiffAt
      ((c l).open_target.mem_nhds hy))
  apply ContDiffAt.contDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [hu.eventuallyEq_nhds,(c l).open_target.eventually_mem hy] with z hz hz'
  rw [matrix_eq N k l _ _ hz',← flux_gradient N l C hk hd hv hn i u hz',
    coordinate_gradient N k l j u hz' hz]

theorem laplacian_eq (hn : 1 ≤ n) (v : smoothTests (H n) X) {y : Box r} (hy : y ∈ (c l).target) :
    realOp (matrix N k l) (v.val ∘ (c l).symm) y =
      weight (c := c) k l y * laplacian modelX v ((c l).symm y) := by
  let f := v.val ∘ (c l).symm
  have h := derivative N C hk hd hv v
  have he (i : Fin (r+1)) :
      (fun z => ∑ j, matrix N k l i j z * partialR j f z) =ᶠ[𝓝 y]
        fun z => factor * flux N l C (A v) i z := by
    filter_upwards [(c l).open_target.eventually_mem hy] with z hz
    exact (row N k l i v hz).trans (flux_gradient N l C hk hd hv hn i v hz)
  refine Eq.trans (b := factor * ∑ i, partialR i (flux N l C (A v) i) y) ?_ ?_
  · rw [realOp,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs := ((flux_smooth N l C h i).contDiffAt
      ((c l).open_target.mem_nhds hy)).differentiableAt (by simp)
    unfold partialR
    erw [(he i).fderiv_eq,(hs.hasFDerivAt.const_mul factor).fderiv]
    rfl
  · rw [flux_divergence N k l C hd h hy,laplacian,mul_left_comm]
    rfl

include hk hd hv in
/-- Equation (2.1) in the real integration chart, after dividing out
the positive Kähler density. -/
theorem laplacian_trace (hn : 1 ≤ n) (v : smoothTests (H n) X) {y : Box r} (hy : y ∈ (c l).target) :
    realOp (matrix N k l) (v.val ∘ (c l).symm) y / weight (c := c) k l y =
      (4 * Real.pi) * curvatureTrace k (levi (H n) v.val) ((c l).symm y) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have hp : 0 < weight (c := c) k l y := by
    have hh := N.volume_pos C (by simpa [H] using hd) continuous_id hk hv l y hy
    rwa [show Module.finrank ℂ (H n) = n by simp [H]] at hh
  rw [laplacian_eq N l C hk hd hv hn v hy,mul_comm,mul_div_cancel_right₀ _ hp.ne']
  exact Tensor.laplace_coefficient modelX hn v.val.contMDiff _

/-- Supply the last local coordinate input to ANNS interior regularity. -/
theorem coordinate_divergence (hn : 1 ≤ n) (Ω : TopologicalSpace.Opens X) :
    OnOpen.CoordinateDivergence modelX Ω := by
  intro x
  obtain ⟨j,hj⟩ := C.covers x.val
  have hpos : 0 < weight (c := c) k j (c j x.val) := by
    have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
    have hh := N.volume_pos C (by simpa [H] using hd) continuous_id hk hv j _ ((c j).map_source hj)
    rwa [show Module.finrank ℂ (H n) = n by simp [H]] at hh
  refine ⟨j,hj,matrix N k j,?_,matrix_positive N k j ((c j).map_source hj) hpos,?_⟩
  · intro i p
    exact (matrix_smooth N j C hk hd hv hn i p).mono
      ((c j).subtypeRestr_target_subset (show Nonempty Ω from ⟨x⟩))
  · exact fun v _ hz => laplacian_eq N j C hk hd hv hn v hz.1

end DivisorNeighborhoods.Trace.Divergence
