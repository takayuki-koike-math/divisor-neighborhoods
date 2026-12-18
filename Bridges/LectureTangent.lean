module

public import Bridges.LectureLevi
public import Bridges.LevelSlice
public import ANNS.ChapterIII.LeviFlat

/-!
# The defining equation of a regular level in ANNS III.1

The vanishing proved by the boundary integral is stronger than vanishing
on pairs of complex tangents. The second vector can be arbitrary.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Hypersurface Defining
open Kahler Coefficients Filter Complex Set
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {n : ℕ} {f : H n → ℝ} {z : H n} {X : Type} [TopologicalSpace X]
    [ChartedSpace (H n) X] {Φ : X → ℝ} {U : Set X} {x : X} {s : ℝ}

theorem ddc_sub_const (f : H n → ℝ) (s : ℝ) :
    Connection.ddc (fun z => f z - s) = Connection.ddc f := by
  have he : Connection.dcUnnormalized (fun z => f z - s) = Connection.dcUnnormalized f := by
    funext y
    rw [Connection.dcUnnormalized,fderiv_sub_const]
    rfl
  funext z
  rw [Connection.ddc,Connection.iTheta,he]
  rfl

def equation (n : ℕ) [ChartedSpace (H n) X] (Φ : X → ℝ) (s : ℝ) (x : X) : H n → ℝ :=
  fun y => localFn (H n) Φ x y - s

theorem equation_smooth (hf : SmoothAt (H n) Φ x) (s : ℝ) :
    ContDiffAt ℝ 2 (equation n Φ s x) (chartAt (H n) x x) :=
  hf.two.sub contDiffAt_const

theorem tangent_equation_iff (hf : SmoothAt (H n) Φ x) (s : ℝ) (v : H n) :
    v ∈ tangent (equation n Φ s x) (chartAt (H n) x x) ↔
      Kahler.ComplexTangent (diff (H n) Φ x) v := by
  rw [formula_102 ((equation_smooth hf s).differentiableAt (by simp))]
  unfold equation
  rw [fderiv_sub_const]
  rfl

theorem equation_pair (hf : SmoothAt (H n) Φ x) (s : ℝ) (v w : H n) :
    Hypersurface.form (equation n Φ s x) (chartAt (H n) x x) v w =
      (Real.pi : ℂ) * Real11.polar (levi (H n) Φ x) v w := by
  rw [levi_pair (equation_smooth hf s)]
  unfold equation
  rw [ddc_sub_const]
  rfl

theorem annihilates_iff (hf : SmoothAt (H n) Φ x) (s : ℝ) :
    TangentialZero (H n) Φ x ↔
      ∀ v ∈ tangent (equation n Φ s x) (chartAt (H n) x x),
        ∀ w, Hypersurface.form (equation n Φ s x) (chartAt (H n) x x) v w = 0 := by
  constructor
  · intro h v hv w
    have he := h v ((tangent_equation_iff hf s v).mp hv)
    rw [equation_pair hf,Real11.polar,he,he,mul_zero,sub_zero,mul_zero]
  · intro h v hv w
    have he := h v ((tangent_equation_iff hf s v).mpr hv) w
    rw [equation_pair hf,mul_eq_zero,or_iff_right (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      Real11.polar] at he
    have hr := congrArg Complex.im he
    rw [Complex.sub_im,hf.real.real,Complex.I_mul_im,Complex.zero_im,zero_sub,neg_eq_zero] at hr
    exact Complex.ext hr (hf.real.real _ _)

theorem flatAt_equation (hf : SmoothAt (H n) Φ x) (h : TangentialZero (H n) Φ x)
    (s : ℝ) : FlatAt (equation n Φ s x) (chartAt (H n) x x) :=
  fun u hu v _ => (annihilates_iff hf s).mp h u hu v

variable [IsManifold 𝓘(ℂ,H n) ∞ X]

/-- The equation supplied to the ANNS definition holds on an open
neighborhood and has nonzero differential. -/
theorem defines_at_center (ho : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ U)
    (hr : RegularValue (H n) Φ U s) (hx : x ∈ levelSet Φ U s) :
    Defines ((chartAt (H n) x).target ∩ (chartAt (H n) x).symm ⁻¹' levelSet Φ U s)
      ⊤ (equation n Φ s x) (chartAt (H n) x x) := by
  let : IsManifold 𝓘(ℝ,H n) ∞ X := Gluing.real_manifold (H n) X
  let c := chartAt (H n) x
  let T := c.target ∩ c.symm ⁻¹' U
  have hxt := c.map_source (mem_chart_source (H n) x)
  have ht : IsOpen T := c.continuousOn_symm.isOpen_inter_preimage c.open_target ho
  have hx' : c.symm (c x) ∈ levelSet Φ U s := by
    rw [c.left_inv (mem_chart_source (H n) x)]
    exact hx
  have hmem : c x ∈ T := ⟨hxt,hx'.1⟩
  have hsm : ContDiffOn ℝ ∞ (localFn (H n) Φ x) T := by
    have he : ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ,H n) ∞ c.symm c.target := contMDiffOn_chart_symm
    exact (hs.comp (he.mono inter_subset_left) inter_subset_right).contDiffOn
  refine ⟨⟨hxt,hx'⟩,?_,?_,?_⟩
  · filter_upwards [ht.eventually_mem hmem] with y hy
    exact (hsm.contDiffAt (ht.mem_nhds hy)).sub contDiffAt_const
  · filter_upwards [ht.eventually_mem hmem] with y hy
    change y ∈ c.target ∧ (c.symm y ∈ U ∧ Φ (c.symm y) = s) ↔ Φ (c.symm y) - s = 0
    rw [and_iff_right hy.1,and_iff_right (show c.symm y ∈ U from hy.2),sub_eq_zero]
  · unfold equation
    rw [fderiv_sub_const]
    exact hr x hx

end DivisorNeighborhoods.Lecture
