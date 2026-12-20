module
public import Bridges.TraceGTWeakV7

/-!
# Dilations in the normal variable

Pull back the positive side by multiplying the normal coordinate by
a negative factor. The inverse map acts on tests. The change of
variables contributes the reciprocal of the dilation factor.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Kahler
open ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff NNReal ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model

open Divergence _root_.Metric
open scoped InnerProductSpace
variable {r : ℕ} {i j : Fin (r+1)} {b : ℝ} {f φ : Box r → ℝ}
def side (i : Fin (r+1)) := {z : Box r | 0 < z i}
local notation "U" => (side i)
local notation "basis" => Pi.basisFun ℝ (Fin (r+1))


def mirror (i : Fin (r+1)) (b : ℝ) : Box r →L[ℝ] Box r :=
  LinearMap.toContinuousLinearMap
    (Matrix.diagonal (fun j => if j = i then -b else (1 : ℝ))).toLin'

theorem mirror_apply (i : Fin (r+1)) (b : ℝ) (x : Box r) (j : Fin (r+1)) :
    mirror i b x j = (if j = i then -b else 1) * x j :=
  Matrix.mulVec_diagonal _ x j

theorem mirror_inverse (i : Fin (r+1)) (hb : 0 < b) (x : Box r) :
    mirror i b⁻¹ (mirror i b x) = x := by
  ext j
  rw [mirror_apply,mirror_apply]
  split <;> simp [hb.ne']

theorem mirror_face (b : ℝ) {z : Box r} (hz : z i = 0) :
    mirror i b⁻¹ z = z := by
  ext j
  rw [mirror_apply]
  by_cases h : j = i
  · subst j; simp [hz]
  simp [h]

theorem mirror_compact (i : Fin (r+1)) (hb : 0 < b) (hc : HasCompactSupport φ) :
    HasCompactSupport (φ ∘ mirror i b⁻¹) := by
  apply HasCompactSupport.intro' (hc.image (mirror i b).continuous)
  · exact (hc.image (mirror i b).continuous).isClosed
  intro z hz
  change φ (mirror i b⁻¹ z) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro h
  apply hz
  exact ⟨_,h,by simpa using mirror_inverse i (inv_pos.mpr hb) z⟩

theorem mirror_partial (i j : Fin (r+1)) (b : ℝ) (hφ : ContDiff ℝ ∞ φ) (z : Box r) :
    partialR j (φ ∘ mirror i b⁻¹) z =
      (if j = i then -b⁻¹ else 1) * partialR j φ (mirror i b⁻¹ z) := by
  have h : mirror i b⁻¹ (basis j) = (if j = i then -b⁻¹ else 1) • (basis j) := by
    ext k
    rw [mirror_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hk : k = j
    · subst k; rfl
    simp [Pi.basisFun_apply,hk]
  rw [partialR,partialR,fderiv_comp _ (hφ.differentiable (by simp) _) (mirror i b⁻¹).differentiableAt,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,h,map_smul,smul_eq_mul]

theorem mirror_map (i : Fin (r+1)) (hb : 0 < b) :
    Measure.map (mirror i b) volume = ENNReal.ofReal b⁻¹ • volume := by
  have hd : LinearMap.det (mirror i b).toLinearMap = -b := by
    unfold mirror
    change LinearMap.det (Matrix.diagonal (fun j => if j = i then -b else (1:ℝ))).toLin' = _
    rw [LinearMap.det_toLin',Matrix.det_diagonal]
    simp
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (show LinearMap.det (mirror i b).toLinearMap ≠ 0 by rw [hd]; exact neg_ne_zero.mpr hb.ne')
  rw [hd,abs_inv,abs_neg,abs_of_pos hb] at h
  exact h

def reflected (i : Fin (r+1)) (b : ℝ) (f : Box r → ℝ) := (side i).indicator f ∘ mirror i b

theorem reflected_mem (i : Fin (r+1)) (hb : 0 < b) (hf : MemLp f 2 volume) :
    MemLp (reflected i b f) 2 volume := by
  refine MemLp.comp_of_map ?_ (mirror i b).continuous.aemeasurable
  rw [mirror_map i hb]
  have hu : MeasurableSet (side i) := (isOpen_lt continuous_const (continuous_apply i)).measurableSet
  exact (hf.indicator hu.nullMeasurableSet).smul_measure
    ENNReal.ofReal_ne_top

theorem mirror_integral (i : Fin (r+1)) (hb : 0 < b) {F : Box r → ℝ}
    (hF : Integrable F volume) : (∫ z, F (mirror i b z)) = b⁻¹ * ∫ z, F z := by
  have h : AEStronglyMeasurable F (Measure.map (mirror i b) volume) := by
    rw [mirror_map i hb]
    exact (hF.smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable
  rw [← integral_map (mirror i b).continuous.aemeasurable h,mirror_map i hb,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hb.le),smul_eq_mul]

theorem reflected_pair (hb : 0 < b) (hf : MemLp f 2 volume) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    (∫ z, reflected i b f z * φ z) = b⁻¹ * ∫ z in U, f z * φ (mirror i b⁻¹ z) := by
  have hm : MemLp (φ ∘ mirror i b⁻¹) 2 volume :=
    (hφ.continuous.comp (mirror i b⁻¹).continuous).memLp_of_hasCompactSupport
      (mirror_compact i hb hc)
  have hu : MeasurableSet (side i) := (isOpen_lt continuous_const (continuous_apply i)).measurableSet
  have he := mirror_integral i hb ((hf.indicator hu.nullMeasurableSet).integrable_mul hm)
  simp only [Pi.mul_apply,Function.comp_apply,mirror_inverse i hb] at he
  rw [← integral_indicator hu]
  refine he.trans (congrArg (fun t : ℝ => b⁻¹ * t) (integral_congr_ae (Eventually.of_forall fun z => ?_)))
  by_cases hz : z ∈ side i <;> simp [hz]

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
