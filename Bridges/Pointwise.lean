module

public import Bridges.TopDegree
public import Bridges.ChartLevi
public import Bridges.UnitAxes

/-!
# The eight top coefficients of the two integrations by parts

Evaluation at a point takes values in the ANNS exterior algebra. The
coefficient reader only needs linearity and the normalization on ωⁿ/n!.
The seven band equations and the mass equation follow separately.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients Forms Transfer MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    {B X : Type} [Ring B] [MeasurableSpace X]
    {D : Calculus B} {I : Integration D} {ν : Measure X} {u ψ : X → ℝ}
    {χ : ℝ → ℝ} {s : ℝ} {v : Volume I ν u} {x : X}
    {b : E ≃ₗ[ℂ] (ι → ℂ)} {a d : Piece E 2}

/-- Coefficients are taken relative to the volume form in a unitary
coframe. No prescribed value on a mixed product occurs here. -/
structure Reading (v : Volume I ν u) (x : X) (b : E ≃ₗ[ℂ] (ι → ℂ)) where
  ev : B →+* Total E
  top : Total E →ₗ[ℂ] ℂ
  normal : top (vol b) = 1
  represents : ∀ t, v.coeff t x = (top (ev t)).re

namespace Reading
variable (r : Reading v x b) {A T W Z : B} {q : Level v ψ χ s}

theorem read (r : Reading v x b) {t : B} {c : ℝ}
    (he : r.ev t = (c : ℂ) • vol b) : v.coeff t x = c := by
  rw [r.represents,he,map_smul,r.normal,smul_eq_mul,mul_one,Complex.ofReal_re]

theorem scalar_mul (r : Reading v x b) {t : B} {c : ℝ}
    (he : r.ev t = put (scalar (c : ℂ))) (w : B) :
    v.coeff (t * w) x = c * v.coeff w x := by
  rw [r.represents,r.represents,map_mul,he,put_scalar,← Algebra.smul_def,
    map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]

theorem trace (hn : 1 ≤ Fintype.card ι) (hT : r.ev T = put d) (hd : Real11 d)
    (hZ : r.ev Z = put (omega b) ^ (Fintype.card ι - 1)) :
    v.coeff (T * Z) x = zFactor ι * ∑ i, thetaEntry d (axis b i) := by
  apply r.read
  rw [map_mul,hT,hZ,trace_top b hn hd]

theorem trace_in (hn : 1 ≤ Fintype.card ι) (hT : r.ev T = put d) (hd : Real11 d)
    (hZ : r.ev Z = put (omega b) ^ (Fintype.card ι - 1)) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    v.coeff (T * Z) x = zFactor ι * ∑ i, thetaEntry d (axis (spectral b hA) i) := by
  apply r.read
  rw [map_mul,hT,hZ]
  have he := trace_top (spectral b hA) hn hd
  rw [omega_spectral,vol_spectral] at he
  exact he

theorem mixed (hn : 2 ≤ Fintype.card ι)
    (hA : r.ev A = put a) (ha : Real11 a) (hT : r.ev T = put d) (hd : Real11 d)
    (hW : r.ev W = put (omega b) ^ (Fintype.card ι - 2)) :
    v.coeff (T * (A * W)) x = wFactor ι * pair (ha.values b)
      (thetaEntry d ∘ axis (spectral b (ha.herm b))) := by
  apply r.read
  rw [map_mul,map_mul,hA,hT,hW,mixed_top b hn ha hd]

theorem square (hn : 2 ≤ Fintype.card ι)
    (hA : r.ev A = put a) (ha : Real11 a)
    (hW : r.ev W = put (omega b) ^ (Fintype.card ι - 2)) :
    v.coeff (A * (A * W)) x = wFactor ι * Trace.wedgeCoefficient (ha.values b) := by
  apply r.read
  rw [map_mul,map_mul,hA,hW,square_top b hn ha]

/-- Read the seven coefficients in any chart containing the point. L
transports tangent vectors from the point chart to that chart. -/
theorem axes (hn : 2 ≤ Fintype.card ι) (ha : Real11 a) (ht : Real11 d)
    (hA : r.ev (D.ddc v.V) = put a) (hT : r.ev (D.ddc q.P) = put d)
    (hW : r.ev q.W = put (omega b) ^ (Fintype.card ι - 2))
    (hZ : r.ev q.Z = put (omega b) ^ (Fintype.card ι - 1))
    {f : E →L[ℝ] ℝ} (hg : r.ev (gradient q) = put (radialForm f))
    {θ : Piece E 2} {g : E →L[ℝ] ℝ} {size : E → ℝ} (L : E → E)
    (hs : ∀ v, lengthSq b v = 1 → size (L v) ≤ 1)
    (he : ∀ v, thetaEntry d v = thetaEntry θ (L v))
    (hf : ∀ v, gradEntry f v = gradEntry g (L v)) :
    Nonempty (UnitAxes q x (ha.values b) θ g size) := by
  let h := axis (spectral b (ha.herm b))
  let t := axis (spectral b (ht.herm b))
  have h₁ : 1 ≤ Fintype.card ι := by omega
  have hθ : thetaEntry d ∘ h = thetaEntry θ ∘ (L ∘ h) := funext fun i => he _
  have hθ' : thetaEntry d ∘ t = thetaEntry θ ∘ (L ∘ t) := funext fun i => he _
  have hh : thetaEntry (radialForm f) ∘ h = gradEntry g ∘ (L ∘ h) := by
    rw [radial_entry]; exact funext fun i => hf _
  have hh' : thetaEntry (radialForm f) ∘ t = gradEntry g ∘ (L ∘ t) := by
    rw [radial_entry]; exact funext fun i => hf _
  have hval : ht.values b = thetaEntry θ ∘ (L ∘ t) :=
    (funext (ht.eigen_line b)).symm.trans hθ'
  refine ⟨⟨L ∘ h, L ∘ t, fun i => hs _ (length_spectral b (ha.herm b) i),
    fun i => hs _ (length_spectral b (ht.herm b) i), ?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact (r.mixed hn hA ha hg (radial_real f) hW).trans (by rw [← hh])
  · apply r.read
    rw [map_mul,hA,hZ,trace_eigen b h₁ ha]
  · exact (r.mixed hn hA ha hT ht hW).trans (by rw [← hθ])
  · exact (r.mixed hn hT ht hg (radial_real f) hW).trans (by rw [← hval,← hh'])
  · exact (r.mixed hn hT ht hT ht hW).trans (by rw [← hval]; simp only [ht.eigen_line,Function.comp_def])
  · apply (r.trace_in h₁ hg (radial_real f) hZ (ht.herm b)).trans
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrFun hh' i
  · apply (r.trace_in h₁ hT ht hZ (ht.herm b)).trans
    congr 1
    exact Finset.sum_congr rfl fun i _ => he _

end Reading
end DivisorNeighborhoods.Kahler
