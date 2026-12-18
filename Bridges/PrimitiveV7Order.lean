module

public import Bridges.PrimitiveV7Patch

/-!
# The full divisor ideal in the local expression for η

The witness for the quotient is smooth and of type (0,1) throughout a
neighborhood. A change to an arbitrary original defining equation need
not respect the chosen adapted covering.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Primitive
open Filter Set Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000


open ANNS ManifoldExteriorDerivative Connection Curvature

variable {M E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {q : ℕ} {y : M} {η : Section (E := E) (M := M) 1}

def Anti (β : OneForm E) : Prop := ∀ v, β (J E ∘ v) = -Complex.I * β v

/-- Membership in the local principal ideal times the smooth (0,1)-forms. -/
def DivisibleAt (w : M → ℂ) (q : ℕ) (η : Section (E := E) (M := M) 1) (y : M) : Prop :=
  let c := chartAt E y
  ∃ β : E → OneForm E, (∀ᶠ z in 𝓝 (c y), ContDiffAt ℝ ∞ β z ∧ Anti (β z)) ∧
    coordinate c η =ᶠ[𝓝 (c y)] ((w ∘ c.symm) ^ q) • β

variable {w g : M → ℂ}

theorem DivisibleAt.of_factor {a f : E → ℂ} (hw : AnalyticAt ℂ (w ∘ (chartAt E y).symm)
      (chartAt E y y)) (ha : ∀ᶠ z in 𝓝 (chartAt E y y), ContDiffAt ℝ ∞ a z)
    (he : ∀ᶠ z in 𝓝 (chartAt E y y), f z = w ((chartAt E y).symm z) ^ q * a z)
    (hf : coordinate (chartAt E y) η =ᶠ[𝓝 (chartAt E y y)] eta f) :
    DivisibleAt w q η y := by
  let c := chartAt E y
  refine ⟨eta a,?_,hf.trans (eta_factor (q := q) hw
    (ha.self_of_nhds.of_le (by simp)) he).1⟩
  filter_upwards [ha] with z hz
  exact ⟨(smooth_eta hz).1,eta_J a z⟩

theorem DivisibleAt.change {b : E → ℂ} (h : DivisibleAt w q η y)
    (hb : AnalyticAt ℂ b (chartAt E y y)) (he : ∀ᶠ z in 𝓝 (chartAt E y y),
      w ((chartAt E y).symm z) = g ((chartAt E y).symm z) * b z) :
    DivisibleAt g q η y := by
  obtain ⟨β,hβ,hh⟩ := h
  let c := chartAt E y
  refine ⟨b ^ q • β,?_,?_⟩
  · filter_upwards [hβ,(hb.pow q).eventually_analyticAt] with z hz hzb
    refine ⟨hzb.restrictScalars.contDiffAt.smul hz.1,?_⟩
    intro v
    change b z ^ q * β z (J E ∘ v) = -Complex.I * (b z ^ q * β z v)
    rw [hz.2,mul_left_comm]
  · filter_upwards [hh,he] with z hz hez
    rw [hz]
    change (w (c.symm z)) ^ q • β z = (g (c.symm z)) ^ q • (b z ^ q • β z)
    rw [hez,mul_pow,mul_smul]

theorem DivisibleAt.type_near (h : DivisibleAt w q η y) :
    ∀ᶠ z in 𝓝 (chartAt E y y), Anti (coordinate (chartAt E y) η z) := by
  obtain ⟨β,hβ,hh⟩ := h
  filter_upwards [hβ,hh] with z hz he
  rw [he]
  intro v
  let r := w ((chartAt E y).symm z) ^ q
  change r * β z (J E ∘ v) = -Complex.I * (r * β z v)
  rw [hz.2,mul_left_comm]

theorem DivisibleAt.zero (h : DivisibleAt w q η y) (hq : 0 < q) (hw : w y = 0) :
    coordinate (chartAt E y) η (chartAt E y y) = 0 := by
  obtain ⟨β,_,hh⟩ := h
  let c := chartAt E y
  rw [hh.self_of_nhds]
  apply ContinuousAlternatingMap.ext
  intro v
  change w (c.symm (c y)) ^ q * β (c y) v = 0
  rw [c.left_inv (mem_chart_source E y),hw,zero_pow hq.ne',zero_mul]

end DivisorNeighborhoods.Primitive
