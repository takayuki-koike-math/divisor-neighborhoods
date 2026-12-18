module

public import Bridges.Intrinsic
public import Bridges.Levi

/-!
# Top exterior identities directly on the tangent space

Write the equalities as equalities of alternating forms on the actual
tangent space with the ANNS Kähler form. The unitary coframe in the
coordinate computation is determined by this form.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior ANNS Set Filter
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {Φ : M → ℝ} {U : Set M} {x : M}
open Coefficients

variable [IsManifold 𝓘(ℂ,E) ∞ M]
open ANNS.ManifoldExteriorDerivative
local notation "T" => TangentSpace 𝓘(ℝ,E)

namespace TangentNorm
scoped instance tangentNorm (x : M) : NormedAddCommGroup (T x) :=
  inferInstanceAs (NormedAddCommGroup E)

scoped instance tangentSpace (x : M) : NormedSpace ℝ (T x) :=
  inferInstanceAs (NormedSpace ℝ E)

end TangentNorm
open scoped TangentNorm

def chartDifferential (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] (x : M) : TangentSpace 𝓘(ℝ,E) x →L[ℝ] E :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x) x

def leviForm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [ChartedSpace E M] (Φ : M → ℝ) (x : M) : Piece (TangentSpace 𝓘(ℝ,E) x) 2 :=
  (levi E Φ x).compContinuousLinearMap (chartDifferential E x)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℝ E] in
theorem restore_section {j : ℕ} (a : Section (E := E) (M := M) j) (x : M) :
    (coordinate (chartAt E x) a (chartAt E x x)).compContinuousLinearMap
      (chartDifferential E x) = a x := by
  let : IsManifold 𝓘(ℝ,E) ∞ M := Gluing.real_manifold E M
  let e := chartAt E x
  have hx := mem_chart_source E x
  have h := (ANNS.ChartTangentMaps.chart_mdifferentiable e
    (IsManifold.chart_mem_maximalAtlas x)).symm_comp_deriv hx
  ext v
  change a (e.symm (e x)) (ANNS.ChartTangentMaps.inverseTangent e (e x) ∘
    chartDifferential E x ∘ v) = a x v
  erw [e.left_inv hx]
  apply congrArg (a x)
  funext i
  exact congrArg (fun L => L (v i)) h

namespace Form
variable (Ω : Form E M)

def frameAt (x : M) := Ω.toBackground.frame (Module.finBasis ℂ E).equivFun x

def eigenvalues (h : SmoothAt E Φ x) := h.real.values (Ω.frameAt x)

def volumeAt (x : M) : Total (T x) :=
  divided (put (Ω.sectionForm x)) (Module.finrank ℂ E)

omit [FiniteDimensional ℂ E] in
theorem restore_omega (x : M) :
    pull (chartDifferential E x) (put (Ω.toBackground.coeff x x)) =
      put (Ω.sectionForm x) := by
  rw [pull_put]
  exact congrArg put (restore_section Ω.sectionForm x)

theorem restore_frame (x : M) :
    pull (chartDifferential E x) (put (omega (Ω.frameAt x))) = put (Ω.sectionForm x) := by
  rw [frameAt,Background.frame_spec,Ω.restore_omega]

theorem restore_volume (x : M) :
    pull (chartDifferential E x) (vol (Ω.frameAt x)) = Ω.volumeAt x := by
  rw [vol,volumeAt,Fintype.card_fin,divided,divided,map_smul,map_pow,Ω.restore_frame]

theorem trace_identity (hn : 1 ≤ Module.finrank ℂ E) (h : SmoothAt E Φ x) :
    put (leviForm E Φ x) * put (Ω.sectionForm x) ^ (Module.finrank ℂ E - 1) =
      (((Module.finrank ℂ E - 1).factorial : ℂ) * ∑ i, (Ω.eigenvalues h i : ℂ)) •
      Ω.volumeAt x := by
  have he := congrArg (pull (chartDifferential E x)) (trace_eigen (Ω.frameAt x)
    (by simpa using hn) h.real)
  rw [map_mul,map_pow,Ω.restore_frame,map_smul,Ω.restore_volume,pull_put,zFactor,
    Fintype.card_fin,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast] at he
  exact he

theorem square_identity (hn : 2 ≤ Module.finrank ℂ E) (h : SmoothAt E Φ x) :
    put (leviForm E Φ x) * (put (leviForm E Φ x) *
      put (Ω.sectionForm x) ^ (Module.finrank ℂ E - 2)) =
      (((Module.finrank ℂ E - 2).factorial : ℂ) *
        (Trace.wedgeCoefficient (Ω.eigenvalues h) : ℂ)) • Ω.volumeAt x := by
  have he := congrArg (pull (chartDifferential E x)) (square_top (Ω.frameAt x)
    (by simpa using hn) h.real)
  rw [map_mul,map_mul,map_pow,Ω.restore_frame,map_smul,Ω.restore_volume,pull_put,wFactor,
    Fintype.card_fin,Complex.ofReal_mul,Complex.ofReal_natCast] at he
  exact he

/-- The second form is read on the unit eigenvectors of the first one.
There is no simultaneous diagonalization assumption. -/
theorem mixed_identity {Ψ : M → ℝ} (hn : 2 ≤ Module.finrank ℂ E)
    (h : SmoothAt E Φ x) (g : SmoothAt E Ψ x) :
    put (leviForm E Ψ x) * (put (leviForm E Φ x) *
      put (Ω.sectionForm x) ^ (Module.finrank ℂ E - 2)) =
      (((Module.finrank ℂ E - 2).factorial : ℂ) *
        (pair (Ω.eigenvalues h) (thetaEntry (levi E Ψ x) ∘
          axis (spectral (Ω.frameAt x) (h.real.herm (Ω.frameAt x)))) : ℂ)) • Ω.volumeAt x := by
  have he := congrArg (pull (chartDifferential E x)) (mixed_top (Ω.frameAt x)
    (by simpa using hn) h.real g.real)
  rw [map_mul,map_mul,map_pow,Ω.restore_frame,map_smul,Ω.restore_volume,pull_put,pull_put,
    wFactor,Fintype.card_fin,Complex.ofReal_mul,Complex.ofReal_natCast] at he
  exact he

theorem volumeAt_ne_zero (x : M) : Ω.volumeAt x ≠ 0 := by
  let : IsManifold 𝓘(ℝ,E) ∞ M := Gluing.real_manifold E M
  let L := (ANNS.ChartTangentMaps.chart_mdifferentiable (chartAt E x)
    (IsManifold.chart_mem_maximalAtlas x)).mfderiv (mem_chart_source E x)
  have hp := pull_injective (chartDifferential E x) L.symm.toContinuousLinearMap
    (by ext v; exact L.apply_symm_apply v)
  rw [← Ω.restore_volume]
  intro he
  obtain ⟨a,s,ha,hs⟩ := volume_witness (Ω.frameAt x)
  rw [ha] at he
  have hz : put a = 0 := hp (he.trans (map_zero _).symm)
  have h0 : a = 0 := put_injective (hz.trans (map_zero _).symm)
  simp [h0] at hs

theorem eigen_rank (h : SmoothAt E Φ x) :
    Growth.leviRank (Ω.eigenvalues h) = complexRank E Φ x :=
  (h.real.rank (Ω.frameAt x)).trans (h.rank_in_basis (Ω.frameAt x))

/-- In all complex dimensions at least two, the square detects whether
a semipositive Levi form has rank at most one. -/
theorem square_zero_iff (hn : 2 ≤ Module.finrank ℂ E) (h : SmoothAt E Φ x)
    (hp : ∀ v, 0 ≤ thetaEntry (levi E Φ x) v) :
    put (leviForm E Φ x) * (put (leviForm E Φ x) *
      put (Ω.sectionForm x) ^ (Module.finrank ℂ E - 2)) = 0 ↔
      complexRank E Φ x ≤ 1 := by
  rw [Ω.square_identity hn h,smul_eq_zero,or_iff_left (Ω.volumeAt_ne_zero x),
    mul_eq_zero,or_iff_right (by exact_mod_cast Nat.factorial_ne_zero _),
    Complex.ofReal_eq_zero,← Ω.eigen_rank h]
  constructor
  · intro hz
    by_contra! hr
    exact (Growth.wedge_pos (h.real.values_nonneg (Ω.frameAt x) hp) hr).ne' hz
  · intro hr
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split
    · rfl
    · rename_i hij
      by_contra he
      obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp he
      exact hr.not_gt (Finset.one_lt_card.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
         j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,hij⟩)

end Form
end DivisorNeighborhoods.Kahler
