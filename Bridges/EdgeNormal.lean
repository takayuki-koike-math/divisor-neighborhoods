module

public import Bridges.EdgeOverPicard

/-!
# Proportionality to du ∧ dᶜu at a regular point

If a semipositive real (1,1) form vanishes on the complex tangent
hyperplane, including mixed evaluations, it is a nonnegative scalar
multiple of the radial form. The argument is fiberwise.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients Complex Filter Set
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {g : E →L[ℝ] ℝ} {u : E}

/-- A vector modulo the complex tangent space has a representative
in the real plane spanned by u and Ju. -/
theorem split_tangent (hu : g u ≠ 0) (v : E) :
    ∃ a b : ℝ, ComplexTangent g (v - (a • u + b • I • u)) := by
  let d := g u ^ 2 + g (I • u) ^ 2
  have hd : d ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)).ne'
  refine ⟨(g v * g u + g (I • v) * g (I • u)) / d,
    (g v * g (I • u) - g (I • v) * g u) / d,?_,?_⟩
  · simp only [map_sub,map_add,map_smul,smul_eq_mul]
    field_simp
    unfold d
    ring
  · rw [smul_sub,smul_add,smul_comm I,smul_comm I _ (I • u),smul_smul,I_mul_I,neg_one_smul]
    simp only [map_sub,map_add,map_smul,map_neg,smul_eq_mul]
    field_simp
    unfold d
    ring

theorem determine_by_normal (t : Piece E 2) (hu : g u ≠ 0)
    (ht : ∀ v, ComplexTangent g v → ∀ w, t ![v,w] = 0)
    (hn : t ![u,I • u] = 0) : t = 0 := by
  have hf (v w : E) : t ![v,w] = 0 → t ![w,v] = 0 := by
    intro h
    rw [flip t v w,h,neg_zero]
  have hself (v : E) : t ![v,v] = 0 :=
    t.toAlternatingMap.map_eq_zero_of_eq ![v,v] (show ![v,v] 0 = ![v,v] 1 from rfl)
      (by decide : (0 : Fin 2) ≠ 1)
  have h (w : E) (h₁ : t ![u,w] = 0) (h₂ : t ![I • u,w] = 0) (v : E) : t ![v,w] = 0 := by
    obtain ⟨a,b,hv⟩ := split_tangent hu v
    have he := ht _ hv w
    rwa [sub_eq_add_neg,add_left,neg_left,add_left,real_left,real_left,h₁,h₂,
      mul_zero,mul_zero,zero_add,neg_zero,add_zero] at he
  ext v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  exact h _ (hf _ _ (h u (hself u) (hf _ _ hn) _))
    (hf _ _ (h (I • u) hn (hself _) _)) _


variable [FiniteDimensional ℝ E] {t : Piece E 2}

theorem radial_tangent {v : E} (hv : ComplexTangent g v) (w : E) :
    radialForm g ![v,w] = 0 := by rw [radial_apply,hv.1,hv.2]; simp

theorem Real11.normal_multiple (ht : Real11 t)
    (hp : ∀ v, 0 ≤ thetaEntry t v) (hg : g ≠ 0)
    (hz : ∀ v, ComplexTangent g v → ∀ w, t ![v,w] = 0) :
    ∃! r : ℝ, 0 ≤ r ∧ t = (r : ℂ) • radialForm g := by
  obtain ⟨u,hu⟩ : ∃ u, g u ≠ 0 := by
    by_contra! he
    exact hg (ContinuousLinearMap.ext he)
  have hd : 0 < thetaEntry (radialForm g) u := by
    rw [radial_entry,gradEntry]
    exact div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)) (by positivity)
  let r := thetaEntry t u / thetaEntry (radialForm g) u
  have hreal (a : Piece E 2) (ha : Real11 a) :
      (thetaEntry a u : ℂ) = a ![u,I • u] :=
    Complex.ext rfl (ha.real _ _).symm
  have he : t ![u,I • u] = (r : ℂ) * radialForm g ![u,I • u] := by
    rw [← hreal t ht,← hreal _ (radial_real g),← ofReal_mul]
    exact congrArg ofReal (div_mul_cancel₀ (thetaEntry t u) hd.ne').symm
  refine ⟨r,⟨div_nonneg (hp _) hd.le,?_⟩,?_⟩
  · apply sub_eq_zero.mp
    apply determine_by_normal _ hu
    · intro v hv w
      simp [hz v hv w,radial_tangent hv w]
    · simp [he]
  rintro r' ⟨_,he'⟩
  have hn : radialForm g ![u,I • u] ≠ 0 := (hreal _ (radial_real g)) ▸ ofReal_ne_zero.mpr hd.ne'
  rw [he'] at he
  exact ofReal_injective (mul_right_cancel₀ hn he)

/-- Intrinsic statement on the real tangent space. -/
theorem regularFlat_iff {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    {Φ : M → ℝ} {x : M} (hf : SmoothAt E Φ x)
    (hp : ∀ v, 0 ≤ thetaEntry (levi E Φ x) v) :
    RegularFlat E Φ x ↔ diff E Φ x ≠ 0 →
      ∃! r : ℝ, 0 ≤ r ∧ levi E Φ x = (r : ℂ) • radialForm (diff E Φ x) := by
  constructor
  · exact fun ht hg => hf.real.normal_multiple hp hg (ht hg)
  intro he hg v hv w
  obtain ⟨r,⟨_,hr⟩,_⟩ := he hg
  rw [hr]
  simp [radial_tangent hv w]

end DivisorNeighborhoods.Kahler
