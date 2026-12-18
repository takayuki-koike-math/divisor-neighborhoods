module

public import Bridges.Total

/-!
# Pullback, homogeneous projections and the parity operator

Everything here is defined on the direct sum of actual ANNS forms.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Exterior
open ANNS.ScalarExteriorProduct
open scoped Topology ContDiff DirectSum
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p q : ℕ}


def part (p : ℕ) : Total E →ₗ[ℂ] Piece E p := DirectSum.component ℂ ℕ (Piece E) p

@[simp] theorem part_put (a : Piece E p) : part p (put a) = a := by
  simp [part,put]

theorem part_other (hp : p ≠ q) (a : Piece E p) : part q (put a) = 0 := by
  simp [part,put,DirectSum.component.of,hp]

@[ext] theorem total_ext {a b : Total E} (he : ∀ p, part p a = part p b) : a = b :=
  DFinsupp.ext he

@[elab_as_elim] theorem total_induction {P : Total E → Prop} (x : Total E)
    (h₀ : P 0) (h₁ : ∀ {p} (a : Piece E p), P (put a))
    (h₂ : ∀ a b, P a → P b → P (a + b)) : P x :=
  DirectSum.induction_on x h₀ (fun _ a => h₁ a) h₂

def pre (L : F →L[ℝ] E) : Piece E p →ₗ[ℂ] Piece F p where
  toFun a := a.compContinuousLinearMap L
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullLinear (L : F →L[ℝ] E) : Total E →ₗ[ℂ] Total F :=
  DirectSum.toModule ℂ ℕ _ fun _ => put.comp (pre L)

theorem pullLinear_put (L : F →L[ℝ] E) (a : Piece E p) :
    pullLinear L (put a) = put (a.compContinuousLinearMap L) :=
  DirectSum.toModule_lof ℂ p a

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

def pull (L : F →L[ℝ] E) : Total E →ₐ[ℂ] Total F where
  toFun := pullLinear L
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    change pullLinear L (put (scalar 1)) = put (scalar 1)
    rw [pullLinear_put]; rfl
  map_mul' a b := by
    let : Ring (Total E) := inferInstance
    let : Ring (Total F) := inferInstance
    induction a using total_induction with
    | h₀ => simp
    | h₂ a d ha hd => rw [add_mul,map_add,map_add,add_mul,ha,hd]
    | h₁ a =>
      induction b using total_induction with
      | h₀ => simp
      | h₂ b d hb hd => rw [mul_add,map_add,map_add,mul_add,hb,hd]
      | h₁ b => rw [put_mul,pullLinear_put,pullLinear_put,pullLinear_put,put_mul,wedge_pullback]
  commutes' z := by
    change pullLinear L (put (scalar z)) = put (scalar z)
    rw [pullLinear_put]; rfl

@[simp] theorem pull_put (L : F →L[ℝ] E) (a : Piece E p) :
    pull L (put a) = put (a.compContinuousLinearMap L) := pullLinear_put L a

theorem pull_comp (L : F →L[ℝ] E) (T : G →L[ℝ] F) (a : Total E) :
    pull T (pull L a) = pull (L.comp T) a := by
  induction a using total_induction with
  | h₀ => simp
  | h₁ a => simp only [pull_put]; rfl
  | h₂ a d ha hd => simp only [map_add,ha,hd]

theorem pull_id (a : Total E) : pull (ContinuousLinearMap.id ℝ E) a = a := by
  induction a using total_induction with
  | h₀ => exact map_zero _
  | h₁ a => rw [pull_put]; rfl
  | h₂ a d ha hd => rw [map_add,ha,hd]

theorem pull_injective (L : F →L[ℝ] E) (T : E →L[ℝ] F)
    (he : L.comp T = ContinuousLinearMap.id ℝ E) : Function.Injective (pull L) := by
  intro a b h
  have e := congrArg (pull T) h
  rwa [pull_comp,pull_comp,he,pull_id,pull_id] at e

theorem part_pull (L : F →L[ℝ] E) (p : ℕ) (a : Total E) :
    part p (pull L a) = (part p a).compContinuousLinearMap L := by
  change part p (pull L a) = pre L (part p a)
  induction a using total_induction with
  | h₀ => simp
  | @h₁ q a =>
    rw [pull_put]
    by_cases h : q = p
    · subst q; rw [part_put,part_put]; rfl
    · rw [part_other h,part_other h,map_zero]
  | h₂ a d ha hd => simp only [map_add,ha,hd]

def sign (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :=
  pull (-(ContinuousLinearMap.id ℝ E))

theorem sign_put (a : Piece E p) :
    sign E (put a) = ((-1 : ℂ)^p) • put a := by
  rw [sign,pull_put,← map_smul]
  apply congrArg put
  apply ContinuousAlternatingMap.ext
  intro v
  have h := a.map_smul_univ (fun _ => (-1 : ℝ)) v
  simpa [ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,
    ← Complex.coe_smul] using h

theorem sign_pull (L : F →L[ℝ] E) (a : Total E) : sign F (pull L a) = pull L (sign E a) := by
  rw [sign,sign,pull_comp,pull_comp]
  congr 2
  ext v
  simp

end DivisorNeighborhoods.Exterior
