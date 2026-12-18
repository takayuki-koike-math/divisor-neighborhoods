module

public import Bridges.Stokes
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# An additive integral defined on the total algebra

Only integrable arguments of the auxiliary linear extension are ever
used. In particular an unbounded potential is never integrated by itself.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open MeasureTheory
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [MeasurableSpace X] (ν : Measure X)

def summableFunctions : Submodule ℝ (X → ℝ) where
  carrier := {f | Integrable f ν}
  zero_mem' := integrable_zero _ _ _
  add_mem' := fun {_ _} hf hg => Integrable.add hf hg
  smul_mem' := fun z _ hf => Integrable.smul z hf

def integralLM : summableFunctions ν →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f.val x ∂ν
  map_add' f g := integral_add f.property g.property
  map_smul' z f := integral_smul z f.val

def extended : (X → ℝ) →ₗ[ℝ] ℝ := (integralLM ν).exists_extend.choose

theorem extended_eq {f : X → ℝ} (h : Integrable f ν) : extended ν f = ∫ x, f x ∂ν := by
  have he := (integralLM ν).exists_extend.choose_spec
  exact DFunLike.congr_fun he ⟨f,h⟩

end DivisorNeighborhoods.Kahler
