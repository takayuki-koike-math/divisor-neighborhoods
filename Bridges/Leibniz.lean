module

public import Bridges.Total
public import ANNS.ChapterI.PairedExteriorLeibniz
public import ANNS.ChapterI.ManifoldExteriorLocal

/-!
# The ANNS graded Leibniz formula for scalar forms

The second factor is paired by multiplication. The two reindexings in
the ANNS formula become the ordinary products in the total algebra.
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

variable [FiniteDimensional ℝ E] {x : E}

theorem ext_dual {b : E → Piece E q} (hb : DifferentiableAt ℝ b x) :
    extDeriv (dualize ∘ b) x = dualize (extDeriv b x) := by
  let L := (dualizeCLM (E := E) (q := q)).restrictScalars ℝ
  have he : fderiv ℝ (dualize ∘ b) x = L.comp (fderiv ℝ b x) :=
    (L.hasFDerivAt.comp x hb.hasFDerivAt).fderiv
  apply ContinuousAlternatingMap.ext
  intro v
  rw [extDeriv,he,extDeriv]
  change _ = ((ContinuousLinearMap.lsmul ℂ ℂ).restrictScalars ℝ)
    (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ b x) v)
  simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,map_sum,map_zsmul]
  rfl

theorem graded_reindex {r : ℕ} (h : p+q = r) (a : Piece E p) (b : Piece E q) :
    put (ANNS.ExteriorPairing.reindex (finSumFinEquiv.trans (finCongr h))
      (ANNS.ExteriorPairing.wedge a (dualize b))) = put a * put b := by
  subst r
  rw [put_mul]
  rfl

theorem leibniz {a : E → Piece E p} {b : E → Piece E q}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    put (extDeriv (fun y => wedge (a y) (b y)) x) =
      put (extDeriv a x) * put (b x) + ((-1 : ℂ) ^ p) • (put (a x) * put (extDeriv b x)) := by
  have hd : DifferentiableAt ℝ (dualize ∘ b) x :=
    ((dualizeCLM (E := E) (q := q)).restrictScalars ℝ).differentiableAt.comp x hb
  have he := ANNS.ExteriorPairing.extDeriv_wedge a (dualize ∘ b) ha hd
  rw [ext_dual hb,Function.comp_apply] at he
  change put (extDeriv (fun y => ANNS.ExteriorPairing.wedgeFinRealCLM (a y)
    ((dualize ∘ b) y)) x) = _
  rw [he,map_add,map_zsmul,ANNS.ExteriorProduct.leftSumEquiv,
    ANNS.ExteriorProduct.rightSumEquiv,graded_reindex,graded_reindex]
  rw [← Int.cast_smul_eq_zsmul ℂ]
  simp

end DivisorNeighborhoods.Exterior
