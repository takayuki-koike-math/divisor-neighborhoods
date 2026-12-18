module

public import Bridges.VolumeForm
public import Bridges.Background
public import Bridges.Stokes
public import ANNS.ChapterI.OrientedTopFormIntegral

/-!
# Reading a form relative to the Kähler volume

Top degree forms are determined by one value on a real basis. We
construct the coefficient map and prove its naturality in every frame,
including invariance under the action of the complex structure.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior ANNS.BoxFormStokes Connection Complex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d n : ℕ}

theorem top_ext (e : Module.Basis (Fin d) ℝ E) {a b : Piece E d} (h : a e = b e) :
    a = b := by
  have he : a.toAlternatingMap = b.toAlternatingMap := by
    rw [ANNS.OrientedTopForm.eq_det_smulRight e a.toAlternatingMap,
      ANNS.OrientedTopForm.eq_det_smulRight e b.toAlternatingMap,
      show a.toAlternatingMap e = b.toAlternatingMap e from h]
  exact ContinuousAlternatingMap.ext fun v => congrArg (fun f => f v) he

theorem top_multiple (e : Module.Basis (Fin d) ℝ E) (a v : Piece E d) (h : v e ≠ 0) :
    a = (a e / v e) • v := by
  apply top_ext e
  exact (div_mul_cancel₀ _ h).symm

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ))

theorem top_nonzero (e : Module.Basis (Fin d) ℝ E) (hd : 2 * Fintype.card ι = d) :
    part d (vol b) e ≠ 0 := by
  subst d
  obtain ⟨a,s,ha,hs⟩ := volume_witness b
  rw [ha,part_put]
  intro h
  have hz : a = 0 := top_ext e h
  rw [hz] at hs
  exact zero_ne_one hs

def readTop (e : Module.Basis (Fin d) ℝ E) : Total E →ₗ[ℂ] ℂ where
  toFun a := part d a e / part d (vol b) e
  map_add' a t := by rw [map_add,ContinuousAlternatingMap.add_apply,add_div]
  map_smul' z a := by rw [map_smul,ContinuousAlternatingMap.smul_apply]; exact mul_div_assoc _ _ _

theorem readTop_normal (e : Module.Basis (Fin d) ℝ E) (hd : 2 * Fintype.card ι = d) :
    readTop b e (vol b) = 1 := div_self (top_nonzero b e hd)

theorem readTop_spec (e : Module.Basis (Fin d) ℝ E) (hd : 2 * Fintype.card ι = d)
    (a : Total E) : part d a = readTop b e a • part d (vol b) :=
  top_multiple e _ _ (top_nonzero b e hd)

theorem readTop_eq (e u : Module.Basis (Fin d) ℝ E) (hd : 2 * Fintype.card ι = d)
    (a : Total E) : readTop b e a = readTop b u a := by
  change part d a e / part d (vol b) e = _
  rw [readTop_spec b u hd a,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    mul_div_cancel_right₀ _ (top_nonzero b e hd)]


omit [FiniteDimensional ℝ E] in
theorem Real11.pull_J {a : Piece E 2} (ha : Real11 a) :
    a.compContinuousLinearMap (J E) = a := by
  apply ext₂
  intro u v
  have h : J E ∘ ![u,v] = ![I • u, I • v] := by funext i; fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,h,ha.invariant]

theorem volume_J (hr : Real11 (omega b)) : pull (J E) (vol b) = vol b := by
  rw [vol,divided,map_smul,map_pow,pull_put,hr.pull_J]

theorem top_J (e : Module.Basis (Fin d) ℝ E) (hd : 2 * Fintype.card ι = d)
    (hr : Real11 (omega b)) (a : Total E) :
    part d (pull (J E) a) = part d a := by
  have h := congrArg (part d) (volume_J b hr)
  rw [part_pull] at h
  rw [part_pull,readTop_spec b e hd a]
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (fun α : Piece E d => readTop b e a * α v) h

theorem volume_real (e : Module.Basis (Fin d) ℝ E) (hd : 2 * Fintype.card ι = d) :
    (part d (vol b) e).im = 0 := by
  subst d
  obtain ⟨a,s,ha,hs⟩ := volume_witness b
  rw [ha,part_put]
  have he := ANNS.OrientedTopForm.eq_det_smulRight e a.toAlternatingMap
  have hv : e.det s • a e = (1 : ℂ) :=
    (congrArg (fun f => f s) he).symm.trans hs
  have hn : e.det s ≠ 0 := by
    intro h
    rw [h,zero_smul] at hv
    exact zero_ne_one hv
  exact (mul_eq_zero.mp (show e.det s * (a e).im = 0 from by simpa using congrArg Complex.im hv)).resolve_left hn

end DivisorNeighborhoods.Kahler
