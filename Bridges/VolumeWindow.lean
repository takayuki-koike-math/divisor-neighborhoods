module

public import Bridges.ClosedKahler
public import Bridges.ReadTop

/-!
# Small real coordinates with controlled Kähler volume

At the center take the ordered frame of real volume one supplied by the
top wedge. Continuity, in a *fixed* frame, gives a neighborhood on which
the coefficient has real part between zero and two.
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
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}

open ANNS.ScalarExteriorProduct ANNS.BoxFormStokes

/-- No topology is needed on the full direct sum. -/
theorem divided_continuous (m d : ℕ) :
    Continuous (fun a : Piece E 2 => part d (divided (put a) m)) := by
  have aux (l : ℕ) : ∃ j : ℕ, ∃ f : Piece E 2 → Piece E j,
      Continuous f ∧ ∀ a, put a ^ l = put (f a) := by
    induction l with
    | zero => exact ⟨0,fun _ => scalar 1,continuous_const,fun _ => pow_zero _⟩
    | succ l ih =>
      obtain ⟨j,f,hc,hf⟩ := ih
      refine ⟨j+2,fun a => wedge (f a) a,?_,?_⟩
      · exact ((wedgeCLM (E := E) (p := j) (q := 2)).continuous.comp hc).clm_apply continuous_id
      · intro a
        rw [pow_succ,hf,put_mul]
  obtain ⟨j,f,hc,hf⟩ := aux m
  simp only [divided,hf,map_smul]
  by_cases h : j = d
  · subst j
    simp only [part_put]
    exact (continuous_const (y := ((m.factorial : ℂ)⁻¹))).smul hc
  · simp only [part_other h]
    exact continuous_const

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {k : Background E M}

theorem volume_basis (b : E ≃ₗ[ℂ] (ι → ℂ)) (hd : 2 * Fintype.card ι = n+1) :
    ∃ T : BoxFormStokes.Model n ≃L[ℝ] E, part (n+1) (vol b) (T ∘ frame n) = 1 := by
  have hr : Module.finrank ℝ E = n+1 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E,Complex.finrank_real_complex,b.finrank_eq,
      Module.finrank_pi,hd]
  have hv : ∃ s : Fin (n+1) → E, part (n+1) (vol b) s = 1 := by
    rw [← hd]
    obtain ⟨a,s,ha,hs⟩ := volume_witness b
    exact ⟨s, by rw [ha,part_put,hs]⟩
  obtain ⟨s,hs⟩ := hv
  let e := Module.finBasisOfFinrankEq ℝ E hr
  let a := part (n+1) (vol b)
  have he := OrientedTopForm.eq_det_smulRight e a.toAlternatingMap
  have hdet : e.det s • a e = (1 : ℂ) :=
    (congrArg (fun f => f s) he).symm.trans hs
  have hn : e.det s ≠ 0 := by
    intro h
    rw [h,zero_smul] at hdet
    exact zero_ne_one hdet
  obtain ⟨hi,hs'⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hn)
  let f := Module.Basis.mk hi hs'.ge
  let T : BoxFormStokes.Model n ≃L[ℝ] E := f.equivFun.symm.toContinuousLinearEquiv
  have ht : T ∘ frame n = s := by
    funext i
    change f.equivFun.symm (Pi.single i 1) = s i
    simp [Module.Basis.equivFun_symm_apply,Pi.single_apply,f]
  exact ⟨T, by rw [ht,hs]⟩

def localVolume (k : Background E M) (m : ℕ) (z : M) (T : BoxFormStokes.Model n ≃L[ℝ] E) (w : M) : ℂ :=
  part (n+1) (divided (put (k.coeff z w)) m) (T ∘ frame n)

structure Window (k : Background E M) (m n : ℕ) (z : M) where
  T : BoxFormStokes.Model n ≃L[ℝ] E
  region : Set M
  open_region : IsOpen region
  center : z ∈ region
  inside : region ⊆ (chartAt E z).source
  bound : ∀ w ∈ region, (localVolume k m z T w).re ∈ Ioo (0 : ℝ) 2
  radius : ℝ
  small : ∀ w ∈ region, ‖T.symm (chartAt E z w)‖ < radius

theorem window_exists (k : Background E M) (b : E ≃ₗ[ℂ] (ι → ℂ))
    (hd : 2 * Fintype.card ι = n+1) (z : M) :
    Nonempty (Window k (Fintype.card ι) n z) := by
  obtain ⟨T,ht⟩ := volume_basis (k.frame b z) hd
  have hv : localVolume k (Fintype.card ι) z T z = 1 := by
    rw [vol,Background.frame_spec] at ht
    exact ht
  let v := Complex.re ∘ localVolume k (Fintype.card ι) z T
  have hc : ContinuousAt v z :=
    Complex.continuous_re.continuousAt.comp
      (((ANNS.ExteriorPairing.evaluate (F := ℂ) (T ∘ frame n)).continuous.comp
        (divided_continuous (Fintype.card ι) (n+1))).continuousAt.comp (k.cont z))
  let r := fun w => ‖T.symm (chartAt E z w)‖
  have hr : ContinuousAt r z :=
    (T.symm.continuous.continuousAt.comp ((chartAt E z).continuousAt (mem_chart_source E z))).norm
  have hv' : v z ∈ Ioo (0 : ℝ) 2 := by simp [v,hv]
  have he : ∀ᶠ w in 𝓝 z, w ∈ (chartAt E z).source ∧
      v w ∈ Ioo (0 : ℝ) 2 ∧ r w < r z + 1 :=
    ((chartAt E z).open_source.eventually_mem (mem_chart_source E z)).and
      ((hc.eventually (isOpen_Ioo.eventually_mem hv')).and
        (hr.eventually (gt_mem_nhds (lt_add_one _))))
  obtain ⟨s,hss,ho,hs⟩ := mem_nhds_iff.mp he
  exact ⟨⟨T,s,ho,hs,fun _ hw => (hss hw).1,fun _ hw => (hss hw).2.1,
    r z + 1,fun _ hw => (hss hw).2.2⟩⟩

end DivisorNeighborhoods.Kahler
