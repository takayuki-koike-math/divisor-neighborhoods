module

public import Bridges.FlatValues
public import ANNS.ChapterI.SubmersionCoordinates

/-!
# Scalar Sard theorem by order of vanishing and dimension induction

Each finite-order stratum of the critical set lies locally on a regular
level of a component of a higher differential. The level coordinates
from ANNS identify it with a subset of a lower dimensional space.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.ScalarSard
open Set Filter MeasureTheory Metric TopologicalSpace Module
open scoped Topology NNReal ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

/-- A local criterion for Hausdorff dimension zero of the image. -/
theorem image_dimH_local {M : Type} [TopologicalSpace M] [SecondCountableTopology M]
    {s : Set M} {g : M → ℝ}
    (h : ∀ x ∈ s, ∃ V ∈ 𝓝 x, dimH (g '' (V ∩ s)) = 0) : dimH (g '' s) = 0 := by
  choose! V hv he using h
  obtain ⟨A,ha,hc,hsub⟩ := countable_cover_nhdsWithin
    (s := s) (f := fun x => V x ∩ s)
    (fun x hx => by rw [inter_comm]; exact inter_mem_nhdsWithin s (hv x hx))
  apply le_bot_iff.mp
  refine (dimH_mono (image_mono hsub)).trans ?_
  rw [image_iUnion₂,dimH_bUnion hc]
  exact iSup₂_le fun x hx => (he x (ha hx)).le

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : E → ℝ} {x : E} {k : ℕ}

def critical (f : E → ℝ) (U : Set E) : Set E :=
  {x | x ∈ U ∧ fderiv ℝ f x = 0}

/-- The first nonzero derivative has order k + 2. -/
def stratum (k : ℕ) (f : E → ℝ) (U : Set E) : Set E :=
  {x | x ∈ U ∧ Vanish (k+1) f x ∧ iteratedFDeriv ℝ (k+1+1) f x ≠ 0}

theorem layers : critical f U ⊆ infinitelyFlat f U ∪ ⋃ k, stratum k f U := by
  classical
  rintro z ⟨hz,hc⟩
  by_cases h : ∃ j : ℕ, iteratedFDeriv ℝ (j+1) f z ≠ 0
  · right
    have hn : Nat.find h ≠ 0 := by
      intro he
      have e := Nat.find_spec h
      rw [he] at e
      apply e
      rw [← norm_eq_zero,norm_iteratedFDeriv_one,hc,norm_zero]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
    refine mem_iUnion.mpr ⟨k,hz,?_,?_⟩
    · intro i hi
      exact not_ne_iff.mp (Nat.find_min h (show i < Nat.find h by rwa [hk]))
    · have hh := Nat.find_spec h
      rw [hk] at hh
      exact hh
  · left
    push Not at h
    exact ⟨hz,fun _ i _ => h i⟩

/-- Use a component of the differential of order k+1 as a defining
function for a smooth hypersurface through the stratum. -/
theorem slicing_function (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ stratum k f U) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧ (∀ z ∈ stratum k f U, g z = 0) ∧
      Function.Surjective (fderiv ℝ g x) := by
  obtain ⟨m,hm⟩ : ∃ m, iteratedFDeriv ℝ (k+1+1) f x m ≠ 0 := by
    by_contra! h
    exact hx.2.2 (ContinuousMultilinearMap.ext h)
  let D := iteratedFDeriv ℝ (k+1) f
  let a := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k+1) => E) ℝ (Fin.tail m)
  have hd : ContDiffOn ℝ ∞ D U := fun z hz =>
    ((hf.contDiffAt (ho.mem_nhds hz)).iteratedFDeriv_right
      (m := ∞) (i := k+1) (by simp)).contDiffWithinAt
  refine ⟨a ∘ D,a.contDiff.comp_contDiffOn hd,?_,?_⟩
  · intro z hz
    change a (iteratedFDeriv ℝ (k+1) f z) = 0
    rw [hz.2.1 k (Nat.lt_succ_self _),map_zero]
  · have hv : fderiv ℝ (a ∘ D) x (m 0) ≠ 0 := by
      rw [fderiv_comp x a.differentiableAt ((hd.contDiffAt
        (ho.mem_nhds hx.1)).differentiableAt (by simp)),a.fderiv]
      rw [iteratedFDeriv_succ_apply_left] at hm
      exact hm
    intro r
    exact ⟨(r / fderiv ℝ (a ∘ D) x (m 0)) • m 0,by
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]⟩

variable [FiniteDimensional ℝ E]

/-- Dimension reduction on every fixed finite-order stratum. -/
theorem dimH_stratum (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (k : ℕ)
    (ih : ∀ {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T],
      finrank ℝ T < finrank ℝ E → ∀ {V : Set T} {b : T → ℝ}, IsOpen V →
      ContDiffOn ℝ ∞ b V → dimH (b '' critical b V) = 0) :
    dimH (f '' stratum k f U) = 0 := by
  have : SecondCountableTopology E := inferInstance
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  apply image_dimH_local
  intro x hx
  obtain ⟨g,hg,hzero,hs⟩ := slicing_function ho hf hx
  obtain ⟨e,he,hen,_,_,hi,hlev⟩ :=
    ANNS.SubmersionCoordinates.level_set_normalForm ho hg hx.1 hs
  let T := (fderiv ℝ g x).ker
  have hlt : finrank ℝ T < finrank ℝ E := by
    apply Submodule.finrank_lt
    intro h
    obtain ⟨v,hv⟩ := hs 1
    have hmem : v ∈ T := by rw [h]; exact Submodule.mem_top
    exact one_ne_zero (hv.symm.trans (show fderiv ℝ g x v = 0 from hmem))
  let j : T → ℝ × T := fun z => (0,z)
  let V := j ⁻¹' e.target
  let p := e.symm ∘ j
  have hj : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
  have hv : IsOpen V := e.open_target.preimage hj.continuous
  have hp : ContDiffOn ℝ ∞ p V := hi.comp hj.contDiffOn fun _ h => h
  have hm : MapsTo p V U := fun _ h => hen (e.map_target h)
  have hdim := ih hlt hv (hf.comp hp hm)
  refine ⟨e.source,e.open_source.mem_nhds he,le_bot_iff.mp ((dimH_mono ?_).trans hdim.le)⟩
  rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
  have heq : j (e z).2 = e z := by
    have h₁ := (hlev z).mp ((hzero z hz').trans (hzero x hx).symm)
    exact Prod.ext h₁.symm rfl
  have hm' : (e z).2 ∈ V := show j (e z).2 ∈ e.target from heq.symm ▸ e.map_source hz
  have he' : p (e z).2 = z := (congrArg e.symm heq).trans (e.left_inv hz)
  refine ⟨(e z).2,⟨hm',?_⟩,congrArg f he'⟩
  rw [fderiv_comp _ ((hf.contDiffAt (ho.mem_nhds (hm hm'))).differentiableAt (by simp))
    ((hp.contDiffAt (hv.mem_nhds hm')).differentiableAt (by simp)),he',hz'.2.1.first]
  rfl

theorem critical_dimH_aux (d : ℕ) (h : finrank ℝ E = d) (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : dimH (f '' critical f U) = 0 := by
  induction d using Nat.strong_induction_on generalizing E with
  | ind d ih =>
    have hs (k : ℕ) : dimH (f '' stratum k f U) = 0 := by
      apply dimH_stratum ho hf
      intro T _ _ _ ht V b hv hb
      exact ih (finrank ℝ T) (ht.trans_eq h) rfl hv hb
    apply le_bot_iff.mp
    refine (dimH_mono (image_mono layers)).trans ?_
    rw [image_union,image_iUnion,dimH_union,dimH_flat ho hf,dimH_iUnion]
    exact max_le le_rfl (iSup_le fun k => (hs k).le)

/-- The critical values of a smooth scalar function have Hausdorff dimension zero. -/
theorem critical_dimH (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    dimH (f '' critical f U) = 0 := critical_dimH_aux _ rfl ho hf

theorem null_of_dimH_zero {s : Set ℝ} (hs : dimH s = 0) : volume s = 0 := by
  rw [← hausdorffMeasure_real]
  simpa only [NNReal.coe_one] using hausdorffMeasure_of_dimH_lt
    (s := s) (d := 1) (by rw [hs]; simp)

theorem critical_null (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' critical f U) = 0 :=
  null_of_dimH_zero (critical_dimH ho hf)

end DivisorNeighborhoods.ScalarSard
