module

public import Bridges.ScalarSard
public import Bridges.LevelSlice
public import Bridges.CenteredBounds

/-!
# Regular values on a complex manifold

Use the real differential in the same charts as the Stokes statement.
A smooth function has a null set of critical values, and every open
interval contains a regular value. In particular the filter in (4.17)
is nontrivial.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open ScalarSard TopologicalSpace Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    [SigmaCompactSpace M] {U : Set M} {f : M → ℝ}

theorem critical_values_dimH (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ f U) :
    dimH {t | ¬ RegularValue E f U t} = 0 := by
  let := Gluing.real_manifold E M
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let Z := {x | x ∈ U ∧ diff E f x = 0}
  have hh : {t | ¬ RegularValue E f U t} ⊆ f '' Z := by
    intro t ht
    by_contra he
    exact ht (fun x hx hd => he ⟨x,⟨hx.1,hd⟩,hx.2⟩)
  apply le_bot_iff.mp
  refine (dimH_mono hh).trans ?_
  suffices he : dimH (f '' Z) = 0 from he.le
  apply image_dimH_local
  intro z _
  let c := chartAt E z
  let V := c.target ∩ c.symm ⁻¹' U
  have hv : IsOpen V := c.continuousOn_symm.isOpen_inter_preimage c.open_target ho
  have hcf : ContDiffOn ℝ ∞ (localFn E f z) V := by
    have he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target := contMDiffOn_chart_symm
    exact (hf.comp (he.mono inter_subset_left) inter_subset_right).contDiffOn
  refine ⟨c.source,c.open_source.mem_nhds (mem_chart_source _ _),
    le_bot_iff.mp ((dimH_mono ?_).trans (critical_dimH hv hcf).le)⟩
  rintro _ ⟨x,⟨hc,hx,hd⟩,rfl⟩
  have hx' : SmoothAt E f x := Coordinates.smooth_pull (hf.contMDiffAt (ho.mem_nhds hx))
  have hm : c x ∈ V := ⟨c.map_source hc,show c.symm (c x) ∈ U from (c.left_inv hc).symm ▸ hx⟩
  refine ⟨c x,⟨hm,?_⟩,congrArg f (c.left_inv hc)⟩
  rw [hx'.diff_change hc] at hd
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := change_surjective hc v
  exact DFunLike.congr_fun hd w

theorem almost_every_regular (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ f U) :
    ∀ᵐ t : ℝ, RegularValue E f U t :=
  ae_iff.mpr (null_of_dimH_zero (critical_values_dimH ho hf))

theorem regular_dense (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ f U) :
    Dense {t | RegularValue E f U t} := by
  have h : dimH {t | ¬ RegularValue E f U t} < ↑(Module.finrank ℝ ℝ) := by
    rw [critical_values_dimH ho hf,Module.finrank_self]
    simp
  simpa only [Set.compl_ofPred,not_not] using dense_compl_of_dimH_lt_finrank h

theorem regular_sequence (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ f U) :
    ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
      ∀ n, 0 < t n ∧ RegularValue E f U (t n) := by
  have he (n : ℕ) := (regular_dense ho hf).inter_open_nonempty (Ioo (n : ℝ) (n+1))
    isOpen_Ioo (nonempty_Ioo.mpr (by linarith))
  choose t h using he
  refine ⟨t,strictMono_nat_of_lt_succ ?_,tendsto_atTop_mono (fun n => (h n).1.1.le)
    tendsto_natCast_atTop_atTop,fun n => ⟨lt_of_le_of_lt (Nat.cast_nonneg _) (h n).1.1,(h n).2⟩⟩
  intro n
  exact (h n).1.2.trans (by simpa using (h (n+1)).1.1)

theorem regular_neBot (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ f U) :
    (atTop ⊓ 𝓟 {t | RegularValue E f U t}).NeBot := by
  obtain ⟨t,_,ht,hr⟩ := regular_sequence ho hf
  exact (tendsto_inf.mpr ⟨ht,tendsto_principal.mpr
    (Eventually.of_forall fun i => (hr i).2)⟩).neBot

end DivisorNeighborhoods.Kahler
