module

public import Bridges.Normalized.SuspensionType

/-!
# Differential of the tubular coordinates in Lemma 3.1

The section splits the derivative of the projection. A transverse
equation has nonzero differential, which vanishes on the section.
Replacing that equation by the smooth normal coordinate with the same
first derivative therefore leaves the real differential invertible.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Tube
open ANNS.ChapterIII ComplexTangent Filter
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

theorem invertible {a : H 2} {p u w : H 2 → ℂ} {s : ℂ → H 2}
    (hp : ContDiffAt ℂ ∞ p a) (hu : ContDiffAt ℂ ∞ u a)
    (hs : ContDiffAt ℂ ∞ s (p a)) (hsa : s (p a) = a)
    (hps : p ∘ s =ᶠ[𝓝 (p a)] id) (hus : u ∘ s =ᶠ[𝓝 (p a)] (fun _ => 0))
    (hdu : fderiv ℂ u a ≠ 0)
    (hw : HasFDerivAt w ((fderiv ℂ u a).restrictScalars ℝ) a) :
    ∃ T : (H 2) ≃L[ℝ] (ℂ × ℂ),
      HasFDerivAt (fun x => (p x,w x)) (T : H 2 →L[ℝ] ℂ × ℂ) a := by
  let P := fderiv ℂ p a
  let U := fderiv ℂ u a
  let S := fderiv ℂ s (p a)
  let L := P.prod U
  have hp' : HasFDerivAt p P (s (p a)) := by
    rw [hsa]
    exact (hp.differentiableAt (by simp)).hasFDerivAt
  have hu' : HasFDerivAt u U (s (p a)) := by
    rw [hsa]
    exact (hu.differentiableAt (by simp)).hasFDerivAt
  have hs' : HasFDerivAt s S (p a) := (hs.differentiableAt (by simp)).hasFDerivAt
  have hP : P.comp S = ContinuousLinearMap.id ℂ ℂ := by
    rw [← (hp'.comp _ hs').fderiv,hps.fderiv_eq,fderiv_id]
  have hU : U.comp S = 0 := by
    rw [← (hu'.comp _ hs').fderiv,hus.fderiv_eq,fderiv_const_apply]
  have hout : Function.Surjective L := by
    obtain ⟨v,hv⟩ : ∃ v, U v ≠ 0 := by
      by_contra! h
      exact hdu (ContinuousLinearMap.ext h)
    rintro ⟨b,c⟩
    let z := (c / U v) • v
    have hz : U z = c := by
      unfold z
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
    refine ⟨z + S (b - P z),Prod.ext ?_ ?_⟩
    · change P (z + S (b - P z)) = b
      rw [map_add,← ContinuousLinearMap.comp_apply,hP,ContinuousLinearMap.id_apply,add_sub_cancel]
    · change U (z + S (b - P z)) = c
      rw [map_add,← ContinuousLinearMap.comp_apply,hU,zero_apply,add_zero,hz]
  have hdim : Module.finrank ℂ (H 2) = Module.finrank ℂ (ℂ × ℂ) := by
    simp [H,Module.finrank_prod]
  have hin : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) hdim).mpr hout
  let T := ContinuousLinearEquiv.ofBijective (L.restrictScalars ℝ)
    (LinearMap.ker_eq_bot.mpr hin) (LinearMap.range_eq_top.mpr hout)
  exact ⟨T,
    ((hp.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).prodMk hw⟩

end DivisorNeighborhoods.Gamma.Tube
