module

public import Bridges.TraceChartFormsV7
public import ANNS.ChapterIII.ComplementPairing

/-!
# Recovering all chart coefficients from the alternating form

Use the normalized Kähler volume and the complementary words of
ANNS III.1, p. 373, to read each exterior coefficient. Conversely, the real
alternating forms are determined by evaluations indexed by the same subsets
as the ANNS exterior basis.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Kahler
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {n : ℕ}

/-- One real tuple reads the density of every chart form. -/
theorem realize_density (n : ℕ) :
    ∃ s : Fin (2*n) → H n, ∀ a : Alg n,
      part (2*n) (realize n a) s = density n a := by
  have h : (1 : Mat n).PosDef := Matrix.PosDef.one
  obtain ⟨v,s,hv,hs⟩ : ∃ (v : Piece (H n) (2*n)) (s : Fin (2*n) → H n),
      vol (frame h) = put v ∧ v s = 1 := by
    have hw := volume_witness (frame h)
    rw [Fintype.card_fin] at hw
    exact hw
  let L : Total (H n) →ₗ[ℂ] ℂ := {
    toFun a := part (2*n) a s
    map_add' a b := by rw [map_add,ContinuousAlternatingMap.add_apply]
    map_smul' z a := by rw [map_smul,ContinuousAlternatingMap.smul_apply]; rfl }
  have hL : ∀ v, part (2*n) v = 0 → L v = 0 := by
    intro w hw
    change part (2*n) w s = 0
    rw [hw]
    rfl
  have hn : L (realize n (riemannianVolume 1)) = 1 := by
    rw [realize_divided h,hv]
    change part (2*n) (put v) s = 1
    rw [part_put,hs]
  refine ⟨s,fun a => ?_⟩
  have he := Trace.PL.ChartTest.top_density L hL h hn a
  rw [Matrix.det_one,one_mul] at he
  exact he

/-- Equality in the real alternating realization detects equality
of all chart coefficients, including inhomogeneous forms. -/
theorem realize_injective (n : ℕ) : Function.Injective (realize n) := by
  obtain ⟨s,hs⟩ := realize_density n
  intro a b h
  apply (exteriorBasis n).repr.injective
  ext S
  change (exteriorBasis n).coord S a = (exteriorBasis n).coord S b
  rw [← read_density,← read_density,← hs,← hs,map_mul (realize n),map_mul (realize n),h]

/-- Read one component on each increasing tuple of real basis vectors. -/
private def readParts (e : Module.Basis (Fin (n+n)) ℝ (H n)) :
    Total (H n) →ₗ[ℂ] (Idx n → ℂ) where
  toFun a S := part S.card a (e ∘ S.orderEmbOfFin rfl)
  map_add' a b := by
    funext S
    rw [map_add,ContinuousAlternatingMap.add_apply]
    rfl
  map_smul' z a := by
    funext S
    rw [map_smul,ContinuousAlternatingMap.smul_apply]
    rfl

private theorem readParts_injective (e : Module.Basis (Fin (n+n)) ℝ (H n)) :
    Function.Injective (readParts e) := by
  intro a b h
  have hs (S : Idx n) {p : ℕ} (hp : S.card = p) :
      part p a (e ∘ S.orderEmbOfFin hp) = part p b (e ∘ S.orderEmbOfFin hp) := by
    subst p
    exact congrFun h S
  apply total_ext
  intro p
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine e.ext_alternating fun v hv => ?_
  let S := Finset.univ.image v
  have hp : S.card = p := by
    rw [Finset.card_image_of_injective _ hv,Finset.card_univ,Fintype.card_fin]
  have hv' : v ∘ Tuple.sort v = S.orderEmbOfFin hp :=
    Finset.orderEmbOfFin_unique hp (fun i => Finset.mem_image_of_mem v (Finset.mem_univ _))
      ((Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective))
  have he : (e ∘ S.orderEmbOfFin hp) ∘ (Tuple.sort v).symm = fun i => e (v i) := by
    rw [← hv']
    funext i
    simp
  rw [← he,AlternatingMap.map_perm,AlternatingMap.map_perm]
  exact congrArg (Equiv.Perm.sign (Tuple.sort v).symm • ·) (hs S hp)

/-- ANNS chart forms account for all complex-valued real alternating forms. -/
theorem realize_surjective (n : ℕ) : Function.Surjective (realize n) := by
  have hd : Module.finrank ℝ (H n) = n+n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (H n),Complex.finrank_real_complex,
      dimension,two_mul]
  let e := Module.finBasisOfFinrankEq ℝ (H n) hd
  let B := (exteriorBasis n).equivFun.symm
  let L := (readParts e).comp ((realize n).toLinearMap.comp B.toLinearMap)
  have hi : Function.Injective L :=
    (readParts_injective e).comp ((realize_injective n).comp B.injective)
  intro a
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hi (readParts e a)
  exact ⟨B x, readParts_injective e hx⟩

/-- Passage between ANNS chart coefficients and the alternating forms in (2.8). -/
def realizeEquiv (n : ℕ) : Alg n ≃ₐ[ℂ] Total (H n) :=
  AlgEquiv.ofBijective (realize n) ⟨realize_injective n,realize_surjective n⟩

@[simp] theorem realizeEquiv_apply (a : Alg n) : realizeEquiv n a = realize n a := rfl

@[simp] theorem realize_symm_apply (a : Total (H n)) :
    realize n ((realizeEquiv n).symm a) = a :=
  (realizeEquiv n).apply_symm_apply a

@[simp] theorem realize_symm_realize (a : Alg n) :
    (realizeEquiv n).symm (realize n a) = a :=
  (realizeEquiv n).symm_apply_apply a

open scoped ContDiff TensorProduct

/-- Assemble a smooth ANNS field on the chart from the real alternating
forms in each degree. Only the coefficients on the open set are prescribed. -/
theorem smooth_field_exists {U : TopologicalSpace.Opens (H n)} (a : H n → Total (H n))
    (ha : ∀ p : ℕ, ContDiffOn ℝ ∞ (fun x => part p (a x)) U) :
    ∃ w : Bidegree.Field (Scalar U) n, ∀ x ∈ U, realize n (evaluate U x w) = a x := by
  have hd : Module.finrank ℝ (H n) = n+n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (H n),Complex.finrank_real_complex,
      dimension,two_mul]
  let e := Module.finBasisOfFinrankEq ℝ (H n) hd
  let T := readParts e
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (K := ℂ)
    (V := Total (H n)) (V' := Idx n → ℂ) T (LinearMap.ker_eq_bot.mpr (readParts_injective e))
  let B := Pi.basisFun ℂ (Idx n)
  have hs (S : Idx n) : ContDiffOn ℝ ∞ (fun x => T (a x) S) U :=
    (ContinuousAlternatingMap.apply ℝ (H n) ℂ (e ∘ S.orderEmbOfFin rfl)).contDiff.comp_contDiffOn
      (ha S.card)
  let f (S : Idx n) := ofSmooth (fun x => T (a x) S) (hs S)
  refine ⟨∑ S : Idx n, f S ⊗ₜ[ℂ] (realizeEquiv n).symm (g (B S)),?_⟩
  intro x hx
  have hf (S : Idx n) : (f S).val x = T (a x) S :=
    (ofSmooth_eq _ (hs S) hx).self_of_nhds
  have he : (∑ S : Idx n, T (a x) S • B S) = T (a x) := by
    simpa only [B,Pi.basisFun_repr] using B.sum_repr (T (a x))
  simp only [map_sum,evaluate_basic,hf,map_smul,realize_symm_apply]
  simp_rw [← map_smul g]
  rw [← map_sum,he]
  exact DFunLike.congr_fun hg (a x)

end DivisorNeighborhoods.Lecture
