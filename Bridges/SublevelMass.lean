module

public import Bridges.FluxLevel
public import Bridges.LevelSlice

/-!
# The sublevel distribution of the exterior square

Define the distribution on all real levels. At a regular value it
agrees with the boundary functional. Monotone convergence to total
mass does not need a choice of regular values.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory Exterior OrientedAtlasIntegral
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {E X A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [TopologicalSpace X] {c : A → OpenPartialHomeomorph X (Box n)}
    {d : B → OpenPartialHomeomorph X (Box n)} {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] {p : X → M}
variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ M] [MeasurableSpace X] {ν ρ : Measure X}
    {k : Background E M} {Ω : Form E M}

variable {u : M → ℝ} {t : ℝ} {F : ℂ}
open Boundary Coefficients TopologicalSpace
open scoped ENNReal
namespace Form

def sublevelMass (Ω : Form E M) (p : X → M) (u : M → ℝ) (ν : Measure X) (t : ℝ) :=
  ∫⁻ x in {x | u (p x) < t}, ENNReal.ofReal (Ω.squareCoefficient u (p x)) ∂ν

omit [TopologicalSpace X] in
theorem monotone_mass (Ω : Form E M) (p : X → M) (u : M → ℝ) (ν : Measure X) :
    Monotone (Ω.sublevelMass p u ν) :=
  fun _ _ h => lintegral_mono_set (fun _ hx => lt_of_lt_of_le hx h)

omit [TopologicalSpace X] in
theorem mass_tendsto (Ω : Form E M) (p : X → M) (u : M → ℝ) (ν : Measure X) :
    Tendsto (Ω.sublevelMass p u ν) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (Ω.squareCoefficient u (p x)) ∂ν)) :=
  Mass.sublevel_tendsto ν (fun x => ENNReal.ofReal (Ω.squareCoefficient u (p x))) (u ∘ p)

variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X] [BorelSpace X]

theorem HasDNFS.eq_mass (h : Ω.HasDNFS p u t F) (hv : Ω.IsVolume p ν)
    (hp : Continuous p) (hn : 2 ≤ Module.finrank ℂ E) (hu : Regular E p u)
    (hpos : ∀ x v, 0 ≤ thetaEntry (levi E u (p x)) v) :
    F.im = 0 ∧ 0 ≤ F.re ∧ ENNReal.ofReal F.re = Ω.sublevelMass p u ν t := by
  obtain ⟨hi,rfl⟩ := h.integral hv hp hn hu
  have hx (x : X) := Ω.coefficient_nonneg (hu x) (hpos x)
  exact ⟨Complex.ofReal_im _,integral_nonneg hx,ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall hx)⟩

theorem HasDNFS.tendsto {S : Set ℝ} {G : ℝ → ℂ}
    (h : ∀ t ∈ S, 0 < t → Ω.HasDNFS p u t (G t)) (hv : Ω.IsVolume p ν)
    (hp : Continuous p) (hn : 2 ≤ Module.finrank ℂ E) (hu : Regular E p u)
    (hpos : ∀ x v, 0 ≤ thetaEntry (levi E u (p x)) v) :
    Tendsto (fun t => ENNReal.ofReal (G t).re) (atTop ⊓ 𝓟 S)
      (𝓝 (∫⁻ x, ENNReal.ofReal (Ω.squareCoefficient u (p x)) ∂ν)) :=
  Mass.regular_tendsto (u := u ∘ p) (fun t hr ht =>
    ((h t hr ht).eq_mass hv hp hn hu hpos).2.2)

end Form

variable {U Y : Set M}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem OuterZero.support_test (hz : OuterZero u U Y)
    (hY : IsClosed Y) (ho : IsOpen U) (hk : IsCompact (closure U))
    (ht : Tendsto u (punctured Y) atTop) (ht' : 0 < t) (m : ℕ) (k : Background E M) :
    let X := ↥(U \ Y)
    let p : X → M := Subtype.val
    ∃ K : Compacts X, (∀ x ∉ K, test k p u m t x = 0) ∧
        ∀ x, u (p x) = t → x ∈ K := by
  let X := ↥(U \ Y)
  let p : X → M := Subtype.val
  obtain ⟨T,hT,hsub,hoff⟩ := hz.zero_off hY ho hk
  obtain ⟨B,hb,hbo,hyb⟩ := mem_nhdsSet.mp
    (eventually_inf_principal.mp (ht.eventually (eventually_gt_atTop (t+2))))
  have hr : T \ B ⊆ range p := by
    rw [show range p = U \ Y from Subtype.range_val]
    exact sdiff_subset_sdiff hsub hyb
  have hS : IsCompact (p ⁻¹' (T \ B)) :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
      rw [image_preimage_eq_of_subset hr]
      exact hT.diff hbo)
  have low (x : X) (hx : u (p x) ≤ t+2) : p x ∉ B :=
    fun h => hx.not_gt (hb h x.property.2)
  refine ⟨⟨_,hS⟩,?_,?_⟩
  · intro x hx
    by_cases hl : u (p x) ≤ t+2
    · have hx' : p x ∉ T := fun h => hx ⟨h,low x hl⟩
      have he := levi_of_zero (E := E) (hoff _ x.property hx')
      rw [test,Pi.mul_apply,primitive,Pi.mul_apply,Pi.mul_apply,hessian,he,
        map_zero,zero_mul,mul_zero,mul_zero]
    · rw [test,Pi.mul_apply,value,Function.comp_apply,cap_zero (le_of_not_ge hl),
        Complex.ofReal_zero,put_scalar,map_zero,zero_mul]
  · intro x hx
    refine ⟨?_,low x (by linarith)⟩
    by_contra h
    exact ht'.ne ((hoff _ x.property h).self_of_nhds.symm.trans hx)

end DivisorNeighborhoods.Kahler
