module

public import Bridges.Tangential
public import Bridges.ChartLevi
public import ANNS.ChapterIII.LeviLeaves
public import DivisorNeighborhoods.Gamma

/-!
# The defining function in Lemma 3.1

Use the radial expression for Ueda's potential on the punctured normal
neighborhood. The superlevel has defining function c − Φ with the
outward sign, and its Levi form is strictly negative on complex tangents.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent
open Kahler Exterior Coefficients Filter Set
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]

/-- Smooth strongly pseudoconcave boundary with the domain on the negative side. -/
def StrongBoundary (U : Set X) : Prop :=
  ∀ x ∈ frontier U, ∃ R : X → ℝ,
    (∀ᶠ y in 𝓝 x, SmoothAt (H 2) R y) ∧ R x = 0 ∧ diff (H 2) R x ≠ 0 ∧
    (∀ᶠ y in 𝓝 x, y ∈ U ↔ R y < 0) ∧
    (∀ᶠ y in 𝓝 x, y ∈ frontier U ↔ R y = 0) ∧
    ∀ v, Kahler.ComplexTangent (diff (H 2) R x) v → v ≠ 0 →
      thetaEntry (levi (H 2) R x) v < 0

variable {S : Type} [TopologicalSpace S] {Y W : Set X} {Φ ψ : X → ℝ} {ℓ : ℕ}
    (P : UedaChart S Y W Φ ψ ℓ)

/-- Only the differentiability of punctured radial paths is used from
the smoothness of the tubular coordinates. -/
def UedaChart.RadialSmooth (P : UedaChart S Y W Φ ψ ℓ) : Prop :=
  ∀ r ∈ Ioo 0 P.radius, ∀ u,
    DifferentiableAt ℝ (fun t => chartAt (H 2) (P.point r u) (P.point t u)) r

theorem UedaChart.regular (hℓ : 0 < ℓ) (ha : P.RadialSmooth)
    (c : ℝ) {x : X} (hx : x ∈ W \ Y) (hs : SmoothAt (H 2) Φ x) :
    diff (H 2) (fun z => c - Φ z) x ≠ 0 := by
  obtain ⟨r,hr,u,rfl⟩ := P.covers _ hx
  let x := P.point r u
  let e := chartAt (H 2) x
  let a := fun t => e (P.point t u)
  let f := localFn (H 2) (fun z => c - Φ z) x
  have hsm : ContDiffAt ℝ ∞ f (a r) := contDiffAt_const.sub hs
  have hlim : ContinuousAt (fun t => P.point t u) r := by
    have hn : Ico 0 P.radius ×ˢ (univ : Set S) ∈ 𝓝 (r,u) :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show (r,u) ∈ Ioo 0 P.radius ×ˢ univ from
        ⟨hr,trivial⟩)) (prod_mono Ioo_subset_Ico_self Subset.rfl)
    have hpair : ContinuousAt (fun t : ℝ => (t,u)) r := continuousAt_id.prodMk_nhds continuousAt_const
    exact (P.continuous.continuousAt hn).tendsto.comp hpair.tendsto
  have he : (fun t => c - (t ^ (2 * ℓ))⁻¹) =ᶠ[𝓝 r] f ∘ a := by
    filter_upwards [isOpen_Ioo.eventually_mem hr,
      hlim.eventually (e.open_source.eventually_mem (mem_chart_source (H 2) x))] with t ht ht'
    change c - (t ^ (2 * ℓ))⁻¹ = c - Φ (e.symm (e (P.point t u)))
    rw [e.left_inv ht',P.normal_form hℓ t ht u]
  intro hz
  have hd : HasFDerivAt f (0 : H 2 →L[ℝ] ℝ) (a r) := by
    change fderiv ℝ f (a r) = 0 at hz
    rw [← hz]
    exact (hsm.differentiableAt (by simp)).hasFDerivAt
  have h₁ := (hd.comp_hasDerivAt r (ha r hr u).hasDerivAt).congr_of_eventuallyEq he
  have h₂ := ((hasDerivAt_pow (2 * ℓ) r).inv (pow_ne_zero _ hr.1.ne')).const_sub c
  have hEq := h₁.unique h₂
  have hr0 := hr.1
  simp only [zero_apply,neg_div,neg_neg] at hEq
  apply ne_of_lt _ hEq
  positivity

private theorem negative_levi (c : ℝ) {x : X} (hs : SmoothAt (H 2) Φ x) (v : H 2) :
    thetaEntry (levi (H 2) (fun z => c - Φ z) x) v =
      -thetaEntry (levi (H 2) Φ x) v := by
  let f := localFn (H 2) Φ x
  let z := chartAt (H 2) x x
  have hf : ContDiffAt ℝ 2 f z := hs.of_le (by simp)
  have hg : ContDiffAt ℝ 2 (fun t => c - f t) z := contDiffAt_const.sub hf
  have he : fderiv ℝ (fun t => c - f t) = -(fderiv ℝ f) := funext fun _ => fderiv_const_sub c
  change thetaEntry (Connection.ddc (fun t => c - f t) z) v =
    -thetaEntry (Connection.ddc f z) v
  rw [thetaEntry,thetaEntry,ddc_eval hg,ddc_eval hf,he,fderiv_neg]
  simp only [Complex.ofReal_re,neg_apply]
  ring

/-- The levels in Lemma 3.1 are regular by the radial formula and
strictly pseudoconcave by strict plurisubharmonicity off the curve. -/
theorem UedaChart.strictLevels (hℓ : 0 < ℓ) (ha : P.RadialSmooth) (hY : IsClosed Y)
    (hs : ∀ x ∈ W \ Y, SmoothAt (H 2) Φ x)
    (hp : ∀ x ∈ W \ Y, ∀ v ≠ 0, 0 < thetaEntry (levi (H 2) Φ x) v) :
    StrictLevels Y W Φ StrongBoundary := by
  filter_upwards [] with c
  intro U hfr hu x hx
  have hx' := hx
  rw [hfr] at hx'
  obtain ⟨hxW, hval⟩ := hx'
  have hw := (P.openSet.sdiff hY).eventually_mem hxW
  refine ⟨fun z => c - Φ z, ?_, sub_eq_zero.mpr hval.symm,
    P.regular hℓ ha c hxW (hs _ hxW), ?_, ?_, ?_⟩
  · filter_upwards [hw] with y hy
    exact contDiffAt_const.sub (hs y hy)
  · filter_upwards [hu x hx] with y hy
    exact hy.trans sub_neg.symm
  · filter_upwards [hw] with y hy
    rw [hfr]
    exact ⟨fun h => sub_eq_zero.mpr h.2.symm, fun h => ⟨hy,(sub_eq_zero.mp h).symm⟩⟩
  · intro v _ hv
    rw [negative_levi c (hs x hxW)]
    exact neg_neg_of_pos (hp x hxW v hv)

/-- Finite type input to `lemma_3_1` and `dense_gamma_parameters_v7`,
now obtained from Ueda's strictly plurisubharmonic potential and the
normal coordinates, without assuming any boundary properties. -/
theorem FiniteTypeData.of_strict_potential [CompactSpace S]
    {ρ : X → ℝ} (hc : Continuous ρ) (hY : IsConnected {x | ρ x = 0})
    (P : UedaChart S {x | ρ x = 0} W Φ ψ ℓ) (hℓ : 0 < ℓ) (ha : P.RadialSmooth)
    (hs : ∀ x ∈ W \ {x | ρ x = 0}, SmoothAt (H 2) Φ x)
    (hp : ∀ x ∈ W \ {x | ρ x = 0}, ∀ v ≠ 0, 0 < thetaEntry (levi (H 2) Φ x) v) :
    FiniteTypeData ρ StrongBoundary :=
  ⟨hY, S, inferInstance, inferInstance, W, Φ, ψ, ℓ, hℓ, ⟨P⟩,
    P.strictLevels hℓ ha (isClosed_eq hc continuous_const) hs hp⟩

/-- The data from Ueda's construction used in the finite type part of
Lemma 3.1. The level sets and their boundary geometry are conclusions. -/
def StrictPotential (ρ : X → ℝ) : Prop :=
  IsConnected {x | ρ x = 0} ∧ ∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S)
    (W : Set X) (Φ ψ : X → ℝ) (ℓ : ℕ) (P : UedaChart S {x | ρ x = 0} W Φ ψ ℓ),
    0 < ℓ ∧ P.RadialSmooth ∧
    (∀ x ∈ W \ {x | ρ x = 0}, SmoothAt (H 2) Φ x) ∧
    ∀ x ∈ W \ {x | ρ x = 0}, ∀ v ≠ 0, 0 < thetaEntry (levi (H 2) Φ x) v

/-- Theorem 1.2 for the given family, with the defining functions and
the connectedness assertions at finite type supplied by Lemma 3.1. -/
theorem theorem_1_2_v7 {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    [∀ z, ChartedSpace (H 2) (F z)] [∀ z, T2Space (F z)]
    (ρ : ∀ z, F z → ℝ) (finiteType flat : Circle → Prop)
    (pshOn : ∀ z, Set (F z) → (F z → WithTop ℝ) → Prop)
    (hc : ∀ z, Continuous (ρ z)) (hn : ∀ z x, 0 ≤ ρ z x)
    (hk : ∀ z, IsCompact {x | ρ z x ≤ 1})
    (ht : FiberCharts ρ (fun _ => StrongBoundary))
    (hFinite : ∀ z, holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z)
    (hUeda : ∀ z, finiteType z → StrictPotential (ρ z))
    (hInfinite : ∀ z, ¬ RootParameter z → ¬ finiteType z)
    (hFlat : ∀ z, flat z → ∃ V : Set (F z), IsOpen V ∧ {x | ρ z x = 0} ⊆ V ∧
      ∀ U, Candidate (ρ z) StrongBoundary U → ¬ closure U ⊆ V)
    (hKOiii : ∀ z, ClassGamma finiteType flat z → ¬ RootParameter z ∧ ¬ Linearizable z)
    (hKO : ∀ z, ¬ RootParameter z → ¬ Linearizable z → BoundedPSH (ρ z) (pshOn z)) :
    Dense {z : Circle | ¬ RootParameter z ∧ ClassGamma finiteType flat z ∧
      HasBasis (ρ z) StrongBoundary ∧ BoundedPSH (ρ z) (pshOn z)} := by
  refine dense_gamma_parameters_v7 ρ (fun _ => StrongBoundary) finiteType flat pshOn
    hc hn hk ht hFinite ?_ hInfinite hFlat hKOiii hKO
  intro z hz
  obtain ⟨hY,S,t,k,W,Φ,ψ,ℓ,P,hℓ,ha,hs,hp⟩ := hUeda z hz
  exact FiniteTypeData.of_strict_potential (hc z) hY P hℓ ha hs hp

end DivisorNeighborhoods.Gamma
