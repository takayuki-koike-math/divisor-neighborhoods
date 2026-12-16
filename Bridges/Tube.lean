module

public import ANNS.ChapterI.TubularNeighborhood
public import DivisorNeighborhoods.Collar
public import DivisorNeighborhoods.Gamma
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Normal tubes and high levels in the degree-zero case (v7, Lemma 3.1)

The normal line of the elliptic curve in §3 is smoothly trivial. We take
the choice of such a trivialization and the Morse–Bott change of variables
on the normal bundle as geometric input. ANNS provides the passage from
that bundle to an open neighborhood in the ambient manifold.

Compactness of the base supplies one positive disk radius for all fibers.
We construct the polar chart on the punctured image, determine a compact
outer region, and use the high-level theorems of `DivisorNeighborhoods.Collar`.
We also construct a basis of relatively compact normal disks with connected
boundary and identify their defining inequalities near the boundary.
-/

@[expose] public section
noncomputable section

open ANNS.NormalTube ANNS.NormalGeometry Filter Set
open scoped Topology ContDiff Manifold

namespace DivisorNeighborhoods.Tube

variable {Y M : Type*} [TopologicalSpace Y] [TopologicalSpace M]

/-- A fixed-radius slice of the trivialized smooth normal line. -/
def slice (r : ℝ) (d : Y × Circle) : Y × ℂ := (d.1, (r : ℂ) * d.2)

theorem continuous_slice (r : ℝ) : Continuous (slice (Y := Y) r) :=
  continuous_fst.prodMk (continuous_const.mul (continuous_subtypeVal.comp continuous_snd))

omit [TopologicalSpace Y] in
theorem norm_slice {r : ℝ} (hr : 0 < r) (d : Y × Circle) : ‖(slice r d).2‖ = r := by
  simp [slice, abs_of_pos hr]

/-- The fibers of the projection from the direction space are actual circles. -/
def directionFiber (y : Y) : Circle ≃ₜ (Prod.fst ⁻¹' {y} : Set (Y × Circle)) where
  toFun z := ⟨(y, z), rfl⟩
  invFun z := z.val.2
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (show z.val.1 = y from z.property).symm rfl)
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_subtypeVal.snd

variable {i : Y → M} {Φ : M → ℝ} {ℓ : ℕ}

/-- The radial expression holds on the punctured part of a local chart.
The chart domain is an arbitrary open neighborhood of the zero section. -/
structure Radial (i : Y → M) (Φ : M → ℝ) (ℓ : ℕ) where
  e : OpenPartialHomeomorph (Y × ℂ) M
  origin : ∀ y, (y, 0) ∈ e.source
  center : ∀ y, e (y, 0) = i y
  radial : ∀ z ∈ e.source, z.2 ≠ 0 → Φ (e z) = (‖z.2‖ ^ (2 * ℓ))⁻¹

/-- Near the boundary of the domain, the defining inequality has the
superlevel sign. For a regular strictly plurisubharmonic potential this is
the sign needed for strong pseudoconcavity. -/
def LocalSuperlevel (i : Y → M) (Φ : M → ℝ) (W U : Set M) : Prop :=
  ∃ (V : Set M) (c : ℝ), IsOpen V ∧ V ⊆ W \ range i ∧ frontier U ⊆ V ∧
    (∀ x ∈ frontier U, Φ x = c) ∧ U ∩ V = {x ∈ V | c < Φ x}

namespace Radial

variable (R : Radial i Φ ℓ)

/-- Compactness of the base gives one positive radius valid over the entire
curve, with the disk bundle mapping inside any prescribed open neighborhood. -/
theorem uniform_disk [CompactSpace Y] {U : Set M} (ho : IsOpen U) (hi : range i ⊆ U) :
    ∃ a : ℝ, 0 < a ∧ (univ : Set Y) ×ˢ Metric.ball (0 : ℂ) a ⊆
      R.e.source ∩ R.e ⁻¹' U := by
  have h : (univ : Set Y) ×ˢ ({0} : Set ℂ) ⊆ R.e.source ∩ R.e ⁻¹' U := by
    rintro ⟨y,z⟩ ⟨_, hz⟩
    change z = 0 at hz
    subst z
    exact ⟨R.origin y, hi ⟨y, (R.center y).symm⟩⟩
  obtain ⟨V, W, _, hW, hV, hzero, hVW⟩ := generalized_tube_lemma
    isCompact_univ isCompact_singleton (R.e.isOpen_inter_preimage ho) h
  obtain ⟨a, ha, hw⟩ := Metric.isOpen_iff.mp hW 0 (hzero rfl)
  exact ⟨a, ha, fun _ hz => hVW ⟨hV hz.1, hw hz.2⟩⟩

/-- Construct the angular parametrization, including surjectivity onto
the punctured disk image. This step uses polar decomposition in ℂ. -/
def polar {a : ℝ} (ha : 0 < a)
    (hs : (univ : Set Y) ×ˢ Metric.ball (0 : ℂ) a ⊆ R.e.source) :
    Collar.PolarChart (Y × Circle)
      (R.e '' ((univ : Set Y) ×ˢ Metric.ball (0 : ℂ) a) \ range i) Φ ℓ := by
  have hmem (r : ℝ) (hr : r ∈ Ioo 0 a) (d : Y × Circle) :
      slice r d ∈ (univ : Set Y) ×ˢ Metric.ball (0 : ℂ) a := by
    refine ⟨mem_univ _, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_slice hr.1]
    exact hr.2
  have hne (r : ℝ) (hr : r ∈ Ioo 0 a) (d : Y × Circle) : (slice r d).2 ≠ 0 :=
    norm_pos_iff.mp ((norm_slice hr.1 d).symm ▸ hr.1)
  refine ⟨a, ha, fun r => R.e ∘ slice r, ?_, ?_, ?_, ?_⟩
  · exact fun r hr => R.e.continuousOn.comp_continuous (continuous_slice r)
      (fun d => hs (hmem r hr d))
  · intro r hr d
    refine ⟨⟨_, hmem r hr d, rfl⟩, ?_⟩
    rintro ⟨y, hy⟩
    have he := R.e.injOn (hs (hmem r hr d)) (R.origin y) (hy.symm.trans (R.center y).symm)
    exact hne r hr d (congrArg Prod.snd he)
  · rintro _ ⟨⟨⟨y, z⟩, hz, rfl⟩, hnot⟩
    have hz0 : z ≠ 0 := fun he => hnot ⟨y, by rw [he, R.center]⟩
    have hza : ‖z‖ < a := by simpa [Metric.mem_ball] using hz.2
    refine ⟨‖z‖, ⟨norm_pos_iff.mpr hz0, hza⟩, (y, Circle.exp (Complex.arg z)), ?_⟩
    simp only [Function.comp_apply, slice, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  · intro r hr d
    exact (R.radial _ (hs (hmem r hr d)) (hne r hr d)).trans (by rw [norm_slice hr.1])

include R in
/-- The compact set used to exclude additional components is the closure
of the ambient neighborhood minus the smaller open normal disk image. -/
theorem high_levels [CompactSpace Y] [ConnectedSpace Y] (hℓ : 0 < ℓ)
    {U : Set M} (ho : IsOpen U) (hi : range i ⊆ U) (hk : IsCompact (closure U))
    (hc : ContinuousOn Φ (closure U \ range i)) :
    ∀ᶠ c : ℝ in atTop, IsConnected {x ∈ U \ range i | Φ x = c} ∧
      IsCompact {x ∈ U \ range i | Φ x = c} := by
  obtain ⟨a, ha, hs⟩ := R.uniform_disk ho hi
  let D := (univ : Set Y) ×ˢ Metric.ball (0 : ℂ) a
  have hD : D ⊆ R.e.source := fun _ hz => (hs hz).1
  let V := R.e '' D
  have hv : IsOpen V := R.e.isOpen_image_of_subset_source (isOpen_univ.prod Metric.isOpen_ball) hD
  have hzero : range i ⊆ V := by
    rintro _ ⟨y, rfl⟩
    exact ⟨(y, 0), ⟨mem_univ _, Metric.mem_ball_self ha⟩, R.center y⟩
  have hvu : V ⊆ U := image_subset_iff.mpr fun _ hz => (hs hz).2
  have hA : V \ range i ⊆ U \ range i := sdiff_subset_sdiff_left hvu
  have hW : U \ range i ⊆ (V \ range i) ∪ (closure U \ V) := by
    intro x hx
    by_cases h : x ∈ V
    · exact Or.inl ⟨h, hx.2⟩
    · exact Or.inr ⟨subset_closure hx.1, h⟩
  have hΦ : ContinuousOn Φ (closure U \ V) :=
    hc.mono fun _ hx => ⟨hx.1, fun he => hx.2 (hzero he)⟩
  let P := R.polar ha hD
  exact (Collar.connected_high_levels Prod.fst continuous_fst isOpenMap_fst directionFiber
    P hℓ hA hW (hk.diff hv) hΦ).and (Collar.compact_high_levels P hℓ hA hW (hk.diff hv) hΦ)

include R in
/-- The disk images form a basis as in §3. Only the differential-geometric
implication from a local superlevel description to the boundary condition
is needed. Compactness and both connectedness assertions are conclusions. -/
theorem hasBasis [CompactSpace Y] [ConnectedSpace Y] [T2Space M] (hℓ : 0 < ℓ)
    {ρ : M → ℝ} (hρ : {x | ρ x = 0} = range i) (hclosed : IsClosed (range i))
    {W : Set M} (hWo : IsOpen W) (hW : range i ⊆ W)
    {strong : Set M → Prop} (hstrong : ∀ U, IsOpen U → LocalSuperlevel i Φ W U → strong U) :
    Gamma.HasBasis ρ strong := by
  intro Z hZo hZ
  rw [hρ] at hZ
  obtain ⟨a, ha, hA⟩ := R.uniform_disk (hZo.inter hWo) (subset_inter hZ hW)
  obtain ⟨r, hr, hra⟩ := exists_between ha
  let D (s : ℝ) := (univ : Set Y) ×ˢ Metric.ball (0 : ℂ) s
  let K := (univ : Set Y) ×ˢ Metric.closedBall (0 : ℂ) r
  have hcl : closure (D r) = K := by
    unfold D K
    rw [closure_prod_eq, closure_univ, closure_ball _ hr.ne']
  have hK : K ⊆ D a := fun _ hz => ⟨hz.1, Metric.closedBall_subset_ball hra hz.2⟩
  have hd : D r ⊆ K := fun _ hz => ⟨hz.1, Metric.ball_subset_closedBall hz.2⟩
  have hS : D a ⊆ R.e.source := fun _ hz => (hA hz).1
  let U := R.e '' D r
  let V := R.e '' D a \ range i
  have hu : IsOpen U := R.e.isOpen_image_of_subset_source
    (isOpen_univ.prod Metric.isOpen_ball) (hd.trans (hK.trans hS))
  have hv : IsOpen V := (R.e.isOpen_image_of_subset_source
    (isOpen_univ.prod Metric.isOpen_ball) hS).sdiff hclosed
  have hz : range i ⊆ U := by
    rintro _ ⟨y, rfl⟩
    exact ⟨(y, 0), ⟨mem_univ _, Metric.mem_ball_self hr⟩, R.center y⟩
  have hcK : IsCompact (R.e '' K) := (isCompact_univ.prod
    (isCompact_closedBall (0 : ℂ) r)).image_of_continuousOn (R.e.continuousOn.mono (hK.trans hS))
  have hucl : closure U = R.e '' K := by
    apply Set.Subset.antisymm (closure_minimal (image_mono hd) hcK.isClosed)
    rw [← hcl]
    exact (R.e.continuousOn.mono (by rw [hcl]; exact hK.trans hS)).image_closure
  have memU {z : Y × ℂ} (hz' : z ∈ D a) : R.e z ∈ U ↔ ‖z.2‖ < r := by
    constructor
    · rintro ⟨t, ht, he⟩
      have heq := R.e.injOn (hS (hK (hd ht))) (hS hz') he
      subst t
      simpa [Metric.mem_ball] using ht.2
    · exact fun he => ⟨z, ⟨mem_univ _, by simpa [Metric.mem_ball] using he⟩, rfl⟩
  let P := R.polar ha hS
  have hin : r ∈ Ioo 0 P.radius := ⟨hr, hra⟩
  have hfront : frontier U = range (P.point r) := by
    rw [hu.frontier_eq, hucl]
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨⟨y, z⟩, hzz, rfl⟩, hn⟩
      have her : ‖z‖ = r := le_antisymm (by simpa [Metric.mem_closedBall] using hzz.2)
        (not_lt.mp (fun hlt => hn ((memU (hK hzz)).mpr hlt)))
      refine ⟨(y, Circle.exp z.arg), ?_⟩
      change R.e (slice r (y, Circle.exp z.arg)) = R.e (y, z)
      rw [← her]
      simp only [slice, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    · rintro _ ⟨d, rfl⟩
      have hsk : slice r d ∈ K := ⟨mem_univ _, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_slice hr]⟩
      exact ⟨⟨_, hsk, rfl⟩, fun ht => (norm_slice hr d).not_lt ((memU (hK hsk)).mp ht)⟩
  refine ⟨U, ⟨hu, ?_, hρ.symm ▸ hz, hucl.symm ▸ hcK, ?_, hstrong U hu ?_⟩, ?_⟩
  · exact (isConnected_univ.prod (Metric.isConnected_ball hr)).image R.e
      (R.e.continuousOn.mono (hd.trans (hK.trans hS)))
  · rw [hfront]
    exact isConnected_range (P.continuous_slice r hin)
  · refine ⟨V, (r ^ (2 * ℓ))⁻¹, hv, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨⟨z, h, rfl⟩, hn⟩
      exact ⟨(hA h).2.2, hn⟩
    · rw [hfront]
      exact range_subset_iff.mpr (P.lands r hin)
    · rw [hfront]
      rintro _ ⟨d, rfl⟩
      exact P.normal_form r hin d
    · ext x
      change (x ∈ U ∧ x ∈ V) ↔ x ∈ V ∧ _
      rw [and_comm]
      refine and_congr_right fun hx => ?_
      obtain ⟨⟨z, hz', rfl⟩, hn⟩ := hx
      have hnz : z.2 ≠ 0 := fun he => hn ⟨z.1, by rw [← R.center z.1, ← he]⟩
      rw [memU hz', R.radial z (hS hz') hnz, inv_lt_inv₀ (pow_pos hr _)
        (pow_pos (norm_pos_iff.mpr hnz) _),
        pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le (Nat.mul_pos (by decide) hℓ).ne']
  · rw [hucl]
    exact image_subset_iff.mpr fun _ h => (hA (hK h)).2.1

end Radial

section Normal

open ANNS

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace Y] [ConnectedSpace Y]

set_option maxHeartbeats 1200000

/-- The remaining normal-form hypothesis is local on the *normal bundle*.
It includes a smooth trivialization in the degree-zero case, used here only
as a topological chart. It does not supply a radius, a parametrization of any
level set, or a homeomorphism onto a neighborhood in the ambient manifold. -/
def MorseBottInput (E F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace F Y] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [FiniteDimensional ℝ E] (i : Y → M) (Φ : M → ℝ) (ℓ : ℕ) : Prop :=
  ∀ g : NativeMetric E M, ∃ e : OpenPartialHomeomorph (Y × ℂ) (normalSet g F i),
    (∀ y, (y, 0) ∈ e.source ∧ e (y, 0) = zeroSection g F i y) ∧
    ∀ z ∈ e.source, z.2 ≠ 0 → Φ (onNormal g F i (e z)) = (‖z.2‖ ^ (2 * ℓ))⁻¹

omit [CompactSpace Y] in
/-- Compose the normal-form chart with the ANNS normal exponential chart.
Only the intersection of the two chart domains is used. -/
theorem radial_of_normal (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)
    (hmb : MorseBottInput E F i Φ ℓ) : Nonempty (Radial i Φ ℓ) := by
  obtain ⟨g, N, _⟩ := tubular_neighborhood hi
  obtain ⟨e, he, hf⟩ := hmb g
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  let f := N.toChart (zeroSection g F i y₀)
  refine ⟨⟨e.trans f, ?_, ?_, ?_⟩⟩
  · intro y
    refine ⟨(he y).1, ?_⟩
    change e (y, 0) ∈ N.source
    rw [(he y).2]
    exact N.contains y
  · intro y
    change onNormal g F i (e (y, 0)) = i y
    rw [(he y).2]
    exact Neighborhood.on_zero y
  · exact fun z hz hz0 => hf z hz.1 hz0

/-- v7, Lemma 3.1, lines 909–925. The outside region is controlled by
continuity on the closure of the prescribed neighborhood away from the curve.
The conclusion concerns the full level inside that neighborhood. -/
theorem high_levels_of_normal (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)
    (hmb : MorseBottInput E F i Φ ℓ) (hℓ : 0 < ℓ) {U : Set M}
    (ho : IsOpen U) (hU : range i ⊆ U) (hk : IsCompact (closure U))
    (hc : ContinuousOn Φ (closure U \ range i)) :
    ∀ᶠ c : ℝ in atTop, IsConnected {x ∈ U \ range i | Φ x = c} ∧
      IsCompact {x ∈ U \ range i | Φ x = c} := by
  obtain ⟨R⟩ := radial_of_normal hi hmb
  exact R.high_levels hℓ ho hU hk hc

/-- The basis input at a torsion parameter for the Baire argument in §3,
given a normal form and a criterion for the boundary Levi sign. -/
theorem hasBasis_of_normal (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)
    (hmb : MorseBottInput E F i Φ ℓ) (hℓ : 0 < ℓ) {ρ : M → ℝ}
    (hρ : {x | ρ x = 0} = range i) {W : Set M} (hWo : IsOpen W) (hW : range i ⊆ W)
    {strong : Set M → Prop} (hstrong : ∀ U, IsOpen U → LocalSuperlevel i Φ W U → strong U) :
    Gamma.HasBasis ρ strong := by
  obtain ⟨R⟩ := radial_of_normal hi hmb
  exact R.hasBasis hℓ hρ (isCompact_range hi.contMDiff.continuous).isClosed hWo hW hstrong

end Normal

end DivisorNeighborhoods.Tube
