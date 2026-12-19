module

public import Bridges.TraceTensorTestsV7

/-!
# The zero extensions and the two quadratic integrals in Lemma 2.3
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter Bidegree OneOne
open scoped Manifold Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ}

section Extension

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (H n) Y]
    [IsManifold 𝓘(ℂ,H n) ∞ Y]

/-- The boundary regularity input is local. Values of f outside S play no role. -/
def SmoothUpTo (n : ℕ) [ChartedSpace (H n) Y] (S : Set Y) (f : Y → ℝ) : Prop :=
  ∀ x ∈ closure S, ∃ (U : Set Y) (g : Y → ℝ), IsOpen U ∧ x ∈ U ∧
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g U ∧ EqOn g f (U ∩ S)

/-- Glue the local extensions without changing the prescribed values.
For the boundary computation use the closed sublevel as S. -/
theorem SmoothUpTo.glue [T2Space Y] [SigmaCompactSpace Y] {S : Set Y} {f : Y → ℝ}
    (h : SmoothUpTo n S f) :
    ∃ g : Y → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g ∧ EqOn g f S := by
  let := Gluing.real_manifold (H n) Y
  have Hx (x : Y) : ∃ (U : Set Y) (g : Y → ℝ), IsOpen U ∧ x ∈ U ∧
      ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g U ∧ EqOn g f (U ∩ S) := by
    by_cases hx : x ∈ closure S
    · exact h x hx
    exact ⟨(closure S)ᶜ,fun _ => 0,isClosed_closure.isOpen_compl,hx,contMDiffOn_const,
      fun _ hy => (hy.1 (subset_closure hy.2)).elim⟩
  choose U g hopen hx hs he using Hx
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,H n) isClosed_univ
    U hopen (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  let G : Y → ℝ := fun x => ∑ᶠ i, ρ i x • g i x
  have hG : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ G := by
    intro x
    apply ρ.contMDiffAt_finsum (g := g) (n := ⊤)
    exact fun i hi => (hs i).contMDiffAt ((hopen i).mem_nhds (hρ i hi))
  have heq : EqOn G f S := by
    intro x hS
    calc
      G x = ∑ᶠ i, ρ i x • f x := by
        apply finsum_congr
        intro i
        by_cases hi : ρ i x = 0
        · rw [hi,zero_smul,zero_smul]
        rw [he i ⟨hρ i (subset_tsupport _ hi),hS⟩]
      _ = f x := by rw [← finsum_smul,ρ.sum_eq_one (mem_univ x),one_smul]
  exact ⟨G,hG,heq⟩

/-- Glue local extensions to read the Hessian on the open set S.
No assertion about the Hessian of the zero extension of f is used. -/
theorem SmoothUpTo.extension [T2Space Y] [SigmaCompactSpace Y] {S : Set Y} {f : Y → ℝ}
    (h : SmoothUpTo n S f) (ho : IsOpen S) :
    ∃ g : Y → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g ∧ EqOn g f S ∧
      EqOn (levi (H n) g) (levi (H n) f) S := by
  obtain ⟨G,hG,heq⟩ := h.glue
  refine ⟨G,hG,heq,?_⟩
  intro x hx
  have hloc : G =ᶠ[𝓝 x] f := (ho.eventually_mem hx).mono fun _ hy => heq hy
  exact Connection.ddc_congr (Coordinates.pull_eventually (H n) x hloc)

theorem SmoothUpTo.form [T2Space Y] [SigmaCompactSpace Y] {S : Set Y} {f : Y → ℝ}
    (h : SmoothUpTo n S f) (ho : IsOpen S) :
    ∃ a : forms n Y, EqOn a.val (levi (H n) f) S := by
  obtain ⟨g,hg,_,he⟩ := h.extension ho
  exact ⟨⟨_,levi_mem hg⟩,he⟩

end Extension

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {Ω : TopologicalSpace.Opens X}
    [ChartedSpace (H n) Ω] [IsManifold 𝓘(ℂ,H n) ∞ Ω] {κ : Kahler.Form (H n) Ω}
    (R : Reader κ)

open Classical in
/-- Chart values only. The sublevel indicator is applied after taking ddᶜ. -/
def Reader.hessian (f : Ω → ℝ) (x : X) : Fiber n :=
  if h : x ∈ Ω then
    let y : Ω := ⟨x,h⟩
    normalize (κ.toBackground.coeff (R.center y) y)
      (localize (R.center y) y (levi (H n) f y))
  else 0

/-- The coefficient of (ddᶜ f)² ∧ ω^(n−2)/(n−2)! relative to dV. -/
def density (κ : Kahler.Form (H n) Ω) (f : Ω → ℝ) : X → ℝ :=
  extendScalar Ω (traceIntegrand κ.toBackground (LinearEquiv.refl ℂ (H n))
    (levi (H n) f) (levi (H n) f))

omit [TopologicalSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
private theorem square_eq (z : Space μ n) :
    square (trace μ n) z =
      ∫ x, (contract (z x) * contract (z x) - ⟪z x,z x⟫_ℝ) ∂μ := by
  rw [square,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    L2.inner_def,L2.inner_def,← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [trace_ae μ z] with x hx
  rw [hx,Real.inner_apply]

variable [T2Space X] [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X]
    {ι : Type*} [Fintype ι] {V₀ : ι → Set X}
    (w : LocalWeights n Ω V₀) (j₀ j : ι)

omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
/-- Realize Aₖ, its contraction, and both occurrences of the quadratic
form by integration over the sublevel. The trace equation is needed
only inside the open set. -/
theorem Reader.realize (hn : 2 ≤ n) {S : Set X} (ho : IsOpen S) (hk : IsCompact (closure S))
    (hi : closure S ⊆ Ω) {f : Ω → ℝ} (hf : SmoothUpTo n (Subtype.val ⁻¹' S : Set Ω) f)
    {rhs : Lp ℝ 2 μ} (he : ∀ᵐ x ∂μ, x ∈ S →
      extendScalar Ω (curvatureTrace κ.toBackground (levi (H n) f)) x = rhs x) :
    ∃ z : Space μ n, ⇑z =ᵐ[μ] S.indicator (R.hessian f) ∧
      ⇑(trace μ n z) =ᵐ[μ] S.indicator rhs ∧
      square (trace μ n) z = (∫ x in S, density κ f x ∂μ) ∧
      ‖w.weight μ j₀ j (trace μ n z)‖ ^ 2 - ‖weight μ w j₀ j z‖ ^ 2 =
        ∫ x in S, w.φ j x * density κ f x ∂μ := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let : LocallyCompactSpace Ω := ChartedSpace.locallyCompactSpace (H n) Ω
  obtain ⟨a,ha⟩ := hf.form (ho.preimage continuous_subtypeVal)
  have hs : S ⊆ Ω := subset_closure.trans hi
  have hK : IsCompact (Subtype.val ⁻¹' closure S : Set Ω) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,image_preimage_eq_of_subset]
    · exact hk
    · rwa [Subtype.range_val]
  obtain ⟨B,hB⟩ := hK.bddAbove_image (R.norm_continuous hn a).continuousOn
  have hm : MemLp (S.indicator (R.extend a)) 2 μ := by
    rw [memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet]
    have : IsFiniteMeasure (μ.restrict S) :=
      ⟨by simpa using measure_lt_top_mono (μ := μ) subset_closure hk.measure_lt_top⟩
    apply MemLp.of_bound (R.extend_measurable a).aestronglyMeasurable B
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hy : x ∈ Ω := hs hx
    rw [Reader.extend,dite_eq_left hy]
    exact hB (mem_image_of_mem _ (show (⟨x,hy⟩ : Ω) ∈ Subtype.val ⁻¹' closure S from
      subset_closure hx))
  let z := hm.toLp _
  have hz : ⇑z =ᵐ[μ] S.indicator (R.extend a) := hm.coeFn_toLp
  have hh (x : X) (hx : x ∈ S) : R.extend a x = R.hessian f x := by
    have hy : x ∈ Ω := hs hx
    simp only [Reader.extend,Reader.hessian,dite_eq_left hy]
    change normalize _ (localize _ _ (a.val ⟨x,hy⟩)) = _
    rw [ha (show (⟨x,hy⟩ : Ω) ∈ Subtype.val ⁻¹' S from hx)]
  have hd (x : X) (hx : x ∈ S) :
      contract (R.extend a x) * contract (R.extend a x) -
        ⟪R.extend a x,R.extend a x⟫_ℝ = density κ f x := by
    have hy : x ∈ Ω := hs hx
    let y : Ω := ⟨x,hy⟩
    rw [density,extendScalar,dite_eq_left hy,Reader.extend,dite_eq_left hy,
      Reader.value,readAt_contract κ (by omega) (R.inside y),readAt_inner κ hn (R.inside y),
      ← trace_difference κ.toBackground (LinearEquiv.refl ℂ (H n)) a.val a.val a.property.1]
    unfold traceIntegrand
    rw [ha (show y ∈ Subtype.val ⁻¹' S from hx)]
  refine ⟨z,?_,?_,?_,?_⟩
  · filter_upwards [hz] with x hx
    by_cases h : x ∈ S
    · rw [hx,indicator_of_mem h,indicator_of_mem h,hh x h]
    · rw [hx,indicator_of_notMem h,indicator_of_notMem h]
  · filter_upwards [hz,trace_ae μ z,he] with x hx ht hr
    rw [ht,hx]
    by_cases h : x ∈ S
    · have hy : x ∈ Ω := hs h
      let y : Ω := ⟨x,hy⟩
      rw [indicator_of_mem h,indicator_of_mem h,← hr h,Reader.extend,dite_eq_left hy,
        Reader.value,readAt_contract κ (by omega) (R.inside y),extendScalar,dite_eq_left hy]
      unfold curvatureTrace
      rw [ha (show y ∈ Subtype.val ⁻¹' S from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem h,map_zero]
  · rw [square_eq,← integral_indicator ho.measurableSet]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    by_cases h : x ∈ S
    · rw [hx,indicator_of_mem h,indicator_of_mem h,hd x h]
    · simp [hx,h]
  · rw [← trace_weight]
    change square (trace μ n) _ = _
    rw [square_eq,← integral_indicator ho.measurableSet]
    apply integral_congr_ae
    filter_upwards [hz,weight_ae μ w j₀ j z] with x hx hw
    by_cases h : x ∈ S
    · rw [hw,hx,indicator_of_mem h,indicator_of_mem h,← hd x h,map_smul,smul_eq_mul,
        real_inner_smul_left,real_inner_smul_right,← Real.sq_sqrt (w.nonneg j x),
        ← w.root_on j₀ j (hs h)]
      ring
    · simp [hw,hx,h]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {U : Set X}

/-- Classical data for Lemma 2.3. The Stokes formulas refer to the
two integrals on Uₖ. Only the scalar trace equation on Uₖ and local
integration by parts are required of the interior derivatives.
No zero extension of ddᶜ uₖ in L² is supplied. -/
structure Solutions (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (R : Reader κ)
    (w : LocalWeights n Ω V₀) (j : ι) (a : forms n Ω)
    (error : V →L[ℝ] V →L[ℝ] ℝ) (P : SteinPotential n U)
    (rhs : Lp ℝ 2 μ) (d : testsIn (H n) U →ₗ[ℝ] V) (u : V) where
  f : ∀ k (v : P.space d k), OnSublevel μ P rhs d k v → Ω → ℝ
  regular : ∀ k v hv, SmoothUpTo n (Subtype.val ⁻¹' P.sublevel k : Set Ω) (f k v hv)
  equation : ∀ k v hv, ∀ᵐ x ∂μ, x ∈ P.sublevel k →
    extendScalar Ω (curvatureTrace κ.toBackground (levi (H n) (f k v hv))) x = rhs x
  stokes : ∀ k v hv, Nonempty (SublevelStokes P k
    (∫ x in P.sublevel k, density κ (f k v hv) x ∂μ)
    (∫ x in P.sublevel k, w.φ j x * density κ (f k v hv) x ∂μ) (error v v))
  test : ∀ W : Set X, IsOpen W → W ⊆ (Ω : Set X) ∩ {x | w.φ j x ≠ 0} → R.fixed W →
    ∀ g : X → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g → HasCompactSupport g →
    tsupport g ⊆ W → ∀ c : Fiber n, ∃ l : V →L[ℝ] ℝ,
      (∫ x, ⟪R.extend a x,g x • c⟫_ℝ ∂μ) = l u ∧
      ∀ k v hv, tsupport g ⊆ P.sublevel k →
        (∫ x in P.sublevel k, ⟪R.hessian (f k v hv) x,g x • c⟫_ℝ ∂μ) = l v

namespace Solutions

variable {R} {w : LocalWeights n Ω V₀} {j : ι} {a : forms n Ω}
    {error : V →L[ℝ] V →L[ℝ] ℝ} {P : SteinPotential n U}
    {rhs : Lp ℝ 2 μ} {d : testsIn (H n) U →ₗ[ℝ] V} {u : V}
    (q : Solutions μ R w j a error P rhs d u)

include q in
theorem toSublevels (hn : 2 ≤ n) (hi : U ⊆ Ω) (j₀ : ι) :
    Nonempty (Sublevels μ R w j₀ j a error P rhs d u) := by
  have hK (k : ℕ) : closure (P.sublevel k) ⊆ Ω :=
    fun _ hx => hi (P.closed_sublevel k hx).1
  choose A hA using fun k v hv =>
    R.realize μ w j₀ j hn (P.sublevel_open k) (P.compactly_contained k).1
      (hK k) (q.regular k v hv) (q.equation k v hv)
  refine ⟨⟨A,?_,?_⟩⟩
  · intro k v hv
    obtain ⟨he,ht,hs,hw⟩ := hA k v hv
    refine ⟨?_,ht,?_⟩
    · filter_upwards [he] with x hx
      intro h
      rw [hx,indicator_of_notMem h]
    · rw [hs,hw]
      exact q.stokes k v hv
  · intro W ho hi hc g hg hk hs c
    obtain ⟨l,hl,hv⟩ := q.test W ho hi hc g hg hk hs c
    refine ⟨l,hl,?_⟩
    intro k v h hsub
    rw [← hv k v h hsub,← integral_indicator (P.sublevel_open k).measurableSet]
    apply integral_congr_ae
    filter_upwards [(hA k v h).1] with x hx
    by_cases hy : x ∈ P.sublevel k <;> simp [hx,hy]

end Solutions
end DivisorNeighborhoods.Trace.Tensor

