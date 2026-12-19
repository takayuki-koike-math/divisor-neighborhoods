module

public import Bridges.TraceFaceMeasureV7

/-!
# ANNS Stokes on a strict sublevel in Lemma 2.3

A coordinate description of a primitive consists of its local exterior
derivative and its outward face coefficient. The surface measure and
the equality of the integrals are constructed from these coefficients.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Faces
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory TopologicalSpace
open ANNS.OrientedAtlasIntegral ANNS.ManifoldExteriorDerivative Kahler Kahler.Boundary
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

local notation "Box" => ANNS.BoxFormStokes.Model

variable {r : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (Box r) X] [IsManifold 𝓘(ℝ, Box r) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f : X → ℝ} {t : ℝ}

/-- An oriented cover adapted to the level. The real part of v is the
positive volume density in the marked charts. -/
structure Charts (r : ℕ) [ChartedSpace (Box r) X] (μ : Measure X) (f : X → ℝ) (t : ℝ) where
  J : Type
  d : J → OpenPartialHomeomorph X (Box r)
  cover : OrientedCover d
  region : BoundaryDomainCharts d {x | f x ≤ t}
  marked : Marked d f t region
  v : J → Box r → ℂ
  volume_eq : VolumeCharts d volume μ v
  continuous : ∀ j, ContinuousOn (v j) (d j).target
  positive : ∀ j y, y ∈ (d j).target → 0 < (v j y).re

open Classical in
def extend {S : Set X} (g : frontier S → ℝ) (x : X) : ℝ :=
  if hx : x ∈ frontier S then g ⟨x,hx⟩ else 0

namespace Charts
variable (D : Charts r μ f t) {S : Set X}

/-- On the closed sublevel read the derivative of a primitive
in volume coordinates. On each oriented boundary face read the primitive
in the same coordinates. These are pointwise requirements. -/
def Reads (a : X → ℝ) (g : frontier S → ℝ) : Prop :=
  ∃ η : Section (E := Box r) (M := X) r,
    (∀ j, ContDiffOn ℝ ∞ (coordinate (D.d j) η) (D.d j).target) ∧
    (∀ j y, y ∈ (D.d j).target → f ((D.d j).symm y) ≤ t →
      derivativeCoefficients D.d η j y = (a ((D.d j).symm y) : ℂ) * D.v j y) ∧
    (∀ j i, D.region.kind j = .boundary i → ∀ y ∈ (D.d j).target, y i = 0 →
      face (D.d j) η i y = (D.v j y).re * extend g ((D.d j).symm y))

omit [IsFiniteMeasureOnCompacts μ] [IsManifold 𝓘(ℝ, Box r) ∞ X]
    [T2Space X] [SigmaCompactSpace X] in
private theorem face_measurable (hf : Continuous f) (hs : {x | f x < t} = S)
    (η : Section (E := Box r) (M := X) r)
    (hη : ∀ j, ContDiffOn ℝ ∞ (coordinate (D.d j) η) (D.d j).target)
    (g : frontier S → ℝ)
    (he : ∀ j i, D.region.kind j = .boundary i → ∀ y ∈ (D.d j).target, y i = 0 →
      face (D.d j) η i y = (D.v j y).re * extend g ((D.d j).symm y)) :
    Measurable (extend g) := by
  classical
  have level (x : X) (hx : x ∈ frontier S) : f x = t :=
    frontier_lt_subset_eq hf (continuous_const (y := t)) (hs.symm ▸ hx)
  have hc : ContinuousOn (extend g) (frontier S) := by
    intro x hx
    obtain ⟨j,hj⟩ := D.cover.covers x
    let e := D.d j
    have hy := e.map_source hj
    have h := D.marked j (e x) hy
    rw [e.left_inv hj,level x hx] at h
    cases hkind : D.region.kind j with
    | inside | outside =>
      rw [hkind] at h
      exact (lt_irrefl t h).elim
    | boundary i =>
      have hform : ContinuousAt (face e η i) (e x) :=
        Complex.continuous_re.continuousAt.comp
          (((faceCoefficient r i).continuous.continuousAt.comp
            ((hη j).continuousOn.continuousAt (e.open_target.mem_nhds hy))).neg)
      have hv : ContinuousAt (fun y => (D.v j y).re) (e x) :=
        Complex.continuous_re.continuousAt.comp
          ((D.continuous j).continuousAt (e.open_target.mem_nhds hy))
      have hd := (hform.div hv (D.positive j _ hy).ne').comp (e.continuousAt hj)
      apply hd.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hx
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (e.open_source.mem_nhds hj)] with z hz hz'
      have hface := D.marked j (e z) (e.map_source hz')
      rw [hkind,e.left_inv hz',level z hz] at hface
      have hread := he j i hkind _ (e.map_source hz') (hface.trans (sub_self t))
      rw [e.left_inv hz'] at hread
      change extend g z = face e η i (e z) / (D.v j (e z)).re
      rw [hread,mul_div_cancel_left₀ _ (D.positive j _ (e.map_source hz')).ne']
  have hm := hc.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const
    isClosed_frontier.measurableSet
  have h0 : (frontier S).piecewise (extend g) (fun _ => (0 : ℝ)) = extend g := by
    funext x
    by_cases h : x ∈ frontier S <;> simp [h,extend]
  exact h0 ▸ hm

/-- Localize every primitive by one smooth cutoff. The derivative on the
closed sublevel and the face coefficient are unchanged. -/
theorem stokes (hf : Continuous f) (hs : {x | f x < t} = S)
    (hc : IsCompact {x | f x ≤ t}) :
    ∃ σ : Measure (frontier S), ∀ a g, Continuous a → D.Reads (S := S) a g →
      (∫ x in S, a x ∂μ) = ∫ x, g x ∂σ := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Box r) X
  obtain ⟨L,hL,hsub,_⟩ := exists_compact_between hc isOpen_univ (subset_univ _)
  let K : Compacts X := ⟨L,hL⟩
  obtain ⟨χ,hzero,hone,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,Box r)
    (n := ⊤) isOpen_interior.isClosed_compl hc.isClosed (subset_compl_iff_disjoint_left.mp
      (show {x | f x ≤ t} ⊆ (interior L)ᶜᶜ by rwa [compl_compl]))
  have hχ (x : X) (hx : f x ≤ t) : ∀ᶠ y in 𝓝 x, χ y = 1 :=
    hone.filter_mono (nhds_le_nhdsSet (show x ∈ {z | f z ≤ t} from hx))
  obtain ⟨σ,hσ⟩ := exists_measure D.region D.cover K D.continuous
    (fun j y hy => (D.positive j y hy).le)
  refine ⟨σ.comap (Subtype.val : frontier S → X),?_⟩
  rintro a g ha ⟨η,hη,hd,hface⟩
  have hg := D.face_measurable hf hs η hη g hface
  let ζ := weightedSection χ η
  have hζ (j : D.J) : ContDiffOn ℝ ∞ (coordinate (D.d j) ζ) (D.d j).target :=
    weighted_coordinate_smooth _ (D.cover.smooth _) χ η (hη j)
  have hK (x : X) (hx : x ∉ K) : ζ x = 0 := by
    have hx' : x ∈ (interior L)ᶜ := fun h => hx (interior_subset h)
    have hz : χ x = 0 := (hzero.filter_mono (nhds_le_nhdsSet hx')).self_of_nhds
    change χ x • η x = 0
    rw [hz]
    exact zero_smul ℝ (η x)
  let z : X → ℂ := fun x => a x
  let b := fun j y => z ((D.d j).symm y) * D.v j y
  have hvol := strict_measure (K := K) D.cover D.volume_eq D.continuous hf
    (Complex.continuous_ofReal.comp ha)
    (fun x hx hx' => (hx (interior_subset (hsub hx'.le))).elim) b (fun _ _ _ => rfl)
  have he := restrict_integral (p := id) (u := f) D.cover D.marked K
    (derivativeCoefficients D.d ζ) b (by
      intro j y hy hy'
      have e : coordinate (D.d j) ζ =ᶠ[𝓝 y] coordinate (D.d j) η := by
        filter_upwards [((D.d j).continuousAt_symm hy).eventually (hχ _ hy')] with w hw
        rw [show ζ = weightedSection χ η from rfl,coordinate_weighted,hw,one_smul]
      refine Eq.trans ?_ (hd j y hy hy')
      unfold derivativeCoefficients
      rw [e.extDeriv_eq])
  have hbulk : (∫ x in {x | f x < t}, z x ∂μ) = D.region.boundaryIntegral D.cover K ζ :=
    (he.trans hvol.2).symm.trans (D.region.stokes D.cover K ζ hζ hK)
  have hreal : (∫ x in S, a x ∂μ) = (D.region.boundaryIntegral D.cover K ζ).re := by
    rw [← hs,← hbulk]
    exact integral_re hvol.1
  refine hreal.trans ((hσ ζ hζ hK (extend g) hg ?_).trans ?_)
  · intro j i hi y hy hy'
    have h := marked_value (p := id) (u := f) D.marked hi hy
    rw [id_eq,hy',sub_zero] at h
    rw [show ζ = weightedSection χ η from rfl,face_weight,(hχ _ h.le).self_of_nhds,
      one_mul,hface j i hi y hy hy']
  have hv : g = fun x : frontier S => extend g x.val :=
    funext fun x => by simp only [extend,dite_eq_left x.property]
  refine Eq.trans ?_ (congrArg (fun w => ∫ x, w x ∂σ.comap (Subtype.val : frontier S → X)) hv.symm)
  rw [integral_subtype_comap isClosed_frontier.measurableSet,← integral_indicator
    isClosed_frontier.measurableSet]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ frontier S <;> simp [extend,hx]

end Charts
end DivisorNeighborhoods.Trace.Faces
