module

public import Bridges.CenteredBounds
public import Bridges.TraceOpenMetricV7

/-!
# The Kähler neighborhood at the end of §3

The local potentials have a common Levi form. Its positivity on the
curve persists by compactness of the unit sphere in a fixed chart. In
the open set where it is positive we use the original surface charts,
so that the form can be used directly in Theorem 1.1.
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
set_option synthInstance.maxHeartbeats 200000

variable {X J : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    [IsManifold 𝓘(ℂ,H 2) ∞ X]

namespace Potentials

private theorem positive_near {f : X → ℝ} {x : X}
    (hs : ∀ᶠ y in 𝓝 x, SmoothAt (H 2) f y)
    (hp : ∀ v, v ≠ 0 → 0 < thetaEntry (levi (H 2) f x) v) :
    ∀ᶠ y in 𝓝 x, ∀ v, v ≠ 0 → 0 < thetaEntry (levi (H 2) f y) v := by
  let c := chartAt (H 2) x
  have hx : x ∈ c.source := mem_chart_source _ _
  let L := Connection.ddc (localFn (H 2) f x) ∘ c
  have hL : ContinuousAt L x :=
    (Gluing.smooth_ddc hs.self_of_nhds).1.continuousAt.comp (c.continuousAt hx)
  have ht : Continuous (fun q : X × H 2 => ![q.2, Complex.I • q.2]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_snd
    · exact continuous_snd.const_smul Complex.I
  let : ProperSpace (H 2) := FiniteDimensional.proper ℝ (H 2)
  have hu : ∀ᶠ y in 𝓝 x, ∀ v ∈ Metric.sphere (0 : H 2) 1, 0 < thetaEntry (L y) v := by
    apply (isCompact_sphere (0 : H 2) 1).eventually_forall_of_forall_eventually
    intro v hv
    have h₀ : v ≠ 0 := by intro he; simp [he] at hv
    have hp' : 0 < thetaEntry (L x) v := hp v h₀
    have hc : ContinuousAt (fun q : X × H 2 => thetaEntry (L q.1) q.2) (x,v) :=
      Complex.continuous_re.continuousAt.comp
        ((hL.comp (x := (x,v)) continuousAt_fst).eval ht.continuousAt)
    exact hc.eventually (lt_mem_nhds hp')
  filter_upwards [c.open_source.eventually_mem hx,hs,hu] with y hy hf hunit
  intro v hv
  rw [Background.line_transport hy _ _ (hf.levi_change hy)]
  let A := change (H 2) y x
  have hA : Function.Injective A := by
    change Function.Injective (A : H 2 →ₗ[ℝ] H 2)
    exact LinearMap.injective_iff_surjective.mpr (change_surjective hy)
  have hn := norm_pos_iff.mpr ((map_ne_zero_iff _ hA).mpr hv)
  have hv' : ‖A v‖⁻¹ • A v ∈ Metric.sphere (0 : H 2) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  specialize hunit _ hv'
  rw [line_real_smul] at hunit
  exact pos_of_mul_pos_right hunit (sq_nonneg _)

variable (U : J → Set X) (φ : J → X → ℝ)
    (ho : ∀ i, IsOpen (U i))
    (hs : ∀ i x, x ∈ U i → SmoothAt (H 2) (φ i) x)
    (he : ∀ i j x, x ∈ U i → x ∈ U j → levi (H 2) (φ i) x = levi (H 2) (φ j) x)

def locus : Set X :=
  {x | ∃ i, x ∈ U i ∧ ∀ v, v ≠ 0 → 0 < thetaEntry (levi (H 2) (φ i) x) v}

include ho hs in
theorem open_locus : IsOpen (locus U φ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨i,hi,hp⟩
  have hu := (ho i).eventually_mem hi
  filter_upwards [hu,positive_near (hu.mono (hs i)) hp] with y hy h
  exact ⟨i,hy,h⟩

/-- In a fixed chart the expression of the local (1,1)-form does not
depend on the potential used to compute it. -/
private theorem agree {x y : X} {f g : X → ℝ}
    (hy : x ∈ (chartAt (H 2) y).source)
    (hf : SmoothAt (H 2) f x) (hg : SmoothAt (H 2) g x)
    (h : levi (H 2) f x = levi (H 2) g x) :
    Connection.ddc (localFn (H 2) f y) (chartAt (H 2) y x) =
    Connection.ddc (localFn (H 2) g y) (chartAt (H 2) y x) := by
  rw [hf.levi_change hy, hg.levi_change hy] at h
  ext v
  choose w hw using fun i => change_surjective hy (v i)
  have hh : change (H 2) x y ∘ w = v := funext hw
  rw [← hh]
  exact congrArg (fun a : Piece (H 2) 2 => a w) h

include ho hs he in
theorem realize (W : TopologicalSpace.Opens X) (hW : (W : Set X) ⊆ locus U φ) :
    ∃ k : Kahler.Background (H 2) W, k.IsKahler ∧
      ∀ i (x : W), x.val ∈ U i → k.coeff x x = levi (H 2) (φ i) x.val := by
  choose i hi hpos using fun x : W => hW x.property
  let a (x y : W) := Connection.ddc (localFn (H 2) (φ (i y)) x.val) (chartAt (H 2) x.val y.val)
  have hg (x : W) :
      a x =ᶠ[𝓝 x] Connection.ddc (localFn (H 2) (φ (i x)) x.val) ∘
        chartAt (H 2) x.val ∘ (Subtype.val : W → X) := by
    let c := chartAt (H 2) x.val
    filter_upwards [continuous_subtypeVal.continuousAt.eventually
      ((c.open_source.eventually_mem (mem_chart_source (H 2) x.val)).and
        ((ho (i x)).eventually_mem (hi x)))] with y hy
    exact agree hy.1 (hs _ _ (hi y)) (hs _ _ hy.2) (he _ _ _ (hi y) hy.2)
  have hs' (x : W) := Gluing.smooth_ddc (hs _ _ (hi x))
  have hcont (x : W) : ContinuousAt (a x) x := by
    have hc := (chartAt (H 2) x.val).continuousAt (mem_chart_source _ _)
    have hd : ContinuousAt (chartAt (H 2) x.val ∘ (Subtype.val : W → X)) x :=
      hc.comp continuous_subtypeVal.continuousAt
    exact ((hs' x).1.continuousAt.comp (x := x) hd).congr (hg x).symm
  have htr (z y : W) (hz : z ∈ (chartAt (H 2) y).source) :
      a z z = (a y z).compContinuousLinearMap (change (H 2) z y) := by
    have eq : change (H 2) z y = change (H 2) z.val y.val :=
      Trace.OnOpen.change_eq (n := 2) W z y
    rw [eq]
    exact (hs _ _ (hi z)).levi_change hz.2
  let k : Kahler.Background (H 2) W :=
    ⟨a,fun x => ⟨(hs _ _ (hi x)).real,hpos x⟩,hcont,htr⟩
  have hloc (x : W) :
      k.coeff x ∘ (chartAt (H 2) x).symm =ᶠ[𝓝 (chartAt (H 2) x x)]
      Connection.ddc (localFn (H 2) (φ (i x)) x.val) := by
    let c := chartAt (H 2) x
    have hx : x ∈ c.source := mem_chart_source _ _
    have hc := (c.continuousAt_symm (c.map_source hx)).tendsto
    rw [c.left_inv hx] at hc
    filter_upwards [hc.eventually (hg x), c.open_target.eventually_mem (c.map_source hx)] with y hy ht
    change a x (c.symm y) = _
    rw [hy]
    exact congrArg (Connection.ddc (localFn (H 2) (φ (i x)) x.val)) (c.right_inv ht)
  exact ⟨k,⟨fun x => (hs' x).1.congr_of_eventuallyEq (hloc x),
    fun x => (hloc x).extDeriv_eq.trans (hs' x).2⟩,fun j x hx => he _ _ _ (hi x) hx⟩

end Potentials

/-- Positivity on the curve gives a Kähler form on a neighborhood and
on every smaller open set. The coefficients are the original local Levi
forms even after restriction to a smaller neighborhood. -/
theorem kahler_of_local_potentials {C : Set X}
    (U : J → Set X) (φ : J → X → ℝ)
    (ho : ∀ i, IsOpen (U i)) (hc : C ⊆ ⋃ i, U i)
    (hs : ∀ i x, x ∈ U i → SmoothAt (H 2) (φ i) x)
    (he : ∀ i j x, x ∈ U i → x ∈ U j → levi (H 2) (φ i) x = levi (H 2) (φ j) x)
    (hp : ∀ i x, x ∈ U i → x ∈ C → ∀ v, v ≠ 0 → 0 < thetaEntry (levi (H 2) (φ i) x) v) :
    ∃ V : TopologicalSpace.Opens X, C ⊆ V ∧
      ∀ W : TopologicalSpace.Opens X, W ≤ V →
        ∃ k : Kahler.Background (H 2) W, k.IsKahler ∧
          ∀ i (x : W), x.val ∈ U i → k.coeff x x = levi (H 2) (φ i) x.val := by
  refine ⟨⟨Potentials.locus U φ,Potentials.open_locus U φ ho hs⟩,?_,
    fun W hW => Potentials.realize U φ ho hs he W hW⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
  exact ⟨i,hi,hp i x hi hx⟩

/-- Reuse the coefficients when Theorem 1.1 is applied to the smaller
surface. The atlas generated by its preferred charts has the same
centered charts as the inherited charted space. -/
theorem kahler_onOpen {W : TopologicalSpace.Opens X}
    (k : Kahler.Background (H 2) W) (hk : k.IsKahler) :
    let a := k.coeff
    let q := Trace.OnOpen.pure 2 W
    letI := q.charted
    letI := q.complex ∞
    ∃ k' : Kahler.Background (H 2) W, k'.IsKahler ∧ k'.coeff = a := by
  let a := k.coeff
  have hp := k.pos
  have hc := k.cont
  have ht := k.transport
  have hs := hk.smooth
  have hd := hk.closed
  let q := Trace.OnOpen.pure 2 W
  let := q.charted
  let := q.complex ∞
  exact ⟨⟨a,hp,hc,ht⟩,⟨hs,hd⟩,rfl⟩

end DivisorNeighborhoods.Gamma
