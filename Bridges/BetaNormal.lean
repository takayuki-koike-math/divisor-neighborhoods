module

public import Bridges.CurveIntrinsicV7
public import Bridges.TraceLineClass

/-!
# Topological triviality of the normal line in the class (β) criterion

At a point of the smooth reduced curve, evaluation by the differential
of a local equation gives the normal coordinate. Differentiating the
transition identity identifies these coordinates with those of the
restricted divisor line.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.CousinData ANNS.ChapterII.Transition
open Lecture VersionSeven VersionSeven.CurveEquations Set Filter
open scoped Topology Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000

variable {X : Type} [TopologicalSpace X]

/-- A nowhere vanishing continuous section of the normal line. In the
centered chart at each point, choose a representative of its tangent
class modulo the tangent to the curve. Continuity is imposed only on
the normal coordinates, in every local defining equation. -/
def TopologicallyTrivialNormal [ChartedSpace (H 2) X] (Y : Set X) : Prop :=
  ∃ v : Y → H 2, ∀ a : Transverse Y,
    ContinuousOn (fun q : Y => a.normal q (v q)) (Subtype.val ⁻¹' a.V) ∧
    ∀ q : Y, q.val ∈ a.V → a.normal q (v q) ≠ 0

variable [T2Space X] [SecondCountableTopology X] {A : ComplexGeometry.Atlas X}

private def normalFrame (p : A.Pure 2) {D : Weil.Divisor A.object} (W : WeilFrames A D)
    (hk : IsCompact (supportOf A D)) (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D)) (i : X) :
    letI := p.charted
    Transverse (supportOf A D) :=
  letI := p.charted
  letI := p.complex ∞
  let L := W.frames.bundle p
  let e := W.frames.equations p
  ⟨W.frames.W i,L.isOpen i,e.w i,e.hol i,e.support i,
    fun _ hi hx => curve_equation_regular p W hk hred hs hx hi⟩

private theorem normal_change (p : A.Pure 2) {D : Weil.Divisor A.object} (W : WeilFrames A D)
    (hk : IsCompact (supportOf A D)) (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D)) (i j : X) (q : supportOf A D)
    (hi : q.val ∈ W.frames.W i) (hj : q.val ∈ W.frames.W j) :
    letI := p.charted
    letI := p.complex ∞
    (normalFrame p W hk hred hs i).normal q =
      ((RealClass.onSet (W.frames.bundle p) W.cover (supportOf A D)).transition i j q).val •
        (normalFrame p W hk hred hs j).normal q := by
  let := p.charted
  let := p.complex ∞
  let L := W.frames.bundle p
  let a := normalFrame p W hk hred hs
  have ho := (L.isOpen i).inter (L.isOpen j)
  have hm := ho.mem_nhds (show q.val ∈ W.frames.W i ∩ W.frames.W j from ⟨hi,hj⟩)
  rw [RealClass.onSet_eq _ _ _ _ _ _ hi hj]
  exact (a j).normal_mul (a i) q hj (L.g i j) ((L.hol i j).contMDiffAt hm)
    (Filter.eventually_of_mem hm (fun z hz => (W.frames.equations p).equation i j z hz))

/-- The identification of the normal line with the restriction of the
divisor line for a smooth reduced curve, applied to a trivialization. -/
theorem trivial_of_normal (p : A.Pure 2) (D : Weil.Divisor A.object) (hd : Weil.Effective D)
    (hk : IsCompact (supportOf A D)) (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D))
    (h : letI := p.charted
         letI := p.complex ∞
         TopologicallyTrivialNormal (supportOf A D)) :
    letI := p.charted
    letI := p.complex ∞
    let W := WeilFrames.choose A hd
    GaugeRelated (RealClass.onSet (W.frames.bundle p) W.cover (supportOf A D))
      (productAtlas (supportOf A D)).cocycle := by
  let := p.charted
  let := p.complex ∞
  intro W
  let Y := supportOf A D
  let L := W.frames.bundle p
  let a := normalFrame p W hk hred hs
  obtain ⟨v,hv⟩ := h
  let c := RealClass.onSet L W.cover Y
  let u : X → Y → ℂˣ := fun i q =>
    if hq : q.val ∈ (a i).V then Units.mk0 _ ((hv (a i)).2 q hq) else 1
  have hu (i : X) (q : Y) (hq : q ∈ c.U i) : (u i q).val = (a i).normal q (v q) := by
    rw [show u i q = _ from dite_eq_left (show q.val ∈ (a i).V from hq)]
    rfl
  have hcont (i : X) : ContinuousOn (u i) (c.U i) := by
    apply Units.isEmbedding_val₀.continuousOn_iff.mpr
    exact (hv (a i)).1.congr (hu i)
  let B : Change (productAtlas Y).cocycle c X :=
    ⟨c.U,c.isOpen_U,c.cover,fun _ => (),id,fun _ => subset_univ _,fun _ => Subset.rfl,u,hcont⟩
  apply GaugeRelated.symm
  apply gauge_of_change B
  intro i j q hi hj
  change u i q * 1 * (u j q)⁻¹ = c.transition i j q
  rw [mul_one,mul_inv_eq_iff_eq_mul]
  apply Units.ext
  have ht := normal_change p W hk hred hs i j q hi hj
  rw [Units.val_mul,hu i q hi,hu j q hj]
  exact congrArg (fun f : H 2 →L[ℂ] ℂ => f (v q)) ht


private theorem representative (d : H 2 →L[ℂ] ℂ) (hd : d ≠ 0) (z : ℂ) :
    ∃ v, d v = z := by
  obtain ⟨w,hw⟩ : ∃ w, d w ≠ 0 := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext h)
  exact ⟨(z / d w) • w,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hw]⟩

/-- A topological trivialization supplies a nonzero system of normal
coordinates. Pick a tangent vector representing the prescribed value
at each point, and use the divisor ideal to pass to every transverse
equation, without requiring a continuous choice of representatives. -/
theorem normal_of_trivial (p : A.Pure 2) (D : Weil.Divisor A.object) (hd : Weil.Effective D)
    (hk : IsCompact (supportOf A D)) (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D))
    (h : letI := p.charted
         letI := p.complex ∞
         let W := WeilFrames.choose A hd
         GaugeRelated (RealClass.onSet (W.frames.bundle p) W.cover (supportOf A D))
           (productAtlas (supportOf A D)).cocycle) :
    letI := p.charted
    letI := p.complex ∞
    TopologicallyTrivialNormal (supportOf A D) := by
  let := p.charted
  let := p.complex ∞
  let W := WeilFrames.choose A hd
  let Y := supportOf A D
  let c := RealClass.onSet (W.frames.bundle p) W.cover Y
  let a := normalFrame p W hk hred hs
  obtain ⟨B,hB⟩ := GaugeRelated.symm h
  let j := fun q : Y => (B.cover q).choose
  have hj (q : Y) : q ∈ B.W (j q) := (B.cover q).choose_spec
  choose v hv using fun q : Y =>
    representative ((a (B.r (j q))).normal q)
      ((a (B.r (j q))).regular q.val (B.right _ (hj q)) q.property) (B.ψ (j q) q).val
  have hv' (i q : Y) (hi : q ∈ B.W i) :
      (a (B.r i)).normal q (v q) = (B.ψ i q).val := by
    have ht := hB i (j q) q hi (hj q)
    change B.ψ i q * 1 * (B.ψ (j q) q)⁻¹ = c.transition (B.r i) (B.r (j q)) q at ht
    rw [mul_one,mul_inv_eq_iff_eq_mul] at ht
    have hchange : (a (B.r i)).normal q =
        (c.transition (B.r i) (B.r (j q)) q).val • (a (B.r (j q))).normal q :=
      normal_change p W hk hred hs _ _ q (B.right _ hi) (B.right _ (hj q))
    rw [hchange,smul_apply,hv,smul_eq_mul,ht,Units.val_mul]
  refine ⟨v,fun b => ?_⟩
  have hloc (q : Y) (hq : q.val ∈ b.V) :
      ContinuousAt (fun z : Y => b.normal z (v z)) q ∧ b.normal q (v q) ≠ 0 := by
    obtain ⟨i,hi⟩ := B.cover q
    obtain ⟨u,hu,he⟩ := curve_coordinate_factor p W hk hred q.property
      (i := B.r i) (B.right i hi) b.isOpen hq b.f b.hol
      (fun z hz hy => (b.locus z hz).mp hy)
    have hh : ∀ᶠ z in 𝓝 q, b.normal z = u z.val • (a (B.r i)).normal z := by
      filter_upwards [(B.opened i).eventually_mem hi,(continuous_subtypeVal.tendsto q).eventually hu,
        (continuous_subtypeVal.tendsto q).eventually he.eventually_nhds] with z hz hz' he'
      exact (a (B.r i)).normal_mul b z (B.right i hz) u hz'
        (he'.mono (fun x hx => hx.trans (mul_comm _ _)))
    have hne : u q.val ≠ 0 := by
      intro he'
      have hz := hh.self_of_nhds
      apply b.regular q.val hq q.property
      change b.normal q = 0
      ext w
      rw [hz,smul_apply,smul_eq_mul,he',zero_mul]
      rfl
    constructor
    · have h₁ : ContinuousAt (fun z : Y => u z.val) q :=
        hu.self_of_nhds.continuousAt.comp continuous_subtypeVal.continuousAt
      have h₂ : ContinuousAt (fun z : Y => (B.ψ i z).val) q :=
        Units.isEmbedding_val₀.continuous.continuousAt.comp
          ((B.cont i).continuousAt ((B.opened i).mem_nhds hi))
      apply (h₁.mul h₂).congr_of_eventuallyEq
      filter_upwards [hh,(B.opened i).eventually_mem hi] with z hz hzi
      change b.normal z (v z) = u z.val * (B.ψ i z).val
      rw [hz,smul_apply,hv' i z hzi,smul_eq_mul]
    · rw [hh.self_of_nhds,smul_apply,hv' i q hi,smul_eq_mul]
      exact mul_ne_zero hne (B.ψ i q).ne_zero
  exact ⟨fun q hq => (hloc q hq).1.continuousWithinAt,fun q hq => (hloc q hq).2⟩

/-- The normal-coordinate definition and the topological triviality
of the restricted line are equivalent for a smooth reduced curve. -/
theorem normal_iff_trivial (p : A.Pure 2) (D : Weil.Divisor A.object) (hd : Weil.Effective D)
    (hk : IsCompact (supportOf A D)) (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D)) :
    letI := p.charted
    letI := p.complex ∞
    let W := WeilFrames.choose A hd
    TopologicallyTrivialNormal (supportOf A D) ↔
      GaugeRelated (RealClass.onSet (W.frames.bundle p) W.cover (supportOf A D))
        (productAtlas (supportOf A D)).cocycle :=
  ⟨trivial_of_normal p D hd hk hred hs,normal_of_trivial p D hd hk hred hs⟩

end DivisorNeighborhoods.Trace
