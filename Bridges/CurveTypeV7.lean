module

public import Bridges.CurveGeometryV7
public import ANNS.ChapterIII.SliceExtension

/-!
# The flat extension for a smooth curve in Theorem 1.3 (2)

For the pullback of the flat transition functions in v7, lines 288–296,
one only needs a continuous neighborhood retraction. Construct it in
the local models of ANNS III.2.7 by shrinking the transverse coordinates.

Then use ANNS III.2.8(ii) on the individual frame functions. The final
formula separates the comparison cited from FPLB from Ueda's two
external growth theorems for the usual type.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Ueda Set Filter
open CategoryTheory Bundle Kahler
open scoped Topology Manifold ContDiff ENat ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

section LocalRetraction

variable {X : Type} [TopologicalSpace X] [T2Space X]
    {A : ComplexGeometry.Atlas X} {Y : Set X}

/-- Project the transverse coordinates to zero near one point, using a
cutoff within the chart. The resulting map fixes the whole curve. -/
private theorem local_projection [LocallyCompactSpace X]
    (hs : IsSubmanifold A Y) (x : Y) :
    ∃ f : X → X, Continuous f ∧ (∀ y ∈ Y, f y = y) ∧ ∀ᶠ y in 𝓝 x.val, f y ∈ Y := by
  classical
  obtain ⟨m,r,⟨a⟩⟩ := hs.local_model x
  let e := a.e
  let P := (Slice.incl m r).comp (Slice.first m r)
  have hzero : (0 : H (m+r)) ∈ e.target := a.zero ▸ a.e.map_source a.mem
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hzero)
  let B := Metric.ball (0 : H (m+r)) δ
  let V := e.source ∩ e ⁻¹' (B ∩ P ⁻¹' B)
  have hv : IsOpen V :=
    e.isOpen_inter_preimage (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage P.continuous))
  have hx : x.val ∈ V := by
    refine ⟨a.mem,?_⟩
    change e x.val ∈ B ∧ P (e x.val) ∈ B
    rw [show e x.val = 0 from a.zero,map_zero]
    exact ⟨Metric.mem_ball_self hδ,Metric.mem_ball_self hδ⟩
  obtain ⟨K,hK,hxK,hKV⟩ := exists_compact_subset hv hx
  obtain ⟨ρ,hρ,_,hsupp,hI⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hv hKV
  let L := fun y => (1 - ρ y) • e y + ρ y • P (e y)
  have hit {y} (hy : y ∈ V) : L y ∈ e.target :=
    hsub ((convex_ball _ δ) hy.2.1 hy.2.2 (sub_nonneg.mpr (hI y).2) (hI y).1
      (sub_add_cancel _ _))
  let f := fun y => if y ∈ V then e.symm (L y) else y
  have fe {y} (hy : y ∈ V) : f y = e.symm (L y) := ite_eq_left hy
  have fixed {y} (hy : y ∉ tsupport ρ) : f y = y := by
    by_cases h : y ∈ V
    · rw [fe h]
      simp only [L,image_eq_zero_of_notMem_tsupport hy,sub_zero,one_smul,zero_smul,
        add_zero,e.left_inv h.1]
    exact ite_eq_right h
  refine ⟨f,continuous_iff_continuousAt.mpr ?_,?_,?_⟩
  · intro y
    by_cases hy : y ∈ V
    · have he := e.continuousAt hy.1
      have hρ' := ρ.continuous.continuousAt (x := y)
      have hl : ContinuousAt L y :=
        ((continuousAt_const.sub hρ').smul he).add (hρ'.smul (P.continuous.continuousAt.comp he))
      exact ((e.continuousAt_symm (hit hy)).comp hl).congr_of_eventuallyEq
        ((hv.eventually_mem hy).mono fun _ hz => fe hz)
    exact continuousAt_id.congr_of_eventuallyEq
      (((isClosed_tsupport ρ).isOpen_compl.eventually_mem (mt (@hsupp y) hy)).mono
        fun _ hz => fixed hz)
  · intro y hy
    by_cases hv' : y ∈ V
    · have hp : P (e y) = e y := Slice.incl_first ((a.locus _ hv'.1).mp hy)
      rw [fe hv']
      simp only [L,hp,← add_smul,sub_add_cancel,one_smul,e.left_inv hv'.1]
    exact ite_eq_right hv'
  · filter_upwards [mem_interior_iff_mem_nhds.mp hxK] with y hy
    have hy' := hKV hy
    have hρy : ρ y = 1 := hρ hy
    rw [fe hy']
    apply (a.locus _ (e.map_target (hit hy'))).mpr
    change Slice.last m r (e (e.symm (L y))) = 0
    rw [e.right_inv (hit hy')]
    simp only [L,hρy,sub_self,zero_smul,one_smul,zero_add]
    exact Slice.last_incl _

/-- Compose finitely many local projections. When one map has sent
a neighborhood into the curve, all later maps fix its image. -/
private theorem project_near_curve [LocallyCompactSpace X] (hs : IsSubmanifold A Y)
    (hc : IsCompact Y) :
    ∃ f : X → X, Continuous f ∧ (∀ y ∈ Y, f y = y) ∧ Y ⊆ interior (f ⁻¹' Y) := by
  let P (S : Set X) := ∃ f : X → X, Continuous f ∧ (∀ y ∈ Y, f y = y) ∧
    ∀ x ∈ S, x ∈ Y → ∀ᶠ y in 𝓝 x, f y ∈ Y
  have hp : P Y := by
    refine hc.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨id,continuous_id,fun _ _ => rfl,fun _ he => he.elim⟩
    · rintro S T hst ⟨f,hf,hfix,hmap⟩
      exact ⟨f,hf,hfix,fun x hx => hmap x (hst hx)⟩
    · rintro S T ⟨f,hf,hfix,hmap⟩ ⟨g,hg,hfix',hmap'⟩
      refine ⟨g ∘ f,hg.comp hf,fun y hy => by rw [Function.comp_apply,hfix y hy,hfix' y hy],?_⟩
      intro x hx hy
      rcases hx with hx | hx
      · filter_upwards [hmap x hx hy] with y h
        rwa [Function.comp_apply,hfix' _ h]
      · have ht : Tendsto f (𝓝 x) (𝓝 x) := by
          simpa only [hfix x hy] using (hf.continuousAt (x := x)).tendsto
        exact ht.eventually (hmap' x hx hy)
    · intro x hx
      obtain ⟨f,hf,hfix,hmap⟩ := local_projection hs ⟨x,hx⟩
      exact ⟨interior (f ⁻¹' Y),mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds
        (mem_interior_iff_mem_nhds.mpr hmap)),f,hf,hfix,
        fun _ hy _ => mem_interior_iff_mem_nhds.mp hy⟩
  obtain ⟨f,hf,hfix,hmap⟩ := hp
  exact ⟨f,hf,hfix,fun x hx => mem_interior_iff_mem_nhds.mpr (hmap x hx hx)⟩

/-- The neighborhood retraction used to extend the flat cocycle in v7.
Values away from the chosen open neighborhood are irrelevant. -/
theorem curve_retraction (h : A.Pure 2) (hs : IsSubmanifold A Y)
    (hc : IsCompact Y) (hn : Y.Nonempty) :
    ∃ N : Set X, IsOpen N ∧ Y ⊆ N ∧ ∃ r : X → Y, ContinuousOn r N ∧ ∀ y : Y, r y = y := by
  classical
  let := h.charted
  let := ChartedSpace.locallyCompactSpace (H 2) X
  obtain ⟨f,hf,hfix,hY⟩ := project_near_curve hs hc
  let N := interior (f ⁻¹' Y)
  let q := fun y : N => (⟨f y,(show N ⊆ f ⁻¹' Y from interior_subset) y.property⟩ : Y)
  let r := Function.extend (Subtype.val : N → X) q (fun _ => ⟨hn.some,hn.some_mem⟩)
  have he : r ∘ (Subtype.val : N → X) = q := Function.extend_comp Subtype.val_injective _ _
  refine ⟨N,isOpen_interior,hY,r,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (r ∘ (Subtype.val : N → X))
    rw [he]
    exact (hf.comp continuous_subtypeVal).subtype_mk _
  · intro y
    have hy : r y.val = q ⟨y.val,hY y.property⟩ := congrFun he ⟨y.val,hY y.property⟩
    rw [hy]
    exact Subtype.ext (hfix y.val y.property)

end LocalRetraction

section Intrinsic
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X} (h : A.Pure 2)
    {Y : Set X} (hs : IsSubmanifold A Y)
    {I K : Type} {V : K → Set X}

/-- A flat frame on each member of a cover of Y, written in a local
frame of the divisor line. The coefficients are holomorphic on Y in
its own atlas. Transitions send coordinates from frame j to frame i. -/
structure CurveFlatFrames
    (L : letI := h.charted
         DivisorNeighborhoods.Flat.LineCocycle (E := H 2) V)
    (U : I → Set Y) (t : Ueda.Flat.Cocycle U) where
  index : I → K
  sub : ∀ i (x : Y), x ∈ U i → x.val ∈ V (index i)
  a : I → Y → ℂ
  good : ∀ i x, x ∈ U i → hs.atlas.Good (a i) x
  ne : ∀ i x, x ∈ U i → a i x ≠ 0
  compatible : letI := h.charted
    ∀ i j x, x ∈ U i → x ∈ U j →
      a i x * t.toComplex U i j x = L.g (index i) (index j) x.val * a j x

/-- Given local holomorphic frames with locally constant unitary
changes of frame on Y, the cocycle and its compatibility with the
divisor frames follow from the transition law for the divisor. -/
theorem curve_frames_of_unitary (U : I → Set Y) :
    letI := h.charted
    ∀ (L : DivisorNeighborhoods.Flat.LineCocycle (E := H 2) V)
      (index : I → K) (a : I → Y → ℂ),
    (∀ i (x : Y), x ∈ U i → x.val ∈ V (index i)) →
    (∀ i x, x ∈ U i → hs.atlas.Good (a i) x) →
    (∀ i x, x ∈ U i → a i x ≠ 0) →
    let t := fun i j (x : Y) => L.g (index i) (index j) x.val * a j x / a i x
    (∀ i j x, x ∈ U i → x ∈ U j → ‖t i j x‖ = 1) →
    (∀ i j, IsLocallyConstant (fun x : ↥(U i ∩ U j) => t i j x.val)) →
    ∃ b : Ueda.Flat.Cocycle U, ∃ c : CurveFlatFrames h hs L U b,
      c.index = index ∧ c.a = a ∧ ∀ i j x, x ∈ U i → x ∈ U j → b.toComplex U i j x = t i j x := by
  let := h.charted
  intro L index a hsub ha hn t hunit hl
  have he (i j x) (hi : x ∈ U i) :
      a i x * t i j x = L.g (index i) (index j) x.val * a j x :=
    mul_div_cancel₀ _ (hn i x hi)
  have law (i j k x) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
      t i j x * t j k x = t i k x := by
    apply mul_left_cancel₀ (hn i x hi)
    rw [← mul_assoc,he i j x hi,mul_assoc,he j k x hj,← mul_assoc,
      L.law _ _ _ _ ⟨⟨hsub i x hi,hsub j x hj⟩,hsub k x hk⟩,he i k x hi]
  let b := Ueda.Flat.Cocycle.ofComplex U t hunit hl law
  have hb (i j x) (hi : x ∈ U i) (hj : x ∈ U j) : b.toComplex U i j x = t i j x := by
    rw [b.toComplex_on U _ _ _ hi hj]
    rfl
  refine ⟨b,⟨index,hsub,a,ha,hn,?_⟩,rfl,rfl,hb⟩
  intro i j x hi hj
  rw [hb i j x hi hj,he i j x hi]

/-- ANNS III.2.8(ii) gives local ambient representatives constant in
the normal variables in a submanifold chart. -/
theorem curve_representative (f : Y → ℂ) (x : Y) (hf : hs.atlas.Good f x) :
    letI := h.charted
    ∃ V : Set X, IsOpen V ∧ x.val ∈ V ∧
      ∃ g : X → ℂ, ContMDiffOn 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ g V ∧
        ∀ y : Y, y.val ∈ V → g y = f y := by
  let := h.charted
  obtain ⟨g,hg,he⟩ := hs.extension_iff.mp hf
  rw [nhds_subtype] at he
  obtain ⟨S,hS,hsub⟩ := mem_comap.mp he
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hg.near hS)
  refine ⟨V,ho,hx,g,?_,fun y hy => hsub (show y.val ∈ S from (hV hy).2)⟩
  intro y hy
  have hgood : A.Good g y := (hV hy).1
  have ha := (Atlas.good_iff (h.admitted y) (h.mem y)).mp hgood
  exact (contMDiffAt_iff.mpr ⟨hgood.continuousAt,ha.contDiffAt.contDiffWithinAt⟩).contMDiffWithinAt

/-- Rewrite the prescribed flat frames in all divisor frames on a common
refinement. The identification is constructed before extending the flat
bundle to a neighborhood. -/
def curve_identification {W : I → Set X} :
    letI := h.charted
    ∀ (L : DivisorNeighborhoods.Flat.LineCocycle (E := H 2) V)
      (t : Ueda.Flat.Cocycle (fun i => (Subtype.val : Y → X) ⁻¹' W i)),
      CurveFlatFrames h hs L _ t → DivisorNeighborhoods.Flat.Identification Y W t L := by
  let := h.charted
  intro L t c
  let b := fun i => Function.extend (Subtype.val : Y → X) (c.a i) (fun _ => 0)
  have hb (i) (x : Y) : b i x.val = c.a i x := Subtype.val_injective.extend_apply _ _ _
  refine ⟨fun i k y => L.g k (c.index i) y * b i y,?_,?_,?_⟩
  · intro i k x hx
    let p : Y := ⟨x,hx.1⟩
    have hi : p ∈ (Subtype.val : Y → X) ⁻¹' W i := hx.2.1
    obtain ⟨S,ho,hp,g,hg,he⟩ := curve_representative h hs _ p (c.good i p hi)
    refine ⟨S ∩ (V k ∩ V (c.index i)),ho.inter ((L.isOpen k).inter (L.isOpen _)),
      ⟨hp,hx.2.2,c.sub i p hi⟩,fun y => L.g k (c.index i) y * g y,
      ((L.hol k _).mono inter_subset_right).mul (hg.mono inter_subset_left),?_⟩
    intro y hy
    exact congrArg (L.g k (c.index i) y * ·)
      ((he ⟨y,hy.1.1⟩ hy.2.1).trans (hb i ⟨y,hy.1.1⟩).symm)
  · intro i k x hx
    let p : Y := ⟨x,hx.1⟩
    exact mul_ne_zero (L.ne _ _ _ ⟨hx.2.2,c.sub i p hx.2.1⟩)
      ((hb i p).symm ▸ c.ne i p hx.2.1)
  · intro i j k l x hi hj
    rw [hb i x,hb j x,mul_assoc,c.compatible i j x hi.1 hj.1,← mul_assoc,
      L.law k (c.index i) (c.index j) _ ⟨⟨hi.2,c.sub i x hi.1⟩,c.sub j x hj.1⟩,
      ← mul_assoc,L.law k l (c.index j) _ ⟨⟨hi.2,hj.2⟩,c.sub j x hj.1⟩]

private theorem curve_identification_cast {W : I → Set X} {U : I → Set Y}
    (hu : U = fun i => (Subtype.val : Y → X) ⁻¹' W i) (t : Ueda.Flat.Cocycle U) :
    letI := h.charted
    ∀ (L : DivisorNeighborhoods.Flat.LineCocycle (E := H 2) V),
      CurveFlatFrames h hs L U t →
        Nonempty (DivisorNeighborhoods.Flat.Identification Y W
          (Eq.mp (congrArg Ueda.Flat.Cocycle hu) t) L) := by
  subst U
  let := h.charted
  intro L a
  exact ⟨curve_identification h hs L t a⟩

end Intrinsic

section Restriction
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure 2)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)
    {I : Type} {W : I → Set X}
    {t : Ueda.Flat.Cocycle (fun i => (Subtype.val : supportOf A D → X) ⁻¹' W i)}

/-- The original identification on the curve induces the isomorphism
on the reduced ringed space Y₀ for the extended cocycle. -/
theorem curve_restriction_iso
    (e : Ueda.Flat.NeighborhoodCocycleExtension (supportOf A D) W t I) :
    letI := h.charted
    let F := WeilFrames.choose A hd
    DivisorNeighborhoods.Flat.Identification (supportOf A D) W t (F.frames.bundle h) →
      Nonempty (Line.onFlat h (Line.supportAnalytic A D) e.isOpen e.covers e.transition 0 ≅
        Line.onDivisor h hd 0) := by
  let := h.charted
  let := h.complex ∞
  intro F a
  let L := F.frames.bundle h
  let p := Line.divisorCommon h hd e.isOpen e.covers e.transition
  let q : Ueda.Flat.NeighborhoodCocycleExtension (supportOf A D) W t (I × X) :=
    ⟨p.domain,p.isOpen,fun i => e.source i.1,fun i x hx => e.subordinate i.1 hx.1,
      p.covers,p.transition,by
        intro i j x hi hj
        exact (Line.refine_apply e.transition F.frames.W i j x.val hi hj).trans
          (e.agrees i.1 j.1 x hi.1 hj.1)⟩
  let c := DivisorNeighborhoods.Flat.comparison L q Prod.snd (fun _ _ hx => hx.2)
  let gen : DivisorNeighborhoods.Flat.CenterGenerator (supportOf A D) c :=
    DivisorNeighborhoods.Flat.centerGenerator L q Prod.snd (fun _ _ hx => hx.2) a
  obtain ⟨z,⟨hz,_⟩,_⟩ := Line.center_section h (Line.supportAnalytic A D) q.covers c gen
  exact ((Line.isomorphic_iff h hd e.isOpen e.covers e.transition 0).mpr ⟨z,hz⟩).map
    (fun i => i.symm)

end Restriction

variable {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure 2)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)

section UsualType
variable {I : Type} {W : I → Set X}
    (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i) (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0))

omit [ConnectedSpace X] in
/-- The comparison with the usual type cited in v7 can be given
order by order. A lift of the prescribed generator is automatically
generating, including in the nonreduced structure sheaf. -/
theorem curveType_iff_lifts (hτ : Line.Generates τ₀) (ℓ : ℕ∞) :
    comparisonType h hd ho hc b τ₀ = (ℓ : ℝ≥0∞) ↔
    ∀ m : ℕ, (m : ℕ∞) < ℓ ↔ ∃ s : Line.H0 (Line.comparisonModule h hd ho hc b m),
      restrictComparison h hd ho hc b m s = τ₀ := by
  classical
  have hgen (m : ℕ) :
      (∃ s : Line.H0 (Line.comparisonModule h hd ho hc b m),
        restrictComparison h hd ho hc b m s = τ₀) ↔
      ¬ liftFails h hd ho hc b τ₀ m := by
    rw [liftFails,not_not]
    exact Line.generating_lift (hy := Line.supportAnalytic A D)
      (hF := (Line.divisorCommon h hd ho hc b).covers) h hτ m
  simp only [hgen]
  unfold comparisonType
  split
  · rename_i ex
    have hf (m : ℕ) : ¬ liftFails h hd ho hc b τ₀ m ↔ m < Nat.find ex := by
      constructor
      · exact fun hn => lt_of_not_ge fun hm =>
          hn (liftFails_mono h hd ho hc b τ₀ hm (Nat.find_spec ex))
      exact fun hm => Nat.find_min ex hm
    simp only [hf]
    induction ℓ using ENat.recTopCoe with
    | top =>
      rw [ENat.toENNReal_top]
      exact iff_of_false (ENNReal.natCast_ne_top _) (fun hp =>
        (lt_irrefl _) ((hp _).mp (ENat.natCast_lt_top (Nat.find ex))))
    | coe k =>
      simp only [ENat.toENNReal_coe,Nat.cast_inj,ENat.natCast_lt_natCast]
      constructor
      · intro he m
        rw [he]
      intro hp
      exact le_antisymm
        (le_of_not_gt fun he => (lt_irrefl _) ((hp k).mpr he))
        (le_of_not_gt fun he => (lt_irrefl _) ((hp _).mp he))
  · rename_i hn
    have hf (m : ℕ) : ¬ liftFails h hd ho hc b τ₀ m := fun he => hn ⟨m,he⟩
    induction ℓ using ENat.recTopCoe with
    | top =>
      exact iff_of_true ENat.toENNReal_top.symm (fun m =>
        iff_of_true (ENat.natCast_lt_top m) (hf m))
    | coe k =>
      rw [ENat.toENNReal_coe]
      exact iff_of_false (ENNReal.natCast_ne_top _).symm
        (fun hp => (lt_irrefl _) ((hp k).mpr (hf k)))

end UsualType

/-- Distance used for both external Ueda assertions. It is fixed on
the surface independently of the flat data and their extension. -/
def surfaceDistance (Y : Set X) : X → ℝ :=
    letI := h.charted
    letI := h.complex ∞
    letI : IsManifold 𝓘(ℝ,H 2) ∞ X := Gluing.real_manifold (H 2) X
    letI : IsManifold 𝓘(ℝ,H 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
    letI := ChartedSpace.locallyCompactSpace (H 2) X
    let g := Classical.choice (surface_metric (X := X))
    letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,H 2) x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    letI := EMetricSpace.ofRiemannianMetric 𝓘(ℝ,H 2) X
    letI := EMetricSpace.toMetricSpace (fun x y : X =>
      isPreconnected_univ.edist_ne_top (mem_univ x) (mem_univ y))
    fun p => Metric.infDist p Y

/-- The comparison type formula with the two cited inputs at a positive
finite type, as in the proof of Theorem 1.3 (2). -/
def CurveTypeFormula (hY : IsCompact (supportOf A D))
    {I : Type} {W : I → Set X} (ho' : ∀ i, IsOpen (W i)) (hc' : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W) : Prop :=
    letI := h.charted
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    letI := h.complex ∞
    let d := surfaceDistance h Y
    let T := Line.H0 (Line.comparisonModule h hd ho' hc' b 0)
    (∃ τ₀ : T, Line.Generates τ₀) ∧ Nonempty (Reference (F.frames.bundle h)) ∧
    ∀ τ₀ : T, Line.Generates τ₀ →
    (∀ k : ℕ, ¬ liftFails h hd ho' hc' b τ₀ k → liftFails h hd ho' hc' b τ₀ (k+1) →
      UedaUpper h hY.isClosed d (k+1) ∧ UedaLower h hY.isClosed d (k+1)) →
    ∀ H₀ : Reference (F.frames.bundle h),
      comparisonType h hd ho' hc' b τ₀ =
        sInf (curveExponents h Y hY.isClosed (H₀.radius F.cover (F.frames.equations h)))

/-- Apply the formula with the usual Ueda type ℓ. The two external
growth assertions here depend only on ℓ and the curve. The separate
comparison input is the characterization cited from FPLB in v7.
It is never necessary to choose compatible lifts at different orders. -/
theorem CurveTypeFormula.of_ueda_type (hY : IsCompact (supportOf A D))
    {I : Type} {W : I → Set X} (ho' : ∀ i, IsOpen (W i)) (hc' : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W) (formula : CurveTypeFormula h hd hY ho' hc' b) (ℓ : ℕ∞) :
    letI := h.charted
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    letI := h.complex ∞
    let d := surfaceDistance h Y
    (∀ k : ℕ, ℓ = ↑(k+1 : ℕ) → UedaUpper h hY.isClosed d (k+1)) →
    (∀ k : ℕ, ℓ = ↑(k+1 : ℕ) → UedaLower h hY.isClosed d (k+1)) →
    ∀ τ₀ : Line.H0 (Line.comparisonModule h hd ho' hc' b 0), Line.Generates τ₀ →
    (∀ m : ℕ, (m : ℕ∞) < ℓ ↔ ∃ s : Line.H0 (Line.comparisonModule h hd ho' hc' b m),
      restrictComparison h hd ho' hc' b m s = τ₀) →
    ∀ H₀ : Reference (F.frames.bundle h),
      (ℓ : ℝ≥0∞) = sInf (curveExponents h Y hY.isClosed
        (H₀.radius F.cover (F.frames.equations h))) := by
  let := h.charted
  intro F Y
  let := h.complex ∞
  intro d upper lower τ₀ hτ htype H₀
  have he := (curveType_iff_lifts h hd ho' hc' b τ₀ hτ ℓ).mpr htype
  refine he.symm.trans (formula.2.2 τ₀ hτ ?_ H₀)
  intro k hk hf
  have hk' := he.symm.trans ((comparisonType_succ_iff h hd ho' hc' b τ₀ k).mpr ⟨hk,hf⟩)
  have hℓ : ℓ = ↑(k+1 : ℕ) := by
    clear upper lower he htype
    induction ℓ using ENat.recTopCoe with
    | top =>
      rw [ENat.toENNReal_top] at hk'
      exact False.elim ((ENNReal.natCast_ne_top _) hk'.symm)
    | coe m =>
      rw [ENat.toENNReal_coe,Nat.cast_inj] at hk'
      exact congrArg Nat.cast hk'
  exact ⟨upper k hℓ,lower k hℓ⟩

/-- Theorem 1.3 (2) starting from the fixed unitary flat structure on
the curve. The cover and its frame functions are given on Y itself.
The neighborhood extension, its identification on Y₀, the comparison
generator, and a reference metric are constructed before invoking
the two local results of Ueda. -/
theorem theorem_1_3_2_curve_v7
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D))
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {U : I → Set (supportOf A D)} (ho : ∀ i, IsOpen (U i))
    (hc : ∀ y : supportOf A D, ∃ i, y ∈ U i)
    (t : Ueda.Flat.Cocycle U) :
    letI := h.charted
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    CurveFlatFrames h hs (F.frames.bundle h) U t →
    ∃ W : I → Set X, (∀ i, IsOpen (W i)) ∧ (Y ⊆ ⋃ i, W i) ∧
    ∃ hu : U = fun i => (Subtype.val : supportOf A D → X) ⁻¹' W i,
    ∃ e : Ueda.Flat.NeighborhoodCocycleExtension Y W (Eq.mp (congrArg Ueda.Flat.Cocycle hu) t) I,
    (∀ i, e.source i = i) ∧
    (∀ i, (Subtype.val : Y → X) ⁻¹' e.domain i = U i) ∧
    let ho' := e.isOpen
    let hc' := e.covers
    let b := e.transition
    Nonempty (Line.onFlat h (Line.supportAnalytic A D) ho' hc' b 0 ≅ Line.onDivisor h hd 0) ∧
    (∃ τ₀ : Line.H0 (Line.comparisonModule h hd ho' hc' b 0), Line.Generates τ₀) ∧
    Nonempty (Reference (F.frames.bundle h)) ∧
    letI := h.complex ∞
    let d := surfaceDistance h Y
    ∀ ℓ : ℕ∞,
    (∀ k : ℕ, ℓ = ↑(k+1 : ℕ) → UedaUpper h hY.isClosed d (k+1)) →
    (∀ k : ℕ, ℓ = ↑(k+1 : ℕ) → UedaLower h hY.isClosed d (k+1)) →
    ∀ τ₀ : Line.H0 (Line.comparisonModule h hd ho' hc' b 0), Line.Generates τ₀ →
    (∀ m : ℕ, (m : ℕ∞) < ℓ ↔ ∃ s : Line.H0 (Line.comparisonModule h hd ho' hc' b m),
      restrictComparison h hd ho' hc' b m s = τ₀) →
    ∀ H₀ : Reference (F.frames.bundle h),
      (ℓ : ℝ≥0∞) = sInf (curveExponents h Y hY.isClosed
        (H₀.radius F.cover (F.frames.equations h))) := by
  let := h.charted
  intro F Y a
  have ambient (i : I) : ∃ V : Set X, IsOpen V ∧ (Subtype.val : supportOf A D → X) ⁻¹' V = U i :=
    isOpen_induced_iff.mp (ho i)
  choose W hw he using ambient
  have hU : U = fun i => (Subtype.val : supportOf A D → X) ⁻¹' W i := (funext he).symm
  have hcW : Y ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨i,hi⟩ := hc ⟨x,hx⟩
    rw [← he i] at hi
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨N,hN,hi,r,hr,hfix⟩ := curve_retraction h hs hY hcY.nonempty
  let e := flatExtension hw hcW (Eq.mp (congrArg Ueda.Flat.Cocycle hU) t) hN hi r hr hfix
  obtain ⟨c⟩ := curve_identification_cast h hs hU t (F.frames.bundle h) a
  have domains (i : I) : (Subtype.val : Y → X) ⁻¹' e.domain i = U i := by
    rw [← he i]
    ext y
    constructor
    · exact fun hy => hy.1
    intro hy
    refine ⟨hy,hi y.property,?_⟩
    change r y.val ∈ (Subtype.val : Y → X) ⁻¹' W i
    rw [hfix y]
    exact hy
  have he' := curve_restriction_iso h hd e c
  have formula : CurveTypeFormula h hd hY e.isOpen e.covers e.transition :=
    theorem_1_3_2_submanifold_v7 h hd hred hs hk hY hcY e.isOpen e.covers e.transition he'
  refine ⟨W,hw,hcW,hU,e,fun _ => rfl,domains,he',formula.1,formula.2.1,?_⟩
  intro d ℓ
  exact CurveTypeFormula.of_ueda_type h hd hY e.isOpen e.covers e.transition formula ℓ

end DivisorNeighborhoods.VersionSeven
