module

public import Bridges.CurveIntrinsicV7
public import UedaTypeLinearization.CoverConstruction.ConormalSheafModel

/-!
# The normal bundle input of Theorem 1.3 (2)

For a reduced smooth curve, compare a unitary frame of the normal line
with a local equation of the divisor. Work with the dual of the conormal
sheaf of actual holomorphic germs. The frame is first lifted locally, then
the two generators in (4.6) are compared on a smaller open set.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Ueda Set Filter
open Bundle Kahler Assembly CurveEquations
open scoped Topology Manifold ContDiff ENat ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000

variable {X : Type} [TopologicalSpace X]

/-- Local holomorphic normal frames, written as linear functionals on
the conormal modules. The change of frame at a stalk is the germ of a
unitary constant, which may vary across components of an overlap. -/
structure UnitaryNormal [ChartedSpace (H 2) X] [IsManifold 𝓘(ℂ,H 2) ∞ X]
    (Y : Set X) (J : Type) where
  V : J → TopologicalSpace.Opens Y
  cover : ∀ q : Y, ∃ i, q ∈ V i
  frame : ∀ i, Conormal.Frame (E := H 2) Y (V i)
  unit : ∀ i j (q : Y) (hi : q ∈ V i) (hj : q ∈ V j), ∃ c : ℂ, ‖c‖ = 1 ∧
    ((frame i).atPoint ⟨q,hi⟩).symm.toLinearMap =
      Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ,H 2) Y q.val)
        (holomorphicConstant 𝓘(ℂ,H 2) ({q.val} : Set X) c) •
          ((frame j).atPoint ⟨q,hj⟩).symm.toLinearMap

/-- Apply a normal frame to the identity between two local expressions
for the conormal class of a divisor equation. -/
private theorem dual_change {R : Type*} [CommRing R] (I : Ideal R)
    (F G : ConormalFrame I) (c a b t : R) (u v : I)
    (hd : F.symm.toLinearMap = Ideal.Quotient.mk I c • G.symm.toLinearMap)
    (hu : I.toCotangent u = F 1) (hv : I.toCotangent v = G 1)
    (he : a * u.val = t * (b * v.val)) :
    Ideal.Quotient.mk I a = Ideal.Quotient.mk I (c * (t * b)) := by
  have h : Ideal.Quotient.mk I a • F 1 =
      Ideal.Quotient.mk I t • (Ideal.Quotient.mk I b • G 1) := by
    rw [← hu, ← hv]
    change a • I.toCotangent u = t • (b • I.toCotangent v)
    rw [← map_smul, ← map_smul, ← map_smul]
    exact congrArg I.toCotangent (Subtype.ext he)
  have e := congrArg F.symm.toLinearMap h
  rw [LinearMap.map_smul, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    smul_eq_mul, mul_one] at e
  rw [e]
  change F.symm.toLinearMap _ = _
  rw [hd, LinearMap.smul_apply, LinearMap.map_smul, LinearMap.map_smul,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mul_one, map_mul, map_mul]

variable {A : ComplexGeometry.Atlas X} (h : A.Pure 2)
    [T2Space X] [SecondCountableTopology X] {D : Weil.Divisor A.object}
    (hd : Weil.Effective D) (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D)) (hY : IsCompact (supportOf A D))

include hred hY in
/-- On a small ambient open set, the divisor equation is a nowhere zero
holomorphic factor times a representative of the chosen conormal frame. -/
private theorem lift_frame (F : WeilFrames A D) (p : supportOf A D) :
    letI := h.charted
    letI := h.complex ∞
    let Y := supportOf A D
    ∀ (V : TopologicalSpace.Opens Y) (B : Conormal.Frame (E := H 2) Y V), p ∈ V →
    ∃ (W : Set X) (a : X → ℂ) (ho : IsOpen W) (hsub : W ⊆ F.frames.W p.val)
        (ha : ContMDiffOn 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ a W), p.val ∈ W ∧
      (∀ x ∈ W, a x ≠ 0) ∧
      ∀ q : Y, ∀ hq : q.val ∈ W, ∃ (hi : q ∈ V) (u : centerStalkIdeal 𝓘(ℂ,H 2) Y q.val),
        (centerStalkIdeal 𝓘(ℂ,H 2) Y q.val).toCotangent u = B.atPoint ⟨q,hi⟩ 1 ∧
        (F.frames.equations h).germ p.val q.val (hsub hq) =
          Main.scalarPointGerm _ ho a ha q.val hq * u.val := by
  let := h.charted
  let := h.complex ∞
  intro Y V B hp
  let L := F.frames.bundle h
  let E := F.frames.equations h
  let I := centerStalkIdeal 𝓘(ℂ,H 2) Y p.val
  have hgen : Ideal.span {E.germ p.val p.val (F.mem _)} = I := by
    have hne : D ≠ 0 := fun he => (show Y.Nonempty from ⟨p.val,p.property⟩).ne_empty
      ((Weil.support_empty D).mpr he)
    obtain ⟨Q,hQ,hm⟩ := attained hY hne
    rw [hred Q hQ] at hm
    have ht := F.cofinal h hY p.val p.val (F.mem _) 1
    simp only [hm,Int.toNat_one,one_mul,pow_one] at ht
    exact le_antisymm ht.2 ht.1
  have hfg : I.FG := hgen ▸ Submodule.fg_span_singleton _
  have hI : I ≠ ⊤ := by
    intro he
    have h1 : (1 : Jet.HolGerm (E := H 2) p.val) ∈ I := he.symm ▸ Submodule.mem_top
    exact one_ne_zero ((mem_centerStalkIdeal_representative 𝓘(ℂ,H 2) Y p.val 1
      (fun _ => 1) rfl).mp h1 |>.self_of_nhdsWithin p.property)
  obtain ⟨r⟩ := Conormal.Section.exists_nearRepresentative B.section_ ⟨p,hp⟩
  let u (q : Y) (hq : q.val ∈ r.domain) : centerStalkIdeal 𝓘(ℂ,H 2) Y q.val :=
    ⟨Main.scalarPointGerm _ r.isOpen r.func r.holomorphic _ hq,
      scalarPointGerm_mem_center_of_vanishing Y _ r.isOpen r.func r.holomorphic
        r.vanishes q.val ⟨q.property,hq⟩⟩
  have hu (q : Y) (hq : q.val ∈ r.domain) :
      (centerStalkIdeal 𝓘(ℂ,H 2) Y q.val).toCotangent (u q hq) =
        B.atPoint ⟨q,r.trace_subset q.val ⟨q.property,hq⟩⟩ 1 :=
    (r.represents q.val ⟨q.property,hq⟩).trans (B.basis _)
  have hz := conormal_lift_generates I hI hfg (B.atPoint ⟨p,hp⟩)
    (u p r.point_mem) (hu p r.point_mem)
  obtain ⟨W,a,ho,hpW,hsub,ha,hne,he⟩ := Main.exists_local_unit_factor_of_pointIdeal_eq
    (E.w p.val) r.func _ ((L.isOpen p.val).inter r.isOpen)
    ((E.hol _).mono inter_subset_left) (r.holomorphic.mono inter_subset_right)
    p.val ⟨F.mem _,r.point_mem⟩ (hgen.trans hz.symm)
  refine ⟨W,a,ho,hsub.trans inter_subset_left,ha,hpW,hne,?_⟩
  intro q hq
  have hq' := (hsub hq).2
  refine ⟨r.trace_subset q.val ⟨q.property,hq'⟩,u q hq',hu q hq',?_⟩
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [ho.eventually_mem hq] with z hz
  exact he z hz

include hred hY in
/-- Identify the restricted divisor line with the normal line in the
frames of the v7 divisor construction. Only the normal frames are given. -/
theorem unitaryOnCurve_of_normal (J : Type) :
    letI := h.charted
    letI := h.complex ∞
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    UnitaryNormal Y J →
    ∃ U : Y → Set Y, (∀ p, IsOpen (U p)) ∧ (∀ p, p ∈ U p) ∧
      Nonempty (UnitaryOnCurve h hs (F.frames.bundle h) U) := by
  let := h.charted
  let := h.complex ∞
  intro F Y N
  let L := F.frames.bundle h
  let E := F.frames.equations h
  choose i hi using N.cover
  choose W a ho hsub ha hp hne he using fun p : Y =>
    lift_frame h hred hY F p _ (N.frame (i p)) (hi p)
  let U (p : Y) := (Subtype.val : Y → X) ⁻¹' W p
  refine ⟨U,fun p => (ho p).preimage continuous_subtypeVal,hp,⟨{
    index := Subtype.val
    sub := fun p _ hq => hsub p hq
    a := fun p q => a p q.val
    ne := fun p q hq => hne p q.val hq
    good := ?_
    unit := ?_
  }⟩⟩
  · intro p q hq
    refine hs.extension_iff.mpr ⟨a p,?_,Eventually.of_forall fun _ => rfl⟩
    exact (Atlas.good_iff (h.admitted _) (h.mem _)).mpr
      (Coordinates.analytic_pull ((ha p).contMDiffAt ((ho p).mem_nhds hq)))
  intro p r q hq hq'
  obtain ⟨hi',u,hu,heu⟩ := he p q hq
  obtain ⟨hj',v,hv,hev⟩ := he r q hq'
  obtain ⟨c,hc,hd'⟩ := N.unit (i p) (i r) q hi' hj'
  let I := centerStalkIdeal 𝓘(ℂ,H 2) Y q.val
  let f := Main.scalarPointGerm _ (ho p) (a p) (ha p) q.val hq
  let b := Main.scalarPointGerm _ (ho r) (a r) (ha r) q.val hq'
  let g := Main.scalarPointGerm _ ((L.isOpen p.val).inter (L.isOpen r.val))
    (L.g p.val r.val) (L.hol p.val r.val) q.val ⟨hsub p hq,hsub r hq'⟩
  have hg : f * u.val = g * (b * v.val) := by
    rw [← heu, ← hev]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    rw [nhdsSet_singleton]
    filter_upwards [(ho p).eventually_mem hq,(ho r).eventually_mem hq'] with z hz hz'
    exact E.equation _ _ z ⟨hsub p hz,hsub r hz'⟩
  have eq := dual_change I _ _ _ f b g u v hd' hu hv hg
  have hvq : a p q.val = c * (L.g p.val r.val q.val * a r q.val) := by
    have hmem := Ideal.Quotient.eq.mp eq
    have hh := (mem_centerStalkIdeal_representative 𝓘(ℂ,H 2) Y q.val _
      (fun z => a p z - c * (L.g p.val r.val z * a r z)) rfl).mp hmem
    exact sub_eq_zero.mp (hh.self_of_nhdsWithin q.property)
  have hn := congrArg norm hvq
  rw [norm_mul, hc, one_mul] at hn
  change ‖L.g p.val r.val q.val * a r q.val / a p q.val‖ = 1
  rw [norm_div, ← hn, div_self (norm_ne_zero_iff.mpr (hne p _ hq))]

variable [ConnectedSpace X]

include hred hs in
/-- Theorem 1.3 (2) starting with a unitary flat normal line. The two
finite-type growth results cited from Ueda remain explicit inputs. -/
theorem theorem_1_3_2_normal_v7
    (hk : HasKahlerNeighborhood h (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {J : Type} :
    letI := h.charted
    letI := h.complex ∞
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    UnitaryNormal Y J →
    UedaGrowthAtType h Y hY.isClosed →
    ∀ H₀ : Reference (F.frames.bundle h),
      (intrinsicType h Y : ℝ≥0∞) = sInf (curveExponents h Y hY.isClosed
        (H₀.radius F.cover (F.frames.equations h))) := by
  let := h.charted
  let := h.complex ∞
  intro F Y N
  obtain ⟨U,ho,hp,⟨u⟩⟩ := unitaryOnCurve_of_normal h hd hred hs hY J N
  exact theorem_1_3_2_on_curve_v7 h hd hred hs hY hk hcY ho (fun p => ⟨p,hp p⟩) u

end DivisorNeighborhoods.VersionSeven
