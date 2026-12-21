module

public import Bridges.BetaApplication
public import Bridges.BetaNormal

/-!
# Class (β) has infinite type

Divide the local equations of the reduced divisor by the nonvanishing
holomorphic functions giving the unitary frames. On an overlap the new
equations differ by a locally constant unitary multiplier. Thus the
same finite defining system works at every order with zero remainder.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture VersionSeven VersionSeven.CurveEquations Set Filter
open scoped Topology Manifold ContDiff ENat Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (p : A.Pure 2) (D : Weil.Divisor A.object)
    (hd : Weil.Effective D) (hk : IsCompact (supportOf A D))
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D)) (hflat : FlatNear p D hd)

include hd hk hred hs hflat

/-- The unitary multipliers are constant as germs, so the transition
identity holds exactly before truncating to any given finite order. -/
theorem intrinsicOrder_of_flatNear (n : ℕ) : intrinsicOrder p (supportOf A D) n := by
  let := p.charted
  let := p.complex ∞
  obtain ⟨Ω,hi,h⟩ := hflat
  let := (OnOpen.pure 2 Ω).charted
  let := (OnOpen.pure 2 Ω).complex ∞
  let Y := supportOf A D
  let W := WeilFrames.choose A hd
  let L := W.frames.bundle p
  let e := W.frames.equations p
  obtain ⟨F⟩ := h
  let U : Ω → Set X := fun i => Subtype.val '' F.U i
  have ho (i : Ω) : IsOpen (U i) := Ω.isOpen.isOpenMap_subtypeVal _ (F.isOpen i)
  have hmem (i z : Ω) : z.val ∈ U i ↔ z ∈ F.U i := Subtype.val_injective.mem_set_image
  have hsub (i : Ω) : U i ⊆ W.frames.W (F.i i) := by
    rintro _ ⟨x,hx,rfl⟩
    exact F.sub i hx
  choose f hf he using fun i => descend_equation (F.isOpen i) (F.hol i)
  have hne (i : Ω) : ∀ x ∈ U i, f i x ≠ 0 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [he]
    exact F.ne i x hx
  let a (i : Ω) : Transverse Y := quotient Y (ho i) (e.w (F.i i)) (f i)
    ((e.hol _).mono (hsub i)) (hf i) (hne i) (fun x hx => e.support _ x (hsub i hx))
    (fun _ hx hy => curve_equation_regular p W hk hred hs hy (hsub i hx))
  have hcov : Y ⊆ ⋃ i, U i := by
    intro x hx
    let z : Ω := ⟨x,hi hx⟩
    exact mem_iUnion.mpr ⟨z,(hmem z z).mpr (F.mem z)⟩
  obtain ⟨S,hS⟩ := hk.elim_finite_subcover U ho hcov
  refine ⟨S,inferInstance,fun j => a j.val,?_,?_⟩
  · intro q
    obtain ⟨j,hj,hq⟩ := mem_iUnion₂.mp (hS q.property)
    exact ⟨⟨j,hj⟩,hq⟩
  intro j k q hj hk'
  let z : Ω := ⟨q.val,hi q.property⟩
  have hz : z ∈ F.U j.val ∩ F.U k.val :=
    ⟨(hmem j.val z).mp hj,(hmem k.val z).mp hk'⟩
  have hopen := (F.isOpen j.val).inter (F.isOpen k.val)
  have ht := Ueda.locallyConstant_on_open_eventually_eq _ hopen _
    (F.t.toComplex_locallyConstant F.U j.val k.val) z hz
  refine ⟨_,F.t.toComplex_unit F.U j.val k.val z,fun _ => 0,
    Eventually.of_forall (fun _ => contMDiffAt_const),?_⟩
  rw [← Ω.isOpenEmbedding'.map_nhds_eq z,Filter.eventually_map]
  filter_upwards [hopen.eventually_mem hz,ht] with x hx htx
  rw [mul_zero,sub_eq_zero]
  change F.t.toComplex F.U j.val k.val z * (e.w (F.i k.val) x.val / f k.val x.val) =
    e.w (F.i j.val) x.val / f j.val x.val
  rw [← htx,he,he,e.equation _ _ _ ⟨F.sub _ hx.1,F.sub _ hx.2⟩,← mul_div_assoc,
    div_eq_div_iff (F.ne _ _ hx.2) (F.ne _ _ hx.1),mul_right_comm,mul_comm _ (F.a j.val x),
    F.compatible _ _ x hx]
  change (L.g (F.i j.val) (F.i k.val) x.val * F.a k.val x) * e.w (F.i k.val) x.val = _
  rw [mul_right_comm]

/-- In particular the class (β) condition implies infinite Ueda type
in the intrinsic definition used for Theorem 1.3 (2). -/
theorem intrinsicType_of_flatNear : intrinsicType p (supportOf A D) = ⊤ := by
  apply top_unique
  apply ENat.forall_natCast_le_iff_le.mp
  intro n _
  have horder := intrinsicOrder_of_flatNear p D hd hk hred hs hflat (n+1)
  unfold intrinsicType
  exact le_iSup_of_le n (le_iSup_of_le horder le_self_add)

end DivisorNeighborhoods.Trace
