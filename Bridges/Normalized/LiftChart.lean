module

public import Bridges.Normalized.SuspensionTube

/-!
# Lifted product coordinates on a fiber of the suspension

Restrict the given product chart to the open part of the fiber, lift
the elliptic coordinate and translate by a fixed complex number.
The inverse is holomorphic by the embedding criterion of ANNS III.2.9.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.MarkedFiber
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600

private theorem good_coord {Y : Type} [TopologicalSpace Y] {A : Atlas Y} (k : A.Pure 2)
    {u : Y → ℂ} {x : Y} (h : A.Good u x) :
    letI := k.charted
    letI := SurfaceModel.paired Y
    ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ u x := by
  let := k.charted
  let := SurfaceModel.paired Y
  have ha := (Atlas.good_iff (k.admitted x) (k.mem x)).mp h
  have hu : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ u x :=
    contMDiffAt_iff.mpr ⟨h.continuousAt,ha.contDiffAt.contDiffWithinAt⟩
  exact hu.comp x (SurfaceModel.ofPair x)

private theorem regular_pair {Y : Type} [TopologicalSpace Y] {A : Atlas Y} (k : A.Pure 2)
    {u : ℂ × ℂ → Y} {p : ℂ × ℂ}
    (h : (Atlas.plain 2).RegularAt A (u ∘ SurfaceModel.e) (SurfaceModel.e.symm p)) :
    letI := k.charted
    letI := SurfaceModel.paired Y
    ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ u p := by
  let := k.charted
  let := SurfaceModel.paired Y
  let v := u ∘ SurfaceModel.e
  let q := SurfaceModel.e.symm p
  have h' := (Atlas.regularAt_iff (k.admitted (v q)) (k.mem (v q))).mp h
  have hd : AnalyticAt ℂ (k.coord (v q) ∘ v) q :=
    (analyticAt_pi_iff (f := fun i y => k.coord (v q) (v y) i)).mpr
      fun i => Atlas.plain_iff.mp (h'.2 i)
  have hv : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ,H 2) ∞ v q :=
    contMDiffAt_iff.mpr ⟨h.1,hd.contDiffAt.contDiffWithinAt⟩
  have hc := hv.comp (f := SurfaceModel.e.symm) p
    SurfaceModel.e.symm.contDiff.contMDiff.contMDiffAt
  apply ((SurfaceModel.toPair (v q)).comp (f := v ∘ SurfaceModel.e.symm) p hc).congr_of_eventuallyEq
  exact Eventually.of_forall fun y => congrArg u (SurfaceModel.e.apply_symm_apply y).symm

variable {X : Type} [TopologicalSpace X] {S : TopologicalSpace.Opens ℂ}
    {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K}
    (D : SuspensionCharts X S) (M : TubeMap T (range D.zero))
    {U : Set X} {z : Circle} {A : Atlas (F z)} {k : A.Pure 2}

private theorem fiber_nonempty (T : FamilyTube F K) (z : Circle) : Nonempty (F z) := by
  let p : Square × Circle := (0,z)
  let v : ClosedDisk := ⟨0,by simp⟩
  let c := T.chart p
  let x := c.toOpenPartialHomeomorph.symm (p,v)
  have h : (p,v) ∈ c.target := c.mem_target.mpr (T.mem p)
  have he : T.length x = 0 := ((T.coord p x (c.map_target h)).symm.trans
    (congrArg (fun q : (Square × Circle) × ClosedDisk => ‖(q.2 : ℂ)‖)
      (c.apply_symm_apply h))).trans norm_zero
  have hx : x ∈ range (T.incl z) := by
    rw [T.interior]
    exact ⟨congrArg Prod.snd (c.proj_symm_apply h),he.trans_lt one_pos⟩
  exact ⟨hx.choose⟩

/-- Insert the fixed parameter in a pair of coordinates to recover
the product chart of the threefold. -/
private theorem insert_regular (a : Square) (v : S) (t : ℂ) {p : ℂ × ℂ}
    (hp : p.1 - t ∈ (liftChart a).target) :
    (Atlas.plain 2).RegularAt (SuspensionCharts.model S)
      ((fun y : ℂ × ℂ => (((liftChart a).symm (y.1 - t),v),y.2)) ∘ SurfaceModel.e)
      (SurfaceModel.e.symm p) := by
  let q := SurfaceModel.e.symm p
  let l := liftChart a
  have h : Atlas.line.RegularAt squareAtlas l.symm (p.1 - t) := by
    have hb := Atlas.Descent.backward Atlas.line liftChart lift_mem translations
      (translations a) (l.map_target hp)
    rwa [show liftChart a (l.symm (p.1 - t)) = p.1 - t from l.right_inv hp] at hb
  have ha : Atlas.line.RegularAt squareAtlas l.symm ((SurfaceModel.e q).1 - t) := by
    simpa only [q,ContinuousLinearEquiv.apply_symm_apply] using h
  have h₁ : (Atlas.plain 2).RegularAt Atlas.line (fun y => (SurfaceModel.e y).1 - t) q :=
    Atlas.line_iff.mpr (Atlas.plain_iff.mpr
      (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp
        (SurfaceModel.e.analyticAt q) |>.sub analyticAt_const))
  have h₂ : (Atlas.plain 2).RegularAt (Atlas.line.openAtlas S) (fun _ => v) q :=
    (Atlas.to_open_iff S _).mpr (Atlas.line_iff.mpr (Atlas.good_const _))
  have h₃ : (Atlas.plain 2).RegularAt Atlas.line (fun y => (SurfaceModel.e y).2) q :=
    Atlas.line_iff.mpr (Atlas.plain_iff.mpr
      (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (SurfaceModel.e.analyticAt q)))
  exact ((ha.comp (F := fun y => (SurfaceModel.e y).1 - t) h₁).pair h₂).pair h₃

theorem lift_chart (ho : IsOpen U)
    (he : Set.range (M.total z) = U ∩ D.projection ⁻¹' {(z : ℂ)})
    (hw : A.Regular D.atlas (M.total z)) (hi : Immersive k D.pure (M.total z))
    (i : X) (a : Square) (t : ℂ) (V : Set (F z)) (hv : IsOpen V)
    (hu : ∀ x ∈ V, M.total z x ∈ (D.sheet i).source ∧
      (D.base (M.total z x)).1 ∈ (liftChart a).source) :
    letI := k.charted
    letI := SurfaceModel.paired (F z)
    ∃ c : OpenPartialHomeomorph (F z) (ℂ × ℂ), c.source = V ∧
      (∀ x ∈ V, c x = (liftChart a (D.base (M.total z x)).1 + t,(D.sheet i (M.total z x)).2)) ∧
      ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ c.symm c.target := by
  let := k.charted
  let := SurfaceModel.paired (F z)
  let := fiber_nonempty T z
  let j := M.total z
  have hj : Atlas.Embedding A D.atlas j := by
    refine ⟨fun y => ?_, M.embedding.comp (T.embedding z)⟩
    exact (Atlas.immersionAt_iff (hw y) (k.admitted y) (D.pure.admitted (j y))
      (k.mem y) (D.pure.mem (j y))).mpr (hi y)
  have hm (x : F z) : j x ∈ U ∧ D.projection (j x) = (z : ℂ) := by
    have h : j x ∈ range (M.total z) := mem_range_self x
    rw [he] at h
    exact h
  let v : S := (D.base (j (Classical.arbitrary (F z)))).2
  have hz : (v : ℂ) = z := (hm _).2
  let d := D.sheet i
  let l := liftChart a
  let f (x : F z) := (l (D.base (j x)).1 + t,(d (j x)).2)
  have hf (x : F z) (hx : x ∈ V) : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ f x := by
    obtain ⟨hs,hl⟩ := hu x hx
    have hb := (Atlas.fst squareAtlas (Atlas.line.openAtlas S) _).comp
      ((D.regular_base _).comp (hw x))
    have hr : squareAtlas.RegularAt Atlas.line l (D.base (j x)).1 :=
      Atlas.Descent.forward _ liftChart lift_mem translations (fun q => translations q a) hl
    have h₁ : A.Good (fun y => l (D.base (j y)).1 + t) x :=
      (Atlas.line_iff.mp (hr.comp (F := fun y => (D.base (j y)).1) hb)).add (Atlas.good_const t)
    have h₂ : A.Good (fun y => (d (j y)).2) x :=
      Atlas.line_iff.mp ((Atlas.snd (curveFamily S) Atlas.line _).comp ((D.forward hs).comp (hw x)))
    exact (good_coord k h₁).prodMk_space (good_coord k h₂)
  let s (y : ℂ × ℂ) := ((l.symm (y.1 - t),v),y.2)
  let g := d.symm ∘ s
  let b := Function.invFun j ∘ g
  have hsf (x : F z) (hx : x ∈ V) : s (f x) = d (j x) := by
    obtain ⟨hs,hl⟩ := hu x hx
    have hv' : v = (D.base (j x)).2 := Subtype.ext (hz.trans (hm x).2.symm)
    change ((l.symm (l (D.base (j x)).1 + t - t),v),(d (j x)).2) = _
    rw [add_sub_cancel_right,l.left_inv hl,hv',D.base_eq hs]
  have hgf (x : F z) (hx : x ∈ V) : g (f x) = j x := by
    rw [show g = d.symm ∘ s from rfl,Function.comp_apply,hsf x hx]
    exact d.left_inv (hu x hx).1
  have hbf (x : F z) (hx : x ∈ V) : b (f x) = x := by
    rw [show b = Function.invFun j ∘ g from rfl,Function.comp_apply,hgf x hx]
    exact Function.leftInverse_invFun hj.embedding.injective x
  have hlocal (x : F z) (hx : x ∈ V) : ∀ᶠ y in 𝓝 (f x),
      y.1 - t ∈ l.target ∧ s y ∈ d.target ∧ j (b y) = g y := by
    have hl : (f x).1 - t ∈ l.target := by
      change l (D.base (j x)).1 + t - t ∈ _
      rw [add_sub_cancel_right]
      exact l.map_source (hu x hx).2
    have hd : s (f x) ∈ d.target := by rw [hsf x hx]; exact d.map_source (hu x hx).1
    have hc : ContinuousAt (fun y : ℂ × ℂ => y.1 - t) (f x) :=
      continuousAt_fst.sub continuousAt_const
    have hs : ContinuousAt s (f x) :=
      (((l.continuousAt_symm hl).comp (f := fun y : ℂ × ℂ => y.1 - t) hc).prodMk_nhds
        continuousAt_const).prodMk_nhds continuousAt_snd
    have hs' : ContinuousAt g (f x) := (d.continuousAt_symm hd).comp hs
    have hU : g (f x) ∈ U := (hgf x hx).symm ▸ (hm x).1
    filter_upwards [hc.eventually (l.open_target.eventually_mem hl),
      hs.eventually (d.open_target.eventually_mem hd),hs'.eventually (ho.eventually_mem hU)]
      with y hy hy' hy''
    refine ⟨hy,hy',Function.invFun_eq (f := j) ?_⟩
    change g y ∈ range (M.total z)
    rw [he]
    refine ⟨hy'',?_⟩
    change ((D.base ((D.sheet i).symm (s y))).2 : ℂ) = z
    rw [D.base_symm hy']
    exact hz
  have hb (x : F z) (hx : x ∈ V) :
      ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ b (f x) := by
    let e := SurfaceModel.e
    let q := e.symm (f x)
    have hq : e q = f x := e.apply_symm_apply _
    obtain ⟨hl,hd,_⟩ := (hlocal x hx).self_of_nhds
    have hd' : (s ∘ e) q ∈ d.target := by rw [Function.comp_apply,hq]; exact hd
    have h : (Atlas.plain 2).RegularAt D.atlas (g ∘ e) q :=
      (D.backward hd').comp (F := s ∘ e) (insert_regular a v t (p := f x) hl)
    apply regular_pair k
    apply hj.cancel.mp
    apply h.congr
    have hu' : Tendsto e (𝓝 q) (𝓝 (f x)) := by rw [← hq]; exact e.continuous.continuousAt
    filter_upwards [hu'.eventually (hlocal x hx)] with y hy
    exact hy.2.2.symm
  have hot : IsOpen (f '' V) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    have hbx : b (f x) ∈ V := (hbf x hx).symm ▸ hx
    filter_upwards [(hb x hx).continuousAt.eventually (hv.eventually_mem hbx),hlocal x hx]
      with y hy hy'
    obtain ⟨hl,hd,heq⟩ := hy'
    refine ⟨b y,hy,?_⟩
    change j (b y) = d.symm (s y) at heq
    change (l (D.base (j (b y))).1 + t,(d (j (b y))).2) = _
    rw [heq,D.base_symm hd,d.right_inv hd]
    exact Prod.ext ((congrArg (· + t) (l.right_inv hl)).trans (sub_add_cancel _ _)) rfl
  let c : OpenPartialHomeomorph (F z) (ℂ × ℂ) := {
    toFun := f
    invFun := b
    source := V
    target := f '' V
    map_source' := fun _ hx => mem_image_of_mem f hx
    map_target' := by rintro _ ⟨x,hx,rfl⟩; rwa [hbf x hx]
    left_inv' := fun _ hx => hbf _ hx
    right_inv' := by rintro _ ⟨x,hx,rfl⟩; rw [hbf x hx]
    open_source := hv
    open_target := hot
    continuousOn_toFun := fun x hx => (hf x hx).continuousAt.continuousWithinAt
    continuousOn_invFun := by
      rintro _ ⟨x,hx,rfl⟩
      exact (hb x hx).continuousAt.continuousWithinAt }
  refine ⟨c,rfl,fun _ _ => rfl,fun x hx => (hf x hx).contMDiffWithinAt,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (hb x hx).contMDiffWithinAt

end DivisorNeighborhoods.Gamma.MarkedFiber
