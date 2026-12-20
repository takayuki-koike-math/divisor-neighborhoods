module

public import Bridges.Normalized.MarkedType
public import Bridges.Normalized.SheetGlue
public import Bridges.Normalized.SquarePeriods
public import Bridges.Normalized.CenterProjection
public import Bridges.Normalized.LiftChart

/-!
# From the period labels of the family to the marked ANNS suspension

The three alternatives in SuspensionChange alone do not specify the
return around either generator. Keep the period labels of the gluing in
§3. They concern the threefold only and involve no complex structure
chosen on a fiber. We derive the neighborhood identification on each
open tube using the ANNS strip quotient.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600

variable {X : Type} [TopologicalSpace X] {S : TopologicalSpace.Opens ℂ}

/-- One sheet with an additive lift of its elliptic coordinate. -/
structure PeriodPatch (D : SuspensionCharts X S) where
  V : Set X
  opened : IsOpen V
  sheet : X
  a : Square
  shift : squareLattice
  sub : ∀ x ∈ V, x ∈ (D.sheet sheet).source ∧ (D.base x,0) ∈ (D.sheet sheet).target ∧
    (D.base x).1 ∈ (liftChart a).source

namespace PeriodPatch
variable {D : SuspensionCharts X S} (p : PeriodPatch D)

def lift (x : X) := liftChart p.a (D.base x).1 + p.shift.val

def trans (x : X) := (D.sheet p.sheet x).2

theorem proj {x : X} (hx : x ∈ p.V) :
    squareProjection (p.lift x) = (D.base x).1 := by
  have hs : ((liftChart p.a).symm : ℂ → Square) = squareProjection :=
    square_cover.localInverseAt_symm _
  have hl := (liftChart p.a).left_inv (p.sub x hx).2.2
  rw [hs] at hl
  have h : squareProjection p.shift.val = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr p.shift.property
  rw [lift,map_add,h,add_zero,hl]

theorem locus {x : X} (hx : x ∈ p.V) :
    x ∈ range D.zero ↔ p.trans x = 0 := by
  let c := D.sheet p.sheet
  obtain ⟨hs,ht,_⟩ := p.sub x hx
  have he := D.zero_eq ht
  constructor
  · rintro ⟨u,hu⟩
    have hb : D.base x = u := by rw [← hu,D.base_zero]
    have hz : c.symm (D.base x,0) = x := he.symm.trans ((congrArg D.zero hb).trans hu)
    exact congrArg Prod.snd ((congrArg c hz.symm).trans (c.right_inv ht))
  · intro h
    have hz : (D.base x,0) = c x := Prod.ext (D.base_eq hs) h.symm
    exact ⟨D.base x,he.trans ((congrArg c.symm hz).trans (c.left_inv hs))⟩

end PeriodPatch

/-- The sheet displacements of §3. Translation in the real direction
does nothing. Crossing the positive imaginary period returns by f.
The strip bounds use the window of ANNS IV.7 with τ = i. -/
structure PeriodMarking (D : SuspensionCharts X S) where
  J : Type
  patch : J → PeriodPatch D
  cover : range D.zero ⊆ ⋃ i, (patch i).V
  strip : ∀ i x, x ∈ (patch i).V → -(1:ℝ)/4 < ((patch i).lift x).im ∧
    ((patch i).lift x).im < 5/4
  overlap : ∀ i j x, x ∈ (patch i).V ∩ (patch j).V →
    let a := (patch i).lift x
    let b := (patch j).lift x
    let u := (patch i).trans x
    let v := (patch j).trans x
    (a.im = b.im ∧ u = v) ∨
      (b.im = a.im + 1 ∧ u = D.projection x * v + v ^ 2) ∨
      (a.im = b.im + 1 ∧ v = D.projection x * u + u ^ 2)

namespace PeriodMarking
open MarkedFiber
variable {D : SuspensionCharts X S} (P : PeriodMarking D)
    {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K}
    (M : TubeMap T (range D.zero)) {U : Set X} {z : Circle}

include P in
theorem related {i j : P.J} {x : X} (hx : x ∈ (P.patch i).V ∩ (P.patch j).V)
    (hz : D.projection x = (z : ℂ)) :
    (model z).Related ((P.patch i).lift x,(P.patch i).trans x)
      ((P.patch j).lift x,(P.patch j).trans x) := by
  refine ⟨(same_base z _ _).mpr (((P.patch i).proj hx.1).trans
    ((P.patch j).proj hx.2).symm),?_⟩
  simpa only [hz,fiber,holonomy,periods,Complex.I_im] using P.overlap i j x hx

include P in
/-- Restrict the threefold sheets to the actual fiber and shrink only
in the transverse variable to enter the ANNS window. -/
theorem identify_fiber [T2Space X] (ho : IsOpen U)
    (he : Set.range (M.total z) = U ∩ D.projection ⁻¹' {(z : ℂ)})
    {A : Atlas (F z)} {k : A.Pure 2}
    (hw : A.Regular D.atlas (M.total z)) (hi : Immersive k D.pure (M.total z)) :
    letI := k.charted
    letI := SurfaceModel.paired (F z)
    Matches (T.curve z) z := by
  let := k.charted
  let := SurfaceModel.paired (F z)
  let : T2Space K := M.embedding.t2Space
  let : ∀ t, T2Space (F t) := fun t => (T.embedding t).t2Space
  let j := M.total z
  let p := P.patch
  let W (i : P.J) := j ⁻¹' (p i).V ∩ ((p i).trans ∘ j) ⁻¹' (model z).f.source
  have hop (i : P.J) : IsOpen (W i) := by
    have hh : ContinuousOn ((p i).trans ∘ j) (j ⁻¹' (p i).V) := by
      intro x hx
      exact (((D.sheet (p i).sheet).continuousAt ((p i).sub (j x) hx).1).snd.comp
        hw.continuous.continuousAt).continuousWithinAt
    exact hh.isOpen_inter_preimage ((p i).opened.preimage hw.continuous) (model z).f.open_source
  have mem (i : P.J) (x : F z) (hx : x ∈ W i) :
      j x ∈ (D.sheet (p i).sheet).source ∧
      (D.base (j x)).1 ∈ (liftChart (p i).a).source := by
    have h := (p i).sub (j x) hx.1
    exact ⟨h.1,h.2.2⟩
  choose c hs hc hhol hinv using fun i : P.J =>
    lift_chart D M ho he hw hi (p i).sheet (p i).a (p i).shift.val (W i) (hop i) (mem i)
  have hv (i : P.J) {x : F z} (hx : x ∈ (c i).source) : x ∈ W i := (hs i) ▸ hx
  have hcoords (i : P.J) {x : F z} (hx : x ∈ (c i).source) :
      c i x = ((p i).lift (j x),(p i).trans (j x)) := hc i x (hv i hx)
  have hzero (i : P.J) {x : F z} (h : j x ∈ (p i).V) :
      x ∈ T.curve z ↔ (p i).trans (j x) = 0 :=
    (M.zero (T.incl z x)).symm.trans ((p i).locus h)
  have hstrip (i : P.J) {x : F z} (h : j x ∈ (p i).V) :
      (p i).lift (j x) ∈ (model z).strip := by
    simpa only [Data.strip,mem_ofPred_eq,periods,Complex.I_im,mul_one] using P.strip i _ h
  suffices Nonempty (Sheets (T.curve z) z) by
    obtain ⟨d⟩ := this
    exact d.identify (T.square z).geometry.1
  refine ⟨⟨P.J,c,?_,?_,hhol,hinv,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨i,hi'⟩ := mem_iUnion.mp (P.cover ((M.zero (T.incl z x)).mpr hx))
    refine mem_iUnion.mpr ⟨i,?_⟩
    rw [hs]
    refine ⟨hi',?_⟩
    change (p i).trans (j x) ∈ (model z).f.source
    rw [(hzero i hi').mp hx]
    exact (model z).germ.zero
  · intro i y hy
    have hx := (c i).map_target hy
    rw [← (c i).right_inv hy,hcoords i hx]
    exact ⟨hstrip i (hv i hx).1,(hv i hx).2⟩
  · intro i x hx
    rw [hcoords i hx]
    exact hzero i (hv i hx).1
  · intro i l x hx
    rw [hcoords i hx.1,hcoords l hx.2]
    have hz : j x ∈ range (M.total z) := mem_range_self x
    rw [he] at hz
    exact P.related ⟨(hv i hx.1).1,(hv l hx.2).1⟩ hz.2
  · obtain ⟨g,hg⟩ := zero_equiv z
    let e := Equiv.ofBijective _ (center_bijective D M ho he)
    refine ⟨e.trans g,?_⟩
    intro i x hx
    have h : j x.val ∈ (p i).V := (hv i hx).1
    change (g (D.base (j x.val)).1).val = _
    rw [hcoords i hx,(hzero i h).mp x.property,← (p i).proj h]
    exact hg _ (hstrip i h)

end PeriodMarking
end DivisorNeighborhoods.Gamma
