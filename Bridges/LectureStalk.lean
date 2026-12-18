module

public import Bridges.LectureDivisor

/-!
# The ANNS structure sheaf and the point germs used for formal extensions

At any point of the atlas we compare holomorphic stalks by equality of
representatives on a neighborhood. Recentring in a chart then gives the
Oka local ring, with the value of each defining equation specified.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open QuotientCoherence (germAt)
open Set Filter TopologicalSpace Ueda
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 260000

namespace LocalToJet
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {x : X} {U V : Opens X} {n : ℕ} (h : A.Pure n)

theorem exists_rep (a : LocalRing A.object x) :
    ∃ (U : Opens X) (hx : x ∈ U) (f : A.Ring U), germAt A.object hx f = a :=
  A.object.space.presheaf.exists_germ_eq a

theorem common_rep (a b : LocalRing A.object x) :
    ∃ (U : Opens X) (hx : x ∈ U) (f g : A.Ring U),
      germAt A.object hx f = a ∧ germAt A.object hx g = b := by
  obtain ⟨U,hu,f,rfl⟩ := exists_rep (A := A) a
  obtain ⟨V,hv,g,rfl⟩ := exists_rep (A := A) b
  have hx : x ∈ U ⊓ V := ⟨hu,hv⟩
  exact ⟨_,hx,_,_,germ_cut (R := A.object) inf_le_left hx f,
    germ_cut (R := A.object) inf_le_right hx g⟩

theorem cut_apply (i : V ≤ U) (f : A.Ring U) (p : V) :
    (show A.Ring V from cut (R := A.object) i f).val p = f.val ⟨p.val,i p.property⟩ := by
  rw [← Atlas.value,← Atlas.value]
  exact congrArg (A.object.germValue p.val) (germ_cut (R := A.object) i p.property f)

theorem eq_iff (hu : x ∈ U) (hv : x ∈ V) (f : A.Ring U) (g : A.Ring V) :
    germAt A.object hu f = germAt A.object hv g ↔
      Atlas.extend f =ᶠ[𝓝 x] Atlas.extend g := by
  constructor
  · intro he
    obtain ⟨W,i,j,hx,hcut⟩ := equal_near (R := A.object) f g hu hv he
    filter_upwards [W.isOpen.eventually_mem hx] with y hy
    rw [Atlas.extend_eq f ⟨y,i hy⟩,Atlas.extend_eq g ⟨y,j hy⟩,← cut_apply i f ⟨y,hy⟩,
      ← cut_apply j g ⟨y,hy⟩,hcut]
  intro he
  obtain ⟨T,ht,ho,hx⟩ := mem_nhds_iff.mp he
  let W : Opens X := (U ⊓ V) ⊓ ⟨T,ho⟩
  let i : W ≤ U := inf_le_left.trans inf_le_left
  let j : W ≤ V := inf_le_left.trans inf_le_right
  have hm : x ∈ W := ⟨⟨hu,hv⟩,hx⟩
  have e : (show A.Ring W from cut (R := A.object) i f) = cut (R := A.object) j g := by
    apply Subtype.ext
    funext p
    have hh : Atlas.extend f p.val = Atlas.extend g p.val := ht p.property.2
    rw [Atlas.extend_eq f ⟨p.val,i p.property⟩,Atlas.extend_eq g ⟨p.val,j p.property⟩] at hh
    exact (cut_apply i f p).trans (hh.trans (cut_apply j g p).symm)
  exact (germ_cut (R := A.object) i hm f).symm.trans
    ((congrArg (germAt A.object hm) e).trans (germ_cut (R := A.object) j hm g))

def scalar (hu : x ∈ U) (f : A.Ring U) : letI := h.charted
    Jet.HolGerm (E := H n) x :=
  letI := h.charted
  letI := h.complex ∞
  Main.scalarPointGerm U U.isOpen (Atlas.extend f) (section_holomorphic h f) x hu

theorem scalar_iff (hu : x ∈ U) (hv : x ∈ V) (f : A.Ring U) (g : A.Ring V) :
    scalar h hu f = scalar h hv g ↔ germAt A.object hu f = germAt A.object hv g := by
  rw [eq_iff hu hv,Subtype.ext_iff]
  change (↑(Atlas.extend f) : Germ (𝓝ˢ ({x} : Set X)) ℂ) = ↑(Atlas.extend g) ↔ _
  rw [Germ.coe_eq,nhdsSet_singleton]

theorem all_scalars :
    letI := h.charted
    ∀ b : Jet.HolGerm (E := H n) x,
      ∃ (U : Opens X) (hx : x ∈ U) (f : A.Ring U), scalar h hx f = b := by
  let := h.charted
  let := h.complex ∞
  intro b
  obtain ⟨g,he,hg⟩ := b.property
  rw [nhdsSet_singleton] at hg
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp hg
  let W : Opens X := ⟨V,ho⟩
  have hh (y) (hy : y ∈ W) : A.Good g y :=
    (Atlas.good_iff (h.admitted y) (h.mem y)).mpr
      (ChartStalk.analytic (mem_chart_source (H n) y)
        ((ho.eventually_mem hy).mono fun _ hz => hV hz))
  let f := A.ofGood W g hh
  refine ⟨W,hx,f,Subtype.ext ?_⟩
  rw [← he]
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [ho.eventually_mem hx] with y hy
  exact Atlas.extend_eq f ⟨y,hy⟩

def toJet (a : LocalRing A.object x) : letI := h.charted
    Jet.HolGerm (E := H n) x :=
  let ha := exists_rep (A := A) a
  scalar h ha.choose_spec.choose ha.choose_spec.choose_spec.choose

theorem toJet_germ (hx : x ∈ U) (f : A.Ring U) :
    toJet h (germAt A.object hx f) = scalar h hx f := by
  unfold toJet
  apply (scalar_iff h _ _ _ _).mpr
  exact (exists_rep (A := A) (germAt A.object hx f)).choose_spec.choose_spec.choose_spec

def hom (x : X) : letI := h.charted
    LocalRing A.object x →+* Jet.HolGerm (E := H n) x where
  toFun := toJet h
  map_one' := by
    have hx : x ∈ (⊤ : Opens X) := trivial
    rw [← map_one (germAt A.object hx),toJet_germ]
    apply Subtype.ext
    change (↑(Atlas.extend (1 : A.Ring ⊤)) : Germ (𝓝ˢ ({x} : Set X)) ℂ) = ↑(fun _ : X => (1 : ℂ))
    rw [Germ.coe_eq,nhdsSet_singleton]
    exact Eventually.of_forall fun z => Atlas.extend_eq (1 : A.Ring ⊤) ⟨z,trivial⟩
  map_zero' := by
    have hx : x ∈ (⊤ : Opens X) := trivial
    rw [← map_zero (germAt A.object hx),toJet_germ]
    apply Subtype.ext
    change (↑(Atlas.extend (0 : A.Ring ⊤)) : Germ (𝓝ˢ ({x} : Set X)) ℂ) = ↑(fun _ : X => (0 : ℂ))
    rw [Germ.coe_eq,nhdsSet_singleton]
    exact Eventually.of_forall fun z => Atlas.extend_eq (0 : A.Ring ⊤) ⟨z,trivial⟩
  map_mul' a b := by
    obtain ⟨U,hx,f,g,rfl,rfl⟩ := common_rep (A := A) a b
    rw [← map_mul,toJet_germ,toJet_germ,toJet_germ]
    apply Subtype.ext
    change (↑(Atlas.extend (f*g)) : Germ (𝓝ˢ ({x} : Set X)) ℂ) =
      ↑(fun z => Atlas.extend f z * Atlas.extend g z)
    rw [Germ.coe_eq,nhdsSet_singleton]
    filter_upwards [U.isOpen.eventually_mem hx] with y hy
    rw [Atlas.extend_eq _ ⟨y,hy⟩,Atlas.extend_eq f ⟨y,hy⟩,Atlas.extend_eq g ⟨y,hy⟩]
    rfl
  map_add' a b := by
    obtain ⟨U,hx,f,g,rfl,rfl⟩ := common_rep (A := A) a b
    rw [← map_add,toJet_germ,toJet_germ,toJet_germ]
    apply Subtype.ext
    change (↑(Atlas.extend (f+g)) : Germ (𝓝ˢ ({x} : Set X)) ℂ) =
      ↑(fun z => Atlas.extend f z + Atlas.extend g z)
    rw [Germ.coe_eq,nhdsSet_singleton]
    filter_upwards [U.isOpen.eventually_mem hx] with y hy
    rw [Atlas.extend_eq _ ⟨y,hy⟩,Atlas.extend_eq f ⟨y,hy⟩,Atlas.extend_eq g ⟨y,hy⟩]
    rfl

def equiv (x : X) : letI := h.charted
    LocalRing A.object x ≃+* Jet.HolGerm (E := H n) x :=
  RingEquiv.ofBijective (hom h x) (by
    let := h.charted
    constructor
    · intro a b
      change toJet h a = toJet h b → _
      obtain ⟨U,hx,f,g,rfl,rfl⟩ := common_rep (A := A) a b
      rw [toJet_germ,toJet_germ,scalar_iff]
      exact id
    intro b
    obtain ⟨U,hx,f,rfl⟩ := all_scalars h b
    exact ⟨_,toJet_germ h hx f⟩)

theorem equiv_germ (hx : x ∈ U) (f : A.Ring U) :
    equiv h x (germAt A.object hx f) = scalar h hx f :=
  toJet_germ h hx f

def inChart (x : X) : LocalRing A.object x ≃+* Oka.HolGerm (H n) :=
  letI := h.charted
  letI := h.complex ∞
  let u := mem_chart_source (H n) x
  (equiv h x).trans ((RingEquiv.ofBijective (ChartStalk.pull u)
    (ChartStalk.pull_bijective u)).symm.trans (Comparison.stalkEquiv _))

theorem inChart_germ (hx : x ∈ U) (f : A.Ring U) :
    letI := h.charted
    ∀ ha : AnalyticAt ℂ (Atlas.extend f ∘ (chartAt (H n) x).symm) (chartAt (H n) x x),
      inChart h x (germAt A.object hx f) =
        Oka.germAt (Atlas.extend f ∘ (chartAt (H n) x).symm) (chartAt (H n) x x) ha := by
  let := h.charted
  let := h.complex ∞
  intro ha
  unfold inChart
  rw [RingEquiv.trans_apply,RingEquiv.trans_apply,equiv_germ,
    ← Comparison.stalkEquiv_pointGerm]
  congr 1
  apply (RingEquiv.symm_apply_eq _).mpr
  exact (ChartStalk.pull_rep (mem_chart_source (H n) x) _ (Atlas.extend f) rfl ha).symm

end LocalToJet
end DivisorNeighborhoods.Lecture
