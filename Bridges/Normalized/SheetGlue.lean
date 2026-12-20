module

public import Bridges.Normalized.MarkedModel

/-!
# Identifying the suspended fiber by its local lifts to the strip

Related lifts have the same image in the ANNS quotient. This gives a
single map on the union of the sheets. Its restriction to the compact
curve is bijective onto the zero section, and the quotient charts supply
holomorphic local inverses. Thus one can identify open neighborhoods of
the two curves.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.MarkedFiber

open Filter Set
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600

local notation "I" => 𝓘(ℂ,ℂ × ℂ)
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    {C : Set X} {z : Circle}

/-- Local lifts of the suspended fiber to the ANNS strip, with the
identification of their zero sections. -/
structure Sheets (C : Set X) (z : Circle) where
  J : Type
  c : J → OpenPartialHomeomorph X (ℂ × ℂ)
  cover : C ⊆ ⋃ i, (c i).source
  window : ∀ i, (c i).target ⊆ (model z).window
  hol : ∀ i, ContMDiffOn I I ∞ (c i) (c i).source
  inv : ∀ i, ContMDiffOn I I ∞ (c i).symm (c i).target
  zero : ∀ i x, x ∈ (c i).source → (x ∈ C ↔ (c i x).2 = 0)
  glue : ∀ i j x, x ∈ (c i).source ∩ (c j).source →
    (model z).Related (c i x) (c j x)
  center : ∃ g : C ≃ (model z).center, ∀ i (x : C), x.val ∈ (c i).source →
    (g x).val = (model z).point (c i x.val)

/-- The quotient map in the lifted coordinates identifies a neighborhood
of the fiber curve with a neighborhood of the ANNS zero section. -/
theorem Sheets.identify (d : Sheets C z) (hc : IsCompact C) :
    ∃ e : OpenPartialHomeomorph X (model z).Surface,
      ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target ∧
      C ⊆ e.source ∧ (model z).center ⊆ e.target ∧
      ∀ x ∈ e.source, x ∈ C ↔ e x ∈ (model z).center := by
  let S := model z
  let U := ⋃ i, (d.c i).source
  have ho : IsOpen U := isOpen_iUnion (fun i => (d.c i).open_source)
  have hl (i : d.J) (x : X) (hx : x ∈ (d.c i).source) : d.c i x ∈ S.window :=
    d.window i ((d.c i).map_source hx)
  let f : X → S.Surface := fun x =>
    if h : x ∈ U then S.point (d.c (mem_iUnion.mp h).choose x) else S.point (0,0)
  have hf (i : d.J) (x : X) (hx : x ∈ (d.c i).source) : f x = S.point (d.c i x) := by
    have h : x ∈ U := mem_iUnion.mpr ⟨i,hx⟩
    unfold f
    rw [dite_eq_left h]
    have hk := (mem_iUnion.mp h).choose_spec
    exact (S.point_eq (hl _ x hk) (hl _ x hx)).mpr (d.glue _ i x ⟨hk,hx⟩)
  obtain ⟨g,hg⟩ := d.center
  have hfg (x : C) : f x.val = (g x).val := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (d.cover x.property)
    exact (hf i _ hi).trans (hg i x hi).symm
  have hinj : InjOn f C := by
    intro x hx y hy he
    have h : g ⟨x,hx⟩ = g ⟨y,hy⟩ :=
      Subtype.ext (((hfg ⟨x,hx⟩).symm.trans he).trans (hfg ⟨y,hy⟩))
    exact congrArg Subtype.val (g.injective h)
  have : Nonempty X := by
    obtain ⟨y,hy⟩ := S.connected.nonempty
    exact ⟨(g.symm ⟨y,hy⟩).val⟩
  have localMap (x : X) (hx : x ∈ C) :
      ∃ e : OpenPartialHomeomorph X S.Surface, x ∈ e.source ∧ ∀ᶠ y in 𝓝 x, f y = e y := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (d.cover hx)
    refine ⟨(d.c i).trans (S.chart (d.c i x).1).symm,⟨hi,S.box_self (hl i x hi)⟩,?_⟩
    filter_upwards [(d.c i).open_source.eventually_mem hi] with y hy
    exact hf i y hy
  obtain ⟨P,hP,hfP⟩ := Tube.inverse_near hc f hinj localMap
  let e := P.restrOpen U ho
  have he (i : d.J) (x : X) (hx : x ∈ e.source) (hi : x ∈ (d.c i).source) :
      e x = S.point (d.c i x) := (hfP hx.1).symm.trans (hf i x hi)
  have hC : C ⊆ e.source := fun _ hx => ⟨hP hx,d.cover hx⟩
  refine ⟨e,?_,?_,hC,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx.2
    have h := (d.hol i).contMDiffAt ((d.c i).open_source.mem_nhds hi)
    apply ContMDiffAt.contMDiffWithinAt
    apply ((S.point_hol (hl i x hi)).comp x h).congr_of_eventuallyEq
    filter_upwards [e.open_source.eventually_mem hx,(d.c i).open_source.eventually_mem hi]
      with y hy hy'
    exact he i y hy hy'
  · intro y hy
    have hx := e.map_target hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx.2
    let a := (d.c i (e.symm y)).1
    have hb : d.c i (e.symm y) ∈ S.box a := S.box_self (hl i _ hi)
    have hpt := (he i _ hx hi).symm.trans (e.right_inv hy)
    have hy' : y ∈ (S.chart a).source := hpt ▸ (S.chart a).map_target hb
    have hcy : S.chart a y = d.c i (e.symm y) :=
      (congrArg (S.chart a) hpt.symm).trans (S.chart_point hb)
    have hti : S.chart a y ∈ (d.c i).target := hcy.symm ▸ (d.c i).map_source hi
    have hch := (S.chart_hol a).contMDiffAt ((S.chart a).open_source.mem_nhds hy')
    have hsinv := (d.inv i).contMDiffAt ((d.c i).open_target.mem_nhds hti)
    apply ContMDiffAt.contMDiffWithinAt
    apply (hsinv.comp y hch).congr_of_eventuallyEq
    have ht := e.continuousAt_symm hy
    have hs := (d.c i).continuousAt hi
    filter_upwards [e.open_target.eventually_mem hy,
      ht.eventually ((d.c i).open_source.eventually_mem hi),
      (hs.comp ht).eventually ((S.open_box a).eventually_mem hb)] with v hv hv' hv''
    have h := (he i _ (e.map_target hv) hv').symm.trans (e.right_inv hv)
    have hcv : S.chart a v = d.c i (e.symm v) :=
      (congrArg (S.chart a) h.symm).trans (S.chart_point hv'')
    rw [Function.comp_apply,hcv,(d.c i).left_inv hv']
  · intro y hy
    obtain ⟨x,hx⟩ := g.surjective ⟨y,hy⟩
    have h : e x.val = y := (hfP (hP x.property)).symm.trans
      ((hfg x).trans (congrArg Subtype.val hx))
    exact h ▸ e.map_source (hC x.property)
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx.2
  rw [he i x hx hi]
  exact (d.zero i x hi).trans (S.point_center (hl i x hi)).symm

end DivisorNeighborhoods.Gamma.MarkedFiber
