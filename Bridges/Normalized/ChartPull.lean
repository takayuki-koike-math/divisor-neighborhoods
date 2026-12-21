module

public import Bridges.Normalized.SuspensionTube

/-!
# Comparing defining systems on a suspended fiber and its marked model

Restrict the ANNS system to the overlap of the two neighborhoods and
compose its equations with the identification. For the generation
condition, a germ vanishing on the curve is first transported by the
inverse map. Its local quotient then pulls back to the required quotient.
The same argument with powers of the ideal transports the order condition.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.MarkedFiber

open ANNS.ChapterIV.SmoothCurve Ueda Filter Set
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

local notation "I" => 𝓘(ℂ,ℂ × ℂ)
variable {X Y : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold I ∞ X]
  [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y] [IsManifold I ∞ Y]
  (e : OpenPartialHomeomorph X Y) (he : ContMDiffOn I I ∞ e e.source)
  (hi : ContMDiffOn I I ∞ e.symm e.target) {C : Set X} {D : Set Y}
  (hC : C ⊆ e.source) (heq : ∀ x ∈ e.source, x ∈ C ↔ e x ∈ D)
  {J : Type} {Ω : Set Y}

omit [IsManifold I ∞ X] in
include he in
private theorem pull_factor (A : Cover D J Ω) (i : J) (x : X) (hx : x ∈ e.source)
    (hy : e x ∈ D ∩ A.domain i) (u : Stalk x)
    (hu : ((A.coord i ∘ e) : Germ (𝓝ˢ ({x} : Set X)) ℂ) = u.val)
    (n : ℕ) (f : Y → ℂ) (v : Stalk (e x))
    (hv : (f : Germ (𝓝ˢ ({e x} : Set Y)) ℂ) = v.val)
    (w : Stalk x) (hw : ((f ∘ e) : Germ (𝓝ˢ ({x} : Set X)) ℂ) = w.val)
    (h : v ∈ ideal D (e x) ^ n) : w ∈ Ideal.span {u} ^ n := by
  rw [show ideal D (e x) = Ideal.span {germ A i (e x) hy.2} from
    (A.generates i (e x) hy).symm, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  unfold germ at h
  rw [← Main.scalarPointGerm_pow] at h
  obtain ⟨q,hq⟩ := h
  obtain ⟨g,hg,hol⟩ := q.property
  have hg' : ∀ᶠ y in 𝓝ˢ ({x} : Set X), ContMDiffAt I 𝓘(ℂ) ∞ (g ∘ e) y := by
    rw [nhdsSet_singleton] at hol ⊢
    filter_upwards [(e.continuousAt hx).eventually hol,e.open_source.eventually_mem hx]
      with y hgy hy'
    exact hgy.comp y (he.contMDiffAt (e.open_source.mem_nhds hy'))
  have hf : ∀ᶠ y in 𝓝 (e x), f y = A.coord i y ^ n * g y := by
    have h' := congrArg Subtype.val hq
    change v.val = ((fun y => A.coord i y ^ n) : Germ (𝓝ˢ ({e x} : Set Y)) ℂ) * q.val at h'
    rw [← hv,← hg,← Germ.coe_mul] at h'
    simpa only [nhdsSet_singleton,EventuallyEq,Pi.mul_apply] using Germ.coe_eq.mp h'
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  refine ⟨⟨↑(g ∘ e),g ∘ e,rfl,hg'⟩,?_⟩
  apply Subtype.ext
  change w.val = u.val ^ n * ((g ∘ e) : Germ (𝓝ˢ ({x} : Set X)) ℂ)
  rw [← hw,← hu,← Germ.coe_pow,← Germ.coe_mul]
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  exact (e.continuousAt hx).eventually hf

omit [IsManifold I ∞ X] in
include he hi heq in
private theorem pull_generator (A : Cover D J Ω) (i : J) (x : X)
    (h : x ∈ C ∩ (e.source ∩ e ⁻¹' A.domain i)) (u : Stalk x)
    (hu : ((A.coord i ∘ e) : Germ (𝓝ˢ ({x} : Set X)) ℂ) = u.val) :
    Ideal.span {u} = ideal C x := by
  have hx := h.2.1
  have hy : e x ∈ D ∩ A.domain i := ⟨(heq x hx).mp h.1,h.2.2⟩
  apply le_antisymm
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply (mem_centerStalkIdeal_representative _ _ _ _ _ hu).mpr
    rw [eventually_nhdsWithin_iff]
    filter_upwards [e.open_source.eventually_mem hx,
      (e.continuousAt hx).eventually ((A.isOpen i).eventually_mem hy.2)] with z hz hz'
    exact fun hc => (A.zero_iff i (e z) hz').mpr ((heq z hz).mp hc)
  intro w hw
  obtain ⟨f,hf,hol⟩ := w.property
  have hz := (mem_centerStalkIdeal_representative _ _ _ _ _ hf).mp hw
  rw [eventually_nhdsWithin_iff] at hz
  have hi' : ∀ᶠ z in 𝓝ˢ ({e x} : Set Y), ContMDiffAt I 𝓘(ℂ) ∞ (f ∘ e.symm) z := by
    rw [nhdsSet_singleton] at hol ⊢
    filter_upwards [(e.tendsto_symm hx).eventually hol,
      e.open_target.eventually_mem (e.map_source hx)] with z hfz hz'
    exact hfz.comp z (hi.contMDiffAt (e.open_target.mem_nhds hz'))
  let v : Stalk (e x) := ⟨↑(f ∘ e.symm),f ∘ e.symm,rfl,hi'⟩
  have hv : v ∈ ideal D (e x) := by
    apply (mem_centerStalkIdeal_representative _ _ _ _ (f ∘ e.symm) rfl).mpr
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(e.tendsto_symm hx).eventually hz,
      e.open_target.eventually_mem (e.map_source hx)] with z hfz hz'
    intro hD
    exact hfz ((heq _ (e.map_target hz')).mpr (by rwa [e.right_inv hz']))
  have hw' : ((f ∘ e.symm ∘ e) : Germ (𝓝ˢ ({x} : Set X)) ℂ) = w.val := by
    rw [← hf,nhdsSet_singleton]
    apply Germ.coe_eq.mpr
    filter_upwards [e.open_source.eventually_mem hx] with z hz'
    simp only [Function.comp_apply,e.left_inv hz']
  simpa only [pow_one] using
    pull_factor e he A i x hx hy u hu 1 (f ∘ e.symm) v rfl w hw' (by rwa [pow_one])

private def system (e : OpenPartialHomeomorph X Y) (he : ContMDiffOn I I ∞ e e.source)
    (hi : ContMDiffOn I I ∞ e.symm e.target) (hC : C ⊆ e.source)
    (heq : ∀ x ∈ e.source, x ∈ C ↔ e x ∈ D) (A : System D J Ω) :
    System C J (e.source ∩ e ⁻¹' Ω) where
  ambient_isOpen := e.isOpen_inter_preimage A.ambient_isOpen
  domain i := e.source ∩ e ⁻¹' A.domain i
  isOpen i := e.isOpen_inter_preimage (A.isOpen i)
  subordinate i _ h := ⟨h.1,A.subordinate i h.2⟩
  covers := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (A.covers ((heq x (hC hx)).mp hx))
    exact mem_iUnion.mpr ⟨i,hC hx,hi⟩
  coord i := A.coord i ∘ e
  holomorphic i := (A.holomorphic i).comp (he.mono inter_subset_left) (fun _ hx => hx.2)
  zero_iff i x hx := (A.zero_iff i (e x) hx.2).trans (heq x hx.1).symm
  generates i x hx := pull_generator e he hi heq A.toCover i x hx _ rfl
  transition i j := A.transition i j ∘ e
  locally_constant i j := by
    let U := (e.source ∩ e ⁻¹' A.domain i) ∩ (e.source ∩ e ⁻¹' A.domain j)
    let p : U → ↥(A.domain i ∩ A.domain j) :=
      fun x => ⟨e x.val,x.property.1.2,x.property.2.2⟩
    have hc : Continuous (fun x : U => e x.val) :=
      (e.continuousOn.mono (show U ⊆ e.source from fun _ h => h.1.1)).domRestrict
    exact (A.locally_constant i j).comp_continuous (f := p) (hc.subtype_mk _)
  unit_norm i j x hx := A.unit_norm _ _ _ ⟨hx.1.2,hx.2.2⟩
  cocycle i j k x hx := A.cocycle _ _ _ _ ⟨⟨hx.1.1.2,hx.1.2.2⟩,hx.2.2⟩

include he hi hC heq

/-- The order of a defining system transports to the identified fiber. -/
theorem pull_order {n : ℕ} (h : HasOrder D n) : HasOrder C n := by
  obtain ⟨J,Ω,A,hA⟩ := h
  let B := system e he hi hC heq A
  refine ⟨J,_,B,?_⟩
  intro i j x hx
  have hs : x ∈ e.source := hx.2.1.1
  have hy : e x ∈ D ∩ (A.domain i ∩ A.domain j) :=
    ⟨(heq x hs).mp hx.1,hx.2.1.2,hx.2.2.2⟩
  have hu : ideal C x = Ideal.span {germ B.toCover i x hx.2.1} :=
    (B.generates i x ⟨hx.1,hx.2.1⟩).symm
  rw [hu]
  exact pull_factor e he A.toCover i x hs ⟨hy.1,hy.2.1⟩ _ rfl (n+1)
    (fun y => A.transition i j (e x) * A.coord j y - A.coord i y)
    _ rfl _ rfl (hA i j _ hy)

/-- Exact linear changes of the defining equations are preserved by
the same pullback on the overlap of the two neighborhoods. -/
theorem pull_linear
    (h : ∃ (J : Type) (Ω : Set Y) (S : System D J Ω),
      ∀ i j x, x ∈ S.domain i ∩ S.domain j → S.transition i j x * S.coord j x = S.coord i x) :
    ∃ (J : Type) (Ω : Set X) (S : System C J Ω),
      ∀ i j x, x ∈ S.domain i ∩ S.domain j → S.transition i j x * S.coord j x = S.coord i x := by
  obtain ⟨J,Ω,A,hA⟩ := h
  exact ⟨J,_,system e he hi hC heq A,fun i j x hx => hA i j (e x) ⟨hx.1.2,hx.2.2⟩⟩

end DivisorNeighborhoods.Gamma.MarkedFiber
