module

public import Bridges.LectureInfinitesimal

/-!
# From the structure sheaf on Y_k to Ueda's jet sheaf

The equivalence below uses holomorphic lifts on variable neighborhoods.
Local presentations suffice in both directions. In particular we never
lift a section over an arbitrary open set to one ambient section.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open QuotientCoherence (germAt)
open Set Filter TopologicalSpace Ueda CategoryTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

namespace Neighborhood
open WeilOrder
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {n j k : ℕ} (h : A.Pure n) {Y : Set X} (hy : AnalyticSubset A.object Y)
    {U V : Opens X}

/-- A holomorphic ambient function as an ANNS section. -/
def ambient (h : A.Pure n) {U : Opens X} (f : X → ℂ)
    (hf : letI := h.charted
      ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ) ∞ f (U : Set X)) : A.Ring U :=
  A.ofGood U f (by
    let := h.charted
    let := h.complex ∞
    intro x hx
    exact (Atlas.good_iff (h.admitted x) (h.mem x)).mpr
      (ChartStalk.analytic (mem_chart_source (H n) x)
        ((U.isOpen.eventually_mem hx).mono fun _ hy =>
          hf.contMDiffAt (U.isOpen.mem_nhds hy))))

theorem ambient_germ (f : X → ℂ) (x : X) (hx : x ∈ U) :
    letI := h.charted
    letI := h.complex ∞
    ∀ hf : ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ) ∞ f (U : Set X),
      LocalToJet.scalar h hx (ambient h f hf) =
        Main.scalarPointGerm U U.isOpen f hf x hx := by
  let := h.charted
  let := h.complex ∞
  intro hf
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [U.isOpen.eventually_mem hx] with y hy
  exact Atlas.extend_eq (ambient h f hf) ⟨y,hy⟩

def forward (hy : AnalyticSubset A.object Y) (k : ℕ) (U : Opens X) :
    letI := h.charted
    letI := h.complex ∞
    Ring A Y k U →+* Formal.Section (E := H n) Y k (slice Y U) := by
  let := h.charted
  let := h.complex ∞
  refine {
    toFun := fun s => ⟨fun y => point h hy k y.val
      (s.val ⟨pt hy k y.val,y.property⟩),?_⟩
    map_zero' := Subtype.ext (funext fun _ => map_zero _)
    map_one' := Subtype.ext (funext fun _ => map_one _)
    map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
    map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul _ _ _) }
  intro p
  obtain ⟨V,i,hx,f,hf⟩ := (ideal A Y k).section_lift (R := A.object) (x := p.val.val) (U := U) s p.property
  let B : Formal.Representative (E := H n) Y (slice Y V) :=
    ⟨V.carrier,V.isOpen,fun q => q.property,Atlas.extend (A := A) (W := V) f,
      section_holomorphic h (U := V) f⟩
  refine ⟨slice Y V,hx,homOfLE (fun _ hh => i hh),B,?_⟩
  funext q
  exact (point_section h hy k q.val (U := V) q.property f).symm.trans
    (congrArg (point h hy k q.val) (hf ⟨pt hy k q.val,q.property⟩))

theorem forward_apply (s : Ring A Y k U) (p : slice Y U) :
    letI := h.charted
    letI := h.complex ∞
    (forward h hy k U s).val p =
      point h hy k p.val (s.val ⟨pt hy k p.val,p.property⟩) := rfl

theorem forward_injective (k : ℕ) (U : Opens X) :
    letI := h.charted
    letI := h.complex ∞
    Function.Injective (forward h hy k U) := by
  let := h.charted
  let := h.complex ∞
  intro s t he
  apply Subtype.ext
  funext p
  let y := back hy k p.val
  exact (point h hy k y).injective
    (congrArg (fun a : Formal.Section (E := H n) Y k (slice Y U) =>
      a.val ⟨y,p.property⟩) he)

theorem forward_surjective (k : ℕ) (U : Opens X) :
    letI := h.charted
    letI := h.complex ∞
    Function.Surjective (forward h hy k U) := by
  let := h.charted
  let := h.complex ∞
  intro s
  refine ⟨⟨fun p => (point h hy k (back hy k p.val)).symm
    (s.val ⟨back hy k p.val,p.property⟩),?_⟩,?_⟩
  · intro p
    let y : slice Y U := ⟨back hy k p.val,p.property⟩
    obtain ⟨B⟩ := Formal.Section.exists_nearRepresentative s y
    let V : Opens X := ⟨B.domain,B.isOpen⟩
    let f := ambient h (U := V) B.func B.holomorphic
    have hsub : (ideal A Y k).pre V ≤ (ideal A Y k).pre U := by
      intro b hb
      exact B.trace_subset b.val ⟨(back hy k b).property,hb⟩
    refine ⟨(ideal A Y k).pre V,B.point_mem,homOfLE hsub,V,le_rfl,f,?_⟩
    intro z
    let b := back hy k z.val
    apply (point h hy k b).eq_symm_apply.mpr
    exact (point_section h hy k b z.property f).trans
      ((congrArg (Ideal.Quotient.mk _) (ambient_germ h B.func b.val
        (U := V) z.property B.holomorphic)).trans
        (B.represents b.val ⟨b.property,z.property⟩))
  apply Subtype.ext
  funext p
  exact (point h hy k p.val).apply_symm_apply (s.val p)

/-- The ANNS ring on the preimage of U in Y_k is naturally the ring
of jet sections over the trace of U on Y. -/
def sections (hy : AnalyticSubset A.object Y) (k : ℕ) (U : Opens X) :
    letI := h.charted
    letI := h.complex ∞
    Ring A Y k U ≃+* Formal.Section (E := H n) Y k (slice Y U) :=
  RingEquiv.ofBijective (forward h hy k U)
    ⟨forward_injective h hy k U,forward_surjective h hy k U⟩

theorem sections_apply (s : Ring A Y k U) (p : slice Y U) :
    letI := h.charted
    letI := h.complex ∞
    (sections h hy k U s).val p =
      point h hy k p.val (s.val ⟨pt hy k p.val,p.property⟩) := rfl

theorem sections_ambient (k : ℕ) (f : A.Ring U) (p : slice Y U) :
    letI := h.charted
    letI := h.complex ∞
    (sections h hy k U ((ideal A Y k).restriction U f)).val p =
      Ideal.Quotient.mk _ (LocalToJet.scalar h (U := U) (x := p.val.val) p.property f) :=
  point_section h hy k p.val p.property f

def restrict (A : ComplexGeometry.Atlas X) (Y : Set X) (k : ℕ) (i : V ≤ U) :
    Ring A Y k U →+* Ring A Y k V :=
  (ideal A Y k).restrict (homOfLE (fun _ hx => i hx))

theorem sections_restrict (i : V ≤ U) (s : Ring A Y k U) :
    letI := h.charted
    letI := h.complex ∞
    sections h hy k V (restrict A Y k i s) =
      Formal.restriction Y k (homOfLE (fun _ hx => i hx)) (sections h hy k U s) := rfl

theorem sections_unit (s : Ring A Y k U) :
    letI := h.charted
    letI := h.complex ∞
    IsUnit (sections h hy k U s) ↔ IsUnit s :=
  ⟨fun hv => by simpa only [RingEquiv.symm_apply_apply] using hv.map (sections h hy k U).symm,
    fun hv => hv.map _⟩

end Neighborhood
end DivisorNeighborhoods.Lecture
