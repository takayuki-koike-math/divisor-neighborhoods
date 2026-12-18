module

public import Bridges.EdgeRigidity

/-!
# Lifting the coefficients of a generator on a nonreduced space

A unit on a quotient sheaf admits a nonvanishing ambient representative
locally. The section relations are used before passing to the reduced set.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open QuotientCoherence (germAt)
open Set Filter TopologicalSpace Ueda Assembly
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000

open WeilOrder
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {n : ℕ} (h : A.Pure n) {Y : Set X} {x : X} {D : Weil.Divisor A.object}
    {ι : Type} {W : ι → Set X} {j k : ℕ} {J : DefiningIdeal A.object}

namespace Line

/-- Projection from the holomorphic germ ring used for the analytic estimates
to the stalk quotient used to define sections on the closed space. -/
def project (J : DefiningIdeal A.object) (p : J.base) :
    letI := h.charted
    Jet.HolGerm (X := X) (E := H n) (p.val : X) →+* J.Q p :=
  letI := h.charted
  (Ideal.Quotient.mk _).comp (LocalToJet.equiv h p.val).symm.toRingHom

theorem project_scalar (p : J.base) {V : Opens X} (hx : p.val ∈ V) (f : A.Ring V) :
    project h J p (LocalToJet.scalar h hx f) = J.proj (R := A.object) (U := V) p hx f := by
  let := h.charted
  rw [← LocalToJet.equiv_germ]
  change Ideal.Quotient.mk _ ((LocalToJet.equiv h p.val).symm (LocalToJet.equiv h p.val _)) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

theorem project_zero (p : J.base) :
    letI := h.charted
    ∀ a : Jet.HolGerm (X := X) (E := H n) (p.val : X),
      project h J p a = 0 ↔ a ∈ Ideal.map (LocalToJet.equiv h p.val) (J.atPoint p.val) := by
  let := h.charted
  intro a
  obtain ⟨b,rfl⟩ := (LocalToJet.equiv h p.val).surjective a
  rw [Ideal.apply_mem_of_equiv_iff]
  change Ideal.Quotient.mk _ ((LocalToJet.equiv h p.val).symm (LocalToJet.equiv h p.val b)) = 0 ↔ _
  rw [RingEquiv.symm_apply_apply, Ideal.Quotient.eq_zero_iff_mem]

def evalOn {V : Opens X} (p : J.base) (hx : p.val ∈ V) :
    (J.ring (J.pre V)) →+* J.Q p where
  toFun s := s.val ⟨p,hx⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

include h in
theorem nonzero_of_unit {V : Opens X} (p : J.base) (hx : p.val ∈ V) (f : A.Ring V)
    (hu : IsUnit (J.proj (R := A.object) (U := V) p hx f)) :
    Atlas.extend f p.val ≠ 0 := by
  let := h.charted
  let := h.complex ∞
  have hn : Nontrivial (J.Q p) := by
    refine ⟨0,1,fun he => p.property ?_⟩
    apply (Ideal.eq_top_iff_one _).mpr
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_one (Ideal.Quotient.mk _)).trans he.symm)
  have hm := IsLocalHom.of_surjective (Ideal.Quotient.mk (J.atPoint p.val))
    Ideal.Quotient.mk_surjective
  have ht : IsUnit (germAt A.object hx f) :=
    isUnit_of_map_unit (Ideal.Quotient.mk (J.atPoint p.val)) _ hu
  have hg := ht.map (LocalToJet.equiv h p.val)
  rw [LocalToJet.equiv_germ] at hg
  exact (hg.map (holomorphicValue (X := X) 𝓘(ℂ,H n) (p.val : X) (S := {p.val}) (by simp))).ne_zero

/-- The representative can be chosen nonvanishing on its whole open set. The last equality is in the full quotient. -/
theorem represent_unit {U : Opens X} (s : J.ring (J.pre U)) (hs : IsUnit s)
    (p : J.base) (hp : p.val ∈ U) :
    letI := h.charted
    letI := h.complex ∞
    ∃ (V : Opens X) (_ : p.val ∈ V) (i : V ≤ U) (f : X → ℂ)
      (hf : ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ) ∞ f (V : Set X)),
        (∀ z ∈ V, f z ≠ 0) ∧
        ∀ (z : J.base) (hz : z.val ∈ V),
          project h J z (Main.scalarPointGerm V V.isOpen f hf z.val hz) =
            s.val ⟨z,i hz⟩ := by
  let := h.charted
  let := h.complex ∞
  obtain ⟨W,i,hx,f,he⟩ := J.section_lift (R := A.object) (x := p.val) (U := U) s hp
  have hu : IsUnit (J.proj (R := A.object) (U := W) p hx f) := by
    have ht := hs.map (evalOn (J := J) (V := U) p hp)
    exact (congrArg IsUnit (he ⟨p,hx⟩)).mpr ht
  have hn := nonzero_of_unit h (V := W) p hx f hu
  let W' : Opens X := W
  have hf : ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ) ∞ (Atlas.extend (A := A) (W := W') f)
      (W' : Set X) := section_holomorphic h (U := W') f
  have hc : ContinuousAt (Atlas.extend (A := A) (W := W') f) p.val :=
    hf.continuousOn.continuousAt (W'.isOpen.mem_nhds hx)
  obtain ⟨T,hT,ho,hm⟩ := mem_nhds_iff.mp (hc.eventually_ne hn)
  let V : Opens X := W' ⊓ ⟨T,ho⟩
  refine ⟨V,⟨hx,hm⟩,inf_le_left.trans i,Atlas.extend (A := A) (W := W) f,
    hf.mono inter_subset_left,fun _ hz => hT hz.2,?_⟩
  intro z hz
  exact (project_scalar h (V := W) z hz.1 f).trans (he ⟨z,hz.1⟩)

end Line
end DivisorNeighborhoods.Lecture
