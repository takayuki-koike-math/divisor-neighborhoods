module

public import Bridges.WeilCofinal
public import Bridges.DivisorData

/-!
# The two ideal sheaves in the point rings of Ueda's jet sheaf

We identify the vanishing ideal of the reduced complex subspace and
the ideal of any local equation of D. The factorization input for the
metric construction has the actual maximum of the Weil coefficients.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open QuotientCoherence (germAt)
open Set Filter TopologicalSpace Ueda
open scoped Topology Manifold ContDiff ENat nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

open WeilOrder
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {n : ℕ} (h : A.Pure n) {Y : Set X} {x : X} {D : Weil.Divisor A.object}

namespace LocalToJet

theorem mem_center (a : LocalRing A.object x) :
    letI := h.charted
    equiv h x a ∈ centerStalkIdeal 𝓘(ℂ,H n) Y x ↔
      a ∈ (vanishing A.object Y).atPoint x := by
  let := h.charted
  obtain ⟨V,hx,f,rfl⟩ := exists_rep (A := A) a
  rw [equiv_germ,mem_centerStalkIdeal_representative _ _ _ _ (Atlas.extend f) rfl,
    eventually_nhdsWithin_iff,vanishing_germ]
  apply eventually_congr
  filter_upwards [V.isOpen.eventually_mem hx] with y hy
  rw [Atlas.extend_eq f ⟨y,hy⟩]
  exact ⟨fun h' _ hY => (Atlas.value f ⟨y,hy⟩).trans (h' hY),
    fun h' hY => (Atlas.value f ⟨y,hy⟩).symm.trans (h' hy hY)⟩

theorem center_eq (Y : Set X) (x : X) :
    letI := h.charted
    Ideal.map (equiv h x) ((vanishing A.object Y).atPoint x) =
      centerStalkIdeal 𝓘(ℂ,H n) Y x := by
  let := h.charted
  apply Ideal.ext
  intro a
  rw [Ideal.mem_map_iff_of_surjective _ (equiv h x).surjective]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact (mem_center h b).mpr hb
  obtain ⟨b,rfl⟩ := (equiv h x).surjective a
  exact fun hb => ⟨b,(mem_center h b).mp hb,rfl⟩

theorem center_power (Y : Set X) (x : X) (q : ℕ) :
    letI := h.charted
    Ideal.map (equiv h x) ((power (vanishing A.object Y) q).atPoint x) =
      centerStalkIdeal 𝓘(ℂ,H n) Y x ^ q := by
  let := h.charted
  rw [power_stalk,Ideal.map_pow,center_eq]

end LocalToJet

namespace WeilFrames
variable [T2Space X] [SecondCountableTopology X]

def pointIdeal {D : Weil.Divisor A.object} (x : X) : letI := h.charted
    Ideal (Jet.HolGerm (E := H n) x) :=
  Ideal.map (LocalToJet.equiv h x) ((divisorIdeal A.manifold D).atPoint x)

variable (F : WeilFrames A D)

theorem pointIdeal_eq (x i : X) (hx : x ∈ F.frames.W i) :
    letI := h.charted
    letI := h.complex ∞
    pointIdeal h (D := D) x = Ideal.span {(F.frames.equations h).germ i x hx} := by
  let := h.charted
  let := h.complex ∞
  rw [pointIdeal,divisor_local A.manifold F.effective (F.localEq i) ⟨x,hx⟩,
    Ideal.map_span,Set.image_singleton]
  exact congrArg (fun a => Ideal.span {a}) (LocalToJet.equiv_germ h (U := F.base i) hx
    (F.frames.localEq i))

theorem bounded (hc : IsCompact (supportOf A D)) (hne : D ≠ 0) (x : X) :
    letI := h.charted
    letI := h.complex ∞
    (F.frames.equations h).BoundedAt (mMax D hc) x := by
  let := h.charted
  let := h.complex ∞
  let G := F.frames.equations h
  have hx := mem_chart_source (H n) x
  have hv : x ∈ F.frames.W x := F.mem x
  have ha := G.analytic hx hv
  refine ⟨x,x,hx,hv,ha,?_⟩
  have he : LocalToJet.inChart h x (germAt A.object (F.mem x) (F.frames.localEq x)) =
      Oka.germAt _ _ ha := LocalToJet.inChart_germ h _ (F.frames.localEq x) ha
  rw [← he]
  exact bound A.manifold F.effective hc hne (LocalToJet.inChart h x)
    ((F.localEq x).associated F.effective ⟨x,F.mem x⟩)

/-- The ideal in the factorization input is literally the image of
the ANNS divisor ideal, independent of the equations chosen in F. -/
theorem jet_data (hc : IsCompact (supportOf A D)) (hne : D ≠ 0) :
    letI := h.charted
    letI := h.complex ∞
    ∃ B : Jet.DivisorData (E := H n) (supportOf A D) (mMax D hc),
      (∀ y, B.ideal y = pointIdeal h (D := D) y.val) ∧
      ∀ (i : X) (y : supportOf A D) (hy : y.val ∈ F.frames.W i),
        B.ideal y = Ideal.span {(F.frames.equations h).germ i y.val hy} := by
  let := h.charted
  let := h.complex ∞
  let G := F.frames.equations h
  let a := fun y : supportOf A D => (G.factors y (F.bounded h hc hne y.val)).some
  refine ⟨⟨positive F.effective hc hne,fun y => pointIdeal h (D := D) y.val,
    fun y => (a y).indices,fun y => (a y).component,fun y => (a y).mult,
    fun y => (a y).bounds,fun y => (a y).reduced,?_⟩,fun _ => rfl,?_⟩
  · intro y
    exact ((F.pointIdeal_eq h y.val y.val (F.mem _)).trans
      ((a y).ideal_eq y.val (F.mem _)).symm).trans (a y).weighted
  intro i y hy
  exact F.pointIdeal_eq h _ _ hy

/-- Stalkwise (4.6) in any local defining equation. -/
theorem cofinal (hc : IsCompact (supportOf A D)) (x i : X) (hx : x ∈ F.frames.W i) (q : ℕ) :
    letI := h.charted
    letI := h.complex ∞
    let I := centerStalkIdeal 𝓘(ℂ,H n) (supportOf A D) x
    let J := Ideal.span {(F.frames.equations h).germ i x hx}
    I ^ (mMax D hc * q) ≤ J ^ q ∧ J ^ q ≤ I ^ q := by
  let := h.charted
  let := h.complex ∞
  dsimp only
  rw [← F.pointIdeal_eq h,← LocalToJet.center_eq h,pointIdeal,
    ← Ideal.map_pow,← Ideal.map_pow,← Ideal.map_pow]
  exact ⟨Ideal.map_mono (left_stalk A.manifold F.effective hc x q),
    Ideal.map_mono (right_stalk A.manifold F.effective x q)⟩

end WeilFrames
end DivisorNeighborhoods.Lecture
