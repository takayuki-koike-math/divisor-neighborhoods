module

public import Bridges.LectureDivisor
public import Bridges.LocalPower
public import Bridges.SmoothReference

/-!
# Growth at an effective Weil divisor in ANNS

One can use any holomorphic local equation supplied by III.2.64 at each
point. The constants can depend on the point. The equivalence with v7's
global one-sided estimate is for every smooth reference metric.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open DivisorEquation TopologicalSpace Set Filter Kahler
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {D : Weil.Divisor A.object} {β : ℝ}
    {u : X → ℝ} {U V : Opens X} {x : X}

/-- The reduced support on the atlas. -/
abbrev supportOf (A : ComplexGeometry.Atlas X) (D : Weil.Divisor A.object) : Set X :=
  Weil.support D

omit [T2Space X] [SecondCountableTopology X] in
theorem support_nonempty (A : ComplexGeometry.Atlas X) {D : Weil.Divisor A.object} (hd : D ≠ 0) :
    (supportOf A D).Nonempty :=
  Set.ne_empty_iff_nonempty.mp fun he => hd ((Weil.support_empty D).mp he)

namespace DivisorEquation.Local

def scalar (A : ComplexGeometry.Atlas X) {D : Weil.Divisor A.object} {U : Opens X}
    (f : Local A.manifold D U) : X → ℂ := Atlas.extend (A := A) (W := U) f.eqn

theorem power_iff (f : Local A.manifold D U) (g : Local A.manifold D V)
    (hx : x ∈ U) (hy : x ∈ V) :
    PowerBoundAt (supportOf A D) u (fun y => ‖f.scalar A y‖) β x ↔
    PowerBoundAt (supportOf A D) u (fun y => ‖g.scalar A y‖) β x := by
  let a : (A.Ring (U ⊓ V))ˣ := f.ratio g
  have hm : x ∈ U ⊓ V := ⟨hx,hy⟩
  have hc := (Atlas.extend_good a.val hm).continuousAt.norm
  refine powerBoundAt_iff (Eventually.of_forall fun _ => norm_nonneg _) hc
    (norm_pos_iff.mpr (section_unit_ne a hm)) ?_
  filter_upwards [(U ⊓ V).isOpen.eventually_mem hm] with y h
  have he := f.value_relation g ⟨y,h⟩
  rw [Atlas.value (A := A) (W := U) f.eqn,
    Atlas.value (A := A) (W := U ⊓ V) a.val,Atlas.value (A := A) (W := V) g.eqn] at he
  change ‖Atlas.extend (A := A) (W := U) f.eqn y‖ =
    ‖Atlas.extend a.val y‖ * ‖Atlas.extend (A := A) (W := V) g.eqn y‖
  rw [Atlas.extend_eq (A := A) (W := U) f.eqn ⟨y,h.1⟩,Atlas.extend_eq a.val ⟨y,h⟩,
    Atlas.extend_eq (A := A) (W := V) g.eqn ⟨y,h.2⟩,← norm_mul]
  exact congrArg (fun z : ℂ => ‖z‖) he

end DivisorEquation.Local

def WeilPower (A : ComplexGeometry.Atlas X) (D : Weil.Divisor A.object)
    (u : X → ℝ) (β : ℝ) : Prop :=
  ∀ x ∈ supportOf A D, ∃ U : Opens X, x ∈ U ∧ ∃ f : Local A.manifold D U,
    PowerBoundAt (supportOf A D) u (fun y => ‖f.scalar A y‖) β x

namespace WeilFrames

variable (h : A.Pure n) (F : WeilFrames A D)

theorem local_power :
    letI := h.charted
    WeilPower A D u β ↔ (F.frames.equations h).LocalPower u β := by
  let := h.charted
  constructor
  · intro hp z hz
    obtain ⟨U,hz',f,hf⟩ := hp z hz
    exact ⟨z,F.mem z,(f.power_iff (A := A) (F.localEq z) hz' (F.mem z)).mp hf⟩
  intro hp z hz
  obtain ⟨i,hi,hp'⟩ := hp z hz
  exact ⟨F.base i,hi,F.localEq i,hp'⟩

theorem power_iff (hc : IsCompact (supportOf A D)) :
    letI := h.charted
    ∀ H₀ : Reference (F.frames.bundle h), WeilPower A D u β ↔
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured (supportOf A D),
      u y ≤ B * H₀.radius F.cover (F.frames.equations h) y ^ (-β) := by
  let := h.charted
  intro H₀
  exact (F.local_power h).trans (H₀.power_iff F.cover (F.frames.equations h) hc).symm

theorem exists_reference (hc : IsCompact (supportOf A D)) (hp : WeilPower A D u β) :
    letI := h.charted
    ∃ H₀ : Reference (F.frames.bundle h), ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured (supportOf A D),
      u y ≤ B * H₀.radius F.cover (F.frames.equations h) y ^ (-β) := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : SigmaCompactSpace X := inferInstance
  obtain ⟨H₀⟩ := (F.frames.bundle h).exists_reference F.cover
  exact ⟨H₀,(F.power_iff h hc H₀).mp hp⟩

end WeilFrames
end DivisorNeighborhoods.Lecture
