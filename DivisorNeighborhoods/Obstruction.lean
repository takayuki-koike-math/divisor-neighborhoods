module

public import DivisorNeighborhoods.Growth
public import DivisorNeighborhoods.Cutoff
public import DivisorNeighborhoods.Transfer

/-!
# One finite obstruction and the infimum formula

The cover family represents all admissible refinements with local lifts.
The identification of the first obstruction with the geometric Ueda type
of a smooth curve is external to the model.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Asymptotics
open scoped ENNReal Topology

namespace DivisorNeighborhoods.Growth

variable {m : ℕ} {β : Type*} (cover : β → Frames.Cover m)

/-- No extension of the prescribed generator on any refinement. -/
def Obstructed (k : ℕ) : Prop := ∀ i, ¬ Frames.OnReducedOrder (cover i) k

open Classical in
def coverType : ℝ≥0∞ :=
  if h : ∃ k, Obstructed cover k then (Nat.find h : ℝ≥0∞) else ∞

theorem coverType_eq_top : coverType cover = ∞ ↔ InfiniteType cover := by
  classical
  unfold coverType
  split
  · rename_i h
    constructor
    · exact fun he => False.elim (ENNReal.natCast_ne_top _ he)
    · intro hi
      obtain ⟨i, hi⟩ := hi (Nat.find h)
      exact False.elim (Nat.find_spec h i hi)
  · rename_i h
    refine ⟨fun _ k => ?_, fun _ => rfl⟩
    by_contra! hn
    exact h ⟨k, hn⟩

theorem coverType_le {k : ℕ} (hk : Obstructed cover k) : coverType cover ≤ (k : ℝ≥0∞) := by
  classical
  have h : ∃ j, Obstructed cover j := ⟨k, hk⟩
  rw [coverType, dite_eq_left h]
  exact_mod_cast Nat.find_min' h hk

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]
  {l : Filter X} {r Φ : X → ℝ} {b c : ℝ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {L : X → ι → ℝ}

/-- Build the metric input directly from the calculus of forms and pointwise
bounds. This version does not require the scalar integration by parts equations. -/
def MetricInput.of_forms {A : Type*} [Ring A] {D : Forms.Calculus A}
    {I : Forms.Integration D} {ψ u : X → ℝ} {χ : ℝ → ℝ} {μ : ℕ} {a C : ℝ}
    (v : Transfer.Volume I ν u) (hψ : Measurable ψ) (hχ : Mass.Cutoff χ)
    (ha : 0 < a) (hC : 0 ≤ C)
    (happroach : ∀ S ∈ l, ∀ᶠ s in atTop, Mass.band ψ s ⊆ S)
    (hcomp : ∀ᶠ x in l, 0 ≤ r x ∧ Real.exp (-(ψ x)) ≤ a * (r x) ^ 2)
    (hlevels : ∀ᶠ s in atTop, ∃ q : Transfer.Level v ψ χ s,
      q.Bounds (density ∘ L) C μ) : MetricInput ν l r u L μ :=
  ⟨ψ, χ, hψ, hχ, a, C, ha, hC, happroach, hcomp, Transfer.band_data v hχ hlevels⟩

/-- Use (4.6) at q = 2μ+1. L represents the spectrum of ddᶜ(λ ∘ Φ).
The metric construction is used only for the indicated μ. -/
theorem obstruction_at_order {μ : ℕ} (hm : 0 < m) (hb : 0 < b) (hμ : b + 1 < (μ : ℝ))
    (hc : 0 < c) (ht : Tendsto Φ l atTop) (hg : Φ =O[l] Order.power r b)
    (hp : ∀ x i, 0 ≤ L x i) (hd : Continuous (density ∘ L))
    (hr : ∃ x, 1 < leviRank (L x))
    (realize : ∀ i, Frames.OnDivisorPower (cover i) (2 * μ + 1) →
      Nonempty (MetricInput ν l r (Cutoff.truncate c ∘ Φ) L μ)) :
    Obstructed cover (Ideals.orderFor m μ) ∧
      coverType cover ≤ (Ideals.orderFor m μ : ℝ≥0∞) := by
  have h₁ : 0 ≤ Cutoff.offset c := hc.le.trans (Cutoff.offset_bounds c).1
  obtain ⟨_, hu, hu'⟩ := affine_tail h₁ ht (Cutoff.comp_affine c ht) hg
  have hno : Obstructed cover (Ideals.orderFor m μ) := by
    intro i hi
    obtain ⟨data⟩ := realize i (Frames.restrict _ hm μ hi)
    obtain ⟨x, hx⟩ := hr
    exact hx.not_ge (rank_bound hp hd hμ (data.estimates hb hu hu') x)
  exact ⟨hno, coverType_le cover hno⟩

/-- Geometric inputs about the explicitly truncated potential. -/
structure TruncatedSurface (ν : Measure X) (l : Filter X) (r Φ : X → ℝ)
    (cover : β → Frames.Cover m) where
  c : ℝ
  positive : 0 < c
  L : X → Fin 2 → ℝ
  psh : ∀ x i, 0 ≤ L x i
  strict : ∀ᶠ x in l, ∀ i, 0 < L x i
  continuous : Continuous (density ∘ L)
  realize : ∀ μ : ℕ, 0 < μ → ∀ i, Frames.OnDivisorPower (cover i) (2 * μ + 1) →
    Nonempty (MetricInput ν l r (Cutoff.truncate c ∘ Φ) L μ)

/-- Theorem 1.3(2), with the type defined by the first failed extension
and the potential modified by the smooth convex function in §4. -/
theorem coverType_eq_infimum [l.NeBot] {Strict : (X → ℝ) → Prop} {d : X → ℝ}
    (hm : 0 < m) (hr : ∀ᶠ x in l, 0 < r x) (hd : Tendsto d l (𝓝[>] 0))
    (h₁ : ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in l, a * d x ≤ r x)
    (h₂ : ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in l, a * r x ≤ d x)
    (hupper : coverType cover ≠ ∞ → Order.UedaExistence l d Strict (coverType cover).toReal)
    (hlower : coverType cover ≠ ∞ → Order.UedaConstancy l d Strict (coverType cover).toReal)
    (geom : ∀ Φ, Strict Φ → Tendsto Φ l atTop →
      Nonempty (TruncatedSurface ν l r Φ cover)) :
    coverType cover = sInf (Order.exponents l r Strict) := by
  refine type_eq_infimum (ν := ν) cover _ hm (coverType_eq_top cover).mp hr hd
    h₁ h₂ hupper hlower ?_
  intro φ hφ ht
  obtain ⟨g⟩ := geom φ hφ ht
  exact ⟨⟨Cutoff.truncate g.c ∘ φ, Cutoff.offset g.c,
    g.positive.le.trans (Cutoff.offset_bounds g.c).1, Cutoff.comp_affine g.c ht,
    g.L, g.psh, g.strict, g.continuous, g.realize⟩⟩

end DivisorNeighborhoods.Growth
