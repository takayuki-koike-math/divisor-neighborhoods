module

public import DivisorNeighborhoods.Ideals

/-!
# Lifted frames on a cover (v7, lines 302–317, 1104–1115)

A chart has its own ring of functions, as does each overlap. Units lift
the coefficients of a generator after shrinking the charts. Agreement
on overlaps is imposed modulo an ideal. The geometric input must supply
a cover and lifts for a section on an infinitesimal neighborhood.
-/

@[expose] public section

namespace DivisorNeighborhoods.Frames

/-- Local factors of a divisor on one chart or overlap. -/
structure Factors (R : Type*) [CommRing R] (m : ℕ) where
  count : ℕ
  ideals : Fin count → Ideal R
  multiplicity : Fin count → ℕ
  bounds : ∀ k, 1 ≤ multiplicity k ∧ multiplicity k ≤ m

namespace Factors
variable {R : Type*} [CommRing R] {m : ℕ} (D : Factors R m)

def reduced : Ideal R := ∏ k, D.ideals k
def divisor : Ideal R := ∏ k, D.ideals k ^ D.multiplicity k

theorem inclusion (hm : 0 < m) (μ : ℕ) :
    D.reduced ^ (Ideals.orderFor m μ + 1) ≤ D.divisor ^ (2 * μ + 1) :=
  (Ideals.finite_order_powers Finset.univ D.ideals D.multiplicity m μ
    (fun k _ => D.bounds k) hm).1

end Factors

/-- The left and right maps on each overlap are restrictions of functions.
Only the reduction of the prescribed section on each chart matters. -/
structure Cover (m : ℕ) where
  Chart : Type
  R : Chart → Type
  S : Chart → Chart → Type
  [chartRing : ∀ i, CommRing (R i)]
  [overlapRing : ∀ i j, CommRing (S i j)]
  left : ∀ i j, R i →+* S i j
  right : ∀ i j, R j →+* S i j
  transitions : ∀ i j, (S i j)ˣ
  reduced : ∀ i, Ideal (R i)
  factors : ∀ i j, Factors (S i j) m
  prescribed : ∀ i, R i

attribute [instance] Cover.chartRing Cover.overlapRing

variable {m : ℕ} (C : Cover m)

/-- The coefficients must be chosen simultaneously for all charts. -/
def Generates (J : ∀ i j, Ideal (C.S i j)) : Prop :=
  ∃ u : ∀ i, (C.R i)ˣ,
    (∀ i, (u i : C.R i) - C.prescribed i ∈ C.reduced i) ∧
    ∀ i j, C.left i j (u i) - (C.transitions i j : C.S i j) * C.right i j (u j) ∈ J i j

def OnReducedOrder (k : ℕ) : Prop :=
  Generates C (fun i j => (C.factors i j).reduced ^ (k + 1))

def OnDivisorPower (q : ℕ) : Prop :=
  Generates C (fun i j => (C.factors i j).divisor ^ q)

/-- One witnessing collection of units suffices at the new order. -/
theorem restrict (hm : 0 < m) (μ : ℕ)
    (h : OnReducedOrder C (Ideals.orderFor m μ)) : OnDivisorPower C (2 * μ + 1) := by
  obtain ⟨u, h₀, hglue⟩ := h
  exact ⟨u, h₀, fun i j => (C.factors i j).inclusion hm μ (hglue i j)⟩

end DivisorNeighborhoods.Frames
