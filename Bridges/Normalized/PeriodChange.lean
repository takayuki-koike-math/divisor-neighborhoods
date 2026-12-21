module

public import Bridges.Normalized.MarkedBasis

/-!
# Periods on overlaps in the suspension of §3

The vertical displacement of two strip lifts is locally constant.
This selects one transverse equation on a neighborhood, including
points of the zero section where all three equations hold.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family
open Filter Set Projection
open scoped Topology

variable {S : TopologicalSpace.Opens ℂ}

abbrev ChartSpace (S : TopologicalSpace.Opens ℂ) := (Square × S) × ℂ

/-- The two lifts have transverse coordinates `u` and `v`, respectively.
Moving down by one imaginary period applies the polynomial of §3. -/
def Crossing (a b u v s : ℂ) : Prop :=
  (a.im = b.im ∧ u = v) ∨
  (b.im = a.im + 1 ∧ u = s * v + v ^ 2) ∨
  (a.im = b.im + 1 ∧ v = s * u + u ^ 2)

theorem suspension_change {p : ChartSpace S} (a b v : ChartSpace S → ℂ)
    (ha : ContinuousAt a p) (hb : ContinuousAt b p)
    (h : ∀ᶠ q in 𝓝 p, Crossing (a q) (b q) q.2 (v q) (q.1.2 : ℂ)) :
    SuspensionChange v p := by
  have hc : ContinuousAt (fun q => (a q).im - (b q).im) p :=
    (Complex.continuous_im.continuousAt.comp ha).sub (Complex.continuous_im.continuousAt.comp hb)
  have hsmall : ∀ᶠ q in 𝓝 p, (a q).im - (b q).im ∈
      Ioo ((a p).im - (b p).im - 1) ((a p).im - (b p).im + 1) :=
    hc.eventually (isOpen_Ioo.eventually_mem ⟨by dsimp; linarith, by dsimp; linarith⟩)
  rcases h.self_of_nhds with ⟨he,_⟩ | ⟨he,_⟩ | ⟨he,_⟩
  · left
    filter_upwards [h,hsmall] with q hq hlt
    rcases hq with ⟨_,eq⟩ | ⟨hx,_⟩ | ⟨hx,_⟩
    · exact eq.symm
    · exfalso; linarith [hlt.1]
    · exfalso; linarith [hlt.2]
  · right; right
    filter_upwards [h,hsmall] with q hq hlt
    rcases hq with ⟨hx,_⟩ | ⟨_,eq⟩ | ⟨hx,_⟩
    · exfalso; linarith [hlt.2]
    · exact eq
    · exfalso; linarith [hlt.2]
  · right; left
    filter_upwards [h,hsmall] with q hq hlt
    rcases hq with ⟨hx,_⟩ | ⟨hx,_⟩ | ⟨_,eq⟩
    · exfalso; linarith [hlt.1]
    · exfalso; linarith [hlt.1]
    · exact eq

/-- The strip and the projection are independent of the transverse
parameter, so the ANNS model at 1 suffices for the zero section. -/
theorem zero_crossing {a b : ℂ} (ha : a ∈ (MarkedFiber.model 1).strip)
    (hb : b ∈ (MarkedFiber.model 1).strip)
    (h : Projection.squareProjection a = Projection.squareProjection b) (s : ℂ) :
    Crossing a b 0 0 s := by
  simpa [Crossing,MarkedFiber.periods] using
    (MarkedFiber.model 1).alternatives ha hb ((MarkedFiber.same_base 1 a b).mpr h)

end DivisorNeighborhoods.Gamma.Family
