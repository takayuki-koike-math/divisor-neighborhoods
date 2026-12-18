module

public import Bridges.ChartStalk
public import Bridges.Multiplicity
public import Bridges.Flat

/-!
# Effective Cartier data and a common multiplicity bound

An equation is given in each frame of the divisor bundle. The transition
law gives the same principal ideal in every frame. The branch bound is
constructed using compactness of the support, separately from any jet.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Filter Set Ueda
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y : Set M} {x z : M} {m : ℕ}

variable {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}

/-- Local equations of an effective Cartier divisor with support Y. -/
structure Equations (Y : Set M) (L : Flat.LineCocycle (E := E) W) where
  w : J → M → ℂ
  hol : ∀ j, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (w j) (W j)
  equation : ∀ i j y, y ∈ W i ∩ W j → w i y = L.g i j y * w j y
  support : ∀ j y, y ∈ W j → (y ∈ Y ↔ w j y = 0)
  nonzero : ∀ j y, y ∈ W j → y ∈ Y → ¬∀ᶠ u in 𝓝 y, w j u = 0

namespace Equations
variable (D : Equations Y L) {i j : J}

def germ (i : J) (x : M) (hi : x ∈ W i) :=
  Main.scalarPointGerm (W i) (L.isOpen i) (D.w i) (D.hol i) x hi

omit [FiniteDimensional ℂ E] in
theorem germ_ne (hi : x ∈ W i) (hy : x ∈ Y) : D.germ i x hi ≠ 0 := by
  intro he
  apply D.nonzero i x hi hy
  rw [← nhdsSet_singleton]
  change D.w i =ᶠ[𝓝ˢ ({x} : Set M)] fun _ => 0
  exact Germ.coe_eq.mp (congrArg Subtype.val he)

omit [FiniteDimensional ℂ E] in
theorem germ_dvd (hi : x ∈ W i) (hj : x ∈ W j) :
    D.germ i x hi ∣ D.germ j x hj := by
  have ho := (L.isOpen j).inter (L.isOpen i)
  refine ⟨Main.scalarPointGerm _ ho (L.g j i) (L.hol j i) x ⟨hj,hi⟩,?_⟩
  rw [mul_comm]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [ho.eventually_mem (show x ∈ W j ∩ W i from ⟨hj,hi⟩)] with u hu
  exact D.equation j i u hu

omit [FiniteDimensional ℂ E] in
theorem germ_span (hi : x ∈ W i) (hj : x ∈ W j) :
    Ideal.span {D.germ i x hi} = Ideal.span {D.germ j x hj} := by
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact D.germ_dvd hj hi
  · rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact D.germ_dvd hi hj

def expr (z : M) (i : J) : E → ℂ := D.w i ∘ (chartAt E z).symm

theorem analytic (hz : x ∈ (chartAt E z).source) (hi : x ∈ W i) :
    AnalyticAt ℂ (D.expr z i) (chartAt E z x) :=
  ChartStalk.analytic hz (((L.isOpen i).eventually_mem hi).mono fun _ hu =>
    (D.hol i).contMDiffAt ((L.isOpen i).mem_nhds hu))

/-- A chart is allowed to be centered elsewhere. -/
def BoundedAt (k : ℕ) (x : M) : Prop :=
  ∃ (z : M) (i : J), x ∈ (chartAt E z).source ∧ x ∈ W i ∧
    ∃ ha : AnalyticAt ℂ (D.expr z i) (chartAt E z x),
    Oka.germAt _ _ ha ≠ 0 ∧ Germs.maxMultiplicity (Oka.germAt _ _ ha) ≤ k

omit [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem BoundedAt.mono {D : Equations Y L} {l : ℕ}
    (hx : D.BoundedAt m x) (hle : m ≤ l) : D.BoundedAt l x := by
  obtain ⟨z,i,hz,hi,ha,hn,hk⟩ := hx
  exact ⟨z,i,hz,hi,ha,hn,hk.trans hle⟩

theorem local_bound (hi : x ∈ W i) (hy : x ∈ Y) :
    ∃ k : ℕ, ∀ᶠ u in 𝓝 x, D.BoundedAt k u := by
  let c := chartAt E x
  have hx := mem_chart_source E x
  have hn : ¬∀ᶠ v in 𝓝 (c x), D.expr x i v = 0 := by
    intro h
    apply D.nonzero i x hi hy
    filter_upwards [(c.continuousAt hx).eventually h,c.open_source.eventually_mem hx]
      with u hu hu'
    change D.w i (c.symm (c u)) = 0 at hu
    rwa [c.left_inv hu'] at hu
  obtain ⟨k,hk⟩ := Germs.local_multiplicity_bound (D.analytic hx hi) hn
  refine ⟨k,?_⟩
  filter_upwards [(c.continuousAt hx).eventually hk,c.open_source.eventually_mem hx,
    (L.isOpen i).eventually_mem hi] with u hu hu' hui
  exact ⟨x,i,hu',hui,hu⟩

theorem uniform_bound (hY : IsCompact Y) (hc : Y ⊆ ⋃ i, W i) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ Y, D.BoundedAt m x := by
  let U (n : ℕ) := interior {x | D.BoundedAt n x}
  have hu : Y ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
    obtain ⟨n,hn⟩ := D.local_bound hi hx
    exact mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr hn⟩
  obtain ⟨s,hs⟩ := hY.elim_finite_subcover U (fun _ => isOpen_interior) hu
  refine ⟨s.sup id + 1,Nat.succ_pos _,?_⟩
  intro x hx
  obtain ⟨n,hn,hxn⟩ := mem_iUnion₂.mp (hs hx)
  exact (show D.BoundedAt n x from interior_subset hxn).mono
    (le_trans (Finset.le_sup (f := id) hn) (Nat.le_succ _))

end Equations
end DivisorNeighborhoods
