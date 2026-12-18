module

public import Bridges.LectureSquareIntegral

/-!
# Assembling the integrals of the ANNS density

Subdivide a Borel set in a relatively compact region by the first
chart containing each point. Any finite disjoint subdivision gives
the same positive integral, even before finiteness is proved. For
the ordinary integral we require integrability and characterize it
in the same coordinates.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS ANNS.ChapterIII ComplexTangent ComplexGeometry
open ANNS.ManifoldExteriorDerivative Atlas.Pure
open Exterior Kahler Filter Set Complex
open scoped ContDiff Manifold ComplexOrder Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open MeasureTheory PositiveDensity
open scoped ENNReal

variable {n : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P] [Nonempty P]
    {p : P → X} (hp : Topology.IsOpenEmbedding p) {A : ComplexGeometry.Atlas X}
    {h : A.Pure n} (a : Fundamental.Metric h) {c : OpenPartialHomeomorph X (H n)}
    [MeasurableSpace P] {ν : Measure P} {s : Set P}

structure Pieces (A : ComplexGeometry.Atlas X) (p : P → X) (n : ℕ) (s : Set P) where
  count : ℕ
  chart : Fin count → OpenPartialHomeomorph X (H n)
  admits : ∀ i, A.Admits ⟨n,chart i⟩
  part : Fin count → Set P
  measurable : ∀ i, MeasurableSet (part i)
  inside : ∀ i x, x ∈ part i → p x ∈ (chart i).source
  disjoint : Pairwise (Function.onFun Disjoint part)
  covers : ⋃ i, part i = s

variable {K : Set X} {u : X → ℝ}

omit [Nonempty P] in
include h in
theorem pieces_exist [BorelSpace P] (hp : Continuous p) (hK : IsCompact K)
    (hi : ∀ x, p x ∈ K) (hs : MeasurableSet s) :
    Nonempty (Pieces A p n s) := by
  classical
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun x => (h.coord x).source)
    (fun x => (h.coord x).open_source) (fun x _ => mem_iUnion.mpr ⟨x,h.mem x⟩)
  let e := Fintype.equivFin (↥t)
  let d := fun i => h.coord (e.symm i).val
  let f := fun i => s ∩ p ⁻¹' (d i).source
  have hm (i) : MeasurableSet (f i) := hs.inter ((d i).open_source.preimage hp).measurableSet
  refine ⟨⟨_,d,fun i => h.admitted _,disjointed f,?_,?_,disjoint_disjointed f,?_⟩⟩
  · intro i
    rw [disjointed_eq_inter_compl]
    exact (hm i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hm j).compl)
  · exact fun i _ hx => (disjointed_subset f i hx).2
  · rw [iUnion_disjointed]
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp (ht (hi x))
    refine mem_iUnion.mpr ⟨e ⟨z,hz⟩,hx,?_⟩
    simpa only [mem_preimage,d,Equiv.symm_apply_apply] using hx'

namespace Pieces

variable (R : Pieces A p n s)

def region (i : Fin R.count) : Set (H n) := (R.chart i ∘ p) '' R.part i

def positiveSum (u : X → ℝ) : ℝ≥0∞ :=
  ∑ i, ∫⁻ z in R.region i, ENNReal.ofReal (chartBulk a u (R.chart i) z)

def integralSum (u : X → ℝ) : ℝ :=
  ∑ i, ∫ z in R.region i, chartBulk a u (R.chart i) z

def IntegrablePieces (u : X → ℝ) : Prop :=
  ∀ i, IntegrableOn (chartBulk a u (R.chart i)) (R.region i)

variable [BorelSpace P] [T2Space X] [SigmaCompactSpace X]

include hp in
theorem assemble (ha : a.Kahler) (hn : 2 ≤ n) (hK : IsCompact K)
    (hi : ∀ x, p x ∈ K) (hv : VolumeLaw (p := p) a ν) :
    letI := h.charted
    Regular (H n) p u →
      ((∫⁻ x in s, ENNReal.ofReal (squareRatio a u (p x)) ∂ν) = R.positiveSum a u ∧
        (IntegrableOn (squareRatio a u ∘ p) s ν ↔ R.IntegrablePieces a u) ∧
        (IntegrableOn (squareRatio a u ∘ p) s ν →
          (∫ x in s, squareRatio a u (p x) ∂ν) = R.integralSum a u)) := by
  let := h.charted
  intro hu
  have he := fun i => integral_in_chart hp a ha hn hK hi hv
    (R.admits i) (R.measurable i) (R.inside i) hu
  have hs (i : Fin R.count) : R.part i ⊆ s :=
    (subset_iUnion R.part i).trans_eq R.covers
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · conv_lhs => rw [← R.covers,lintegral_iUnion R.measurable R.disjoint,tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => (he i).1
  · exact fun h' i => (he i).2.1.mp (h'.mono_set (hs i))
  · intro h'
    have hf : IntegrableOn (squareRatio a u ∘ p) (⋃ i ∈ Finset.univ, R.part i) ν :=
      integrableOn_finset_iUnion.mpr fun i _ => (he i).2.1.mpr (h' i)
    simpa only [Finset.mem_univ,iUnion_true,R.covers] using hf
  · intro h'
    have hpart := fun i => h'.mono_set (hs i)
    have ht := integral_iUnion_fintype R.measurable R.disjoint hpart
    rw [R.covers] at ht
    exact ht.trans (Finset.sum_congr rfl fun i _ => (he i).2.2)

end Pieces

end DivisorNeighborhoods.Lecture
