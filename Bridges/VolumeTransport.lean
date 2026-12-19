module

public import Bridges.VolumeTests
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Transport and uniqueness of the local volume formula

A test supported in the new chart is integrated by a finite partition
in the old atlas. ANNS compares this partition with a single weight in
the new chart. There is no common real atlas among the input data.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory Exterior OrientedAtlasIntegral
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {E X A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [TopologicalSpace X] {c : A → OpenPartialHomeomorph X (Box n)}
    {d : B → OpenPartialHomeomorph X (Box n)} {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] {p : X → M}

variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    [ChartedSpace (Box n) X] [IsManifold 𝓘(ℝ,Box n) ∞ X]

namespace VolumeCharts

omit [IsFiniteMeasure ν] in
theorem transport [IsFiniteMeasureOnCompacts ν] (C : OrientedCover c) (U : Domain E c p) (V : Domain E d p)
    {a : X → Total E} (hv : VolumeCharts c volume ν (topIn p c a))
    (hc : ∀ i, ContinuousOn (topIn p c a i) (c i).target)
    (hd : ∀ j, ContinuousOn (topIn p d a j) (d j).target)
    (hp : ∀ i y, y ∈ (c i).target → 0 < (topIn p c a i y).re)
    (hq : ∀ j y, y ∈ (d j).target → 0 < (topIn p d a j y).re) :
    VolumeCharts d volume ν (topIn p d a) := by
  intro j u hu hk hs
  let K : TopologicalSpace.Compacts X := ⟨tsupport u,hk⟩
  let P := compactPartition c C K
  obtain ⟨w,hw,hwk,hws,hwe,_⟩ := chart_weight hk (d j).open_source hs
  let f := fun i y => u ((c i).symm y) * topIn p c a i y
  let g := fun y => u ((d j).symm y) * topIn p d a j y
  have hz (x : X) (hx : x ∉ K) : u x = 0 := by_contra fun h => hx (subset_tsupport u h)
  rw [hv.compute C K f u hu hz (fun _ _ _ => rfl)]
  let cc := fun i => c (P.chart i)
  have H : finiteIntegral volume cc (fun i => f (P.chart i)) (fun i => P.weight i) =
      finiteIntegral volume (fun _ : Unit => d j) (fun _ => g) (fun _ => w) := by
    apply finiteIntegral_independent_of_locallyIntegrable volume _ _ _ _ (K : Set X)
    · exact fun i => (P.weight i).property.continuous
    · exact fun _ => hw
    · exact P.compact
    · exact fun _ => hwk
    · exact P.subordinate
    · exact fun _ => hws
    · exact P.sum_eq_one
    · intro x hx
      simpa using hwe x hx
    · intro i y _ hx
      exact mul_eq_zero_of_left (hz _ hx) _
    · intro i y _ hx
      exact mul_eq_zero_of_left (hz _ hx) _
    · intro i
      exact ((hu.comp_continuousOn (cc i).continuousOn_symm).mul
        (hc (P.chart i))).locallyIntegrableOn (cc i).open_target.measurableSet
    · intro i
      exact ((hu.comp_continuousOn (d j).continuousOn_symm).mul
        (hd j)).locallyIntegrableOn (d j).open_target.measurableSet
    · exact fun i _ y hy => (U.cross V (P.chart i) j hy).1.differentiableWithinAt
    · intro i _ y hy
      have hh := hp (P.chart i) y hy.1
      rw [U.cross_top V a (P.chart i) j hy,Complex.real_smul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
      exact pos_of_mul_pos_left hh (hq j _ ((d j).map_source hy.2)).le
    · intro i _ y hy
      let t := (cc i).symm.trans (d j)
      have ht : (d j).symm (t y) = (cc i).symm y := (d j).left_inv hy.2
      change u ((cc i).symm y) * topIn p c a (P.chart i) y =
        _ • (u ((d j).symm (t y)) * topIn p d a j (t y))
      rw [ht,U.cross_top V a (P.chart i) j hy,mul_smul_comm]
  refine H.trans ?_
  simp only [finiteIntegral,chartIntegral,Fintype.sum_unique]
  apply setIntegral_congr_fun (d j).open_target.measurableSet
  intro y _
  change w ((d j).symm y) • g y = g y
  by_cases hy : (d j).symm y ∈ K
  · rw [hwe _ hy,one_smul]
  · simp [g,hz _ hy]

variable {v : A → Box n → ℂ} {ρ : Measure X} [IsFiniteMeasure ρ]

theorem unique (C : OrientedCover c)
    (hv : VolumeCharts c volume ν v) (hr : VolumeCharts c volume ρ v) : ν = ρ := by
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (Box n) X
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let K : TopologicalSpace.Compacts X := ⟨tsupport f,f.hasCompactSupport⟩
  let g : X → ℂ := fun x => f x
  let h := fun i y => g ((c i).symm y) * v i y
  have hc : Continuous g := Complex.continuous_ofReal.comp f.continuous
  have hz (x : X) (hx : x ∉ K) : g x = 0 := by
    have he : f x = 0 := by_contra fun h => hx (subset_tsupport f h)
    simp [g,he]
  exact (hv.compare C K h g hc hz (fun _ _ _ => rfl)).trans
    (hr.compare C K h g hc hz (fun _ _ _ => rfl)).symm

end VolumeCharts
end DivisorNeighborhoods.Kahler
