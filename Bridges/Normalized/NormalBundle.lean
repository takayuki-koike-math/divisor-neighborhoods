module

public import Bridges.Normalized.SuspensionType

/-!
# Unitary frames of the normal line in Lemma 3.1

The multiplier from chart k to chart j acts on the normal coordinate
by multiplication by t j k. Its absolute value is one, so the fiber norm
is independent of the chosen frame.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Tube
open Bundle Set Filter
open scoped Bundle Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {X : Type} [TopologicalSpace X] {Y : Set X} {J : Type} {U : J → Set Y}
    (ho : ∀ j, IsOpen (U j)) (i : Y → J) (hi : ∀ y, y ∈ U (i y))
    (t : Ueda.Flat.Cocycle U)

include ho in
/-- The changes of frame are constant on a neighborhood in the curve. -/
theorem locally (j k : J) (x : Y) (hj : x ∈ U j) (hk : x ∈ U k) :
    ∀ᶠ y in 𝓝 x, t.toComplex U j k y = t.toComplex U j k x := by
  rw [← nhdsWithin_eq_nhds.mpr (((ho j).inter (ho k)).mem_nhds ⟨hj,hk⟩)]
  exact (eventually_nhds_subtype_iff (U j ∩ U k) ⟨x,hj,hk⟩
    (fun y => t.toComplex U j k y = t.toComplex U j k x)).mp
    ((IsLocallyConstant.iff_eventually_eq _).mp (t.toComplex_locallyConstant U j k) _)

/-- The normal bundle defined by the unitary changes of coordinate. -/
def normalBundle : VectorBundleCore ℂ Y ℂ J where
  baseSet := U
  isOpen_baseSet := ho
  indexAt := i
  mem_baseSet_at := hi
  coordChange j k y := ContinuousLinearMap.mul ℂ ℂ (t.toComplex U k j y)
  coordChange_self j y hy v := by
    have he := t.toComplex_law U j j j y ⟨⟨hy,hy⟩,hy⟩
    have hn : t.toComplex U j j y ≠ 0 :=
      norm_ne_zero_iff.mp ((t.toComplex_unit U j j y).trans_ne one_ne_zero)
    change t.toComplex U j j y * v = v
    rw [mul_right_cancel₀ hn (he.trans (one_mul _).symm),one_mul]
  continuousOn_coordChange j k := by
    have hc : ContinuousOn (t.toComplex U k j) (U k ∩ U j) :=
      continuousOn_iff_continuous_domRestrict.mpr (t.toComplex_locallyConstant U k j).continuous
    exact (ContinuousLinearMap.mul ℂ ℂ).continuous.comp_continuousOn
      (hc.mono (fun _ h => ⟨h.2,h.1⟩))
  coordChange_comp j k l y hy v := by
    change t.toComplex U l k y * (t.toComplex U k j y * v) = t.toComplex U l j y * v
    rw [← mul_assoc,t.toComplex_law U l k j y ⟨⟨hy.2,hy.1.2⟩,hy.1.1⟩]

instance normalNorm (y : Y) : NormedAddCommGroup ((normalBundle ho i hi t).Fiber y) :=
  inferInstanceAs (NormedAddCommGroup ℂ)

instance normalReal (y : Y) : NormedSpace ℝ ((normalBundle ho i hi t).Fiber y) :=
  inferInstanceAs (NormedSpace ℝ ℂ)

theorem normal_change (j k : J) (v : TotalSpace ℂ (normalBundle ho i hi t).Fiber)
    (hj : v.1 ∈ U j) (hk : v.1 ∈ U k) :
    ((normalBundle ho i hi t).localTriv j v).2 =
      t.toComplex U j k v.1 * ((normalBundle ho i hi t).localTriv k v).2 := by
  let w : ℂ := v.2
  change t.toComplex U j (i v.1) v.1 * w =
    t.toComplex U j k v.1 * (t.toComplex U k (i v.1) v.1 * w)
  rw [← mul_assoc,t.toComplex_law U j k (i v.1) v.1 ⟨⟨hj,hk⟩,hi v.1⟩]

/-- The local frames preserve lengths and scalar multiplication along
the real rays used for the tubular coordinates. -/
def normalFrames : NormalFrames (normalBundle ho i hi t).Fiber where
  chart y := (normalBundle ho i hi t).localTriv (i y)
  at_base := hi
  length y v _ := by
    let w : ℂ := v.2
    change ‖t.toComplex U (i y) (i v.1) v.1 * w‖ = ‖w‖
    rw [norm_mul,t.toComplex_unit,one_mul]
  scale y v r _ := by
    let w : ℂ := v.2
    change t.toComplex U (i y) (i v.1) v.1 * (r • w) =
      r • (t.toComplex U (i y) (i v.1) v.1 * w)
    rw [mul_smul_comm]

end DivisorNeighborhoods.Gamma.Tube
