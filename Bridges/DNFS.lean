module

public import Bridges.SublevelStokes
public import Bridges.CompactTest

/-!
# From zero bulk to Levi-flat regular levels, via boundary Stokes

This is the boundary argument of version 7. The primitive used for the
DNFS functional is unmodified in the statement. Only one truncation
height is used throughout the proof.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler.Boundary
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open Exterior OrientedAtlasIntegral
local notation "Box" => ANNS.BoxFormStokes.Model
variable {E X A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m n : ℕ} [TopologicalSpace X] [ChartedSpace (Box n) X]
    {c : A → OpenPartialHomeomorph X (Box n)} {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] {p : X → M} {u : M → ℝ} {t : ℝ}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] {k : Background E M}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    [IsManifold 𝓘(ℝ,Box n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {R : BoundaryDomainCharts c {x | u (p x) ≤ t}} {K : Compacts X}
open Coefficients ManifoldExteriorDerivative

/-- The outward DNFS integral of the actual boundary form. -/
def flux (U : Domain E c p) (C : OrientedCover c)
    (R : BoundaryDomainCharts c {x | u (p x) ≤ t}) (k : Background E M)
    (m : ℕ) (K : Compacts X) : ℂ :=
  R.boundaryIntegral C K ((U.frames C).component n (primitive k p u m))

theorem dnfs_zero (U : Domain E c p) (C : OrientedCover c) (hp : Continuous p)
    (hk : k.IsKahler) (hu : Regular E p u) (hm : Marked c (u ∘ p) t R)
    (hs : ∀ x ∉ K, test k p u m t x = 0) (hz : ∀ x, bulk k p u m x = 0) :
    flux U C R k m K = 0 := by
  rw [flux,dnfs_bulk U C hp hk hu hm hs]
  have he : topIn p c (bulk k p u m) = 0 := by
    funext j y
    rw [topIn,hz,map_zero,map_zero]
    rfl
  rw [he]
  apply Eq.trans _ (OrientedAtlasIntegral.integral_zero c volume C K)
  unfold strictIntegral
  congr 1
  ext j y
  simp

theorem flat_of_flux (U : Domain E c p) (C : OrientedCover c) (hp : Continuous p)
    (hk : k.IsKahler) (hu : Regular E p u) (hm : Marked c (u ∘ p) t R)
    (hpos : ∀ x v, 0 ≤ thetaEntry (levi E u (p x)) v)
    (hr : ∀ x, u (p x) = t → diff E u (p x) ≠ 0)
    (b : E ≃ₗ[ℂ] (ι → ℂ)) (hn : 2 ≤ Fintype.card ι)
    (hv : ∀ j y, y ∈ (c j).target → 0 < (topIn p c (volumeField k p (Fintype.card ι)) j y).re)
    (hs : ∀ x ∉ K, test k p u (Fintype.card ι) t x = 0)
    (hK : ∀ x, u (p x) = t → x ∈ K)
    (hzero : flux U C R k (Fintype.card ι) K = 0) :
      ∀ x, u (p x) = t → TangentialZero E u (p x) := by
  let m := Fintype.card ι
  let L := U.frames C
  let η := L.component n (test k p u m t)
  have ht : R.boundaryIntegral C K η = 0 := by
    refine (boundary_congr C hm K η (L.component n (primitive k p u m)) ?_).trans hzero
    intro x hx
    unfold η PointFrames.component
    rw [test_eq k hx.le]
  have hs' : ∀ x ∉ K, η x = 0 := by
    intro x hx
    unfold η PointFrames.component
    rw [hs x hx,map_zero]
    rfl
  have hη : ∀ i, ContDiffOn ℝ ∞ (coordinate (c i) η) (c i).target :=
    L.smooth_part (test_derivative U C hp hk hu m t) n
  intro x hx
  obtain ⟨j,i,hi,hxj,hy,he⟩ := face_vanishes C hm hη hs' hK
    (fun _ _ h _ h' hy0 => (density_sign U C hp hu hm hpos hr b hn hv h h' hy0).1)
    ht x hx
  have hflat := (density_sign U C hp hu hm hpos hr b hn hv hi ((c j).map_source hxj) hy).2 he
  rwa [(c j).left_inv hxj] at hflat

theorem regular_flat (U : Domain E c p) (C : OrientedCover c) (hp : Continuous p)
    (hk : k.IsKahler) (hu : Regular E p u) (hm : Marked c (u ∘ p) t R)
    (hpos : ∀ x v, 0 ≤ thetaEntry (levi E u (p x)) v)
    (hr : ∀ x, u (p x) = t → diff E u (p x) ≠ 0)
    (b : E ≃ₗ[ℂ] (ι → ℂ)) (hn : 2 ≤ Fintype.card ι)
    (hv : ∀ j y, y ∈ (c j).target → 0 < (topIn p c (volumeField k p (Fintype.card ι)) j y).re)
    (hs : ∀ x ∉ K, test k p u (Fintype.card ι) t x = 0)
    (hK : ∀ x, u (p x) = t → x ∈ K)
    (hz : ∀ x, bulk k p u (Fintype.card ι) x = 0) :
    flux U C R k (Fintype.card ι) K = 0 ∧
      ∀ x, u (p x) = t → TangentialZero E u (p x) := by
  have hzero := dnfs_zero U C hp hk hu hm hs hz
  exact ⟨hzero,flat_of_flux U C hp hk hu hm hpos hr b hn hv hs hK hzero⟩

variable {F : Type} {V : M → Type} [∀ y, NormedAddCommGroup (V y)]
    {σ : ∀ y, V y} {S : Set M} {c₀ : ℝ} {Φ : M → ℝ}

omit [TopologicalSpace M] in
theorem truncate_level {x s : ℝ} (hs : c₀ + 1 < s) :
    Cutoff.truncate c₀ x = s - Cutoff.offset c₀ ↔ x = s := by
  constructor
  · intro he
    have hx : c₀ + 1 < x := by
      by_contra! hh
      have hb := Cutoff.monotone_truncate c₀ hh
      rw [Cutoff.truncate_affine (le_refl _),he] at hb
      linarith
    rw [Cutoff.truncate_affine hx.le] at he
    linarith
  · rintro rfl
    exact Cutoff.truncate_affine hs.le

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem diff_affine {z : M} (h : SmoothAt E Φ z) (hz : c₀ + 1 < Φ z) :
    diff E (Cutoff.truncate c₀ ∘ Φ) z = diff E Φ z := by
  rw [h.diff_comp (Cutoff.smooth_truncate c₀),Cutoff.deriv_truncate]
  dsimp only
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ Φ z - c₀),one_smul]

/-- The original potential on a high regular level, with the fixed u
of v7 throughout. -/
theorem high_regular [T2Space M] (U : Domain E c p) (C : OrientedCover c)
    (hk : k.IsKahler) (r : Region σ p S) (hu : Regular E p Φ)
    (hcont : ContinuousOn Φ (S \ {y | σ y = 0}))
    (ho : OuterBound σ p S Φ c₀) (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop)
    (hpos : ∀ x v, 0 ≤ thetaEntry (levi E Φ (p x)) v)
    (b : E ≃ₗ[ℂ] (ι → ℂ)) (hn : 2 ≤ Fintype.card ι)
    (hd : 2 * Fintype.card ι = n+1)
    (hv : ∀ j y, y ∈ (c j).target → 0 < (topIn p c (volumeField k p (Fintype.card ι)) j y).re)
    (hz : ∀ x, bulk k p (Cutoff.truncate c₀ ∘ Φ) (Fintype.card ι) x = 0)
    {s : ℝ} (hs : c₀ + 1 < s)
    (hr : ∀ x, Φ (p x) = s → diff E Φ (p x) ≠ 0) :
    ∀ x, Φ (p x) = s → TangentialZero E Φ (p x) := by
  let u := Cutoff.truncate c₀ ∘ Φ
  let t := s - Cutoff.offset c₀
  have ht' : 0 < t := sub_pos.mpr ((Cutoff.offset_bounds c₀).2.trans_lt hs)
  have hreg : Regular E p u := hu.comp (Cutoff.smooth_truncate c₀)
  have hr' (x : X) (hx : u (p x) = t) : diff E u (p x) ≠ 0 := by
    have he : Φ (p x) = s := (truncate_level hs).mp hx
    rw [show diff E u (p x) = _ from diff_affine (c₀ := c₀) (hu x) (he.symm ▸ hs)]
    exact hr _ he
  obtain ⟨K,hK,hL⟩ := test_support r k hu hcont ho ht (Fintype.card ι) ht'
  obtain ⟨d,C',U',R,hm,hv'⟩ := refine_cover U C r.embedding.continuous hreg hd hr' hv
  have hf := (regular_flat U' C' r.embedding.continuous hk hreg hm
    (fun x => (hu x).truncate_pos (hpos x) c₀) hr' b hn hv' hK hL hz).2
  intro x hx
  have hx' : c₀ + 1 < Φ (p x) := hx.symm ▸ hs
  have he := hf x ((truncate_level hs).mpr hx)
  unfold TangentialZero at he
  unfold u at he
  rwa [diff_affine (hu x) hx',(hu x).truncate_eq hx'] at he

end DivisorNeighborhoods.Kahler.Boundary
