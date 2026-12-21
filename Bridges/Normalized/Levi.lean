module

public import Bridges.Normalized.SurfaceModel
public import Bridges.DiscTest
public import ANNSUeda.ChapterV.SurfaceGrowth

/-!
# The Levi sign in Lemma 3.1

ANNS Chapter V tests the Laplacian divided by four along a complex line.
In the normalization of the paper this is π times the evaluation of ddᶜ on
the pair of tangent vectors (v, iv).
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.SurfaceModel
open ANNS.ChapterIII ComplexTangent
open Kahler Exterior Coefficients
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

attribute [local instance] paired

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    {φ : X → ℝ} {x : X}

theorem levi_eq (hφ : ANNS.ChapterV.SmoothAt φ x) (v : H 2) :
    ANNS.ChapterV.levi φ x (e v) = Real.pi * thetaEntry (levi (H 2) φ x) v := by
  let p := chartAt (H 2) x x
  have he : φ ∘ ANNS.ChapterV.line x (e v) = localFn (H 2) φ x ∘ Disc.line p v := by
    funext z
    change φ ((chartAt (H 2) x).symm (e.symm (e p + z • e v))) =
      φ ((chartAt (H 2) x).symm (p + z • v))
    rw [map_add,map_smul,e.symm_apply_apply,e.symm_apply_apply]
  have hs : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ φ x :=
    hφ.comp (f := (id : X → X)) x (toPairReal x)
  have h0 : Disc.line p v 0 = p := by simp [Disc.line]
  have hc : ContDiffAt ℝ 2 (localFn (H 2) φ x) (Disc.line p v 0) := by
    rw [h0]
    exact (Coordinates.smooth_pull hs).of_le (by simp)
  rw [ANNS.ChapterV.levi,he,← Disc.lap_eq,Disc.disc_lap hc (Disc.line_analytic p v 0 trivial),
    Disc.line_deriv,h0,levi]
  change 4 * Real.pi * thetaEntry (Connection.ddc (localFn (H 2) φ x) p) v / 4 =
    Real.pi * thetaEntry (Connection.ddc (localFn (H 2) φ x) p) v
  ring

theorem levi_pos {V : Set X} (ho : IsOpen V) (hφ : ANNS.ChapterV.Strong V φ) (hx : x ∈ V) :
    ∀ v ≠ 0, 0 < thetaEntry (levi (H 2) φ x) v := by
  intro v hv
  have h := hφ.2 x hx (e v) ((map_ne_zero_iff e e.injective).mpr hv)
  rw [levi_eq (hφ.1.contMDiffAt (ho.mem_nhds hx))] at h
  exact pos_of_mul_pos_right h Real.pi_pos.le

end DivisorNeighborhoods.Gamma.SurfaceModel
