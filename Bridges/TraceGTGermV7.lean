module
public import Bridges.TraceGTSecondV7

/-!
# Local weak derivatives up to the face

The L² condition includes the full half-ball at each order. Test supports
may approach the face. Integrals are over the whole coordinate space
since the test functions have compact support in the indicated set.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Kahler
open ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff NNReal ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model

open Divergence _root_.Metric
open scoped InnerProductSpace
variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ} (H : HalfBallProblem i p R A g v u)


def NearTest (i : Fin (r+1)) (p : Box r) (R : ℝ) (φ : Box r → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Metric.ball p R ∩ {z | 0 < z i} ∧ HasCompactSupport φ

def NearEq (i : Fin (r+1)) (p : Box r) (f g : Box r → ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ φ, NearTest i p R φ → (∫ z, f z * φ z) = ∫ z, g z * φ z

def NearD (i : Fin (r+1)) (p : Box r) (j : Fin (r+1)) (f d : Box r → ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ φ, NearTest i p R φ →
    (∫ z, f z * partialR j φ z) = -(∫ z, d z * φ z)

def NearL2 (p : Box r) (f : Box r → ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ MemLp f 2 (volume.restrict (Metric.ball p R))

def Regular (i : Fin (r+1)) (p : Box r) : ℕ → (Box r → ℝ) → Prop
  | 0, f => NearL2 p f
  | m+1, f => NearL2 p f ∧ ∀ j, ∃ d, NearD i p j f d ∧ Regular i p m d

variable {φ f d b : Box r → ℝ} {j k : Fin (r+1)} {m : ℕ} {S : ℝ}

theorem NearTest.mono (hf : NearTest i p R φ) (h : R ≤ S) : NearTest i p S φ :=
  ⟨hf.1,hf.2.1.trans (inter_subset_inter (ball_subset_ball h) (Subset.refl _)),hf.2.2⟩

theorem NearTest.partial (hf : NearTest i p R φ) (j : Fin (r+1)) :
    NearTest i p R (partialR j φ) := by
  have hs : tsupport (partialR j φ) ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ _
  exact ⟨(hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hs.trans hf.2.1,hf.2.2.mono' ((subset_tsupport _).trans hs)⟩

theorem NearTest.pair (hf : NearTest i p R φ) (f : Box r → ℝ) :
    (∫ z in Metric.ball p R, f z * φ z) = ∫ z, f z * φ z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hz =>
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      (fun h => hz (hf.2.1 h).1))

theorem Regular.base (hf : Regular i p m f) : NearL2 p f := by
  cases m with
  | zero => exact hf
  | succ n => exact hf.1

theorem Regular.down (hf : Regular i p (m+1) f) : Regular i p m f := by
  induction m generalizing f with
  | zero => exact hf.base
  | succ m ih =>
    refine ⟨hf.base,fun j => ?_⟩
    obtain ⟨d,hd,hr⟩ := hf.2 j
    exact ⟨d,hd,ih hr⟩

theorem NearD.unique (hf : NearD i p j f d) (hg : NearD i p j f g) :
    NearEq i p d g := by
  obtain ⟨R,hR,hr⟩ := hf
  obtain ⟨S,hS,hs⟩ := hg
  refine ⟨min R S,lt_min hR hS,fun φ hφ => neg_injective ?_⟩
  exact (hr φ (hφ.mono (min_le_left _ _))).symm.trans (hs φ (hφ.mono (min_le_right _ _)))

theorem NearD.congr_left (hd : NearD i p j f d) (he : NearEq i p f b) :
    NearD i p j b d := by
  obtain ⟨R,hR,hr⟩ := hd
  obtain ⟨S,hS,hs⟩ := he
  refine ⟨min R S,lt_min hR hS,fun φ hφ => ?_⟩
  exact (hs _ ((hφ.mono (min_le_right _ _)).partial j)).symm.trans
    (hr φ (hφ.mono (min_le_left _ _)))

theorem Regular.of_eq (hf : Regular i p m f) (hb : NearL2 p b) (he : NearEq i p f b) :
    Regular i p m b := by
  cases m with
  | zero => exact hb
  | succ m =>
    refine ⟨hb,fun j => ?_⟩
    obtain ⟨d,hd,hr⟩ := hf.2 j
    exact ⟨d,hd.congr_left he,hr⟩

theorem Regular.derivative (hf : Regular i p (m+1) f) (hb : NearL2 p b)
    (hd : NearD i p j f b) : Regular i p m b := by
  obtain ⟨d,h,hr⟩ := hf.2 j
  exact hr.of_eq hb (h.unique hd)

theorem NearD.commute (hf : NearD i p j f d) (hd : NearD i p k d b)
    (hg : NearD i p k f g) : NearD i p j g b := by
  obtain ⟨R,hR,hr⟩ := hf
  obtain ⟨S,hS,hs⟩ := hd
  obtain ⟨T,hT,ht⟩ := hg
  refine ⟨min (min R S) T,lt_min (lt_min hR hS) hT,fun φ hφ => ?_⟩
  have ha := hr _ ((hφ.mono ((min_le_left _ _).trans (min_le_left _ _))).partial k)
  have hb := hs _ (hφ.mono ((min_le_left _ _).trans (min_le_right _ _)))
  have hc := ht _ ((hφ.mono (min_le_right _ _)).partial j)
  rw [hb,neg_neg] at ha
  have he : partialR j (partialR k φ) = partialR k (partialR j φ) :=
    mixed_eq j k hφ.1
  rw [he,hc] at ha
  exact neg_eq_iff_eq_neg.mp ha

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
