module
public import Bridges.DiscLevi

/-!
# Plurisubharmonicity on complex vector spaces

Test on affine complex lines or on arbitrary holomorphic discs, with
the subharmonicity convention of ANNS I.9. Both tests characterize
the pointwise sign of the complex Hessian.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Disc
open ANNS.OneVariable Filter _root_.Metric Set Real InnerProductSpace MeasureTheory
open ANNS.ChapterIII ComplexTangent Lecture Kahler Coefficients Complex
open scoped ContDiff Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E → ℝ} {V : Set E}

def line (p v : E) (z : ℂ) := p + z • v

theorem line_analytic (p v : E) : AnalyticOnNhd ℂ (line p v) univ := by
  intro z _
  unfold line
  fun_prop

theorem line_deriv (p v : E) (z : ℂ) : fderiv ℂ (line p v) z 1 = v := by
  let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have he : HasFDerivAt (line p v) L z := L.hasFDerivAt.const_add p
  rw [he.fderiv]
  change (1:ℂ) • v = _
  exact one_smul _ _

def OnLines (u : E → ℝ) (V : Set E) : Prop :=
  ∀ p v : E, SubharmonicOn (finite (u ∘ line p v)) (line p v ⁻¹' V)

def OnDiscs (u : E → ℝ) (V : Set E) : Prop :=
  ∀ {D : Set ℂ}, IsOpen D → ∀ γ : ℂ → E, DifferentiableOn ℂ γ D → MapsTo γ D V →
    SubharmonicOn (finite (u ∘ γ)) D

theorem OnDiscs.lines (h : OnDiscs u V) (ho : IsOpen V) : OnLines u V := by
  intro p v
  have ha := line_analytic p v
  have hc := continuous_iff_continuousAt.mpr fun z => (ha z trivial).continuousAt
  exact h (ho.preimage hc) _ (ha.differentiableOn.mono (subset_univ _)) fun _ hx => hx

variable [CompleteSpace E] (ho : IsOpen V) (hu : ∀ x ∈ V, ContDiffAt ℝ 2 u x)

include ho hu in
theorem OnLines.nonneg (h : OnLines u V) :
    ∀ p ∈ V, ∀ v, 0 ≤ thetaEntry (Connection.ddc u p) v := by
  intro p hp v
  have ha := line_analytic p v
  have hc := continuous_iff_continuousAt.mpr fun z => (ha z trivial).continuousAt
  have he : line p v 0 = p := by simp [line]
  have h0 : 0 ∈ line p v ⁻¹' V := by simpa only [mem_preimage,he] using hp
  have hs (z : ℂ) (hz : z ∈ line p v ⁻¹' V) : ContDiffAt ℝ 2 (u ∘ line p v) z :=
    (hu _ hz).comp z (ha z trivial).harmonicAt.1
  have hpos := (subharmonic_iff (ho.preimage hc) hs).mp (h p v) 0 h0
  rw [disc_lap (hu _ h0) (ha 0 trivial),line_deriv,he] at hpos
  exact nonneg_of_mul_nonneg_right hpos (by positivity)

include hu in
theorem of_nonneg (h : ∀ p ∈ V, ∀ v, 0 ≤ thetaEntry (Connection.ddc u p) v) :
    OnDiscs u V := by
  intro D hD γ hg hv
  have ha := hg.analyticOnNhd hD
  have hs (z : ℂ) (hz : z ∈ D) : ContDiffAt ℝ 2 (u ∘ γ) z :=
    (hu _ (hv hz)).comp z (ha z hz).harmonicAt.1
  apply (subharmonic_iff hD hs).mpr
  intro z hz
  rw [disc_lap (hu _ (hv hz)) (ha z hz)]
  exact mul_nonneg (by positivity) (h _ (hv hz) _)

include ho hu in
theorem lines_iff_discs : OnLines u V ↔ OnDiscs u V :=
  ⟨fun h => of_nonneg hu (h.nonneg ho hu),fun h => h.lines ho⟩

theorem matrix_iff {n : ℕ} {f : H n → ℝ} {U : Set (H n)} (hU : IsOpen U)
    (hs : ∀ x ∈ U, ContDiffAt ℝ 2 f x) :
    OnDiscs f U ↔ ∀ x ∈ U, (Levi.hessian (Hypersurface.lift f) x).PosSemidef := by
  constructor
  · intro h x hx
    exact (semipositive_iff (hs x hx)).mpr ((h.lines hU).nonneg hU hs x hx)
  intro h
  exact of_nonneg hs fun x hx => (semipositive_iff (hs x hx)).mp (h x hx)

end DivisorNeighborhoods.Disc
