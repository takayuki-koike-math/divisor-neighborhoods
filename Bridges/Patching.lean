module

public import Bridges.Assembly
public import Bridges.Weights

/-!
# A smooth metric in the adapted frames of Lemma 4.1

Normalize the comparison cocycle by the finite jet lifts. Its transition
functions are 1 on the center and locally 1 modulo the prescribed power
of the divisor equation. The real parts of the weighted logarithms
patch to squared metric coefficients on the open cover.
-/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace Ueda
open scoped Topology Manifold ContDiff

namespace DivisorNeighborhoods.Patching

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {M E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {W : J → Set M} {Y : Set M} {L : Flat.LineCocycle (E := E) W} {m q : ℕ}
  {D : Jet.DivisorData (E := E) Y m} (A : Assembly.Adapted L D q)

/-- Coordinates in adapted frame j are carried into adapted frame i. -/
def t (i j : Y) (x : M) : ℂ :=
  L.g (A.index i) (A.index j) x * A.f j x / A.f i x

theorem t_ne {i j : Y} {x : M} (hi : x ∈ A.U i) (hj : x ∈ A.U j) :
    t A i j x ≠ 0 :=
  div_ne_zero (mul_ne_zero (L.ne _ _ x ⟨A.sub i hi, A.sub j hj⟩)
    (A.nz j x hj)) (A.nz i x hi)

theorem t_law {i j k : Y} {x : M} (hi : x ∈ A.U i) (hj : x ∈ A.U j)
    (hk : x ∈ A.U k) : t A i j x * t A j k x = t A i k x := by
  unfold t
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (A.nz i x hi) (A.nz j x hj))
    (A.nz i x hi), ← L.law (A.index i) (A.index j) (A.index k) x
      ⟨⟨A.sub i hi, A.sub j hj⟩, A.sub k hk⟩]
  ring

theorem t_hol (i j : Y) :
    ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (t A i j) (A.U i ∩ A.U j) := by
  unfold t
  simp only [div_eq_mul_inv]
  exact (((L.hol _ _).mono (inter_subset_inter (A.sub i) (A.sub j))).mul
    ((A.hol j).mono inter_subset_right)).mul
      (((A.hol i).mono inter_subset_left).inv₀ (fun x hx => A.nz i x hx.1))

def normalized : Flat.LineCocycle (E := E) A.U where
  isOpen := A.isOpen
  g := t A
  hol := t_hol A
  ne := fun _ _ _ hx => t_ne A hx.1 hx.2
  law := fun _ _ _ _ hx => t_law A hx.1.1 hx.1.2 hx.2

theorem t_center (hq : 0 < q) {i j : Y} (x : Y)
    (hi : (x : M) ∈ A.U i) (hj : (x : M) ∈ A.U j) : t A i j x = 1 := by
  have hmem := ((D.cofinal x q).2.trans (Ideal.pow_le_self hq.ne')) (A.error i j x hi hj)
  rw [mem_centerStalkIdeal_representative 𝓘(ℂ,E) Y (x : M) _
    (fun z => L.g (A.index i) (A.index j) z * A.f j z - A.f i z) rfl] at hmem
  exact (div_eq_one_iff_eq (A.nz i x hi)).mpr
    (sub_eq_zero.mp (hmem.self_of_nhdsWithin x.property))

/-- Squared metric coefficient in frame i. -/
def h (ρ : ↥A.active → M → ℝ) (i : Y) :=
  Weights.metricSq ρ (fun k => t A k.val i)

theorem positive (ρ : ↥A.active → M → ℝ) (i : Y) (x : M) : 0 < h A ρ i x :=
  Weights.positive ρ _ x

theorem metric_change (ρ : ↥A.active → M → ℝ) {i j : Y} {x : M}
    (hi : x ∈ A.U i) (hj : x ∈ A.U j) (hsum : ∑ k, ρ k x = 1)
    (hsub : ∀ k, ρ k x ≠ 0 → x ∈ A.U k.val) :
    h A ρ j x = h A ρ i x * ‖t A i j x‖ ^ 2 :=
  Weights.metric_change ρ (fun k => t A k.val i) (fun k => t A k.val j) x (t A i j x)
    (t_ne A hi hj) hsum (fun k hk =>
      ⟨t_ne A (hsub k hk) hi, (t_law A (hsub k hk) hi hj).symm⟩)

/-- Divisibility of the actual transition function on an ambient
neighborhood. The equation may be specified on any open set containing x. -/
theorem t_factor_on {i j : Y} (x : Y) (hi : (x : M) ∈ A.U i) (hj : (x : M) ∈ A.U j)
    {V : Set M} (hV : IsOpen V) (hx : (x : M) ∈ V)
    {w : M → ℂ} (hw : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ w V)
    (hg : D.ideal x = Ideal.span {Main.scalarPointGerm V hV w hw x hx}) :
    ∃ b : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ b x.val ∧
      ∀ᶠ z in 𝓝 x.val, t A i j z = 1 + w z ^ q * b z := by
  have hd := A.error i j x hi hj
  rw [hg, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hd
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, he, hb⟩ := a.property
  have heq : ∀ᶠ z in 𝓝 x.val, L.g (A.index i) (A.index j) z * A.f j z - A.f i z =
      w z ^ q * b z := by
    rw [← nhdsSet_singleton]
    change (fun z => L.g (A.index i) (A.index j) z * A.f j z - A.f i z) =ᶠ[𝓝ˢ ({x.val} : Set M)]
      fun z => w z ^ q * b z
    apply Germ.coe_eq.mp
    rw [← (show HolomorphicAlong.ofFun 𝓘(ℂ,E) b hb = a from Subtype.ext he)] at ha
    exact congrArg Subtype.val ha
  rw [nhdsSet_singleton] at hb
  refine ⟨fun z => b z * (A.f i z)⁻¹, hb.self_of_nhds.mul
    (((A.hol i).contMDiffAt ((A.isOpen i).mem_nhds hi)).inv₀ (A.nz i x hi)), ?_⟩
  filter_upwards [heq, (A.isOpen i).mem_nhds hi] with z hz hzi
  rw [t, sub_eq_iff_eq_add.mp hz, div_eq_mul_inv, add_mul, mul_inv_cancel₀ (A.nz i z hzi)]
  ring

theorem t_factor {i j : Y} (x : Y) (hi : (x : M) ∈ A.U i) (hj : (x : M) ∈ A.U j)
    {w : M → ℂ} (hw : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ w (W (A.index i)))
    (hg : D.ideal x = Ideal.span {Main.scalarPointGerm _ (L.isOpen _) w hw x (A.sub i hi)}) :
    ∃ b : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ b x.val ∧
      ∀ᶠ z in 𝓝 x.val, t A i j z = 1 + w z ^ q * b z :=
  t_factor_on A x hi hj (L.isOpen _) (A.sub i hi) hw hg

/-- The lifted frames have unit norm along the reduced divisor. -/
theorem metric_on_center (ρ : ↥A.active → M → ℝ) (hq : 0 < q) {i : Y} (x : Y)
    (hi : (x : M) ∈ A.U i) (hsub : ∀ k, ρ k x ≠ 0 → (x : M) ∈ A.U k.val) :
    h A ρ i x = 1 := by
  rw [h, Weights.metricSq, Weights.potential_re]
  have hz (k : ↥A.active) : ρ k x * Real.log ‖t A k.val i x‖ = 0 := by
    by_cases hk : ρ k x = 0
    · rw [hk, zero_mul]
    · rw [t_center A hq x (hsub k hk) hi, norm_one, Real.log_one, mul_zero]
  simp [hz]

theorem continuousOn (ρ : ↥A.active → M → ℝ) (i : Y)
    (hr : ∀ k, Continuous (ρ k)) (hsub : ∀ k, tsupport (ρ k) ⊆ A.U k.val) :
    ContinuousOn (h A ρ i) (A.U i) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hterm (k : ↥A.active) : ContinuousAt
      (fun z => ρ k z * Real.log ‖t A k.val i z‖) x := by
    by_cases hk : x ∈ tsupport (ρ k)
    · have hki := hsub k hk
      have ht := (t_hol A k.val i).continuousOn.continuousAt
        (((A.isOpen k.val).inter (A.isOpen i)).mem_nhds ⟨hki, hx⟩)
      exact (hr k).continuousAt.mul (ht.norm.log (norm_ne_zero_iff.mpr (t_ne A hki hx)))
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hk] with z hz
      simp [hz]
  unfold h Weights.metricSq
  simp only [Weights.potential_re]
  apply ContinuousAt.rexp
  apply continuousAt_const.mul
  exact tendsto_finsetSum _ (fun k _ => hterm k)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

omit [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem real_smooth {g : M → ℂ} {x : M}
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g x := by
  rw [contMDiffAt_iff] at hg ⊢
  exact ⟨hg.1, hg.2.restrict_scalars ℝ⟩

/-- Smoothness across the boundaries of auxiliary charts follows from
subordination of the topological supports, without any extensions of t. -/
theorem smoothOn (ρ : ↥A.active → M → ℝ) (i : Y)
    (hr : ∀ k, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (ρ k))
    (hsub : ∀ k, tsupport (ρ k) ⊆ A.U k.val) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ (h A ρ i) (A.U i) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  have hterm (k : ↥A.active) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞
      (fun z => ρ k z * Real.log ‖t A k.val i z‖) x := by
    by_cases hk : x ∈ tsupport (ρ k)
    · have hki := hsub k hk
      have ht := real_smooth ((t_hol A k.val i).contMDiffAt
        (((A.isOpen k.val).inter (A.isOpen i)).mem_nhds ⟨hki, hx⟩))
      have hn := t_ne A hki hx
      exact (hr k x).mul ((Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hn)).comp_contMDiffAt
        (f := fun z => ‖t A k.val i z‖) ((contDiffAt_norm ℝ hn).comp_contMDiffAt ht))
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hk] with z hz
      simp [hz]
  unfold h Weights.metricSq
  simp only [Weights.potential_re]
  exact Real.contDiff_exp.contDiffAt.comp_contMDiffAt
    (contMDiffAt_const.mul (ContMDiffAt.sum (t := Finset.univ) (fun k _ => hterm k)))

end DivisorNeighborhoods.Patching
