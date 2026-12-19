module

public import Bridges.TraceCoverV7

/-!
# The cutoff at the start of Lemma 2.3

Multiplication by χ on compactly supported tests extends to the
Dirichlet graph. Use the product rule and the smooth test identity for
Δχ to compute Δ(χf) in the weak formulation of Lemma 2.1.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Filter Set MeasureTheory
open scoped Topology Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ]
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    {Ω : TopologicalSpace.Opens X} (s : SteinCover n Ω) (j : s.ι)

namespace SteinCover

def cutTest (v : smoothTests (H n) X) : smoothTests (H n) X :=
  ⟨⟨fun x => s.χ j x * v.val x,(s.smooth j).mul v.val.contMDiff⟩,
    HasCompactSupport.mul_left (f := s.χ j) v.property⟩

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem cutTest_in {v : smoothTests (H n) X} (hv : v ∈ testsIn (H n) Ω) :
    s.cutTest j v ∈ testsIn (H n) ((Ω : Set X) ∩ (s.V j : Set X)) :=
  subset_inter (tsupport_mul_subset_right.trans hv)
    (tsupport_mul_subset_left.trans (s.support j).2)

def cutScalar (μ : Measure X) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  MemLp.toLp (fun x => s.χ j x * u x) (by
    apply (Lp.memLp u).mono ((s.smooth j).continuous.aestronglyMeasurable.mul
      (Lp.stronglyMeasurable u).aestronglyMeasurable)
    filter_upwards with x
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (s.bound j x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (s.bound j x).2)

omit [IsFiniteMeasureOnCompacts μ] in
theorem cutScalar_ae (u : Lp ℝ 2 μ) :
    ⇑(s.cutScalar j μ u) =ᵐ[μ] fun x => s.χ j x * u x :=
  MemLp.coeFn_toLp _

omit [IsFiniteMeasureOnCompacts μ] in
theorem cutScalar_continuous : Continuous (s.cutScalar j μ) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (s.cutScalar j μ a) (s.cutScalar j μ b),
    Lp.coeFn_sub a b,s.cutScalar_ae j a,s.cutScalar_ae j b] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄,← mul_sub,norm_mul,
    Real.norm_eq_abs,abs_of_nonneg (s.bound j x).1]
  exact mul_le_mul_of_nonneg_right (s.bound j x).2 (norm_nonneg _)

theorem cut_test_val (v : smoothTests (H n) X) :
    testInclusion μ (s.cutTest j v) = s.cutScalar j μ (testInclusion μ v) := by
  apply Lp.ext
  filter_upwards [(test_memLp μ (s.cutTest j v)).coeFn_toLp,(test_memLp μ v).coeFn_toLp,
    s.cutScalar_ae j (testInclusion μ v)] with x hx hy he
  rw [he]
  change ((test_memLp μ (s.cutTest j v)).toLp _) x =
    s.χ j x * ((test_memLp μ v).toLp _) x
  rw [hx,hy]
  rfl

omit [IsFiniteMeasureOnCompacts μ] in
theorem cut_symmetric (u v : Lp ℝ 2 μ) :
    ⟪s.cutScalar j μ u,v⟫_ℝ = ⟪u,s.cutScalar j μ v⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [s.cutScalar_ae j u,s.cutScalar_ae j v] with x hu hv
  rw [hu,hv,Real.inner_apply,Real.inner_apply]
  ring

end SteinCover

/-- The geometric operations on the ambient L² spaces. The three
multipliers correspond to χ on one-forms, dχ, and Δχ. The last two
identities on smooth tests are the product rule and the weak formula
for Δχ against a product of two tests. -/
structure CutoffOperators (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (grad : smoothTests (H n) X →ₗ[ℝ] B) where
  forms : B →L[ℝ] B
  first : Lp ℝ 2 μ →L[ℝ] B
  lap : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ
  symmetric : ∀ a b, ⟪forms a,b⟫_ℝ = ⟪a,forms b⟫_ℝ
  constant : ∀ a b, ∀ᵐ x ∂μ, (∀ᶠ y in 𝓝 x, s.χ j y = 1) →
    first.adjoint a x = 0 ∧ lap b x = 0
  product : ∀ v, grad (s.cutTest j v) = forms (grad v) + first (testInclusion μ v)
  divergence : ∀ v w, ⟪grad v,first (testInclusion μ w)⟫_ℝ +
    ⟪first (testInclusion μ v),grad w⟫_ℝ = -⟪lap (testInclusion μ v),testInclusion μ w⟫_ℝ

namespace CutoffOperators
variable {s j} {grad : smoothTests (H n) X →ₗ[ℝ] B} (Q : CutoffOperators s j μ grad)
    {u : Lp ℝ 2 μ × B} {b : Lp ℝ 2 μ}

def cut (u : Lp ℝ 2 μ × B) : Lp ℝ 2 μ × B :=
  (s.cutScalar j μ u.1,Q.forms u.2 + Q.first u.1)

theorem graph (hu : u ∈ dirichletGraph μ grad Ω) :
    Q.cut u ∈ dirichletGraph μ grad ((Ω : Set X) ∩ (s.V j : Set X)) := by
  have hc : Continuous Q.cut :=
    (s.cutScalar_continuous j |>.comp continuous_fst).prodMk
      ((Q.forms.continuous.comp continuous_snd).add (Q.first.continuous.comp continuous_fst))
  apply Set.MapsTo.closure _ hc hu
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨s.cutTest j v,s.cutTest_in j hv,?_⟩
  exact Prod.ext (s.cut_test_val j v) (Q.product v)

/-- F in the first display of Lemma 2.3. -/
def source (b : Lp ℝ 2 μ) (u : Lp ℝ 2 μ × B) : Lp ℝ 2 μ :=
  s.cutScalar j μ b + (2 : ℝ) • Q.first.adjoint u.2 + Q.lap u.1

theorem weak_cut (hu : WeakPoisson (dirichletGraph μ grad Ω) b u)
    {w : smoothTests (H n) X} (hw : w ∈ testsIn (H n) Ω) :
    ⟪(Q.cut u).2,grad w⟫_ℝ = -⟪Q.source b u,testInclusion μ w⟫_ℝ := by
  have hcut : s.cutTest j w ∈ testsIn (H n) Ω :=
    Set.Subset.trans (s.cutTest_in j hw) inter_subset_left
  have h := hu.2 (testInclusion μ (s.cutTest j w),grad (s.cutTest j w)) (subset_closure
    (show _ ∈ (testsIn (H n) Ω).map ((testInclusion μ).prod grad) from ⟨_,hcut,rfl⟩))
  have hd : ⟪u.2,Q.first (testInclusion μ w)⟫_ℝ + ⟪Q.first u.1,grad w⟫_ℝ =
      -⟪Q.lap u.1,testInclusion μ w⟫_ℝ := by
    suffices H : (dirichletGraph μ grad Ω : Set (Lp ℝ 2 μ × B)) ⊆
        {z : Lp ℝ 2 μ × B | ⟪z.2,Q.first (testInclusion μ w)⟫_ℝ + ⟪Q.first z.1,grad w⟫_ℝ =
          -⟪Q.lap z.1,testInclusion μ w⟫_ℝ} by exact H hu.1
    apply closure_minimal _ (isClosed_eq
      ((continuous_snd.inner continuous_const).add
        ((Q.first.continuous.comp continuous_fst).inner continuous_const))
      (((Q.lap.continuous.comp continuous_fst).inner continuous_const).neg))
    rintro _ ⟨v,_,rfl⟩
    exact Q.divergence v w
  dsimp only at h
  rw [Q.product,inner_add_right,s.cut_test_val,← s.cut_symmetric] at h
  rw [cut,source]
  dsimp only
  rw [inner_add_left,Q.symmetric,inner_add_left,inner_add_left,real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]
  linarith

/-- The normalization of Λddᶜu on U, extended by zero before taking
the restrictions to regular sublevels. -/
def rhs (b : Lp ℝ 2 μ) (u : Lp ℝ 2 μ × B) : Lp ℝ 2 μ :=
  (4 * Real.pi)⁻¹ • ((Lp.memLp (Q.source b u)).indicator
    (Ω.isOpen.inter (s.V j).isOpen).measurableSet.nullMeasurableSet).toLp _

theorem rhs_ae (b : Lp ℝ 2 μ) (u : Lp ℝ 2 μ × B) :
    ∀ᵐ x ∂μ, 4 * Real.pi * Q.rhs b u x =
      ((Ω : Set X) ∩ (s.V j : Set X)).indicator (Q.source b u) x := by
  have h := (Lp.memLp (Q.source b u)).indicator
    (Ω.isOpen.inter (s.V j).isOpen).measurableSet.nullMeasurableSet
  filter_upwards [Lp.coeFn_smul (4 * Real.pi)⁻¹ (h.toLp _),h.coeFn_toLp] with x hx he
  unfold rhs
  rw [hx,Pi.smul_apply,he,smul_eq_mul,mul_inv_cancel_left₀ (by positivity : 4 * Real.pi ≠ 0)]

theorem supported (b : Lp ℝ 2 μ) (u : Lp ℝ 2 μ × B) :
    Q.rhs b u ∈ zeroExtensions μ ((Ω : Set X) ∩ (s.V j : Set X)) := by
  filter_upwards [Q.rhs_ae b u] with x hx
  intro ho
  rw [indicator_of_notMem ho] at hx
  exact (mul_eq_zero.mp hx).resolve_left (by positivity)

theorem test_equation (hu : WeakPoisson (dirichletGraph μ grad Ω) b u)
    (v : testsIn (H n) ((Ω : Set X) ∩ (s.V j : Set X))) :
    ⟪(Q.cut u).2,grad v.val⟫_ℝ =
      -(∫ x in (Ω : Set X) ∩ (s.V j : Set X), (4 * Real.pi * Q.rhs b u x) * v.val.val x ∂μ) := by
  have hm := (Ω.isOpen.inter (s.V j).isOpen).measurableSet
  have hv : v.val ∈ testsIn (H n) Ω := Set.Subset.trans v.property inter_subset_left
  rw [Q.weak_cut hu hv,test_inner μ hm _ v.property]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae (Q.rhs_ae b u)] with x hx he
  rw [he,indicator_of_mem hx]

theorem agrees_on_weight (a : Lp ℝ 2 μ) (u : Lp ℝ 2 μ × B) :
    ∀ᵐ x ∂μ, x ∈ Ω → s.weights.φ j x ≠ 0 →
      4 * Real.pi * Q.rhs ((2 : ℝ) • a) u x = 2 * a x := by
  let b := (2 : ℝ) • a
  let z := Q.first.adjoint u.2
  filter_upwards [Q.rhs_ae b u,Q.constant u.2 u.1,
    Lp.coeFn_add (s.cutScalar j μ b + (2 : ℝ) • z) (Q.lap u.1),
    Lp.coeFn_add (s.cutScalar j μ b) ((2 : ℝ) • z),Lp.coeFn_smul (2 : ℝ) z,
    s.cutScalar_ae j b,Lp.coeFn_smul (2 : ℝ) a] with x he hc h₁ h₂ h₃ h₄ h₅
  intro hx hy
  have hv := subset_tsupport (s.weights.φ j) hy
  have hw := s.one j x hv
  obtain ⟨hz,hl⟩ := hc hw
  have hi : x ∈ (Ω : Set X) ∩ (s.V j : Set X) := ⟨hx,s.weights.supported j hv⟩
  rw [he,indicator_of_mem hi,source,h₁,Pi.add_apply,h₂,Pi.add_apply,h₃,Pi.smul_apply,
    h₄,hw.self_of_nhds,hl,hz,h₅,Pi.smul_apply]
  simp

end CutoffOperators
end DivisorNeighborhoods.Trace
