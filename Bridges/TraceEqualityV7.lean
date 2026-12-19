module

public import Bridges.TraceLocalV7
public import Bridges.TraceFlatV7
public import Bridges.PrimitiveV7Cutoff
public import Bridges.SmoothReference

/-!
# The intersection number and unitary flatness in Theorem 1.1

On Ω use (2.9) for smooth functions. For the converse, compute with the
flat metric provided by the unitary frames. The logarithm of the ratio
of the two metrics accounts for their curvature difference.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Hypersurface Defining Atlas.Pure LeviLeaf
open Kahler Exterior Filter Set
open scoped Manifold ContDiff Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000

variable {n : ℕ} {X : Type} [TopologicalSpace X] {I : Type} {U : I → Set X} {Y : Set X}

section Metric
variable [ChartedSpace (H n) X] {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
    (cover : ∀ x : X, ∃ i, x ∈ U i) (g k : Reference L)

/-- The difference of the two curvatures is the Hessian of a global
smooth function. The metric components have the same transition rule. -/
theorem metric_ratio :
    ∃ u : X → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u ∧
      ∀ x, k.curvature cover x = g.curvature cover x - levi (H n) u x := by
  let i := fun x => (cover x).choose
  have hi (x) : x ∈ U (i x) := (cover x).choose_spec
  let u := fun x => Real.log (k.r (i x) x) - Real.log (g.r (i x) x)
  have he {x : X} {j : I} (h : x ∈ U j) :
      u x = Real.log (k.r j x) - Real.log (g.r j x) := by
    have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr (L.ne j (i x) x ⟨h,hi x⟩))
    dsimp only [u]
    rw [k.change j _ x ⟨h,hi x⟩,g.change j _ x ⟨h,hi x⟩,
      Real.log_mul (k.pos j x h).ne' hn,Real.log_mul (g.pos j x h).ne' hn]
    ring
  have hs : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u := by
    intro x
    have hj := (L.isOpen _).mem_nhds (hi x)
    have hd (m : Reference L) :
        ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (Real.log ∘ m.r (i x)) x :=
      (Real.contDiffAt_log.mpr (m.pos _ _ (hi x)).ne').contMDiffAt.comp x
        ((m.smooth _).contMDiffAt hj)
    exact ((hd k).sub (hd g)).congr_of_eventuallyEq (eventually_of_mem hj fun _ hy => he hy)
  refine ⟨u,hs,fun x => ?_⟩
  rw [← corrected_curvature cover g hs]
  let e := chartAt (H n) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto
  apply Connection.ddc_congr
  filter_upwards [ht.eventually ((L.isOpen _).eventually_mem (hi x))] with z hz
  change -Real.log (k.r (i x) (e.symm z)) =
    -Real.log (Real.exp (u (e.symm z)) * g.r (i x) (e.symm z))
  rw [Real.log_mul (Real.exp_pos _).ne' (g.pos _ _ hz).ne',Real.log_exp,he hz]
  ring

end Metric

section Initial
variable [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    [T2Space X] [SigmaCompactSpace X]
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}

/-- Initial metric of Theorem 1.1, just before (2.8). Use a smooth
cutoff to make the canonical section have unit norm outside a compact
neighborhood. The logarithm there is zero and so is the curvature. -/
theorem initial_metric (cover : ∀ x : X, ∃ i, x ∈ U i) (D : Equations Y L) (hk : IsCompact Y) :
    ∃ (k : Reference L) (K : Set X), IsCompact K ∧ Y ⊆ interior K ∧
      ∀ x ∉ K, k.radius cover D x ^ 2 = 1 ∧ k.curvature cover x = 0 := by
  obtain ⟨g⟩ := L.exists_reference cover
  obtain ⟨χ,hχ,hc,_,h₁,_⟩ := Primitive.cutoff_inside (E := H n) hk isOpen_univ
    (subset_univ Y)
  let r := fun x => g.radius cover D x ^ 2
  have hr (x : X) (hx : x ∉ Y) : 0 < r x := by
    obtain ⟨i,hi⟩ := cover x
    rw [show r x = _ from g.radius_sq cover D hi]
    exact mul_pos (g.pos i x hi)
      (pow_pos (norm_pos_iff.mpr (mt (D.support i x hi).mpr hx)) _)
  have hs : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ r := by
    intro x
    obtain ⟨i,hi⟩ := cover x
    have hg := (g.smooth i).contMDiffAt ((L.isOpen i).mem_nhds hi)
    have hw := Patching.real_smooth ((D.hol i).contMDiffAt ((L.isOpen i).mem_nhds hi))
    have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) (D.w i x) := contDiffAt_id.norm_sq ℂ
    apply (hg.mul (hn.contMDiffAt.comp x hw)).congr_of_eventuallyEq
    filter_upwards [(L.isOpen i).eventually_mem hi] with y hiy
    exact g.radius_sq cover D hiy
  let f := fun x => (χ x - 1) * Real.log (r x)
  have hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f := by
    intro x
    by_cases hx : x ∈ Y
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [h₁ _ hx] with y hy
      simp [f,hy]
    · have hl : ContDiffAt ℝ ∞ Real.log (r x) := Real.contDiffAt_log.mpr (hr x hx).ne'
      exact ((hχ x).sub contMDiffAt_const).mul (hl.contMDiffAt.comp x (hs x))
  let k := correctedMetric g hf
  have hY : Y ⊆ interior (tsupport χ) := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h₁ x hx] with y hy
    exact subset_tsupport χ (show χ y ≠ 0 from hy.symm ▸ one_ne_zero)
  have hu (x : X) (hx : x ∉ tsupport χ) : k.radius cover D x ^ 2 = 1 := by
    have hc' : χ x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.self_of_nhds
    have hp := hr x (fun h => hx (interior_subset (hY h)))
    rw [show k.radius cover D x ^ 2 = _ from g.rescale_radius cover D (Real.exp ∘ f)
      (Real.contDiff_exp.contMDiff.comp hf) (fun _ => Real.exp_pos _) x]
    change Real.exp ((χ x - 1) * Real.log (r x)) * r x = 1
    rw [hc',zero_sub,neg_one_mul,Real.exp_neg,Real.exp_log hp,inv_mul_cancel₀ hp.ne']
  refine ⟨k,tsupport χ,hc,hY,fun x hx => ⟨hu x hx,?_⟩⟩
  rw [k.curvature_off cover D (fun h => hx (interior_subset (hY h)))]
  let e := chartAt (H n) x
  have hxe : x ∈ e.source := mem_chart_source _ _
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hxe] using (e.continuousAt_symm (e.map_source hxe)).tendsto
  have he : localFn (H n) (k.weight cover D) x =ᶠ[𝓝 (e x)] fun _ => (0 : ℝ) := by
    filter_upwards [ht.eventually ((isClosed_tsupport χ).isOpen_compl.eventually_mem hx)]
      with z hz
    change -Real.log (k.radius cover D (e.symm z) ^ 2) = 0
    rw [hu _ hz,Real.log_one,neg_zero]
  rw [levi,Connection.ddc_congr he]
  apply ext₂
  intro v w
  rw [ddc_eval contDiffAt_const]
  simp

end Initial

variable {E F G ι D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [AddCommGroup G] [Module ℝ G] [Fintype ι]
    [AddCommGroup D] [Module ℝ D]
    [TopologicalSpace.SeparableSpace E] [CompleteSpace E]
    {T : E →ₗ[ℝ] F} {W : ι → E →ₗ[ℝ] E} {P : ι → F →ₗ[ℝ] F}
    (M : HessianPartition D W) [T2Space X] [SigmaCompactSpace X]
    {A : Atlas X} (h : A.Pure n)

variable {Energy : ι → Type*} [∀ j, NormedAddCommGroup (Energy j)]
    [∀ j, InnerProductSpace ℝ (Energy j)]

/-- The sign, the unitary flatness equivalence and the Levi-flat basis
in Theorem 1.1. The inputs include the smooth Poisson solution, the local
exhaustions and the two integral identities (2.9). For the reverse
implication the second identity is used for the logarithmic metric ratio,
as allowed by its smooth test function quantifier. -/
theorem theorem_1_1_v7
    (hk : IsCompact Y) (hy : IsConnected Y)
    (cover : ∀ x : X, ∃ i, x ∈ U i)
    (J : Submodule ℝ (X → Piece (H n) 2)) (d : J →ₗ[ℝ] D)
    (hinj : Function.Injective d) (hT : Continuous T)
    (hw : ∀ j x y, ⟪W j x,y⟫_ℝ = ⟪x,W j y⟫_ℝ)
    (hp : ∀ j x y, ⟪P j x,y⟫_ℝ = ⟪x,P j y⟫_ℝ)
    (hP : ∀ x, ∑ j, P j (P j x) = x)
    (ht : ∀ j z, T (W j z) = P j (T z))
    (δ : ι → G) (R : G →ₗ[ℝ] ℝ) (hδ : ∑ j, δ j = 0) (q : ℝ) :
    letI := h.charted
    ∀ {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
      (_D : Equations Y L) (g : Reference L)
      (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f)
      (hg : g.curvature cover ∈ J) (hreg : levi (H n) f ∈ J)
      (a : E), M.into a = d ⟨g.curvature cover,hg⟩ →
    square T ((2 * Real.pi) • a) = (2 * Real.pi) ^ 2 * q →
    (∀ u : X → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u →
      ∀ (hu : levi (H n) u ∈ J) (z : E), M.into z = d ⟨levi (H n) u,hu⟩ →
        mixed T ((2 * Real.pi) • a) z = 0) →
    ∀ (ex : ∀ j, LocalDirichlet (Energy j) T (W j) (P j)
      ((M.weight j).comp M.into) (M.weight j (d ⟨levi (H n) f,hreg⟩)) (R (δ j))),
    (∀ j, (4 * Real.pi) • P j (ex j).rhs = (2 : ℝ) • P j (T ((2 * Real.pi) • a))) →
    q ≤ 0 ∧ (q = 0 ↔ Nonempty (UnitaryFrames L)) ∧
      (q = 0 ↔ ∀ x, (correctedMetric g hf).curvature cover x = 0) ∧
      (q = 0 → (𝓝ˢ Y).HasBasis (fun O : Set X => IsOpen O ∧ IsConnected O ∧ Y ⊆ O ∧
        IsCompact (closure O) ∧ IsCompact (frontier O) ∧
        SmoothHypersurface A (frontier O) ∧ LeviLeaf.Flat A (frontier O)) id) := by
  let := h.charted
  let := h.complex ∞
  intro L e g f hf hg hreg a ha hq hm ex hl
  obtain ⟨hs,he,hb⟩ := basis_of_local_dirichlet M h hk hy cover J d hinj hT hw hp hP ht
    δ R hδ q e g f hf hg hreg a ha hq (hm f hf hreg) ex hl
  refine ⟨hs,⟨fun hz => ?_,fun hu => ?_⟩,he,hb⟩
  · exact (unitary_iff_flat_metric cover).mpr ⟨correctedMetric g hf,he.mp hz⟩
  · obtain ⟨k,hk'⟩ := (unitary_iff_flat_metric cover).mp hu
    obtain ⟨u,hsu,heq⟩ := metric_ratio cover g k
    have he' : levi (H n) u = g.curvature cover := by
      funext x
      exact (sub_eq_zero.mp ((heq x).symm.trans (hk' x))).symm
    have hup : levi (H n) u ∈ J := he'.symm ▸ hg
    have hu' := hm u hsu hup a (ha.trans (congrArg d (Subtype.ext he'.symm)))
    let C := (2 * Real.pi) • a
    have hz : mixed T C C = 0 := by
      change mixed T C ((2 * Real.pi) • a) = 0
      rw [mixed,map_smul,real_inner_smul_right,real_inner_smul_right,← mul_sub]
      apply mul_eq_zero_of_right
      simpa only [mixed,map_smul] using hu'
    simp only [mixed,real_inner_self_eq_norm_sq] at hz
    have hn : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp (hq.symm.trans hz)).resolve_left hn

end DivisorNeighborhoods.Trace
