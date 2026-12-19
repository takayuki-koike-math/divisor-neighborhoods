module

public import Bridges.TraceMetricV7

/-!
# Square integrability in Lemmas 2.2 and 2.3

The Hessian of f initially acts on compactly supported tests. A local
Dirichlet problem gives an L² representative after multiplication by a
partition weight. Only the smooth weights φ act on distributions. Their
square roots act on Hilbert spaces.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Filter Set
open scoped Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {E F V G ι D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup G] [Module ℝ G] [Fintype ι]
    [AddCommGroup D] [Module ℝ D]

/-- Partition of unity acting on distributions. Here `into` sends an
L² form to its distribution, and `weight j` is multiplication by φⱼ. -/
structure HessianPartition (D : Type*) [AddCommGroup D] [Module ℝ D]
    (W : ι → E →ₗ[ℝ] E) where
  into : E →ₗ[ℝ] D
  injective : Function.Injective into
  weight : ι → D →ₗ[ℝ] D
  partition : ∀ a, ∑ j, weight j a = a
  compatible : ∀ j z, into (W j (W j z)) = weight j (into z)

/-- Local data of Lemma 2.3 before a global L² Hessian is known.
The distributional test identity is localized by the smooth weight.
No square root of a weight is applied to a distribution. -/
structure LocalDirichlet (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : E →ₗ[ℝ] F) (W : E →ₗ[ℝ] E) (P : F →ₗ[ℝ] F) (localize : E →ₗ[ℝ] D) (H : D) (B : ℝ) where
  S : ℕ → Submodule ℝ V
  nested : Monotone S
  dense : Dense (⋃ k, (S k : Set V))
  complete : ∀ k, CompleteSpace (S k)
  u : V
  load : V →L[ℝ] ℝ
  equation : ∀ z, ⟪u,z⟫_ℝ = -load z
  rhs : F
  Q : ℕ → Submodule ℝ F
  nestedQ : Monotone Q
  approx_rhs : rhs ∈ closure (⋃ k, (Q k : Set F))
  test : Set E
  pairing : E → V →L[ℝ] ℝ
  testsAt : ℕ → Set E
  exhaust : ∀ j ∈ test, ∀ᶠ k in atTop, j ∈ testsAt k
  identify : ∀ Z, (∀ j ∈ test, ⟪Z,j⟫_ℝ = pairing j u) → localize Z = H
  error : V →L[ℝ] V →L[ℝ] ℝ
  error_at_u : error u u = B
  smooth : ∀ k (v : S k), (∀ z : S k, ⟪v,z⟫_ℝ = -load (z : V)) →
    ∃ A : E, T A ∈ Q k ∧ (∀ z ∈ Q k, ⟪rhs,z⟫_ℝ = ⟪T A,z⟫_ℝ) ∧
      0 ≤ square T A ∧
      (∃ b : ℝ, 0 ≤ b ∧ ‖P (T A)‖ ^ 2 - ‖W A‖ ^ 2 = b - error v v) ∧
      ∀ j ∈ test, j ∈ testsAt k → ⟪A,j⟫_ℝ = pairing j v

variable [TopologicalSpace.SeparableSpace E] [CompleteSpace E]
    {T : E →ₗ[ℝ] F} {W : ι → E →ₗ[ℝ] E} {P : ι → F →ₗ[ℝ] F}

/-- The L² representative of ddᶜ(χ f) provided by weak compactness.
Its trace is the actual right hand side divided by 4π. -/
theorem LocalDirichlet.representative {w : E →ₗ[ℝ] E} {p : F →ₗ[ℝ] F}
    {L : E →ₗ[ℝ] D} {H : D} {b : ℝ}
    (d : LocalDirichlet V T w p L H b) (hT : Continuous T) :
    ∃ Z, L Z = H ∧ T Z = d.rhs := by
  have solve (k : ℕ) : ∃ w : d.S k, ∀ z : d.S k, ⟪w,z⟫_ℝ = -d.load z := by
    let := d.complete k
    exact (weak_dirichlet (d.load.comp (d.S k).subtypeL)).exists
  choose w hw using solve
  let v := fun k => (w k : V)
  have hweak (k : ℕ) (z : V) (hz : z ∈ d.S k) : ⟪d.u,z⟫_ℝ = ⟪v k,z⟫_ℝ :=
    (d.equation z).trans (hw k ⟨z,hz⟩).symm
  have hv := dirichlet_convergence d.S d.nested d.dense d.u v (fun k => (w k).property) hweak
  choose A hA using fun k => d.smooth k (w k) (hw k)
  have ht := dirichlet_convergence_of_mem_closure d.Q d.nestedQ d.rhs d.approx_rhs
    (fun k => T (A k))
    (fun k => (hA k).1) (fun k => (hA k).2.1)
  have hbound (k : ℕ) : ‖A k‖ ≤ ‖d.rhs‖ := by
    have he := (hA k).2.1 _ (hA k).1
    rw [real_inner_self_eq_norm_sq] at he
    have hl := sq_nonneg ‖d.rhs - T (A k)‖
    rw [norm_sub_sq_real,he] at hl
    have hsq : 0 ≤ ‖T (A k)‖ ^ 2 - ‖A k‖ ^ 2 := (hA k).2.2.1
    nlinarith [norm_nonneg d.rhs,norm_nonneg (A k)]
  have htest (j : d.test) :
      ∀ᶠ k in atTop, ⟪A k,(j : E)⟫_ℝ = d.pairing j (v k) := by
    filter_upwards [d.exhaust j j.property] with k hk
    exact (hA k).2.2.2.2 j j.property hk
  obtain ⟨Z,hZ,φ,hφ,hlim⟩ := hessian_subsequence (fun j : d.test => j.val)
    (fun j => d.pairing j) hv A _ hbound htest
  have hloc := d.identify Z (fun j hj => hZ ⟨j,hj⟩)
  refine ⟨Z,hloc,?_⟩
  let y := T Z - d.rhs
  let f : E →L[ℝ] ℝ := (innerSL ℝ y).comp (⟨T,hT⟩ : E →L[ℝ] F)
  obtain ⟨z,hz⟩ := (InnerProductSpace.toDual ℝ E).surjective f
  have hp (x : E) : ⟪x,z⟫_ℝ = ⟪y,T x⟫_ℝ := by
    rw [real_inner_comm]
    exact congrArg (fun g : E →L[ℝ] ℝ => g x) hz
  have h := hlim z
  simp only [hp] at h
  have he : ⟪y,T Z⟫_ℝ = ⟪y,d.rhs⟫_ℝ :=
    tendsto_nhds_unique h (((innerSL ℝ y).continuous.tendsto _).comp
       (ht.comp hφ.tendsto_atTop))
  have hn : ⟪y,y⟫_ℝ = 0 := (inner_sub_right (𝕜 := ℝ) y (T Z) d.rhs).trans (sub_eq_zero.mpr he)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hn)

variable {Energy : ι → Type*} [∀ j, NormedAddCommGroup (Energy j)]
    [∀ j, InnerProductSpace ℝ (Energy j)]

variable (M : HessianPartition D W)

omit [TopologicalSpace.SeparableSpace E] [CompleteSpace E] in
private theorem localize_eq {j : ι} (hs : ∀ x y, ⟪W j x,y⟫_ℝ = ⟪x,W j y⟫_ℝ)
    {x y : E} (he : M.weight j (M.into x) = M.weight j (M.into y)) :
    W j x = W j y := by
  have h := M.injective ((M.compatible j x).trans (he.trans (M.compatible j y).symm))
  have hh : W j (W j (x - y)) = 0 := by rw [map_sub,map_sub,h,sub_self]
  have hn : ⟪W j (x-y), W j (x-y)⟫_ℝ = 0 := by rw [hs,hh,inner_zero_right]
  exact sub_eq_zero.mp ((map_sub (W j) x y).symm.trans (inner_self_eq_zero.mp hn))

/-- Sum the weighted local representatives. The distributional partition
recovers the original Hessian and identifies each weighted L² limit.
Contraction commutes with multiplication by the square root of a weight. -/
theorem local_representatives (hT : Continuous T)
    (hw : ∀ j x y, ⟪W j x,y⟫_ℝ = ⟪x,W j y⟫_ℝ)
    (ht : ∀ j z, T (W j z) = P j (T z))
    {H : D} {b : ι → ℝ}
    (ex : ∀ j, LocalDirichlet (Energy j) T (W j) (P j)
      ((M.weight j).comp M.into) (M.weight j H) (b j)) :
    ∃ Z, M.into Z = H ∧ (∀ j, P j (ex j).rhs = P j (T Z)) ∧
      Nonempty (∀ j, DirichletExhaustion (Energy j) T (W j) (P j) Z (b j)) := by
  choose A hA using fun j => (ex j).representative hT
  let Z := ∑ j, W j (W j (A j))
  have hZ : M.into Z = H := by
    unfold Z
    rw [map_sum, ← M.partition H]
    exact Finset.sum_congr rfl fun j _ => (M.compatible j _).trans (hA j).1
  have hl (j : ι) (x : E) (hx : M.weight j (M.into x) = M.weight j H) :
      W j x = W j Z := localize_eq M (hw j) (hx.trans (congrArg (M.weight j) hZ.symm))
  have htrace (j : ι) : P j (ex j).rhs = P j (T Z) := by
    rw [← (hA j).2,← ht,← ht,hl j _ (hA j).1]
  refine ⟨Z,hZ,htrace,⟨fun j => ?_⟩⟩
  let d := ex j
  exact {
    S := d.S, nested := d.nested, dense := d.dense, complete := d.complete
    u := d.u, load := d.load, equation := d.equation
    rhs := d.rhs, Q := d.Q, nestedQ := d.nestedQ, approx_rhs := d.approx_rhs
    local_trace := htrace j, test := d.test, pairing := d.pairing
    testsAt := d.testsAt, exhaust := d.exhaust
    identify := fun x hx => hl j x (d.identify x hx)
    error := d.error, error_at_u := d.error_at_u, smooth := d.smooth }

omit [TopologicalSpace.SeparableSpace E] [CompleteSpace E] in
/-- The smooth partition identity on distributions also holds in L². -/
theorem HessianPartition.sum_squares (M : HessianPartition D W) (x : E) :
    ∑ j, W j (W j x) = x := by
  apply M.injective
  rw [map_sum]
  simpa only [M.compatible] using M.partition (M.into x)

/-- Lemma 2.2. The input H is the distribution ddᶜ f. Both its L²
representability and nonnegativity of the integrated square follow. -/
theorem lemma_2_2_v7 (hT : Continuous T)
    (hw : ∀ j x y, ⟪W j x,y⟫_ℝ = ⟪x,W j y⟫_ℝ)
    (hp : ∀ j x y, ⟪P j x,y⟫_ℝ = ⟪x,P j y⟫_ℝ)
    (hP : ∀ x, ∑ j, P j (P j x) = x)
    (ht : ∀ j z, T (W j z) = P j (T z))
    (δ : ι → G) (R : G →ₗ[ℝ] ℝ) (hδ : ∑ j, δ j = 0)
    (H : D) (ex : ∀ j, LocalDirichlet (Energy j) T (W j) (P j)
      ((M.weight j).comp M.into) (M.weight j H) (R (δ j))) :
    ∃ Z, M.into Z = H ∧ ‖Z‖ ^ 2 = ∑ j, ‖W j Z‖ ^ 2 ∧ 0 ≤ square T Z := by
  obtain ⟨Z,hZ,_,⟨d⟩⟩ := local_representatives M hT hw ht ex
  exact ⟨Z,hZ,(partition_norm_sq W hw M.sum_squares Z).symm,
    hessian_nonneg_of_dirichlet_exhaustions T Z W P hw hp M.sum_squares hP δ R hδ d⟩

omit [TopologicalSpace.SeparableSpace E] [CompleteSpace E] in
/-- Intersect the smooth forms with the L² forms using their respective
embeddings into distributions. This recovers the subspace and inclusion
used in `basis_of_dirichlet_exhaustions`. -/
private theorem intersection_inclusion {C : Type*} [AddCommGroup C] [Module ℝ C]
    (J : Submodule ℝ C) (d : J →ₗ[ℝ] D) (hinj : Function.Injective d) :
    ∃ (S : Submodule ℝ C) (incl : S →ₗ[ℝ] E), Function.Injective incl ∧
      ∀ (a : J) (z : E), M.into z = d a → ∃ h : (a : C) ∈ S, incl ⟨a,h⟩ = z := by
  let S := (M.into.range.comap d).map J.subtype
  have hS : S ≤ J := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Submodule.mem_map.mp hx
    exact y.property
  let i := Submodule.inclusion hS
  have hr : ∀ x : S, d (i x) ∈ M.into.range := by
    rintro ⟨x,hx⟩
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
    exact hy
  let r := (d.comp i).codRestrict M.into.range hr
  let e := LinearEquiv.ofInjective M.into M.injective
  let incl := e.symm.toLinearMap.comp r
  have he (x : S) : M.into (incl x) = d (i x) :=
    congrArg (fun a : M.into.range => (a : D)) (e.apply_symm_apply (r x))
  refine ⟨S,incl,?_,?_⟩
  · intro x y hxy
    have h := hinj ((he x).symm.trans ((congrArg M.into hxy).trans (he y)))
    exact Subtype.ext (congrArg (fun z : J => (z : C)) h)
  · intro a z hz
    have ha : (a : C) ∈ S := Submodule.mem_map.mpr ⟨a,⟨z,hz⟩,rfl⟩
    exact ⟨ha,M.injective ((he ⟨a,ha⟩).trans hz.symm)⟩

open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Hypersurface Defining Atlas.Pure LeviLeaf
open Kahler Exterior
open scoped Manifold ContDiff
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    {A : Atlas X} (h : A.Pure n) {I : Type} {U : I → Set X} {Y : Set X}

/-- Theorem 1.1 starting from the smooth Poisson solution and the local
exhaustions. The global Hessian is supplied only as a smooth form acting
on tests. The Laplacian identity is needed only on the pieces where
χ = 1. The integral identities of (2.9) are geometric inputs. -/
theorem basis_of_local_dirichlet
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
    (∀ z, M.into z = d ⟨levi (H n) f,hreg⟩ → mixed T ((2 * Real.pi) • a) z = 0) →
    ∀ (ex : ∀ j, LocalDirichlet (Energy j) T (W j) (P j)
      ((M.weight j).comp M.into) (M.weight j (d ⟨levi (H n) f,hreg⟩)) (R (δ j))),
    (∀ j, (4 * Real.pi) • P j (ex j).rhs = (2 : ℝ) • P j (T ((2 * Real.pi) • a))) →
    q ≤ 0 ∧
      (q = 0 ↔ ∀ x, (correctedMetric g hf).curvature cover x = 0) ∧
      (q = 0 → (𝓝ˢ Y).HasBasis (fun O : Set X => IsOpen O ∧ IsConnected O ∧ Y ⊆ O ∧
        IsCompact (closure O) ∧ IsCompact (frontier O) ∧
        SmoothHypersurface A (frontier O) ∧ LeviLeaf.Flat A (frontier O)) id) := by
  let := h.charted
  intro L e g f hf hg hreg a ha hq hm ex hl
  let C := (2 * Real.pi) • a
  obtain ⟨Z,hZ,htrace,⟨ds⟩⟩ := local_representatives M hT hw ht ex
  have hlap : (4 * Real.pi) • T Z = (2 : ℝ) • T C := by
    rw [← hP (T Z), ← hP (T C), Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← htrace j,← map_smul,hl,map_smul]
  obtain ⟨S,incl,hi,hrep⟩ := intersection_inclusion M J d hinj
  obtain ⟨ha',hea⟩ := hrep ⟨g.curvature cover,hg⟩ a ha
  obtain ⟨hz',hez⟩ := hrep ⟨levi (H n) f,hreg⟩ Z hZ
  change incl ⟨g.curvature cover,ha'⟩ = a at hea
  change incl ⟨levi (H n) f,hz'⟩ = Z at hez
  have out := basis_of_dirichlet_exhaustions (Energy := Energy) (ι := ι) (G := G) h hk hy cover
    S incl hi T q e g f hf ha' hz'
  dsimp only at out
  rw [hea,hez] at out
  exact out hq (hm Z hZ) hlap W P hw hp M.sum_squares hP δ R hδ ds

section MeasurableExhaustion

open MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The subspace of zero extensions from a measurable subset of Ω. -/
def zeroExtensions (μ : Measure α) (s : Set α) : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {v | ∀ᵐ x ∂μ, x ∉ s → v x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    exact fun _ => hx
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha,hb,Lp.coeFn_add a b] with x hx hy hh
    intro h
    rw [hh, Pi.add_apply, hx h, hy h, add_zero]
  smul_mem' := by
    intro c a ha
    filter_upwards [ha,Lp.coeFn_smul c a] with x hx hh
    intro h
    rw [hh,Pi.smul_apply,hx h,smul_zero]

/-- Multiplication by the indicator realizes the trace projection in
the formula after (2.6). -/
theorem trace_projection (s : Set α) (F g : Lp ℝ 2 μ)
    (he : ⇑g =ᵐ[μ] s.indicator F) :
    g ∈ zeroExtensions μ s ∧
    ∀ z ∈ zeroExtensions μ s, ⟪F,z⟫_ℝ = ⟪g,z⟫_ℝ := by
  constructor
  · filter_upwards [he] with x hx
    exact fun h => hx.trans (indicator_of_notMem h _)
  · intro z hz
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he,hz] with x hx hz'
    by_cases h : x ∈ s
    · rw [hx,indicator_of_mem h]
    · rw [hz' h,inner_zero_right,inner_zero_right]

/-- The indicator traces tend strongly in L² on increasing subdomains.
Only the vanishing of F off their union is needed. -/
theorem trace_strong_of_exhaustion (s : ℕ → Set α) (hs : ∀ k, MeasurableSet (s k))
    (hmono : Monotone s) (F : Lp ℝ 2 μ) (hf : F ∈ zeroExtensions μ (⋃ k, s k))
    (g : ℕ → Lp ℝ 2 μ) (he : ∀ k, ⇑(g k) =ᵐ[μ] (s k).indicator F) :
    Tendsto g atTop (𝓝 F) := by
  let a := fun x => ⟪F x,F x⟫_ℝ
  have hlim := tendsto_setIntegral_of_monotone hs hmono
      (show IntegrableOn a (⋃ k, s k) μ from (L2.integrable_inner (𝕜 := ℝ) F F).integrableOn)
  have hfull : (∫ x in ⋃ k, s k, a x ∂μ) = ‖F‖ ^ 2 := by
    rw [← integral_indicator (MeasurableSet.iUnion hs),← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    by_cases h : x ∈ ⋃ k, s k
    · exact indicator_of_mem h a
    · rw [indicator_of_notMem h,hx h,inner_zero_right]
  have hsub (k : ℕ) : (∫ x in s k, a x ∂μ) = ‖g k‖ ^ 2 := by
    rw [← integral_indicator (hs k),← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he k] with x hx
    by_cases h : x ∈ s k
    · rw [hx,indicator_of_mem h,indicator_of_mem h]
    · rw [hx,indicator_of_notMem h,indicator_of_notMem h,inner_zero_right]
  rw [hfull] at hlim
  simp_rw [hsub] at hlim
  have hnorm (k : ℕ) : ‖g k - F‖ ^ 2 = ‖F‖ ^ 2 - ‖g k‖ ^ 2 := by
    obtain ⟨hg,hg'⟩ := trace_projection (s k) F (g k) (he k)
    rw [norm_sub_sq_real,real_inner_comm,hg' (g k) hg,real_inner_self_eq_norm_sq]
    ring
  have hz := ((tendsto_const_nhds (x := ‖F‖ ^ 2)).sub hlim).sqrt
  simp_rw [← hnorm, Real.sqrt_sq (norm_nonneg _), sub_self,Real.sqrt_zero] at hz
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hz

/-- The approximation required in `LocalDirichlet` for the zero extensions
of L² functions on the exhausting domains. -/
theorem approx_rhs_of_exhaustion (s : ℕ → Set α) (hs : ∀ k, MeasurableSet (s k))
    (hmono : Monotone s) (F : Lp ℝ 2 μ) (hf : F ∈ zeroExtensions μ (⋃ k, s k)) :
    F ∈ closure (⋃ k, (zeroExtensions μ (s k) : Set (Lp ℝ 2 μ))) := by
  have hm (k : ℕ) := (Lp.memLp F).indicator (hs k).nullMeasurableSet
  let g := fun k => (hm k).toLp _
  have he (k : ℕ) : ⇑(g k) =ᵐ[μ] (s k).indicator F := (hm k).coeFn_toLp
  apply mem_closure_of_tendsto (trace_strong_of_exhaustion s hs hmono F hf g he)
  exact Eventually.of_forall fun k => mem_iUnion.mpr ⟨k,(trace_projection _ _ _ (he k)).1⟩

/-- Local Dirichlet data built directly from the trace formula
Λ Aₖ = 𝟙_{Uₖ} F/(4π) in Lemma 2.3. The variational equation,
smooth boundary identities and test pairings are the geometric inputs.
The projection identities, subspaces and approximation are derived. -/
def LocalDirichlet.of_exhaustion
    (t : E →ₗ[ℝ] Lp ℝ 2 μ) (w : E →ₗ[ℝ] E) (p : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)
    (loc : E →ₗ[ℝ] D) (H : D) (B : ℝ)
    (s : ℕ → Set α) (hs : ∀ k, MeasurableSet (s k)) (hmono : Monotone s)
    (rhs : Lp ℝ 2 μ) (hf : rhs ∈ zeroExtensions μ (⋃ k, s k))
    (S : ℕ → Submodule ℝ V) (hn : Monotone S) (hd : Dense (⋃ k, (S k : Set V)))
    (hc : ∀ k, CompleteSpace (S k)) (u : V) (load : V →L[ℝ] ℝ)
    (hu : ∀ z, ⟪u,z⟫_ℝ = -load z) (test : Set E) (pairing : E → V →L[ℝ] ℝ)
    (testsAt : ℕ → Set E) (hex : ∀ j ∈ test, ∀ᶠ k in atTop, j ∈ testsAt k)
    (hi : ∀ Z, (∀ j ∈ test, ⟪Z,j⟫_ℝ = pairing j u) → loc Z = H)
    (error : V →L[ℝ] V →L[ℝ] ℝ) (he : error u u = B)
    (smooth : ∀ k (v : S k), (∀ z : S k, ⟪v,z⟫_ℝ = -load (z : V)) →
      ∃ A : E, ⇑(t A) =ᵐ[μ] (s k).indicator rhs ∧
        0 ≤ square t A ∧
        (∃ b : ℝ, 0 ≤ b ∧ ‖p (t A)‖ ^ 2 - ‖w A‖ ^ 2 = b - error v v) ∧
        ∀ j ∈ test, j ∈ testsAt k → ⟪A,j⟫_ℝ = pairing j v) :
    LocalDirichlet V t w p loc H B where
  S := S
  nested := hn
  dense := hd
  complete := hc
  u := u
  load := load
  equation := hu
  rhs := rhs
  Q k := zeroExtensions μ (s k)
  nestedQ := by
    intro k l hkl z hz
    change ∀ᵐ x ∂μ, x ∉ s k → z x = 0 at hz
    change ∀ᵐ x ∂μ, x ∉ s l → z x = 0
    filter_upwards [hz] with x hx
    exact fun hx' => hx (fun h => hx' (hmono hkl h))
  approx_rhs := approx_rhs_of_exhaustion s hs hmono rhs hf
  test := test
  pairing := pairing
  testsAt := testsAt
  exhaust := hex
  identify := hi
  error := error
  error_at_u := he
  smooth := by
    intro k v hv
    obtain ⟨A,hA,hrest⟩ := smooth k v hv
    obtain ⟨hm,ho⟩ := trace_projection _ _ _ hA
    exact ⟨A,hm,ho,hrest⟩

end MeasurableExhaustion
end DivisorNeighborhoods.Trace
