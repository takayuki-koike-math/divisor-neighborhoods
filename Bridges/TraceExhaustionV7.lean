module

public import Bridges.TraceKahlerV7

/-!
# Regular sublevels and the continuous error term in Lemma 2.3

Choose the exhausting domains by regular values of the strictly
plurisubharmonic exhaustion on U. Their Dirichlet spaces are closures of
the corresponding compactly supported tests. In the gradient coordinates
the remainder term is integration against a bounded field of bilinear
forms.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Kahler Exterior Coefficients Filter Set MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 260000

/-- The strictly plurisubharmonic exhaustion of the Stein open set U
used in Lemma 2.3. Its values off U play no role. -/
structure SteinPotential (n : ℕ) {X : Type} [TopologicalSpace X]
    [ChartedSpace (H n) X] (U : Set X) where
  opened : IsOpen U
  ρ : X → ℝ
  smooth : ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ ρ U
  compact : ∀ c : ℝ, IsCompact (U ∩ {x | ρ x ≤ c})
  strict : ∀ x ∈ U, ∀ v : H n, v ≠ 0 → 0 < thetaEntry (levi (H n) ρ x) v

variable {X : Type} [TopologicalSpace X] {n : ℕ} [ChartedSpace (H n) X]
    [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X] {U : Set X}

namespace SteinPotential
variable (P : SteinPotential n U)

def levels : ℕ → ℝ :=
  (regular_sequence P.opened P.smooth).choose

theorem levels_spec : StrictMono P.levels ∧ Tendsto P.levels atTop atTop ∧
    ∀ k, 0 < P.levels k ∧ RegularValue (H n) P.ρ U (P.levels k) :=
  (regular_sequence P.opened P.smooth).choose_spec

/-- The regular sublevels Uₖ of Lemma 2.3. -/
def sublevel (k : ℕ) := U ∩ {x | P.ρ x < P.levels k}

theorem sublevel_open (k : ℕ) : IsOpen (P.sublevel k) :=
  P.smooth.continuousOn.isOpen_inter_preimage P.opened isOpen_Iio

theorem sublevel_mono : Monotone P.sublevel :=
  fun _ _ h _ hx => ⟨hx.1,lt_of_lt_of_le hx.2 (P.levels_spec.1.monotone h)⟩

theorem exhaust : ⋃ k, P.sublevel k = U := by
  refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
  intro x hx
  obtain ⟨k,hk⟩ := (P.levels_spec.2.1.eventually (eventually_gt_atTop (P.ρ x))).exists
  exact mem_iUnion.mpr ⟨k,hx,hk⟩

variable [T2Space X]

theorem closed_sublevel (k : ℕ) : closure (P.sublevel k) ⊆ U ∩ {x | P.ρ x ≤ P.levels k} :=
  closure_minimal (fun x hx => ⟨hx.1,(show P.ρ x < P.levels k from hx.2).le⟩) (P.compact _).isClosed

theorem compactly_contained (k : ℕ) :
    IsCompact (closure (P.sublevel k)) ∧ closure (P.sublevel k) ⊆ P.sublevel (k+1) := by
  refine ⟨(P.compact _).of_isClosed_subset isClosed_closure (P.closed_sublevel k),?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := P.closed_sublevel k hx
  exact ⟨h₁,lt_of_le_of_lt h₂ (P.levels_spec.1 (Nat.lt_succ_self k))⟩

/-- Every boundary point lies on the chosen regular level. -/
theorem frontier_regular {k : ℕ} {x : X} (hx : x ∈ frontier (P.sublevel k)) :
    x ∈ U ∧ P.ρ x = P.levels k ∧ diff (H n) P.ρ x ≠ 0 := by
  obtain ⟨hu,hc⟩ := P.closed_sublevel k hx.1
  have hm : x ∉ P.sublevel k := by simpa only [(P.sublevel_open k).interior_eq] using hx.2
  have he : P.ρ x = P.levels k := le_antisymm hc (le_of_not_gt fun hh => hm ⟨hu,hh⟩)
  exact ⟨hu,he,(P.levels_spec.2.2 k).2 x ⟨hu,he⟩⟩

/-- Conversely every point of the regular level is on the boundary.
Otherwise ρ would have a local minimum there. -/
theorem frontier_eq (k : ℕ) :
    frontier (P.sublevel k) = U ∩ {x | P.ρ x = P.levels k} := by
  refine Set.Subset.antisymm (fun _ hx =>
    ⟨(P.frontier_regular hx).1,(P.frontier_regular hx).2.1⟩) ?_
  rw [(P.sublevel_open k).frontier_eq]
  rintro x ⟨hu,he⟩
  change P.ρ x = P.levels k at he
  refine ⟨?_,fun h => (show P.ρ x < P.levels k from h.2).ne he⟩
  by_contra hn
  apply (P.levels_spec.2.2 k).2 x ⟨hu,he⟩
  have hmin : IsLocalMin (localFn (H n) P.ρ x) (chartAt (H n) x x) := by
    filter_upwards [Coordinates.pull_eventually (H n) x (P.opened.eventually_mem hu),
      Coordinates.pull_eventually (H n) x (isClosed_closure.isOpen_compl.eventually_mem hn)]
      with z hz hn'
    rw [localFn_center,he]
    exact le_of_not_gt fun h => hn' (subset_closure ⟨hz,h⟩)
  exact hmin.fderiv_eq_zero

def defining (k : ℕ) (x : X) : H n → ℝ := fun y => localFn (H n) P.ρ x y - P.levels k

theorem boundary_density (hn : 2 ≤ n) {k : ℕ} {x : X} (hx : x ∈ frontier (P.sublevel k))
    (b : H n ≃ₗ[ℂ] (Fin n → ℂ)) (f : H n → ℝ)
    (hf : ContDiffAt ℝ 2 f (chartAt (H n) x x))
    (hz : ∀ᶠ y in 𝓝 (chartAt (H n) x x), P.defining k x y = 0 → f y = 0) :
    ∃ d : ℝ, BoundaryDensity n d ∧
      outwardForm b (P.defining k x) f (chartAt (H n) x x) = (d : ℂ) • vol b := by
  let c := chartAt (H n) x
  have hs : x ∈ c.source := mem_chart_source _ _
  obtain ⟨hu,ht,hg⟩ := P.frontier_regular hx
  let W := c.target ∩ c.symm ⁻¹' U
  have hw : IsOpen W := c.continuousOn_symm.isOpen_inter_preimage c.open_target P.opened
  have hr : ContDiffOn ℝ ∞ (localFn (H n) P.ρ x) W := by
    let := Gluing.real_manifold (H n) X
    have hm : ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ,H n) ∞ c.symm c.target := contMDiffOn_chart_symm
    exact (P.smooth.comp (hm.mono inter_subset_left) inter_subset_right).contDiffOn
  have hx' : c x ∈ W :=
    ⟨c.map_source hs,show c.symm (c x) ∈ U from by rwa [c.left_inv hs]⟩
  have hz' : P.defining k x (c x) = 0 := by
    change localFn (H n) P.ρ x (chartAt (H n) x x) - P.levels k = 0
    rw [localFn_center,ht,sub_self]
  have hd : fderiv ℝ (P.defining k x) (c x) ≠ 0 := by
    unfold defining
    rw [fderiv_sub_const]
    exact hg
  have hlevi : ∀ v, ComplexTangent (fderiv ℝ (P.defining k x) (c x)) v →
      0 ≤ thetaEntry (Connection.ddc (P.defining k x) (c x)) v := by
    intro v _
    unfold defining
    rw [Lecture.ddc_sub_const]
    by_cases h : v = 0
    · subst v
      simp only [thetaEntry,smul_zero]
      rw [ContinuousAlternatingMap.map_eq_zero_of_eq _ _ (show (![0, 0] : Fin 2 → H n) 0 = ![0, 0] 1 from rfl) zero_ne_one]
      exact le_rfl
    · exact (P.strict x hu v h).le
  have hr' : ContDiffOn ℝ ∞ (P.defining k x) W := hr.sub contDiffOn_const
  obtain ⟨a,d,_,he,_⟩ :=
    dirichlet_boundary_sign b (by simpa using hn) hw hr' hx' hz' hd hf hz hlevi
  exact ⟨_,⟨W,P.defining k x,f,c x,b,hw,hr',hx',hz',hd,hf,hz,hlevi,he⟩,he⟩

end SteinPotential

section ErrorForm
omit [SigmaCompactSpace X]

/-- In the local orthonormal frame the factor ddᶜφ ∧ Bω in the error
term gives a field of operators on real cotangent vectors. The field
vanishes off the compact support of the weight. -/
structure ErrorField (X G : Type) [TopologicalSpace X]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] where
  op : X → G →L[ℝ] G
  continuous : Continuous op
  compact : HasCompactSupport op

namespace ErrorField
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (C : ErrorField X G)

omit [FiniteDimensional ℝ G] in
theorem bounded : ∃ L : ℝ, ∀ x y, ‖C.op x y‖ ≤ L * ‖y‖ := by
  obtain ⟨L,hL⟩ := C.compact.exists_bound_of_continuousOn C.continuous.continuousOn
  refine ⟨max L 0,fun x y => (C.op x).le_opNorm y |>.trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  by_cases h : x ∈ tsupport C.op
  · exact (hL x h).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
    exact le_max_right _ _

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}

theorem apply_memLp (z : Lp G 2 μ) : MemLp (fun x => C.op x (z x)) 2 μ := by
  obtain ⟨L,hL⟩ := C.bounded
  have hc : Continuous (fun a : (G →L[ℝ] G) × G => a.1 a.2) :=
    continuous_fst.clm_apply continuous_snd
  exact ((Lp.memLp z).norm.const_mul L).mono'
    (hc.comp_aestronglyMeasurable
      (C.continuous.aestronglyMeasurable.prodMk (Lp.stronglyMeasurable z).aestronglyMeasurable))
    (Eventually.of_forall fun x => hL x (z x))

def applyLinear : Lp G 2 μ →ₗ[ℝ] Lp G 2 μ where
  toFun z := (C.apply_memLp z).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(C.apply_memLp (u+v)).coeFn_toLp,
      Lp.coeFn_add ((C.apply_memLp u).toLp _) ((C.apply_memLp v).toLp _),
      (C.apply_memLp u).coeFn_toLp,(C.apply_memLp v).coeFn_toLp,
      Lp.coeFn_add u v] with x hx hy hu hv he
    rw [hx,hy,Pi.add_apply,hu,hv,he,Pi.add_apply,map_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(C.apply_memLp (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((C.apply_memLp u).toLp _),(C.apply_memLp u).coeFn_toLp,
      Lp.coeFn_smul c u] with x hx hy hu he
    simp only [RingHom.id_apply]
    rw [hx,hy,Pi.smul_apply,hu,he,Pi.smul_apply,map_smul]

def multiply (μ : Measure X) : Lp G 2 μ →L[ℝ] Lp G 2 μ :=
  C.applyLinear.mkContinuous C.bounded.choose (by
    intro z
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(C.apply_memLp z).coeFn_toLp] with x hx
    change ‖((C.apply_memLp z).toLp _) x‖ ≤ _
    rw [hx]
    exact C.bounded.choose_spec x _)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (grad : V →L[ℝ] Lp G 2 μ)

/-- Continuous bilinear form of the error term on the energy space. -/
def integralForm : V →L[ℝ] V →L[ℝ] ℝ :=
  (grad.precomp ℝ).comp ((innerSL ℝ).comp ((C.multiply μ).comp grad))

theorem integralForm_eq (u v : V) :
    C.integralForm grad u v = ∫ x, ⟪C.op x (grad u x),grad v x⟫_ℝ ∂μ := by
  change ⟪(C.apply_memLp (grad u)).toLp _,grad v⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(C.apply_memLp (grad u)).coeFn_toLp] with x hx
  rw [hx]

theorem integrable (u v : V) :
    Integrable (fun x => ⟪C.op x (grad u x),grad v x⟫_ℝ) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) ((C.apply_memLp (grad u)).toLp _) (grad v)).congr
  filter_upwards [(C.apply_memLp (grad u)).coeFn_toLp] with x hx
  rw [hx]

end ErrorField
end ErrorForm

variable [T2Space X] [MeasurableSpace X]

namespace SteinPotential

def center (P : SteinPotential n U) (k : ℕ) (x : frontier (P.sublevel k)) :=
  chartAt (H n) x.val x.val

def normal (P : SteinPotential n U) (k : ℕ) (x : frontier (P.sublevel k)) :=
  put (first (fderiv ℝ (P.defining k x.val) (P.center k x)))

end SteinPotential

open Forms

/-- Smooth solutions on the regular sublevels. The input Stokes formulas
are for arbitrary primitives. On the boundary, ev evaluates the smooth
forms in the centered chart, top reads the real volume coefficient,
and topC incorporates the complex structure for dᶜ. Here B is ω^(n−2)
and the normalizing factor 1/(n−2)! is included in I and σ. -/
structure SublevelStokes (P : SteinPotential n U) (k : ℕ)
    (unweighted weighted error : ℝ) where
  dimension : 2 ≤ n
  A : Type
  [ring : Ring A]
  D : Calculus A
  u : A
  φ : A
  B : A
  I : A →+ ℝ
  closed : D.d B = 0
  closedC : D.dc B = 0
  even_u : D.parity u = u
  even_φ : D.parity φ = φ
  cross : D.dc u * D.d φ = -(D.d φ * D.dc u)
  commute : D.ddc u * D.ddc φ = D.ddc φ * D.ddc u
  quadratic : unweighted = I (D.ddc u * (D.ddc u * B))
  quadratic_weight : weighted = I (φ * (D.ddc u * (D.ddc u * B)))
  remainder : error = I (D.d u * (D.dc u * (D.ddc φ * B)))
  σ : Measure (frontier (P.sublevel k))
  ev : frontier (P.sublevel k) → A →+* Total (H n)
  b : frontier (P.sublevel k) → H n ≃ₗ[ℂ] (Fin n → ℂ)
  top : frontier (P.sublevel k) → Total (H n) →+ ℝ
  topC : frontier (P.sublevel k) → Total (H n) →+ ℝ
  normalized : ∀ x (r : ℝ), top x ((r : ℂ) • vol (b x)) = r
  stokes : ∀ w, I (D.d w) = ∫ x, top x (P.normal k x * ev x w) ∂σ
  stokesC : ∀ w, I (D.dc w) = ∫ x, topC x (ev x w) ∂σ
  f : frontier (P.sublevel k) → H n → ℝ
  smooth : ∀ x, ContDiffAt ℝ 2 (f x) (P.center k x)
  vanish : ∀ x, ∀ᶠ y in 𝓝 (P.center k x),
    (chartAt (H n) x.val).symm y ∈ frontier (P.sublevel k) → f x y = 0
  value : ∀ x, ev x u = put (scalar (f x (P.center k x)))
  dc : ∀ x, ev x (D.dc u) = put (Connection.dc (f x) (P.center k x))
  ddc : ∀ x, ev x (D.ddc u) = put (Connection.ddc (f x) (P.center k x))
  omega : ∀ x, ev x B = put (Kahler.omega (b x)) ^ (n-2)
  weight : frontier (P.sublevel k) → ℝ
  weight_nonneg : ∀ x, 0 ≤ weight x
  weight_value : ∀ x, ev x φ = put (scalar (weight x))

namespace SublevelStokes

variable {P : SteinPotential n U} {k : ℕ} {a c e : ℝ}
    (s : SublevelStokes P k a c e)

theorem level_zero (x : frontier (P.sublevel k)) :
    ∀ᶠ y in 𝓝 (P.center k x), P.defining k x.val y = 0 → s.f x y = 0 := by
  have hu := P.opened.eventually_mem (P.frontier_regular x.property).1
  filter_upwards [s.vanish x,Coordinates.pull_eventually (H n) x.val hu] with y hy hy'
  intro hz
  apply hy
  apply (P.frontier_eq k).symm.subset
  exact ⟨hy',sub_eq_zero.mp hz⟩

theorem zero : ∀ x, s.ev x s.u = 0 := by
  intro x
  have hx : P.defining k x.val (P.center k x) = 0 := by
    rw [SteinPotential.defining,SteinPotential.center,localFn_center,
      (P.frontier_regular x.property).2.1,sub_self]
  rw [s.value,(s.level_zero x).self_of_nhds hx,Complex.ofReal_zero,put_scalar,map_zero]

theorem rules : letI := s.ring; DirichletStokes s.D s.u s.φ s.B s.I :=
  letI := s.ring
  { closed := s.closed
    closedC := s.closedC
    even_u := s.even_u
    even_φ := s.even_φ
    cross := s.cross
    commute := s.commute
    zero w := by rw [s.stokes]; simp [s.zero]
    zeroC w := by rw [s.stokesC]; simp [s.zero] }

private theorem read_weight {R : Type} [Ring R] [Algebra ℂ R]
    (u v z : R) (w d : ℝ) (he : u * v = (d : ℂ) • z) :
    u * (algebraMap ℂ R w * v) = ((w * d : ℝ) : ℂ) • z := by
  rw [← Algebra.smul_def,mul_smul_comm,he,smul_smul,Complex.ofReal_mul]

include s in
/-- On the actual frontier, the chart density and both special Stokes
formulas follow from the defining function and standard Stokes. -/
theorem smooth_data : Nonempty (SmoothDirichlet n a c e) := by
  let := s.ring
  let v := s.D.dc s.u * (s.D.ddc s.u * s.B)
  choose d hd he using fun x : frontier (P.sublevel k) =>
    P.boundary_density s.dimension x.property (s.b x) (s.f x) (s.smooth x) (s.level_zero x)
  have htop (x : frontier (P.sublevel k)) :
      P.normal k x * s.ev x v = ((d x : ℝ) : ℂ) • vol (s.b x) := by
    have h := he x
    rw [outwardForm,Fintype.card_fin] at h
    unfold v
    rw [map_mul,map_mul,s.dc,s.ddc,s.omega]
    exact (mul_assoc (P.normal k x) _ _).symm.trans h
  refine ⟨{ A := s.A, D := s.D, u := s.u, φ := s.φ, B := s.B, I := s.I, rules := s.rules
            quadratic := s.quadratic, quadratic_weight := s.quadratic_weight
            remainder := s.remainder, Y := frontier (P.sublevel k), σ := s.σ
            density := d, weight := s.weight
            weight_nonneg := Eventually.of_forall s.weight_nonneg
            chart := Eventually.of_forall hd, stokes := ?_, stokes_weight := ?_ }⟩
  · rw [s.stokes]
    apply integral_congr_ae
    filter_upwards with x
    change s.top x (P.normal k x * s.ev x v) = _
    rw [htop,s.normalized]
  · rw [s.stokes]
    apply integral_congr_ae
    filter_upwards with x
    change s.top x (P.normal k x * s.ev x (s.φ * v)) = _
    rw [map_mul (s.ev x),s.weight_value,put_scalar]
    exact (congrArg (s.top x) (read_weight (P.normal k x) (s.ev x v)
      (vol (s.b x)) (s.weight x) (d x) (htop x))).trans (s.normalized x _)

end SublevelStokes

namespace SteinPotential
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : SteinPotential n U) (g : testsIn (H n) U →ₗ[ℝ] V)

/-- In the gradient Hilbert space of U, take the closure of the
zero-extended compactly supported tests on Uₖ. -/
def space (k : ℕ) : Submodule ℝ V :=
  (((testsIn (H n) (P.sublevel k)).comap (testsIn (H n) U).subtype).map g).topologicalClosure

omit [MeasurableSpace X] [T2Space X]

theorem space_mono : Monotone (P.space g) := by
  intro k l h
  apply Submodule.topologicalClosure_mono
  apply Submodule.map_mono
  apply Submodule.comap_mono
  intro z hz
  exact Set.Subset.trans (show tsupport (z.val : X → ℝ) ⊆ P.sublevel k from hz) (P.sublevel_mono h)

theorem space_complete [CompleteSpace V] (k : ℕ) : CompleteSpace (P.space g k) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem space_member (j : testsIn (H n) U) (k : ℕ)
    (h : tsupport (j.val.val : X → ℝ) ⊆ P.sublevel k) : g j ∈ P.space g k :=
  subset_closure (show g j ∈ ((testsIn (H n) (P.sublevel k)).comap (testsIn (H n) U).subtype).map g
    from ⟨j,h,rfl⟩)

end SteinPotential

namespace ErrorField
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {φ : X → ℝ} (hφ : HasCompactSupport φ)
    (R : X → Piece (H n) 2 →ₗ[ℝ] (G →L[ℝ] G))
    (hc : Continuous fun x => R x (levi (H n) φ x))

/-- Apply the coordinate realization of the wedge pairing with Bω
to ddᶜφ. The resulting coefficient field has compact support. -/
def of_weight : ErrorField X G where
  op x := R x (levi (H n) φ x)
  continuous := hc
  compact := by
    apply (show IsCompact (tsupport φ) from hφ).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    have he : levi (H n) φ x = 0 :=
      levi_of_zero (notMem_tsupport_iff_eventuallyEq.mp hn)
    exact hx (by simp [he])

omit [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X] [T2Space X] in
/-- The replacement of d(χf) by df in the limiting error term
uses χ = 1 on a neighborhood of supp φ, including all its boundary. -/
theorem cutoff_error (μ : Measure X)
    (T : X → ((H n) →L[ℝ] ℝ) →ₗ[ℝ] G) (χ f : X → ℝ)
    (hχ : ∀ x ∈ tsupport φ, ∀ᶠ y in 𝓝 x, χ y = 1) :
    let a := of_weight hφ R hc
    let g := fun v x => T x (diff (H n) v x)
    (∫ x, ⟪a.op x (g (χ * f) x),g (χ * f) x⟫_ℝ ∂μ) =
      ∫ x, ⟪a.op x (g f x),g f x⟫_ℝ ∂μ := by
  intro a g
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ tsupport φ
  · have he : localFn (H n) (χ * f) x =ᶠ[𝓝 (chartAt (H n) x x)] localFn (H n) f x := by
      filter_upwards [Coordinates.pull_eventually (H n) x (hχ x h)] with y hy
      simp [localFn,hy]
    have hh : g (χ * f) x = g f x := congrArg (T x) he.fderiv_eq
    rw [hh]
  · have he : a.op x = 0 := by
      have hz : levi (H n) φ x = 0 :=
        levi_of_zero (notMem_tsupport_iff_eventuallyEq.mp h)
      change R x (levi (H n) φ x) = _
      rw [hz,map_zero]
    simp [he]

end ErrorField

variable [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {E V D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddCommGroup D] [Module ℝ D]

/-- The Poincaré estimate for the test gradients on U follows from
the same smooth-domain inequality used for Ω in Lemma 2.1. -/
theorem local_poincare {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {Ω : Set X} (i : U ⊆ Ω) (hc : IsConnected Ω) (hk : IsCompact (closure Ω))
    (he : (closure Ω)ᶜ.Nonempty) (d : smoothTests (H n) X →ₗ[ℝ] B)
    (hp : SmoothPoincare μ d) (g : testsIn (H n) U →ₗ[ℝ] V)
    (hg : ∀ j, ‖g j‖ = ‖d j.val‖) :
    ∃ C : ℝ, ∀ j, ‖testInclusion μ j.val‖ ≤ C * ‖g j‖ := by
  obtain ⟨W,hw,hW⟩ := exists_regular_domain (H n) hc hk he
  obtain ⟨C,hC⟩ := hp W hW
  refine ⟨C,fun j => ?_⟩
  rw [hg]
  exact hC j.val (show tsupport (j.val.val : X → ℝ) ⊆ W from
    Set.Subset.trans j.property (i.trans (subset_closure.trans hw)))

section LocalLoad
omit [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X] [T2Space X]

private theorem descend {J K L : Type*} [AddCommGroup J] [AddCommGroup K] [AddCommGroup L]
    [Module ℝ J] [Module ℝ K] [Module ℝ L]
    (f : J →ₗ[ℝ] K) (g : J →ₗ[ℝ] L) (hs : Function.Surjective f)
    (h : f.ker ≤ g.ker) : ∃ F : K →ₗ[ℝ] L, ∀ j, F (f j) = g j :=
  ⟨(LinearMap.liftOfSurjective (f := f) (M₃ := L) hs) ⟨g,h⟩,
    fun _ => LinearMap.equivOfSurjective_apply (f := f) (g := g) hs h⟩

/-- The Poincaré bound on smooth tests gives a continuous inclusion of
the completed energy space into L². -/
theorem local_inclusion (g : testsIn (H n) U →ₗ[ℝ] V) (h : DenseRange g)
    {C : ℝ} (hp : ∀ j, ‖testInclusion μ j.val‖ ≤ C * ‖g j‖) :
    ∃ F : V →L[ℝ] Lp ℝ 2 μ, ∀ j, F (g j) = testInclusion μ j.val := by
  let val := (testInclusion μ).comp (testsIn (H n) U).subtype
  have hs : Function.Surjective g.rangeRestrict := by
    rintro ⟨_,j,rfl⟩
    exact ⟨j,rfl⟩
  have hk : g.rangeRestrict.ker ≤ val.ker := by
    rw [LinearMap.ker_rangeRestrict]
    intro j hj
    have he := hp j
    rw [LinearMap.mem_ker.mp hj,norm_zero,mul_zero] at he
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp he)
  obtain ⟨L,he⟩ := descend (J := testsIn (H n) U) (K := g.range) (L := Lp ℝ 2 μ) g.rangeRestrict val hs hk
  have hl : ∀ z, ‖L z‖ ≤ C * ‖z‖ := by
    intro z
    obtain ⟨j,rfl⟩ := hs z
    rw [he]
    exact hp j
  let i := g.range.subtypeL
  have hd : DenseRange i := by
    apply Dense.mono _ h
    rintro _ ⟨j,rfl⟩
    exact ⟨g.rangeRestrict j,rfl⟩
  have hi : IsUniformInducing i := (isometry_subtypeVal (s := (g.range : Set V))).isUniformInducing
  let F := L.mkContinuous C hl
  refine ⟨F.extend i,fun j => ?_⟩
  exact (F.extend_eq hd hi (g.rangeRestrict j)).trans (he j)

/-- Construct the source functional of Lemma 2.3 from rhs = F/(4π),
with F = Δu. Only the test equation is needed for the cutoff solution. -/
theorem local_load (ho : IsOpen U) (g : testsIn (H n) U →ₗ[ℝ] V) (h : DenseRange g)
    {C : ℝ} (hp : ∀ j, ‖testInclusion μ j.val‖ ≤ C * ‖g j‖)
    (rhs : Lp ℝ 2 μ) (u : V)
    (hu : ∀ j, ⟪u,g j⟫_ℝ = -(∫ x in U, (4 * Real.pi * rhs x) * j.val.val x ∂μ)) :
    ∃ ℓ : V →L[ℝ] ℝ, (∀ z, ⟪u,z⟫_ℝ = -ℓ z) ∧
      ∀ j, ℓ (g j) = ∫ x in U, (4 * Real.pi * rhs x) * j.val.val x ∂μ := by
  obtain ⟨F,hF⟩ := local_inclusion g h hp
  let b := (4 * Real.pi) • rhs
  let ℓ := (innerSL ℝ b).comp F
  have he (j) : ℓ (g j) = ∫ x in U, (4 * Real.pi * rhs x) * j.val.val x ∂μ := by
    change ⟪b,F (g j)⟫_ℝ = _
    rw [hF,test_inner μ ho.measurableSet b j.property]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (4 * Real.pi) rhs)] with x hx
    exact congrArg (fun r : ℝ => r * j.val.val x) hx
  refine ⟨ℓ,?_,he⟩
  have heq : (fun z => ⟪u,z⟫_ℝ) = (fun z => -ℓ z) := by
    apply h.equalizer (continuous_const.inner continuous_id) ℓ.continuous.neg
    funext j
    change ⟪u,g j⟫_ℝ = -ℓ (g j)
    rw [hu,he]
  exact congrFun heq

end LocalLoad

/-- Input on U for Lemma 2.3. The test equation uses the scalar source
F, recorded as rhs = F/(4π). The error field is the realization of
ddᶜφ ∧ Bω in real orthonormal coordinates. The last field invokes the
boundary regularity step and the realizations of the smooth forms. -/
structure SteinData (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (n : ℕ) [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (t : E →ₗ[ℝ] Lp ℝ 2 μ) (w : E →ₗ[ℝ] E) (p : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)
    (loc : E →ₗ[ℝ] D) (target : D) (err : ℝ) (U : Set X) (P : SteinPotential n U)
    (rhs : Lp ℝ 2 μ) (g : testsIn (H n) U →ₗ[ℝ] V) (u : V) where
  test : Set E
  K : E → Set X
  compactTests : ∀ j ∈ test, IsCompact (K j) ∧ K j ⊆ U
  pairing : E → V →L[ℝ] ℝ
  identify : ∀ Z, (∀ j ∈ test, ⟪Z,j⟫_ℝ = pairing j u) → loc Z = target
  field : ErrorField X (EuclideanSpace ℝ (Fin (2*n)))
  grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin (2*n))) 2 μ
  limit : (∫ x, ⟪field.op x (grad u x),grad u x⟫_ℝ ∂μ) = err
  smooth : ∀ k (v : P.space g k),
    (∀ j : testsIn (H n) U, tsupport (j.val.val : X → ℝ) ⊆ P.sublevel k →
      ⟪(v : V),g j⟫_ℝ = -(∫ x in U, (4 * Real.pi * rhs x) * j.val.val x ∂μ)) →
    ∃ A : E, ⇑(t A) =ᵐ[μ] (P.sublevel k).indicator rhs ∧
      Nonempty (SublevelStokes P k (square t A) (‖p (t A)‖ ^ 2 - ‖w A‖ ^ 2)
        (∫ x, ⟪field.op x (grad v x),grad v x⟫_ℝ ∂μ)) ∧
      ∀ j ∈ test, K j ⊆ P.sublevel k → ⟪A,j⟫_ℝ = pairing j v

namespace SteinData

variable [CompleteSpace V] {P : SteinPotential n U}
    {t : E →ₗ[ℝ] Lp ℝ 2 μ} {w : E →ₗ[ℝ] E} {p : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ}
    {loc : E →ₗ[ℝ] D} {target : D} {err : ℝ}
    {rhs : Lp ℝ 2 μ} {g : testsIn (H n) U →ₗ[ℝ] V} {u : V}
    (q : SteinData μ n V t w p loc target err U P rhs g u)
    (hd : DenseRange g) (hp : ∃ C : ℝ, ∀ j, ‖testInclusion μ j.val‖ ≤ C * ‖g j‖)
    (hs : rhs ∈ zeroExtensions μ U)
    (hw : ∀ j, ⟪u,g j⟫_ℝ = -(∫ x in U, (4 * Real.pi * rhs x) * j.val.val x ∂μ))

/-- Construct the local exhaustion used in the proof of Theorem 1.1.
All auxiliary boundary charts come from the same exhaustion function. -/
def boundary : BoundaryExhaustion μ n V t w p loc target err U :=
  let h := local_load P.opened g hd hp.choose_spec rhs u hw
  { s := P.sublevel
    opened := P.sublevel_open
    nested := P.sublevel_mono
    exhaust := P.exhaust
    rhs := rhs
    supported := by rw [P.exhaust]; exact hs
    S := P.space g
    inclusion := P.space_mono g
    complete := P.space_complete g
    tests := testsIn (H n) U
    grad := g
    dense := hd
    support := fun j => tsupport (j.val.val : X → ℝ)
    compact := fun j => ⟨j.val.property,by rw [P.exhaust]; exact j.property⟩
    inside := P.space_member g
    u := u
    load := h.choose
    equation := h.choose_spec.1
    test := q.test
    K := q.K
    compactTests := by rw [P.exhaust]; exact q.compactTests
    pairing := q.pairing
    identify := q.identify
    error := q.field.integralForm q.grad
    limit := (q.field.integralForm_eq q.grad u u).trans q.limit
    smooth := by
      intro k v hv
      have he (j : testsIn (H n) U) (hj : tsupport (j.val.val : X → ℝ) ⊆ P.sublevel k) :
          ⟪(v : V),g j⟫_ℝ = -(∫ x in U, (4 * Real.pi * rhs x) * j.val.val x ∂μ) :=
        (hv ⟨g j,P.space_member g j k hj⟩).trans (congrArg Neg.neg (h.choose_spec.2 j))
      obtain ⟨A,ha,⟨s⟩,ht⟩ := q.smooth k v he
      refine ⟨A,ha,?_,ht⟩
      rw [q.field.integralForm_eq]
      exact s.smooth_data }

theorem boundary_rhs : (q.boundary hd hp hs hw).rhs = rhs := rfl

end SteinData

end DivisorNeighborhoods.Trace
