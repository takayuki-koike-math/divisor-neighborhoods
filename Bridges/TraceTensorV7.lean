module

public import Bridges.TraceSteinV7
public import ANNS.ChapterI.OrderedEigenvalues

/-!
# The tensor norm of v7, (2.2) and Lemmas 2.2–2.3

Read real (1,1)-forms in a fixed chart, using the inverse square root
of the Hermitian matrix of the Kähler form. The resulting Hilbert
coordinates have invariant trace and real inner product.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter Bidegree OneOne
open ANNS.OrderedEigenvalues (continuous_relativeMatrix relativeMatrix_isHermitian)
open scoped Matrix.Norms.L2Operator
open scoped Manifold Topology ContDiff InnerProductSpace MatrixOrder ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ}

abbrev Fiber (n : ℕ) := EuclideanSpace ℂ (Fin n × Fin n)
abbrev Two (n : ℕ) := Piece (H n) 2

def flatten : Mat n →ₗ[ℝ] Fiber n where
  toFun a := WithLp.toLp 2 (fun ij => a ij.1 ij.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matrixOf : Two n →ₗ[ℝ] Mat n where
  toFun := covariant
  map_add' a b := by
    ext i j
    simp only [covariant,Real11.polar,ContinuousAlternatingMap.add_apply,Matrix.add_apply]
    ring
  map_smul' c a := by
    ext i j
    simp only [covariant,Real11.polar,ContinuousAlternatingMap.smul_apply,Matrix.smul_apply,
      RingHom.id_apply,Complex.real_smul]
    ring

/-- Normalize by the Kähler matrix in these coordinates. -/
def normalize (w : Two n) : Two n →ₗ[ℝ] Fiber n where
  toFun a := flatten (ANNS.OrderedEigenvalues.relativeMatrix (matrixOf a) (covariant w))
  map_add' a b := by
    simp only [ANNS.OrderedEigenvalues.relativeMatrix,map_add,mul_add,add_mul]
  map_smul' c a := by
    simp only [ANNS.OrderedEigenvalues.relativeMatrix,map_smul,mul_smul_comm,smul_mul_assoc,
      RingHom.id_apply]

private theorem matrix_cont : Continuous (matrixOf (n := n)) := by
  apply continuous_matrix
  intro i j
  change Continuous fun a : Two n => Real11.polar a (e i) (e j) / 2
  unfold Real11.polar
  fun_prop

private theorem norm_cont {S : Type} [TopologicalSpace S] {a w : S → Two n}
    (ha : Continuous a) (hw : Continuous w) (hp : ∀ x, Positive (w x)) :
    Continuous (fun x => normalize (w x) (a x)) :=
  (flatten.continuous_of_finiteDimensional).comp
    (continuous_relativeMatrix (matrixOf ∘ a) (matrixOf ∘ w)
      (matrix_cont.comp ha)
      (matrix_cont.comp hw) (fun x => covariant_pos (hp x)))

/-- The real trace on Hermitian coefficients. -/
def contract : Fiber n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => ∑ i : Fin n, (v (i,i)).re
    map_add' := fun a b => by simp [Finset.sum_add_distrib]
    map_smul' := fun c a => by simp [Finset.mul_sum] }

private theorem inner_flat {A B : Mat n} (hA : A.IsHermitian) :
    ⟪flatten A, flatten B⟫_ℝ = (B * A).trace.re := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Matrix.trace,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪A i j,B i j⟫_ℝ = _
  rw [← hA.apply j i]
  rfl

private theorem inv_pair {W : Mat n} (hw : W.PosDef) :
    (CFC.sqrt W)⁻¹ * (CFC.sqrt W)⁻¹ = W⁻¹ := by
  rw [← Matrix.mul_inv_rev,← sq,CFC.sq_sqrt W hw.posSemidef.nonneg]

theorem contract_normalize {w : Two n} (hw : Positive w) (a : Two n) :
    contract (normalize w a) = ((covariant w)⁻¹ * covariant a).trace.re := by
  let G := (CFC.sqrt (covariant w))⁻¹
  change (∑ i, ((G * covariant a * G) i i).re) = _
  rw [← Complex.re_sum]
  change (G * covariant a * G).trace.re = _
  rw [Matrix.trace_mul_cycle,inv_pair (covariant_pos hw)]

theorem inner_normalize {w a : Two n} (hw : Positive w) (ha : Real11 a) (b : Two n) :
    ⟪normalize w a, normalize w b⟫_ℝ =
      ((covariant w)⁻¹ * covariant b * ((covariant w)⁻¹ * covariant a)).trace.re := by
  let G := (CFC.sqrt (covariant w))⁻¹
  have he : G * G = (covariant w)⁻¹ := inv_pair (covariant_pos hw)
  change ⟪flatten (G * covariant a * G),flatten (G * covariant b * G)⟫_ℝ = _
  have hh : (G * covariant a * G).IsHermitian :=
    relativeMatrix_isHermitian (covariant_hermitian ha) (covariant_pos hw)
  rw [inner_flat hh,← mul_assoc (G * covariant b * G) _ G,Matrix.trace_mul_cycle,← he]
  simp only [mul_assoc]

theorem normalize_inj {w a : Two n} (hw : Positive w) (ha : Real11 a)
    (hz : normalize w a = 0) : a = 0 := by
  let R := CFC.sqrt (covariant w)
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr
    (ANNS.ChapterI.positive_sqrt_posDef (covariant_pos hw)).det_pos.ne'
  have h : R⁻¹ * covariant a * R⁻¹ = 0 := by
    ext i j
    exact congrArg (fun v : Fiber n => v (i,j)) hz
  have he := congrArg (fun M => R * M * R) h
  change R * (R⁻¹ * covariant a * R⁻¹) * R = R * 0 * R at he
  rw [← mul_assoc,← mul_assoc,Matrix.mul_nonsing_inv _ hu,one_mul,
    mul_assoc,Matrix.nonsing_inv_mul _ hu,mul_one,mul_zero,zero_mul] at he
  have hzero : Real11 (0 : Two n) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [← covariant_recover ha,he,← show covariant (0 : Two n) = 0 from map_zero matrixOf,
    covariant_recover hzero]

section Invariance

private theorem read_volume {w : Two n} (hw : Positive w) :
    realize n (riemannianVolume (covariant w)) = divided (put w) n := by
  rw [remark_1_25_volume (covariant_pos hw),map_smul,map_pow,covariant_realize hw.toReal11]
  rfl

private theorem cancel_volume {w : Two n} (hw : Positive w) (r : ℕ) {p q : ℂ}
    (h : ((r.factorial : ℂ) * p) • divided (put w) n =
         ((r.factorial : ℂ) * q) • divided (put w) n) : p = q := by
  let b := hw.unitary (LinearEquiv.refl ℂ (H n))
  have e : omega b = w := hw.unitary_spec _
  obtain ⟨a,v,hv,h₁⟩ := volume_witness b
  have ht : divided (put w) n = put a := by
    simpa only [vol,Fintype.card_fin,e] using hv
  rw [ht] at h
  have he := congrArg (fun z => (part (2 * Fintype.card (Fin n)) z) v) h
  simp only [map_smul,ContinuousAlternatingMap.smul_apply,part_put,h₁,smul_eq_mul,mul_one] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) he

variable {w a b W A B : Two n} {L : H n →L[ℝ] H n}

theorem single_change (hn : 1 ≤ n)
    (hw : Positive w) (hW : Positive W) (ha : Real11 a) (hA : Real11 A)
    (ew : w = W.compContinuousLinearMap L) (ea : a = A.compContinuousLinearMap L) :
    ((covariant w)⁻¹ * covariant a).trace = ((covariant W)⁻¹ * covariant A).trace := by
  have h := congrArg (pull L) (trace_covariant hn (covariant_pos hW) hA)
  rw [read_volume hW,covariant_realize hW.toReal11,map_mul,map_pow,map_smul,divided,
    map_smul,map_pow,pull_put,pull_put,← ew,← ea] at h
  have ht := trace_covariant hn (covariant_pos hw) ha
  rw [read_volume hw,covariant_realize hw.toReal11] at ht
  exact cancel_volume hw (n-1) (ht.symm.trans h)

theorem mixed_change (hn : 2 ≤ n)
    (hw : Positive w) (hW : Positive W) (ha : Real11 a) (hA : Real11 A)
    (hb : Real11 b) (hB : Real11 B)
    (ew : w = W.compContinuousLinearMap L) (ea : a = A.compContinuousLinearMap L)
    (eb : b = B.compContinuousLinearMap L) :
    traceProduct ((covariant w)⁻¹ * covariant b) ((covariant w)⁻¹ * covariant a) =
      traceProduct ((covariant W)⁻¹ * covariant B) ((covariant W)⁻¹ * covariant A) := by
  have h := congrArg (pull L) (mixed_covariant hn (covariant_pos hW) hB hA)
  rw [read_volume hW,covariant_realize hW.toReal11,map_mul,map_mul,map_pow,map_smul,divided,
    map_smul,map_pow,pull_put,pull_put,pull_put,← ew,← ea,← eb] at h
  have ht := mixed_covariant hn (covariant_pos hw) hb ha
  rw [read_volume hw,covariant_realize hw.toReal11] at ht
  exact cancel_volume hw (n-2) (ht.symm.trans h)

private theorem double_change (hn : 2 ≤ n)
    (hw : Positive w) (hW : Positive W) (ha : Real11 a) (hA : Real11 A)
    (hb : Real11 b) (hB : Real11 B)
    (ew : w = W.compContinuousLinearMap L) (ea : a = A.compContinuousLinearMap L)
    (eb : b = B.compContinuousLinearMap L) :
    ((covariant w)⁻¹ * covariant b * ((covariant w)⁻¹ * covariant a)).trace =
      ((covariant W)⁻¹ * covariant B * ((covariant W)⁻¹ * covariant A)).trace := by
  have hm := mixed_change hn hw hW ha hA hb hB ew ea eb
  have h1 : 1 ≤ n := by omega
  rw [traceProduct,traceProduct,single_change h1 hw hW ha hA ew ea,
    single_change h1 hw hW hb hB ew eb] at hm
  exact sub_right_inj.mp hm

end Invariance

section Charts

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (H n) Y] [IsManifold 𝓘(ℂ,H n) ∞ Y]

/-- A real (1,1)-form written in a fixed chart. No continuity of
the chart selected by `chartAt` as a function of its center is used. -/
def back (n : ℕ) {Y : Type} [TopologicalSpace Y] [ChartedSpace (H n) Y]
    [IsManifold 𝓘(ℂ,H n) ∞ Y] (y x : Y) : H n →L[ℝ] H n := by
  classical
  exact if h : x ∈ (chartAt (H n) y).source then
    LinearMap.toContinuousLinearMap ((change (H n) x y).toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (change_surjective h))).choose else 0

def localize (y x : Y) : Two n →ₗ[ℝ] Two n where
  toFun a := a.compContinuousLinearMap (back n y x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem local_eq {y x : Y} (hx : x ∈ (chartAt (H n) y).source)
    (a : Two n) : localize y x (a.compContinuousLinearMap (change (H n) x y)) = a := by
  have he (v : H n) : change (H n) x y (back n y x v) = v := by
    rw [back,dite_eq_left hx]
    exact LinearMap.congr_fun ((change (H n) x y).toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (change_surjective hx))).choose_spec v
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg a (show change (H n) x y ∘ back n y x ∘ v = v from funext fun i => he (v i))

private theorem transfer_real {y x : Y} (hx : x ∈ (chartAt (H n) y).source)
    {a b : Two n} (ha : Real11 a) (he : a = b.compContinuousLinearMap (change (H n) x y)) :
    Real11 b := by
  let F := change (H n) x y
  have e (u v : H n) : a ![u,v] = b ![F u,F v] := by
    rw [he,ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  constructor
  · intro u v
    obtain ⟨p,rfl⟩ := change_surjective hx u
    obtain ⟨q,rfl⟩ := change_surjective hx v
    exact (congrArg Complex.im (e p q).symm).trans (ha.real p q)
  · intro u v
    obtain ⟨p,rfl⟩ := change_surjective hx u
    obtain ⟨q,rfl⟩ := change_surjective hx v
    rw [← Background.change_I hx,← Background.change_I hx]
    exact (e _ _).symm.trans ((ha.invariant p q).trans (e p q))

variable (κ : Kahler.Form (H n) Y)

private theorem coeff_pos {y x : Y} (hx : x ∈ (chartAt (H n) y).source) :
    Positive (κ.toBackground.coeff y x) := by
  let k := κ.toBackground
  refine ⟨transfer_real hx (k.pos x).toReal11 (k.transport x y hx),?_⟩
  intro v hv
  obtain ⟨p,rfl⟩ := change_surjective hx v
  rw [← Background.line_transport hx _ _ (k.transport x y hx)]
  exact (k.pos x).pos p (fun h => hv (by rw [h,map_zero]))


/-- The domain of the distribution map. There is no global L²
condition on these forms before applying Lemma 2.2. -/
def forms (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (H n) Y]
    [IsManifold 𝓘(ℂ,H n) ∞ Y] : Submodule ℝ (Y → Two n) where
  carrier := {a | (∀ x, Real11 (a x)) ∧ ∀ y x, x ∈ (chartAt (H n) y).source →
    a x = (localize y x (a x)).compContinuousLinearMap (change (H n) x y) ∧
    ContinuousAt (fun z => localize y z (a z)) x}
  zero_mem' := ⟨fun x => ⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ _ => ⟨rfl,continuousAt_const⟩⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨fun x => ⟨fun u v => ?_,fun u v => ?_⟩,fun y x hx => ?_⟩
    · simp only [Pi.add_apply,ContinuousAlternatingMap.add_apply,Complex.add_im,
        (ha.1 x).real,(hb.1 x).real,add_zero]
    · simp only [Pi.add_apply,ContinuousAlternatingMap.add_apply,(ha.1 x).invariant,(hb.1 x).invariant]
    · exact ⟨congrArg₂ (· + ·) (ha.2 y x hx).1 (hb.2 y x hx).1,
        (ha.2 y x hx).2.add (hb.2 y x hx).2⟩
  smul_mem' := by
    intro t a ha
    refine ⟨fun x => ⟨fun u v => ?_,fun u v => ?_⟩,fun y x hx => ?_⟩
    · simp only [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,Complex.real_smul,
        Complex.mul_im,Complex.ofReal_im,(ha.1 x).real,mul_zero,zero_mul,add_zero]
    · simp only [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,(ha.1 x).invariant]
    · exact ⟨congrArg (t • ·) (ha.2 y x hx).1,(ha.2 y x hx).2.const_smul t⟩

private theorem of_potentials (a : Y → Two n)
    (h : ∀ x, ∃ f : Y → ℝ, ∀ᶠ z in 𝓝 x, SmoothAt (H n) f z ∧ a z = levi (H n) f z) :
    a ∈ forms n Y := by
  constructor
  · intro x
    obtain ⟨_,hf⟩ := h x
    rw [hf.self_of_nhds.2]
    exact hf.self_of_nhds.1.real
  intro y x hx
  obtain ⟨f,hf⟩ := h x
  let c := chartAt (H n) y
  let A := fun z => Connection.ddc (localFn (H n) f y) (c z)
  have he : (fun z => localize y z (a z)) =ᶠ[𝓝 x] A := by
    filter_upwards [hf,c.open_source.eventually_mem hx] with z hz hcz
    rw [hz.2,hz.1.levi_change hcz,local_eq hcz]
  refine ⟨?_,?_⟩
  · rw [show localize y x (a x) = A x from he.self_of_nhds,hf.self_of_nhds.2]
    exact hf.self_of_nhds.1.levi_change hx
  · exact ((Gluing.smooth_ddc (hf.self_of_nhds.1.overlap hx)).1.continuousAt.comp
      (c.continuousAt hx)).congr he.symm

theorem levi_mem {f : Y → ℝ} (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f) :
    levi (H n) f ∈ forms n Y :=
  of_potentials _ fun _ => ⟨f,Eventually.of_forall fun x => ⟨Coordinates.smooth_pull (hf x),rfl⟩⟩

theorem curvature_mem {I : Type} {U : I → Set Y}
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
    (cover : ∀ x : Y, ∃ i, x ∈ U i) (g : Reference L) : g.curvature cover ∈ forms n Y := by
  apply of_potentials
  intro x
  obtain ⟨i,hi⟩ := cover x
  refine ⟨g.frameWeight i,?_⟩
  filter_upwards [(L.isOpen i).eventually_mem hi] with z hz
  exact ⟨g.frameWeight_smooth hz,g.curvature_frame cover hz⟩

def readAt (y x : Y) : forms n Y →ₗ[ℝ] Fiber n :=
  ((normalize (κ.toBackground.coeff y x)).comp (localize y x)).comp
    ((LinearMap.proj x).comp (forms n Y).subtype)

theorem readAt_cont (a : forms n Y) (y : Y) :
    ContinuousOn (fun x => readAt κ y x a) (chartAt (H n) y).source := by
  let c := chartAt (H n) y
  rw [continuousOn_iff_continuous_domRestrict]
  have ha : Continuous (fun x : c.source => localize y x.val (a.val x.val)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (a.property.2 y x.val x.property).2.comp continuousAt_subtypeVal
  have hw : Continuous (fun x : c.source => κ.toBackground.coeff y x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (((κ.smooth y).continuousOn.continuousAt (c.open_target.mem_nhds (c.map_source x.property))).comp
        (c.continuousAt x.property)).comp continuousAt_subtypeVal
  exact norm_cont ha hw (fun x => coeff_pos κ x.property)

variable {x y : Y}

theorem readAt_contract (hn : 1 ≤ n) (hx : x ∈ (chartAt (H n) y).source) (a : forms n Y) :
    contract (readAt κ y x a) = curvatureTrace κ.toBackground a.val x := by
  have ha := (a.property.2 y x hx).1
  exact (contract_normalize (coeff_pos κ hx) _).trans (congrArg Complex.re
    (single_change hn (κ.toBackground.pos x) (coeff_pos κ hx) (a.property.1 x)
      (transfer_real hx (a.property.1 x) ha) (κ.transport x y hx) ha).symm)

theorem readAt_inner (hn : 2 ≤ n) (hx : x ∈ (chartAt (H n) y).source) (a b : forms n Y) :
    ⟪readAt κ y x a,readAt κ y x b⟫_ℝ = tensorPair κ.toBackground a.val b.val x := by
  have ha := (a.property.2 y x hx).1
  have hb := (b.property.2 y x hx).1
  have h := transfer_real hx (a.property.1 x) ha
  exact (inner_normalize (coeff_pos κ hx) h _).trans (congrArg Complex.re
    (double_change hn (κ.toBackground.pos x) (coeff_pos κ hx) (a.property.1 x) h
      (b.property.1 x) (transfer_real hx (b.property.1 x) hb) (κ.transport x y hx) ha hb).symm)

theorem readAt_zero (hx : x ∈ (chartAt (H n) y).source) (a : forms n Y)
    (hz : readAt κ y x a = 0) : a.val x = 0 := by
  have ha := (a.property.2 y x hx).1
  have h := normalize_inj (coeff_pos κ hx) (transfer_real hx (a.property.1 x) ha) hz
  exact ha.trans (by rw [h]; rfl)

end Charts

end DivisorNeighborhoods.Trace.Tensor

