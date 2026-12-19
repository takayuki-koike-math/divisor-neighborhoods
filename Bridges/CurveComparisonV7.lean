module

public import Bridges.CurveLocalDataV7

/-!
# Defining equations on a smooth reduced curve in v7, lines 319–328

Use only the fixed transitions on the curve in the order condition
for the two cited results of Ueda. A finite cover and transverse
holomorphic defining functions suffice. The choice of the Weil frames
and the extension of the flat cocycle enter the comparison proof.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Ueda Set Filter
open CategoryTheory Kahler Assembly CurveEquations
open scoped Topology Manifold ContDiff ENat ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X} (h : A.Pure 2)

namespace CurveEquations

section Local

variable [ChartedSpace (H 2) X]

/-- A holomorphic defining function whose differential does not vanish
along the curve. -/
structure Transverse (Y : Set X) where
  V : Set X
  isOpen : IsOpen V
  f : X → ℂ
  hol : ContMDiffOn 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ f V
  locus : ∀ x ∈ V, x ∈ Y ↔ f x = 0
  regular : ∀ x ∈ V, x ∈ Y →
    fderiv ℂ (f ∘ (chartAt (H 2) x).symm) (chartAt (H 2) x x) ≠ 0

variable [IsManifold 𝓘(ℂ,H 2) ∞ X]

/-- At a zero of w, a factorization f = w b with df nonzero forces
b to be a unit. -/
theorem factor_ne_of_transverse {x : X} {w b f : X → ℂ}
    (hw : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ w z)
    (hb : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ b z)
    (he : ∀ᶠ z in 𝓝 x, f z = w z * b z) (hz : w x = 0)
    (hne : fderiv ℂ (f ∘ (chartAt (H 2) x).symm) (chartAt (H 2) x x) ≠ 0) :
    b x ≠ 0 := by
  let c := chartAt (H 2) x
  have hx : x ∈ c.source := mem_chart_source _ _
  have eq : f ∘ c.symm =ᶠ[𝓝 (c x)] (w ∘ c.symm) * (b ∘ c.symm) :=
    (ChartStalk.tendsto hx).eventually he
  intro hzero
  apply hne
  rw [eq.fderiv_eq,fderiv_mul (ChartStalk.analytic hx hw).differentiableAt
    (ChartStalk.analytic hx hb).differentiableAt,Function.comp_apply,Function.comp_apply,
    c.left_inv hx,hz,hzero]
  ext v
  simp

/-- Division of a regular equation by a holomorphic unit preserves
transversality at every point of the curve. -/
def quotient (Y : Set X) {V : Set X} (ho : IsOpen V) (w a : X → ℂ)
    (hw : ContMDiffOn 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ w V)
    (ha : ContMDiffOn 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ a V)
    (hne : ∀ x ∈ V, a x ≠ 0) (hz : ∀ x ∈ V, x ∈ Y ↔ w x = 0)
    (hd : ∀ x ∈ V, x ∈ Y →
      fderiv ℂ (w ∘ (chartAt (H 2) x).symm) (chartAt (H 2) x x) ≠ 0) :
    Transverse Y where
  V := V
  isOpen := ho
  f x := w x / a x
  hol := by
    simp only [div_eq_mul_inv]
    exact hw.mul (ha.inv₀ hne)
  locus x hx := by rw [hz x hx,div_eq_zero_iff,or_iff_left (hne x hx)]
  regular x hx hy := by
    let c := chartAt (H 2) x
    have hc : x ∈ c.source := mem_chart_source _ _
    have hf : ContMDiffOn 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ (fun z => w z / a z) V := by
      simp only [div_eq_mul_inv]
      exact hw.mul (ha.inv₀ hne)
    let f (z : X) := w z / a z
    have he : ∀ᶠ z in 𝓝 x, w z = f z * a z :=
      (ho.eventually_mem hx).mono fun z hz => (div_mul_cancel₀ _ (hne _ hz)).symm
    have eq : w ∘ c.symm =ᶠ[𝓝 (c x)] (f ∘ c.symm) * (a ∘ c.symm) :=
      (ChartStalk.tendsto hc).eventually he
    have hf' := ChartStalk.analytic hc ((ho.eventually_mem hx).mono
      fun z hz => hf.contMDiffAt (ho.mem_nhds hz))
    have ha' := ChartStalk.analytic hc ((ho.eventually_mem hx).mono
      fun z hz => ha.contMDiffAt (ho.mem_nhds hz))
    have hz' : (f ∘ c.symm) (c x) = 0 := by
      rw [Function.comp_apply,c.left_inv hc]
      exact div_eq_zero_iff.mpr (Or.inl ((hz x hx).mp hy))
    intro hzero
    apply hd x hx hy
    rw [eq.fderiv_eq,fderiv_mul hf'.differentiableAt ha'.differentiableAt,hz',hzero]
    ext v
    simp

end Local

end CurveEquations

/-- A system of order n, using transverse equations on a finite cover
and the fixed unitary transitions on Y itself. -/
def transverseOrder (Y : Set X) {I : Type} {U : I → Set Y}
    (t : Ueda.Flat.Cocycle U) (n : ℕ) : Prop :=
  letI := h.charted
  ∃ (J : Type) (_ : Finite J) (i : J → I) (a : J → Transverse Y),
    (∀ q : Y, ∃ j, q.val ∈ (a j).V) ∧
    (∀ j (q : Y), q.val ∈ (a j).V → q ∈ U (i j)) ∧
    ∀ j k (q : Y), q.val ∈ (a j).V → q.val ∈ (a k).V →
      ∃ g : X → ℂ, (∀ᶠ x in 𝓝 q.val, ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ g x) ∧
        ∀ᶠ x in 𝓝 q.val, t.toComplex U (i j) (i k) q * (a k).f x -
          (a j).f x = ((a j).f x)^(n+1) * g x

variable [T2Space X] [SecondCountableTopology X] {D : Weil.Divisor A.object}
    (hd : Weil.Effective D) (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D)) (hY : IsCompact (supportOf A D))

include hred hY in
/-- Equation (4.6) gives divisibility. Transversality makes the quotient
a unit after shrinking the neighborhood of the chosen point. -/
theorem transverse_factor (F : WeilFrames A D) {x : X} (hx : x ∈ supportOf A D)
    {i : X} (hi : x ∈ F.frames.W i) :
    letI := h.charted
    ∀ a : Transverse (supportOf A D), x ∈ a.V →
      ∃ b : X → ℂ, ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ b z ∧
        b z ≠ 0 ∧ a.f z = (F.frames.equations h).w i z / b z := by
  let := h.charted
  let := h.complex ∞
  intro a ha
  obtain ⟨b,hb,he⟩ := curve_coordinate_factor h F hY hred hx hi a.isOpen ha a.f a.hol
    (fun y hy => (a.locus y hy).mp)
  let G := F.frames.equations h
  have hw : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ (G.w i) z :=
    (((F.frames.bundle h).isOpen i).eventually_mem hi).mono fun _ hz =>
      (G.hol i).contMDiffAt (((F.frames.bundle h).isOpen i).mem_nhds hz)
  have hn := factor_ne_of_transverse hw hb he ((G.support i x hi).mp hx) (a.regular x ha hx)
  refine ⟨fun z => (b z)⁻¹,?_⟩
  filter_upwards [hb,he,hb.self_of_nhds.continuousAt.eventually_ne hn] with z hz hz' hne
  exact ⟨hz.inv₀ hne,inv_ne_zero hne,by rw [hz',div_inv_eq_mul]⟩

section Comparison

variable {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i))
    (hc : supportOf A D ⊆ ⋃ i, W i) (b : Ueda.Flat.Cocycle W)
    {U : I → Set (supportOf A D)} (t : Ueda.Flat.Cocycle U)
    (hdom : ∀ i, (Subtype.val : supportOf A D → X) ⁻¹' W i = U i)
    (ht : ∀ i j (q : supportOf A D), q.val ∈ W i → q.val ∈ W j →
      b.toComplex W i j q.val = t.toComplex U i j q)

include hY hred hs hdom ht

/-- The order condition of the comparison proof is exactly the existence
of a finite transverse defining system with the fixed multipliers on Y.
Use compactness in one direction and (4.6) in the other. -/
theorem uedaOrder_iff_transverseOrder (n : ℕ) :
    uedaOrder h hd ho hc b n ↔ transverseOrder h (supportOf A D) t n := by
  let := h.charted
  let := h.complex ∞
  let F := WeilFrames.choose A hd
  let P := Line.divisorCommon h hd ho hc b
  let C := DivisorNeighborhoods.Flat.comparison (F.frames.bundle h) P Prod.snd
    (fun _ _ hi => hi.2)
  let Y := supportOf A D
  let G := F.frames.equations h
  have agree (i j : I × X) (q : Y) (hi : q.val ∈ P.domain i) (hj : q.val ∈ P.domain j) :
      P.transition.toComplex P.domain i j q.val = t.toComplex U i.1 j.1 q :=
    (Line.refine_apply b F.frames.W i j q.val hi hj).trans (ht i.1 j.1 q hi.1 hj.1)
  change PointOrder G P.transition Prod.snd C n ↔ _
  constructor
  · rintro ⟨d,hd',R,he⟩
    have hcov : Y ⊆ ⋃ p : Y, (R p).V :=
      fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(R ⟨x,hx⟩).mem⟩
    obtain ⟨S,hS⟩ := hY.elim_finite_subcover _ (fun p => (R p).isOpen) hcov
    let A (j : S) : Transverse Y :=
      quotient Y (R j.val).isOpen (G.w (d j.val).2) (R j.val).a
        ((G.hol _).mono (fun _ hx => ((R j.val).sub hx).2))
        (R j.val).hol (R j.val).ne
        (fun x hx => G.support _ x ((R j.val).sub hx).2)
        (fun _ hx hy => curve_equation_regular h F hY hred hs hy ((R j.val).sub hx).2)
    refine ⟨S,inferInstance,fun j => (d j.val).1,A,?_,?_,?_⟩
    · intro q
      obtain ⟨j,hj,hq⟩ := mem_iUnion₂.mp (hS q.property)
      exact ⟨⟨j,hj⟩,hq⟩
    · intro j q hq
      rw [← hdom]
      exact ((R j.val).sub hq).1
    intro j k q hj hk
    rw [← agree (d j.val) (d k.val) q ((R j.val).sub hj) ((R k.val).sub hk)]
    exact he j.val k.val q hj hk
  rintro ⟨J,_,i,a,hcov,hu,he⟩
  choose j hj using hcov
  let d (p : Y) := (i (j p),p.val)
  have hd' (p : Y) : p.val ∈ P.domain (d p) := by
    have hq := hu (j p) p (hj p)
    rw [← hdom] at hq
    exact ⟨hq,F.mem _⟩
  have loc (p : Y) : ∃ R : Factor C (d p) ⟨p,hd' p⟩,
      R.V ⊆ (a (j p)).V ∧ ∀ x ∈ R.V, (a (j p)).f x = G.w (d p).2 x / R.a x := by
    obtain ⟨u,hu'⟩ := transverse_factor h hred hY F p.property (F.mem _) _ (hj p)
    obtain ⟨V,hV,hopen,hmem⟩ := mem_nhds_iff.mp (inter_mem ((P.isOpen _).mem_nhds (hd' p))
      (inter_mem ((a (j p)).isOpen.mem_nhds (hj p)) hu'))
    refine ⟨⟨V,hopen,hmem,fun _ hx => (hV hx).1,u,?_,?_⟩,fun _ hx => (hV hx).2.1,
      fun _ hx => (hV hx).2.2.2.2⟩
    · exact fun _ hx => (hV hx).2.2.1.contMDiffWithinAt
    exact fun _ hx => (hV hx).2.2.2.1
  choose R hsub hR using loc
  refine ⟨d,hd',R,?_⟩
  intro u p r q hp hr
  obtain ⟨g,hg,hg'⟩ := he (j p) (j r) q (hsub _ hp) (hsub _ hr)
  refine ⟨g,hg,?_⟩
  filter_upwards [hg',(R p).isOpen.eventually_mem hp,(R r).isOpen.eventually_mem hr]
    with x hx hxp hxr
  rw [hR p x hxp,hR r x hxr] at hx
  rw [agree (d p) (d r) q ((R p).sub hp) ((R r).sub hr)]
  exact hx

end Comparison

/-- Supremum of the positive orders of systems on the curve, as in
lines 319–324. No extension to a neighborhood occurs in this definition. -/
def transverseType (Y : Set X) {I : Type} {U : I → Set Y} (t : Ueda.Flat.Cocycle U) : ℕ∞ :=
  ⨆ m : ℕ, ⨆ (_ : transverseOrder h Y t (m+1)), ((m : ℕ∞) + 1)

variable [ConnectedSpace X]

/-- In the finite case the hypotheses of the two Ueda results use only
transverse defining equations and the original cocycle on the curve.
The lift equivalences hold separately at each order, even in infinite type. -/
def TransverseFormula {I : Type} {U : I → Set (supportOf A D)} (t : Ueda.Flat.Cocycle U)
    {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W) : Prop :=
  letI := h.charted
  let F := WeilFrames.choose A hd
  let Y := supportOf A D
  let d := surfaceDistance h Y
  let order := transverseOrder h Y t
  let ℓ := transverseType h Y t
  (∀ τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0), Line.Generates τ₀ →
    (∀ m : ℕ, order (m+1) ↔ ∃ s : Line.H0 (Line.comparisonModule h hd ho hc b m),
      restrictComparison h hd ho hc b m s = τ₀) ∧
    comparisonType h hd ho hc b τ₀ = (ℓ : ℝ≥0∞)) ∧
  ((∀ k : ℕ, order (k+1) → ¬ order (k+2) → UedaUpperLocal h hY.isClosed d (k+1)) →
   (∀ k : ℕ, order (k+1) → ¬ order (k+2) → UedaLowerLocal h hY.isClosed d (k+1)) →
   ∀ H₀ : Reference (F.frames.bundle h),
     (ℓ : ℝ≥0∞) = sInf (curveExponents h Y hY.isClosed
       (H₀.radius F.cover (F.frames.equations h))))

include hred hs in
theorem CurveLocalFormula.transverse (hcY : IsConnected (supportOf A D))
    {I : Type} {U : I → Set (supportOf A D)} (t : Ueda.Flat.Cocycle U)
    {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (hdom : ∀ i, (Subtype.val : supportOf A D → X) ⁻¹' W i = U i)
    (ht : ∀ i j (q : supportOf A D), q.val ∈ W i → q.val ∈ W j →
      b.toComplex W i j q.val = t.toComplex U i j q)
    (hu : CurveLocalFormula h hd hY ho hc b) :
    TransverseFormula h hd hY t ho hc b := by
  let := h.charted
  have he := uedaOrder_iff_transverseOrder h hd hred hs hY ho hc b t hdom ht
  have eq : uedaSystemType h hd ho hc b = transverseType h (supportOf A D) t := by
    simp only [uedaSystemType,transverseType,he]
  have hem := hu.1
  have hu' := hu.2
  simp only [eq,he] at hem hu'
  refine ⟨fun τ₀ hτ => ⟨?_,hem τ₀ hτ⟩,hu'⟩
  intro m
  exact (he (m+1)).symm.trans (uedaOrder_iff_lift h hd ho hc b τ₀ hred hs hY hcY hτ m)

omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] in
private theorem extension_agrees {I : Type} {Y : Set X} {U : I → Set Y}
    {W : I → Set X} (t : Ueda.Flat.Cocycle U)
    (hu : U = fun i => (Subtype.val : Y → X) ⁻¹' W i)
    (e : Ueda.Flat.NeighborhoodCocycleExtension Y W (Eq.mp (congrArg Ueda.Flat.Cocycle hu) t) I)
    (hsrc : ∀ i, e.source i = i) (i j : I) (q : Y)
    (hi : q.val ∈ e.domain i) (hj : q.val ∈ e.domain j) :
    e.transition.toComplex e.domain i j q.val = t.toComplex U i j q := by
  subst U
  simpa [hsrc] using e.agrees i j q hi hj

include hred hs in
/-- Theorem 1.3 (2) for the unitary structure on Y. The order in the
growth inputs is measured on finite systems of local defining equations,
before choosing the extension used in the comparison module. -/
theorem theorem_1_3_2_transverse_v7
    (hk : HasKahlerNeighborhood h (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {U : I → Set (supportOf A D)} (ho : ∀ i, IsOpen (U i))
    (hc : ∀ y : supportOf A D, ∃ i, y ∈ U i) :
    letI := h.charted
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    ∀ u : UnitaryOnCurve h hs (F.frames.bundle h) U,
    ∃ t : Ueda.Flat.Cocycle U,
    (∀ i j x, x ∈ U i → x ∈ U j → t.toComplex U i j x = u.transition i j x) ∧
    ∃ W : I → Set X, (∀ i, IsOpen (W i)) ∧ (Y ⊆ ⋃ i, W i) ∧
    ∃ hu : U = fun i => (Subtype.val : supportOf A D → X) ⁻¹' W i,
    ∃ e : Ueda.Flat.NeighborhoodCocycleExtension Y W (Eq.mp (congrArg Ueda.Flat.Cocycle hu) t) I,
    (∀ i, e.source i = i) ∧
    (∀ i, (Subtype.val : Y → X) ⁻¹' e.domain i = U i) ∧
    let ho' := e.isOpen
    let hc' := e.covers
    let b := e.transition
    Nonempty (Line.onFlat h (Line.supportAnalytic A D) ho' hc' b 0 ≅ Line.onDivisor h hd 0) ∧
    (∃ τ₀ : Line.H0 (Line.comparisonModule h hd ho' hc' b 0), Line.Generates τ₀) ∧
    Nonempty (Reference (F.frames.bundle h)) ∧
    TransverseFormula h hd hY t ho' hc' b := by
  let := h.charted
  intro F Y u
  obtain ⟨t,ht,W,hW,hcW,hu,e,hsrc,hdom,he⟩ :=
    theorem_1_3_2_local_data_v7 h hd hred hs hk hY hcY ho hc u
  exact ⟨t,ht,W,hW,hcW,hu,e,hsrc,hdom,he.1,he.2.1,he.2.2.1,
    CurveLocalFormula.transverse h hd hred hs hY hcY t e.isOpen e.covers e.transition hdom
      (extension_agrees t hu e hsrc) he.2.2.2⟩

include hred hs in
/-- If the extension and the generator are already fixed, as in lines
288–304 of v7, use those very data. Restriction to Y gives the multipliers
in the two finite-type inputs. No new choice of extension is needed. -/
theorem theorem_1_3_2_fixed_v7
    (hk : HasKahlerNeighborhood h (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0)) (hτ : Line.Generates τ₀) :
    TransverseFormula h hd hY (Line.reduce (supportOf A D) b) ho hc b := by
  let := h.charted
  let Y := supportOf A D
  have ht (i j : I) (q : Y) (hi : q.val ∈ W i) (hj : q.val ∈ W j) :
      b.toComplex W i j q.val = (Line.reduce Y b).toComplex _ i j q := by
    rw [b.toComplex_on _ _ _ _ hi hj,(Line.reduce Y b).toComplex_on _ _ _ _ hi hj]
    rfl
  refine CurveLocalFormula.transverse h hd hred hs hY hcY _ ho hc b (fun _ => rfl) ht
    (UedaFormula.local_inputs h hd hY hcY ho hc b ?_)
  have eq (z : Line.H0 (Line.comparisonModule h hd ho hc b 0)) (hz : Line.Generates z) :=
    comparisonType_eq_uedaSystemType h hd ho hc b z hred hs hY hcY hz
  refine ⟨eq,?_⟩
  intro upper lower H₀
  have hi := (Line.isomorphic_iff h hd ho hc b 0).mpr ⟨τ₀,hτ⟩
  have formula : CurveTypeFormula h hd hY ho hc b :=
    theorem_1_3_2_submanifold_v7 h hd hred hs hk hY hcY ho hc b (hi.map fun e => e.symm)
  refine (eq τ₀ hτ).symm.trans (formula.2.2 τ₀ hτ ?_ H₀)
  intro k hk' hf
  have st := (comparisonType_iff_uedaOrder h hd ho hc b τ₀ hred hs hY hcY hτ k).mp
    ((comparisonType_succ_iff h hd ho hc b τ₀ k).mpr ⟨hk',hf⟩)
  exact ⟨upper k st.1 st.2,lower k st.1 st.2⟩

end DivisorNeighborhoods.VersionSeven
