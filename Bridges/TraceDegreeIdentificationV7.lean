module

public import Bridges.TraceDegreeAmbientV7
public import Bridges.TraceDegreeFormsV7
public import Bridges.TraceDegreeMetricV7
public import Bridges.TraceDegreePushV7
public import Bridges.TraceDegreeRestrictionV7

/-!
# The integral on X and the computation on Ω in v7

The action on an ambient form is obtained by restriction and a cutoff
equal to one near the support. This also characterizes the extension
uniquely. The metric in the ambient integral is arbitrary.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Kahler Exterior Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 5600

attribute [local instance] OnOpen.complexCharts OnOpen.complexStructure
local notation "Box" => ANNS.BoxFormStokes.Model

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    [ChartedSpace (Box r) X] [IsManifold 𝓘(ℝ,Box r) ∞ X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    (N : Kahler.Domain (H n) c (id : X → X))
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)
    {k : Kahler.Background (H n) X}
    (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1) (hv : N.HasVolume C k μ)
    {Ω : TopologicalSpace.Opens X} (hne : Nonempty Ω) [SigmaCompactSpace Ω]
    {Y : Set X} {ν : Measure Ω} {κ : Kahler.Form (H n) Ω}
    (m : Kahler.Model (OnOpen.oriented hne C) (id : Ω → Ω) ν κ.toBackground
      (LinearEquiv.refl ℂ (H n)))

local notation "modelX" => (N.model (b := LinearEquiv.refl ℂ (H n)) C continuous_id hk hd hv)

/-- The current supported on Y, acting on all ambient forms. For each
form the first clause provides a compact test. The second one allows
every such test to compute the action. -/
structure DivisorPush (Y : Set X) (TD : m.B →+ ℝ) (T : (modelX).B →+ ℝ) : Prop where
  test : ∀ v : (modelX).B, ∃ w : m.B, IsCompact (m.rep.support w) ∧
    ∀ x ∈ Shrink.inside Ω Y, ∀ᶠ y in 𝓝 x, m.ev y w = (modelX).ev y.val v
  action : ∀ (v : (modelX).B) (w : m.B), IsCompact (m.rep.support w) →
    (∀ x ∈ Shrink.inside Ω Y, ∀ᶠ y in 𝓝 x, m.ev y w = (modelX).ev y.val v) →
    T v = TD w

theorem DivisorPush.unique {TD : m.B →+ ℝ} {T T' : (modelX).B →+ ℝ}
    (h : DivisorPush N C hk hd hv hne m Y TD T)
    (h' : DivisorPush N C hk hd hv hne m Y TD T') : T = T' := by
  ext v
  obtain ⟨w,hw,he⟩ := h.test v
  exact (h.action v w hw he).trans (h'.action v w hw he).symm

/-- The ambient action is supported on the compact divisor support. -/
theorem DivisorPush.vanish {TD : m.B →+ ℝ} {T : (modelX).B →+ ℝ}
    (hp : DivisorPush N C hk hd hv hne m Y TD T) (v : (modelX).B)
    (h : ∀ x ∈ Y, ∀ᶠ y in 𝓝 x, (modelX).ev y v = 0) : T v = 0 := by
  have hc : IsCompact (m.rep.support 0) :=
    m.compact_of_vanish (isCompact_empty (X := Ω)) 0 (fun x _ => map_zero _)
  refine (hp.action v 0 hc ?_).trans (map_zero _)
  intro x hx
  filter_upwards [(continuous_subtypeVal.tendsto x).eventually (h x.val hx)] with y hy
  exact (map_zero (m.ev y)).trans (Eq.symm hy)

/-- Localize a primitive before applying closedness on Ω. -/
theorem DivisorPush.closed {TD : m.B →+ ℝ} {T : (modelX).B →+ ℝ}
    (hp : DivisorPush N C hk hd hv hne m Y TD T) (hY : IsCompact (Shrink.inside Ω Y))
    (hc : ∀ z, IsCompact (m.rep.support z) → TD (m.D.d z) = 0)
    (res : ∀ v : (modelX).B, ∃ w : m.B, ∀ x : Ω,
      m.ev x (m.D.d w) = (modelX).ev x.val ((modelX).D.d v))
    (v : (modelX).B) : T ((modelX).D.d v) = 0 := by
  obtain ⟨w,hw⟩ := res v
  obtain ⟨z,hz,he⟩ := localize_derivative m hY w
  have hd' := hz.of_isClosed_subset (m.rep.closed _) (m.rep.dsupp _)
  refine (hp.action _ (m.D.d z) hd' ?_).trans (hc z hz)
  intro x hx
  filter_upwards [he x hx] with y hy
  exact hy.trans (hw y)

variable {J : Type} {U : J → Set X} {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
    (cover : ∀ x : X, ∃ i, x ∈ U i)

include cover in
theorem ambient_divisor (e : Equations Y L) (hY : IsCompact (Shrink.inside Ω Y))
    (forms : ∀ v : (((OnOpen.restrict_domain hne N).frames (OnOpen.oriented hne C)).pair
        (OnOpen.oriented hne C)).forms, ∃ w : m.B, ∀ x, m.ev x w = v.val x)
    (TD : m.B →+ ℝ) (pl : LocalPL m TD (OnOpen.restrictEquations Ω e)) :
    ∃ T : (modelX).B →+ ℝ, DivisorPush N C hk hd hv hne m Y TD T := by
  let read := fun x : Ω => ((modelX).ev x.val).toAddMonoidHom
  have res : ∀ v : (modelX).B, ∃ w : m.B, ∀ z, m.ev z w = read z v :=
    fun v => forms (OnOpen.restrictForm hne N C v)
  obtain ⟨T,hT⟩ := push_divisor (OnOpen.restrictCover Ω cover)
    (OnOpen.restrictEquations Ω e) m TD pl hY read res
  exact ⟨T,divisor_test m hY read res,hT⟩

theorem qOmega_eq (hω : Tensor.Restriction k κ) (hY : IsCompact (Shrink.inside Ω Y))
    (g : Reference (OnOpen.restrictLine Ω L)) {K : Set Ω} (hK : IsCompact K)
    (hout : ∀ x ∉ K, g.curvature (OnOpen.restrictCover Ω cover) x = 0)
    (TD t : m.B →+ ℝ) (a : m.B)
    (he : ∀ x, m.ev x a = put (g.curvature (OnOpen.restrictCover Ω cover) x))
    (ha : m.D.d a = 0) (pl : ∀ v, IsCompact (m.rep.support v) →
      TD v - m.rep.functional (a * v) = t (m.D.ddc v))
    (T : (modelX).B →+ ℝ) (hp : DivisorPush N C hk hd hv hne m Y TD T)
    (h : Reference L) :
    qOmega N C hk hd hv cover T h = TD (a * m.Ω ^ (n-2)) / (n-2).factorial := by
  obtain ⟨w,hw,heq,ht⟩ := degree_test (OnOpen.restrictCover Ω cover) g m hY hK hout
    TD t a he ha pl (OnOpen.restrictReference Ω h)
  have coeff (x : Ω) : κ.toBackground.coeff x x = k.coeff x.val x.val := by
    rw [hω.metric x,(OnOpen.inclusion_germ Ω x).fderiv_eq,fderiv_id]
    rfl
  unfold qOmega
  congr 1
  refine (hp.action _ w hw ?_).trans ht
  intro x hx
  filter_upwards [heq x hx] with y hy
  rw [hy,map_mul,map_pow,ambientCurvature_eval,(modelX).kahler,id_eq,coeff,
    OnOpen.restrict_curvature]

end DivisorNeighborhoods.Trace
