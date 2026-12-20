module

public import Bridges.TraceSurfacePairingV7
public import Bridges.TraceSurfaceTopV7

/-!
# Computing the number of §2 by a metric adapted on X

Its normalized curvature vanishes outside a compact subset of Ω.
We compare the integrals using the restriction of the Kähler volume.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Kahler Exterior Set MeasureTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 5600

local notation "Box" => ANNS.BoxFormStokes.Model

attribute [local instance] OnOpen.complexCharts OnOpen.complexStructure

variable {r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    [IsManifold 𝓘(ℂ,H 2) ∞ X] [T2Space X] [SigmaCompactSpace X]
    [ChartedSpace (Box r) X] [IsManifold 𝓘(ℝ,Box r) ∞ X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    (N : Kahler.Domain (H 2) c (id : X → X))
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)
    {k : Kahler.Background (H 2) X}
    (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin 2) = r+1) (hv : N.HasVolume C k μ)
    {Ω : TopologicalSpace.Opens X} (hne : Nonempty Ω) [SigmaCompactSpace Ω]
    {Y : Set X} {κ : Kahler.Form (H 2) Ω}
    (m : Kahler.Model (OnOpen.oriented hne C) (id : Ω → Ω) (μ.comap (Subtype.val : Ω → X)) κ.toBackground
      (LinearEquiv.refl ℂ (H 2)))
    {J : Type} {U : J → Set X} {L : DivisorNeighborhoods.Flat.LineCocycle (E := H 2) U}
    (cover : ∀ x : X, ∃ i, x ∈ U i)

local notation "modelX" => (N.model (b := LinearEquiv.refl ℂ (H 2)) C continuous_id hk hd hv)

/-- Both readings use the divided square of the same Kähler form. -/
theorem square_on_open (hω : Tensor.Restriction k κ) (v : m.B) (w : (modelX).B)
    (x : Ω) (α : Piece (H 2) 2) (he : m.ev x v = put α)
    (he' : (modelX).ev x.val w = put α) :
    m.coeff (v * v) x = (modelX).coeff (w * w) x.val := by
  have hc : κ.toBackground.coeff x x = k.coeff x.val x.val := by
    rw [hω.metric x,(OnOpen.inclusion_germ Ω x).fderiv_eq,fderiv_id]
    rfl
  have hn := (modelX).normal x.val
  rw [Fintype.card_fin,(modelX).kahler,id_eq] at hn
  have h := Surface.scalar_square m x α
  rw [hc] at h
  have hv' := congrArg ((modelX).top x.val) h
  rw [map_smul,hn,smul_eq_mul,mul_one] at hv'
  rw [Kahler.Model.coeff,Kahler.Model.coeff,map_mul (m.ev x),map_mul ((modelX).ev x.val),he,he',hv']

theorem qOmega_adapted (hω : Tensor.Restriction k κ)
    (g : Reference (OnOpen.restrictLine Ω L)) (TD t : m.B →+ ℝ) (a : m.B)
    (he : ∀ x, m.ev x a = put (g.curvature (OnOpen.restrictCover Ω cover) x))
    (ha : m.D.d a = 0) (pl : ∀ v, IsCompact (m.rep.support v) →
      TD v - m.rep.functional (a * v) = t (m.D.ddc v))
    (T : (modelX).B →+ ℝ) (hp : DivisorPush N C hk hd hv hne m Y TD T)
    (h : Reference L) {K : Set X} (hK : IsCompact K) (hi : K ⊆ Ω)
    (hout : ∀ x ∉ K, h.curvature cover x = 0) :
    let w := ambientCurvature N C hk hd hv cover h
    qOmega N C hk hd hv cover T h = (modelX).rep.functional (w * w) := by
  intro w
  have hh (x : X) : (modelX).ev x w = put (h.curvature cover x) := rfl
  have hz (x : X) (hx : x ∉ K) : (modelX).ev x w = 0 := by
    rw [hh,hout x hx,map_zero]
  have hc := (modelX).compact_of_vanish hK w hz
  obtain ⟨v,he',hvc,ht⟩ := pairing_second_metric m TD t a pl
    (OnOpen.restrictCover Ω cover) g (OnOpen.restrictReference Ω h)
    he ha (Shrink.compact hi hK)
    (fun y hy => (OnOpen.restrict_curvature Ω cover h y).trans (hout _ hy))
  have hval (y : Ω) : m.ev y v = put (h.curvature cover y.val) := by
    rw [he',OnOpen.restrict_curvature]
  have act := hp.action w v hvc (fun _ _ => Filter.Eventually.of_forall
    (fun y => (hval y).trans (hh _).symm))
  have eq : qOmega N C hk hd hv cover T h = T w := by
    simp only [qOmega,Nat.sub_self,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
    rfl
  rw [eq,act,ht,(modelX).integral _ ((modelX).rep.integration.mul_left w (b := w) hc)]
  change _ = ∫ y, (modelX).coeff (w * w) y ∂μ
  calc
    _ = ∫ y : Ω, (modelX).coeff (w * w) y.val ∂(μ.comap (Subtype.val : Ω → X)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun y =>
        square_on_open N C hk hd hv hne m hω v w y _ (hval y) (hh _))
    _ = _ := by
      trans ∫ y in (Ω : Set X), (modelX).coeff (w * w) y ∂μ
      · rw [← integral_subtype_comap Ω.isOpen.measurableSet]
        rfl
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [Kahler.Model.coeff,map_mul,hz y (fun h => hy (hi h)),zero_mul,map_zero,Complex.zero_re]

end DivisorNeighborhoods.Trace
