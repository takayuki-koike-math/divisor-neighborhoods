module

public import Bridges.TraceCurrentV7

/-!
# Support of the divisor current in Theorem 1.1

Off the support of the divisor, the logarithm in the local
Poincaré–Lelong formula is pluriharmonic. Use a cutoff around the
support of the test form to transfer both derivatives to the logarithm.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Kahler Exterior Filter Set MeasureTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [T2Space X] [SigmaCompactSpace X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    {I : Type} {U : I → Set X} {Y K : Set X}
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
    (cover : ∀ x : X, ∃ i, x ∈ U i) (e : Equations Y L)

private theorem log_off_divisor {i : I} (hk : IsCompact K) (hi : K ⊆ U i)
    (hs : K ⊆ Yᶜ) (ho : IsOpen Yᶜ) :
    ∃ f, Regular (H n) (id : X → X) f ∧
      ∀ x ∈ K, f x = -Real.log (‖e.w i x‖ ^ 2) ∧ levi (H n) f x = 0 := by
  obtain ⟨χ,hχ,_,hsupp,h₁,_⟩ := Primitive.cutoff_inside (E := H n) hk
    ((L.isOpen i).inter ho) (subset_inter hi hs)
  let a := fun y => -Real.log (‖e.w i y‖ ^ 2)
  refine ⟨fun y => χ y * a y,?_,?_⟩
  · intro x
    by_cases hx : x ∈ U i ∩ Yᶜ
    · have hw := Patching.real_smooth ((e.hol i).contMDiffAt ((L.isOpen i).mem_nhds hx.1))
      have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) (e.w i x) := contDiffAt_id.norm_sq ℂ
      have hl : ContDiffAt ℝ ∞ Real.log (‖e.w i x‖ ^ 2) :=
        Real.contDiffAt_log.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr
          (mt (e.support i x hx.1).mpr hx.2)))
      exact Coordinates.smooth_pull ((hχ x).mul (hl.contMDiffAt.comp x
        (hn.contMDiffAt.comp x hw)).neg)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Coordinates.pull_eventually (H n) x
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hsupp x) hx))] with z hz
      exact (congrArg (fun t : ℝ => t * a ((chartAt (H n) x).symm z)) hz).trans (zero_mul _)
  · intro x hx
    have he : (fun y => χ y * a y) =ᶠ[𝓝 x] a := by
      filter_upwards [h₁ x hx] with y hy
      rw [hy,one_mul]
    refine ⟨he.self_of_nhds,?_⟩
    have hl : levi (H n) a x = levi (H n) (fun _ => -Real.log 1) x :=
      levi_log_mul (a := fun _ => 1) (b := fun z => ‖e.w i z‖ ^ 2) contMDiffAt_const
        zero_lt_one ((e.hol i).contMDiffAt ((L.isOpen i).mem_nhds (hi hx)))
        (mt (e.support i x (hi hx)).mpr (hs hx)) (Eventually.of_forall fun _ => (one_mul _).symm)
    refine (Connection.ddc_congr (Coordinates.pull_eventually (H n) x he)).trans (hl.trans ?_)
    apply ext₂
    intro v w
    change Connection.ddc (fun _ : H n => -Real.log 1) (chartAt (H n) x x) ![v,w] = 0
    rw [ddc_eval contDiffAt_const]
    simp

variable [MeasurableSpace X]
    {ν : Measure X}
    [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {J : Type} {c : J → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Background (H n) X} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    (m : Kahler.Model C (id : X → X) ν k b)
    (TD : m.B →+ ℝ) (pl : LocalPL m TD e)

omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
private theorem off_test {a : m.B} {x : X} (hx : x ∉ m.rep.support a) : m.ev x a = 0 := by
  rw [m.supp] at hx
  exact of_not_not fun h => hx (subset_closure h)

include pl in
private theorem divisor_vanish_local {i : I} (v : m.B) (hk : IsCompact (m.rep.support v))
    (hi : m.rep.support v ⊆ U i) (hs : m.rep.support v ⊆ Yᶜ) (ho : IsOpen Yᶜ) :
    TD v = 0 := by
  obtain ⟨f,hf,he⟩ := log_off_divisor e hk hi hs ho
  have heq : m.D.ddc (m.lift f) * v = 0 := by
    apply m.faithful
    intro x
    rw [map_mul,map_zero]
    by_cases hx : x ∈ m.rep.support v
    · rw [m.ddc hf,id_eq,(he x hx).2,map_zero,zero_mul]
    · rw [off_test m hx,mul_zero]
  let z := m.D.ddc v
  have hz : m.rep.support z ⊆ m.rep.support v := (m.rep.dsupp _).trans (m.rep.dcsupp _)
  have hp : IsCompact (m.rep.support (m.lift f * z)) :=
    hk.of_isClosed_subset (m.rep.closed _) ((m.rep.product _ _).trans hz)
  have ht : m.rep.functional (m.lift f * z) = -TD v := by
    rw [pl.formula i v hk hi,← integral_neg]
    refine (m.integral _ hp).trans (integral_congr_ae ?_)
    filter_upwards with x
    change m.coeff (m.lift f * z) x = -(_ * m.coeff z x)
    rw [m.lift_mul hf,id_eq]
    by_cases hx : x ∈ m.rep.support v
    · rw [(he x hx).1,neg_mul]
    · simp [Kahler.Model.coeff,off_test m (mt (@hz x) hx)]
  have h := (m.rep.integration.ibp (m.even hf) (β := v) hk).trans ht
  rw [heq,map_zero] at h
  exact neg_eq_zero.mp h.symm

include cover pl in
/-- The divisor current vanishes on every compact test form that vanishes
on a neighborhood of each point of the reduced support. -/
theorem divisor_vanish (v : m.B) (hk : IsCompact (m.rep.support v))
    (hs : ∀ x ∈ Y, ∀ᶠ y in 𝓝 x, m.ev y v = 0) : TD v = 0 := by
  have ho : IsOpen Yᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨i,hi⟩ := cover x
    have hw := ((e.hol i).contMDiffAt ((L.isOpen i).mem_nhds hi)).continuousAt
    filter_upwards [(L.isOpen i).eventually_mem hi,
      hw.eventually_ne (mt (e.support i x hi).mpr hx)] with y hy hn
    exact mt (e.support i y hy).mp hn
  have hsub : m.rep.support v ⊆ Yᶜ := by
    rw [m.supp]
    intro x hx hy
    obtain ⟨y,he,hn⟩ := mem_closure_iff_nhds.mp hx _ (hs x hy)
    exact hn he
  obtain ⟨χ,hχ,_,hsupp,h₁,_⟩ := Primitive.cutoff_inside (E := H n) hk ho hsub
  have hr : Regular (H n) (id : X → X) χ := fun x => Coordinates.smooth_pull (hχ x)
  have heq : m.lift χ * v = v := by
    apply m.faithful
    intro x
    rw [map_mul]
    by_cases hx : x ∈ m.rep.support v
    · rw [m.value hr,id_eq,(h₁ x hx).self_of_nhds,put_scalar,Complex.ofReal_one,map_one]
      exact _root_.one_mul (m.ev x v)
    · rw [off_test m hx,mul_zero]
  obtain ⟨s,a,ha,h⟩ := localize_test cover m L.isOpen v hk
  rw [← heq,← ha,Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hd := m.rep.product (m.lift χ) (a i)
  refine divisor_vanish_local e m TD pl _ ((h i).1.of_isClosed_subset (m.rep.closed _) hd)
    (hd.trans (h i).2) ?_ ho
  rw [m.supp]
  apply Set.Subset.trans _ hsupp
  apply closure_mono
  intro x hx
  change χ x ≠ 0
  intro h₀
  apply hx
  rw [map_mul,m.value hr,id_eq,h₀,put_scalar,Complex.ofReal_zero,map_zero,zero_mul]

end DivisorNeighborhoods.Trace
