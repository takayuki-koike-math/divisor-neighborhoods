module

public import Bridges.GammaSuspensionV7
public import ANNS.ChapterI.FlowAffineCoordinate

/-!
# Local identification of the fibers in v7, Lemma 3.1

Construct the two lifts of the parameter directions in simultaneous charts
of the threefold and its divisor. Patch them using the same partition of
unity, then apply ANNS I.8.2 on both manifolds.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ANNS.ManifoldLocalFlows
open Kahler Exterior Coefficients Filter Set Bundle
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {A : Type} [TopologicalSpace A] [ChartedSpace (H 3) A] {Y : Set A}
    {P : A → ℂ} {b : ℂ}

/-- The lift projects to a constant vector on the annulus. Tangency is
expressed by a smooth field on the divisor related by the inclusion. -/
structure Lift [IsManifold 𝓘(ℝ,H 3) ∞ A] (Y : Set A) [ChartedSpace (H 2) Y]
    [IsManifold 𝓘(ℝ,H 2) ∞ Y] (P : A → ℂ) (b : ℂ) where
  v : (x : A) → TangentSpace 𝓘(ℝ,H 3) x
  smooth : ContMDiff 𝓘(ℝ,H 3) (𝓘(ℝ,H 3).prod 𝓘(ℝ,H 3)) ∞
      (fun x ↦ (⟨x,v x⟩ : TangentBundle 𝓘(ℝ,H 3) A))
  projects : ∀ x, mfderiv 𝓘(ℝ,H 3) 𝓘(ℝ,ℂ) P x (v x) = b
  w : (x : Y) → TangentSpace 𝓘(ℝ,H 2) x
  restricted : ContMDiff 𝓘(ℝ,H 2) (𝓘(ℝ,H 2).prod 𝓘(ℝ,H 2)) ∞
      (fun x ↦ (⟨x,w x⟩ : TangentBundle 𝓘(ℝ,H 2) Y))
  tangent : ∀ x, mfderiv 𝓘(ℝ,H 2) 𝓘(ℝ,H 3) (Subtype.val : Y → A) x (w x) = v x

/-- Local lifts in adapted coordinates. On the divisor the local fields
are related by the differential of the inclusion. -/
def LocalLifts [IsManifold 𝓘(ℝ,H 3) ∞ A] (Y : Set A) [ChartedSpace (H 2) Y]
    [IsManifold 𝓘(ℝ,H 2) ∞ Y] (P : A → ℂ) (b : ℂ) : Prop :=
  ∀ a : A, ∃ U : Set A, IsOpen U ∧ a ∈ U ∧
    ∃ (v : (x : A) → TangentSpace 𝓘(ℝ,H 3) x) (w : (x : Y) → TangentSpace 𝓘(ℝ,H 2) x),
      ContMDiffOn 𝓘(ℝ,H 3) (𝓘(ℝ,H 3).prod 𝓘(ℝ,H 3)) ∞
        (fun x ↦ (⟨x,v x⟩ : TangentBundle 𝓘(ℝ,H 3) A)) U ∧
      (∀ x ∈ U, mfderiv 𝓘(ℝ,H 3) 𝓘(ℝ,ℂ) P x (v x) = b) ∧
      ContMDiffOn 𝓘(ℝ,H 2) (𝓘(ℝ,H 2).prod 𝓘(ℝ,H 2)) ∞
        (fun x ↦ (⟨x,w x⟩ : TangentBundle 𝓘(ℝ,H 2) Y)) (Subtype.val ⁻¹' U) ∧
      ∀ x : Y, (x : A) ∈ U →
        mfderiv 𝓘(ℝ,H 2) 𝓘(ℝ,H 3) (Subtype.val : Y → A) x (w x) = v x

/-- Use identical weights on the threefold and the divisor, so tangency
and the prescribed derivative under the projection survive patching. -/
theorem LocalLifts.glue [IsManifold 𝓘(ℝ,H 3) ∞ A] [T2Space A] [SigmaCompactSpace A]
    [ChartedSpace (H 2) Y] [IsManifold 𝓘(ℝ,H 2) ∞ Y] (h : LocalLifts Y P b)
    (hi : ContMDiff 𝓘(ℝ,H 2) 𝓘(ℝ,H 3) ∞ (Subtype.val : Y → A)) :
    Nonempty (Lift Y P b) := by
  choose U ho hu v w hv hp hw ht using h
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,H 3) isClosed_univ U
    ho (fun a _ => mem_iUnion.mpr ⟨a,hu a⟩)
  let V (j : A) (a : A) := ρ j a • v j a
  let W (j : A) (x : Y) := ρ j x • w j x
  have hf : LocallyFinite (fun j => {a : A | V j a ≠ 0}) :=
    ρ.locallyFinite.subset (fun _ _ h' => left_ne_zero_of_smul h')
  have hg : LocallyFinite (fun j => {x : Y | W j x ≠ 0}) := by
    intro x
    obtain ⟨s,hs,hs'⟩ := ρ.locallyFinite x.val
    refine ⟨Subtype.val ⁻¹' s,hi.continuous.continuousAt.preimage_mem_nhds hs,hs'.subset ?_⟩
    rintro j ⟨y,hy,hy'⟩
    exact ⟨y,left_ne_zero_of_smul hy,hy'⟩
  refine ⟨fun a => ∑ᶠ j, V j a,?_,?_,fun x => ∑ᶠ j, W j x,?_,?_⟩
  · apply ContMDiff.finsum_section_of_locallyFinite (t := V) hf
    intro j
    exact ContMDiffOn.smul_section_of_tsupport (ρ j).contMDiff.contMDiffOn (ho j) (hρ j) (hv j)
  · intro a
    rw [map_finsum _ (hf.point_finite a)]
    calc
      _ = ∑ᶠ j, ρ j a • b := by
        apply finsum_congr
        intro j
        unfold V
        rw [map_smul]
        by_cases hh : ρ j a = 0
        · simp [hh]
        rw [hp j a (hρ j (subset_tsupport _ hh))]
      _ = b := by rw [← finsum_smul,ρ.sum_eq_one (mem_univ a),one_smul]
  · apply ContMDiff.finsum_section_of_locallyFinite (t := W) hg
    intro j
    exact ContMDiffOn.smul_section_of_tsupport ((ρ j).contMDiff.comp hi).contMDiffOn
      ((ho j).preimage hi.continuous) ((tsupport_comp_subset_preimage _ hi.continuous).trans
        (preimage_mono (hρ j))) (hw j)
  · intro x
    rw [map_finsum _ (hg.point_finite x)]
    apply finsum_congr
    intro j
    unfold W V
    rw [map_smul]
    by_cases hh : ρ j x = 0
    · simp [hh]
    rw [ht j x (hρ j (subset_tsupport _ hh))]

section Coordinates

/-- Vary the base coordinate, keeping the two fiber coordinates (or the
single fiber coordinate on the divisor) fixed. -/
private def shift {N : Type} (p : ℂ × N) (b : ℂ) (t : ℝ) := (p.1 + t • b,p.2)

private theorem shift_zero {N : Type} (p : ℂ × N) (b : ℂ) : shift p b 0 = p := by
  simp [shift]

private theorem shift_deriv {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (p : ℂ × N) (b : ℂ) : HasDerivAt (shift p b) (b,0) 0 := by
  have h : HasDerivAt (fun t : ℝ => p.1 + t • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add p.1
  exact h.prodMk (hasDerivAt_const _ _)

/-- Take the differential of an inverse chart in the parameter direction.
This is used on both the ambient manifold and the divisor. -/
private theorem coordinateField {N E X : Type}
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    (c : OpenPartialHomeomorph X (ℂ × N)) (b : ℂ)
    (hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ × N) ∞ c c.source)
    (hc' : ContMDiffOn 𝓘(ℝ,ℂ × N) 𝓘(ℝ,E) ∞ c.symm c.target) :
    ∃ v : (x : X) → TangentSpace 𝓘(ℝ,E) x,
      ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
        (fun x ↦ (⟨x,v x⟩ : TangentBundle 𝓘(ℝ,E) X)) c.source ∧
      ∀ x ∈ c.source, MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (c.symm ∘ shift (c x) b) 0 ∧
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (c.symm ∘ shift (c x) b) 0 (1 : ℝ) = v x := by
  let v := fun x => mfderiv 𝓘(ℝ,ℂ × N) 𝓘(ℝ,E) c.symm (c x) (b,0)
  have hs (x) (hx : x ∈ c.source) := hc'.contMDiffAt
    (c.open_target.mem_nhds (c.map_source hx))
  refine ⟨v,?_,?_⟩
  · intro x hx
    let l (u : X) : TangentBundle 𝓘(ℝ,ℂ × N) (ℂ × N) := ⟨c u,(b,0)⟩
    let g : X → ModelProd (ℂ × N) (ℂ × N) := fun u => (c u,(b,0))
    have hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ × N).tangent ∞ g x := by
      have h := (hc.contMDiffAt (c.open_source.mem_nhds hx)).prodMk_space
        (contMDiffAt_const (c := (b,(0 : N))))
      rw [contMDiffAt_iff] at h ⊢
      exact ⟨h.1,h.2⟩
    have hl : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ × N).tangent ∞ l x := by
      have h := (contMDiff_tangentBundleModelSpaceHomeomorph_symm
        (I := 𝓘(ℝ,ℂ × N)) (n := ∞)).contMDiffAt.comp x hg
      exact h
    have hd := (hs x hx).contMDiffAt_tangentMap (X := l x) (m := ∞) (by simp)
    apply ContMDiffAt.contMDiffWithinAt
    apply (hd.comp x hl).congr_of_eventuallyEq
    filter_upwards [c.open_source.eventually_mem hx] with u hu
    change (⟨u,v u⟩ : TangentBundle 𝓘(ℝ,E) X) = ⟨c.symm (c u),v u⟩
    rw [c.left_inv hu]
  · intro x hx
    have hd := (shift_deriv (c x) b).hasFDerivAt.hasMFDerivAt
    have hf := (hs x hx).mdifferentiableAt (by simp)
    refine ⟨hf.comp_of_eq 0 hd.mdifferentiableAt (shift_zero _ _),?_⟩
    rw [mfderiv_comp_apply_of_eq _ hf hd.mdifferentiableAt (shift_zero _ _),hd.mfderiv]
    change mfderiv 𝓘(ℝ,ℂ × N) 𝓘(ℝ,E) c.symm (c x) ((1 : ℝ) • (b,0)) = _
    rw [one_smul]

/-- Simultaneous submersion charts for the projection and its restriction
to the divisor. The first coordinate is the parameter and the normal
coordinate vanishes on the divisor. -/
def AdaptedCharts (Y : Set A) [ChartedSpace (H 2) Y] (P : A → ℂ) : Prop :=
  ∀ a : A, ∃ c : OpenPartialHomeomorph A (ℂ × H 2), a ∈ c.source ∧
    ContMDiffOn 𝓘(ℝ,H 3) 𝓘(ℝ,ℂ × H 2) ∞ c c.source ∧
    ContMDiffOn 𝓘(ℝ,ℂ × H 2) 𝓘(ℝ,H 3) ∞ c.symm c.target ∧
    (∀ x ∈ c.source, P x = (c x).1) ∧
    ∃ d : OpenPartialHomeomorph Y (ℂ × ℂ),
      d.source = Subtype.val ⁻¹' c.source ∧
      ContMDiffOn 𝓘(ℝ,H 2) 𝓘(ℝ,ℂ × ℂ) ∞ d d.source ∧
      ContMDiffOn 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,H 2) ∞ d.symm d.target ∧
      ∀ y ∈ d.source, c y = ((d y).1,![(d y).2,0])

theorem AdaptedCharts.projection [ChartedSpace (H 2) Y]
    (h : AdaptedCharts Y P) : ContMDiff 𝓘(ℝ,H 3) 𝓘(ℝ,ℂ) ∞ P := by
  intro a
  obtain ⟨c,ha,hc,_,hp,_⟩ := h a
  exact (contDiff_fst.contMDiff.contMDiffAt.comp a
    (hc.contMDiffAt (c.open_source.mem_nhds ha))).congr_of_eventuallyEq
      ((c.open_source.eventually_mem ha).mono hp)

theorem AdaptedCharts.inclusion [ChartedSpace (H 2) Y]
    (h : AdaptedCharts Y P) :
    ContMDiff 𝓘(ℝ,H 2) 𝓘(ℝ,H 3) ∞ (Subtype.val : Y → A) := by
  intro y
  obtain ⟨c,hy,_,hc,_,d,hs,hd,_,he⟩ := h y
  have hy' : y ∈ d.source := by rw [hs]; exact hy
  let j : ℂ × ℂ → ℂ × H 2 := fun p => (p.1,![p.2,0])
  have hj : ContDiff ℝ ∞ j := by
    apply contDiff_fst.prodMk
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_snd
    · exact contDiff_const
  have hf := hj.contMDiff.contMDiffAt.comp y (hd.contMDiffAt (d.open_source.mem_nhds hy'))
  apply ((hc.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))).comp_of_eq hf
    (he y hy').symm).congr_of_eventuallyEq
  filter_upwards [d.open_source.eventually_mem hy'] with x hx
  change (x : A) = c.symm ((d x).1,![(d x).2,0])
  rw [← he x hx,c.left_inv (by rw [hs] at hx; exact hx)]

/-- Differentiating the inverse charts in the parameter coordinate
gives compatible local lifts, also at points of the divisor. -/
theorem AdaptedCharts.localLifts [IsManifold 𝓘(ℝ,H 3) ∞ A]
    [ChartedSpace (H 2) Y] [IsManifold 𝓘(ℝ,H 2) ∞ Y]
    (h : AdaptedCharts Y P) (b : ℂ) : LocalLifts Y P b := by
  have hi := h.inclusion
  have hP := h.projection
  intro a
  obtain ⟨c,ha,hc,hc',hp,d,hs,hd,hd',he⟩ := h a
  obtain ⟨v,hv,hv'⟩ := coordinateField c b hc hc'
  obtain ⟨w,hw,hw'⟩ := coordinateField d b hd hd'
  refine ⟨c.source,c.open_source,ha,v,w,hv,?_,by rw [← hs]; exact hw,?_⟩
  · intro x hx
    obtain ⟨hγ,hv₀⟩ := hv' x hx
    have hm : ∀ᶠ t in 𝓝 (0 : ℝ), shift (c x) b t ∈ c.target :=
      (shift_deriv (c x) b).continuousAt.eventually
        (c.open_target.eventually_mem (by rw [shift_zero]; exact c.map_source hx))
    have heq : P ∘ (c.symm ∘ shift (c x) b) =ᶠ[𝓝 (0 : ℝ)] fun t => (c x).1 + t • b := by
      filter_upwards [hm] with t ht
      change P (c.symm (shift (c x) b t)) = _
      rw [hp _ (c.map_target ht),c.right_inv ht]
      rfl
    have hh : HasDerivAt (fun t : ℝ => (c x).1 + t • b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add (c x).1
    have h₀ : (c.symm ∘ shift (c x) b) 0 = x := by
      rw [Function.comp_apply,shift_zero,c.left_inv hx]
    rw [← hv₀,← mfderiv_comp_apply_of_eq _ (hP.mdifferentiable (by simp) x) hγ h₀,
      heq.mfderiv_eq,hh.hasFDerivAt.hasMFDerivAt.mfderiv]
    change (1 : ℝ) • b = b
    rw [one_smul]
  · intro y hy
    have hy' : y ∈ d.source := by rw [hs]; exact hy
    obtain ⟨hγ,hw₀⟩ := hw' y hy'
    have hm : ∀ᶠ t in 𝓝 (0 : ℝ), shift (d y) b t ∈ d.target :=
      (shift_deriv (d y) b).continuousAt.eventually
        (d.open_target.eventually_mem (by rw [shift_zero]; exact d.map_source hy'))
    have heq : (Subtype.val : Y → A) ∘ (d.symm ∘ shift (d y) b) =ᶠ[𝓝 (0 : ℝ)]
        c.symm ∘ shift (c y) b := by
      filter_upwards [hm] with t ht
      let u := d.symm (shift (d y) b t)
      have hu : u ∈ d.source := d.map_target ht
      have hu' : (u : A) ∈ c.source := by rw [hs] at hu; exact hu
      have hd₁ : d u = shift (d y) b t := d.right_inv ht
      have hh : c u = shift (c y) b t := by rw [he u hu,hd₁,he y hy']; rfl
      change (u : A) = c.symm (shift (c y) b t)
      rw [← hh,c.left_inv hu']
    have h₀ : (d.symm ∘ shift (d y) b) 0 = y := by
      rw [Function.comp_apply,shift_zero,d.left_inv hy']
    rw [← hw₀,← mfderiv_comp_apply_of_eq _ (hi.mdifferentiable (by simp) y) hγ h₀,
      heq.mfderiv_eq]
    exact (hv' _ hy).2

end Coordinates

section Lifts
variable [IsManifold 𝓘(ℝ,H 3) ∞ A] [T2Space A] [ChartedSpace (H 2) Y]
    [IsManifold 𝓘(ℝ,H 2) ∞ Y]
    (L : Lift Y P b) {D : Set (ℝ × A)} {φ : ℝ × A → A} (h : IsFlow L.v D φ)
include h

omit [T2Space A] in
/-- ANNS I.8.8 with the two real components of the annulus kept together. -/
private theorem Lift.base (hP : ContMDiff 𝓘(ℝ,H 3) 𝓘(ℝ,ℂ) ∞ P)
    {t : ℝ} {x : A} (ht : (t,x) ∈ D) : P (φ (t,x)) = P x + t • b := by
  let S := {u | (u,x) ∈ D}
  have ho : IsOpen S := h.open_domain.preimage (continuous_id.prodMk continuous_const)
  have hd (u : ℝ) (hu : u ∈ S) : HasDerivAt (fun r => P (φ (r,x))) b u := by
    have hγ := ((h.integral x).isMIntegralCurveAt (ho.mem_nhds hu)).hasMFDerivAt
    have hf := (hP.mdifferentiable (by simp) (φ (u,x))).hasMFDerivAt
    convert! (hf.comp u hγ).hasFDerivAt.hasDerivAt using 1
    change b = mfderiv 𝓘(ℝ,H 3) 𝓘(ℝ,ℂ) P (φ (u,x)) ((1 : ℝ) • L.v (φ (u,x)))
    rw [one_smul,L.projects]
  have ha (u : ℝ) : HasDerivAt (fun r ↦ P x + r • b) b u := by
    simpa using ((hasDerivAt_id u).smul_const b).const_add (P x)
  exact ho.eqOn_of_deriv_eq (h.connected_times x).isPreconnected
    (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u _ ↦ (ha u).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hd u hu).deriv.trans (ha u).deriv.symm)
    (h.zero_mem x) (by simp [h.initial x]) ht

/-- Uniqueness compares the restricted and ambient flows on their common
time interval. The comparison is uniform near each point of the divisor. -/
private theorem Lift.preserves
    (hi : ContMDiff 𝓘(ℝ,H 2) 𝓘(ℝ,H 3) ∞ (Subtype.val : Y → A))
    {x : A} (hx : x ∈ Y) :
    ∀ᶠ p : ℝ × A in 𝓝 (0,x), p.2 ∈ Y → φ p ∈ Y := by
  obtain ⟨G,ψ,k⟩ := ANNS.ChapterI.proposition_8_2 L.w L.restricted
  let j := Prod.map (id : ℝ → ℝ) (Subtype.val : Y → A)
  have hj : Topology.IsInducing j :=
    Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
  let a : Y := ⟨x,hx⟩
  have hn : ∀ᶠ p : ℝ × Y in 𝓝 (0,a), p ∈ G := k.open_domain.eventually_mem (k.zero_mem a)
  rw [hj.nhds_eq_comap,eventually_comap] at hn
  change ∀ᶠ p : ℝ × A in 𝓝 (0,x), ∀ q, j q = p → q ∈ G at hn
  filter_upwards [hn,h.open_domain.eventually_mem (h.zero_mem x)] with p hp hd hy
  let y : Y := ⟨p.2,hy⟩
  let S := {u | (u,p.2) ∈ D}
  let R := {u | (u,y) ∈ G}
  have ho : IsOpen S := h.open_domain.preimage (continuous_id.prodMk continuous_const)
  have hr : IsOpen R := k.open_domain.preimage (continuous_id.prodMk continuous_const)
  have hc : IsPreconnected (S ∩ R) :=
    ((h.connected_times p.2).isPreconnected.ordConnected.inter
      (k.connected_times y).isPreconnected.ordConnected).isPreconnected
  have hγ : IsMIntegralCurveOn (fun u => (ψ (u,y) : A)) L.v R := by
    apply IsMIntegralCurveAt.isMIntegralCurveOn
    intro t ht
    filter_upwards [hr.eventually_mem ht] with u hu
    have hd' := ((k.integral y).isMIntegralCurveAt (hr.mem_nhds hu)).hasMFDerivAt
    have hf := (hi.mdifferentiable (by simp) (ψ (u,y))).hasMFDerivAt
    convert! hf.comp u hd' using 1
    apply ContinuousLinearMap.ext
    intro r
    change r • L.v (ψ (u,y)) = mfderiv 𝓘(ℝ,H 2) 𝓘(ℝ,H 3) (Subtype.val : Y → A)
      (ψ (u,y)) (r • L.w (ψ (u,y)))
    rw [map_smul,L.tangent]
  have he := integral_eqOn L.smooth (ho.inter hr) hc
    ((h.integral p.2).mono inter_subset_left) (hγ.mono inter_subset_right)
    ⟨h.zero_mem _,k.zero_mem _⟩ (by rw [h.initial,k.initial])
  have he' : φ p = (ψ (p.1,y) : A) := he (show p.1 ∈ S ∩ R from ⟨hd,hp (p.1,y) rfl⟩)
  exact he'.symm ▸ (ψ (p.1,y)).property

end Lifts

/-- The flow for one of the two coordinate directions in Lemma 3.1. -/
private structure Step (Y : Set A) (P : A → ℂ) (b : ℂ) where
  e : ℝ → OpenPartialHomeomorph A A
  zero : e 0 = OpenPartialHomeomorph.refl A
  base : ∀ t a, a ∈ (e t).source → P (e t a) = P a + t • b
  defined : ∀ a, ∀ᶠ p : ℝ × A in 𝓝 (0,a), p.2 ∈ (e p.1).source
  cont : ∀ a, ContinuousAt (fun p : ℝ × A => e p.1 p.2) (0,a)
  back : ∀ (x : A) (f : A → ℝ) (g : A → A),
    f x = 0 → (∀ᶠ a in 𝓝 x, ContMDiffAt 𝓘(ℝ,H 3) 𝓘(ℝ,ℝ) ∞ f a) →
    (∀ᶠ a in 𝓝 x, ContMDiffAt 𝓘(ℝ,H 3) 𝓘(ℝ,H 3) ∞ g a) →
    ∀ᶠ u in 𝓝 x, ContMDiffAt 𝓘(ℝ,H 3) 𝓘(ℝ,H 3) ∞ (fun a => (e (f a)).symm (g a)) u
  divisor : ∀ a ∈ Y, ∀ᶠ p : ℝ × A in 𝓝 (0,a), p.2 ∈ Y ↔ e p.1 p.2 ∈ Y

private theorem Lift.step [IsManifold 𝓘(ℝ,H 3) ∞ A] [T2Space A] [ChartedSpace (H 2) Y]
    [IsManifold 𝓘(ℝ,H 2) ∞ Y] (L : Lift Y P b)
    (hi : ContMDiff 𝓘(ℝ,H 2) 𝓘(ℝ,H 3) ∞ (Subtype.val : Y → A))
    (hP : ContMDiff 𝓘(ℝ,H 3) 𝓘(ℝ,ℂ) ∞ P) : Nonempty (Step Y P b) := by
  obtain ⟨D,φ,h⟩ := ANNS.ChapterI.proposition_8_2 L.v L.smooth
  let S := fun t => {a | (t,a) ∈ D}
  let R := fun t => {a | (t,a) ∈ D ∧ (-t,φ (t,a)) ∈ D}
  have hs (t) : IsOpen (S t) := h.open_domain.preimage (continuous_const.prodMk continuous_id)
  have hc (t) : ContinuousOn (fun a => φ (t,a)) (S t) :=
    h.smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ha => ha)
  have hr (t) : IsOpen (R t) := (hc t).isOpen_inter_preimage (hs t) (hs (-t))
  have hinv (t a) (ha : a ∈ R t) : φ (-t,φ (t,a)) = a := by
    rw [h.add _ _ _ ha.1 (by rw [neg_add_cancel]; exact h.zero_mem a) ha.2,
      neg_add_cancel,h.initial]
  have hmap (t a) (ha : a ∈ R t) : φ (t,a) ∈ R (-t) := by
    refine ⟨ha.2,?_⟩
    rw [neg_neg,hinv t a ha]
    exact ha.1
  let e (t : ℝ) : OpenPartialHomeomorph A A :=
    { toFun := fun a => φ (t,a)
      invFun := fun a => φ (-t,a)
      source := R t
      target := R (-t)
      map_source' := hmap t
      map_target' := by simpa only [neg_neg] using hmap (-t)
      left_inv' := hinv t
      right_inv' := by simpa only [neg_neg] using hinv (-t)
      open_source := hr t
      open_target := hr (-t)
      continuousOn_toFun := (hc t).mono (fun _ ha => ha.1)
      continuousOn_invFun := (hc (-t)).mono (fun _ ha => ha.1) }
  have hφ (a : A) := h.smooth.contMDiffAt (h.open_domain.mem_nhds (h.zero_mem a))
  have ht (a : A) : Tendsto (fun p : ℝ × A => (-p.1,φ p)) (𝓝 (0,a)) (𝓝 (0,a)) := by
    simpa only [Pi.neg_apply,neg_zero,h.initial] using
      continuousAt_fst.neg.prodMk_nhds (hφ a).continuousAt
  have hd (a : A) : ∀ᶠ p : ℝ × A in 𝓝 (0,a), p.2 ∈ R p.1 :=
    (h.open_domain.eventually_mem (h.zero_mem a)).and
      ((ht a).eventually (h.open_domain.eventually_mem (h.zero_mem a)))
  refine ⟨e,?_,fun _ _ ha => L.base h hP ha.1,hd,fun a => (hφ a).continuousAt,?_,?_⟩
  · apply OpenPartialHomeomorph.ext
    · exact h.initial
    · change ∀ a, φ (-0,a) = a
      rw [neg_zero]
      exact h.initial
    · exact eq_univ_of_forall fun a => (hd a).self_of_nhds
  · intro x f g hfx hf hg
    have hv : ContinuousAt (fun a => (-f a,g a)) x :=
      hf.self_of_nhds.neg.continuousAt.prodMk_nhds hg.self_of_nhds.continuousAt
    have hw : (-f x,g x) ∈ D := by rw [hfx,neg_zero]; exact h.zero_mem _
    filter_upwards [hv.eventually (h.open_domain.eventually_mem hw),hf,hg] with u hu hfu hgu
    exact (h.smooth.contMDiffAt (h.open_domain.mem_nhds hu)).comp u (hfu.neg.prodMk hgu)
  · intro a ha
    have hp := L.preserves h hi ha
    filter_upwards [hp,(ht a).eventually hp,hd a] with p hu hv hw
    exact ⟨hu,fun hy => hinv p.1 p.2 hw ▸ hv hy⟩

private structure Translation (Y : Set A) (P : A → ℂ) where
  e : ℂ → OpenPartialHomeomorph A A
  zero : e 0 = OpenPartialHomeomorph.refl A
  base : ∀ t a, a ∈ (e t).source → P (e t a) = P a + t
  defined : ∀ a, ∀ᶠ p : ℂ × A in 𝓝 (0,a), p.2 ∈ (e p.1).source
  cont : ∀ a, Tendsto (fun p : ℂ × A => e p.1 p.2) (𝓝 (0,a)) (𝓝 a)
  back : ∀ x, ∀ᶠ u in 𝓝 x, ContMDiffAt 𝓘(ℝ,H 3) 𝓘(ℝ,H 3) ∞
      (fun a => (e (P a - P x)).symm a) u
  divisor : ∀ a ∈ Y, ∀ᶠ p : ℂ × A in 𝓝 (0,a), p.2 ∈ Y ↔ e p.1 p.2 ∈ Y

/-- Follow the two coordinate fields in succession. The reverse map
uses both times as functions of the point in the threefold. -/
private def Step.combine (r : Step Y P 1) (i : Step Y P Complex.I)
    (hP : ContMDiff 𝓘(ℝ,H 3) 𝓘(ℝ,ℂ) ∞ P) : Translation Y P := by
  have hr (a : A) : Tendsto (fun p : ℂ × A => (p.1.re,p.2)) (𝓝 (0,a)) (𝓝 (0,a)) :=
    (Complex.continuous_re.continuousAt.comp continuousAt_fst).prodMk_nhds continuousAt_snd
  have hi (a : A) : Tendsto (fun p : ℂ × A => (p.1.im,r.e p.1.re p.2))
      (𝓝 (0,a)) (𝓝 (0,a)) := by
    have hh : Tendsto (fun p : ℝ × A => r.e p.1 p.2) (𝓝 (0,a)) (𝓝 a) := by
      simpa only [r.zero,OpenPartialHomeomorph.refl_apply,id_eq] using (r.cont a).tendsto
    exact (Complex.continuous_im.continuousAt.comp continuousAt_fst).prodMk_nhds (hh.comp (hr a))
  refine ⟨fun t => (r.e t.re).trans (i.e t.im),?_,?_,?_,?_,?_,?_⟩
  · simp [r.zero,i.zero]
  · intro t a ha
    change P (i.e t.im (r.e t.re a)) = _
    rw [i.base t.im (r.e t.re a) ha.2,r.base t.re a ha.1,Complex.real_smul,Complex.real_smul,
      mul_one,add_assoc,Complex.re_add_im]
  · intro a
    exact ((hr a).eventually (r.defined a)).and ((hi a).eventually (i.defined a))
  · intro a
    have hh : Tendsto (fun p : ℝ × A => i.e p.1 p.2) (𝓝 (0,a)) (𝓝 a) := by
      simpa only [i.zero,OpenPartialHomeomorph.refl_apply,id_eq] using (i.cont a).tendsto
    exact hh.comp (hi a)
  · intro x
    have hd : ContMDiff 𝓘(ℝ,H 3) 𝓘(ℝ,ℂ) ∞ (fun a => P a - P x) :=
      hP.sub contMDiff_const
    have hre := (Complex.reCLM.contDiff.contMDiff.comp hd)
    have him := (Complex.imCLM.contDiff.contMDiff.comp hd)
    exact r.back x _ _ (by simp) (Eventually.of_forall hre)
      (i.back x _ id (by simp) (Eventually.of_forall him) (Eventually.of_forall contMDiff_id))
  · intro a ha
    filter_upwards [(hr a).eventually (r.divisor a ha),(hi a).eventually (i.divisor a ha)]
      with p hp hq
    exact hp.trans hq

variable {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    [∀ z, ChartedSpace (H 2) (F z)] {K : Type} [TopologicalSpace K]
    {T : FamilyTube F K}

namespace TubeMap

/-- Fiber charts of the submersion in v7, Section 3. Each open tube
is cut out on its fiber by the same open set in the threefold. -/
structure FiberAtlas (M : TubeMap T Y) (P : A → ℂ) where
  tube : Set A
  isOpen : IsOpen tube
  image : ∀ z, range (M.total z) = tube ∩ P ⁻¹' {(z : ℂ)}
  chart : ∀ z (x : F z), ∃ c : OpenPartialHomeomorph A (ℂ × H 2),
    M.total z x ∈ c.source ∧ ContMDiffOn 𝓘(ℝ,H 3) 𝓘(ℝ,ℂ × H 2) ∞ c c.source ∧
    ContMDiffOn 𝓘(ℝ,ℂ × H 2) 𝓘(ℝ,H 3) ∞ c.symm c.target ∧
    ∀ y (u : F y), M.total y u ∈ c.source →
      ∃ d : OpenPartialHomeomorph (F y) (H 2),
        d ∈ IsManifold.maximalAtlas 𝓘(ℂ,H 2) ⊤ (F y) ∧ u ∈ d.source ∧
        ∀ᶠ v in 𝓝 u, c (M.total y v) = ((y : ℂ),d v)

namespace FiberAtlas

variable {M : TubeMap T Y} (B : M.FiberAtlas P)

theorem submersionCharts (B : M.FiberAtlas P) : M.SubmersionCharts := by
  intro z x
  obtain ⟨c,hs,_,hc,hd⟩ := B.chart z x
  exact ⟨c,hs,hc,hd⟩

omit [ChartedSpace (H 3) A] [∀ z, ChartedSpace (H 2) (F z)] in
private theorem emb (M : TubeMap T Y) (z : Circle) : Topology.IsEmbedding (M.total z) :=
  M.embedding.comp (T.embedding z)

include B

private theorem proj (z) (x : F z) : M.total z x ∈ B.tube ∧ P (M.total z x) = z :=
  (B.image z).subset (mem_range_self x)

/-- Smooth extraction of a point of the reference fiber in the local chart. -/
private theorem slice [∀ z, IsManifold 𝓘(ℂ,H 2) ⊤ (F z)] (z) (x : F z) :
    ∃ r : A → F z, (∀ᶠ a in 𝓝 (M.total z x), ContMDiffAt 𝓘(ℝ,H 3) 𝓘(ℝ,H 2) ∞ r a) ∧
      ∀ᶠ v in 𝓝 x, r (M.total z v) = v := by
  obtain ⟨c,hs,hc,_,hd⟩ := B.chart z x
  obtain ⟨d,hmax,hu,he⟩ := hd z x hs
  refine ⟨fun a => d.symm (c a).2,?_,?_⟩
  · have ht : (c (M.total z x)).2 ∈ d.target := by
      rw [he.self_of_nhds]
      exact d.map_source hu
    filter_upwards [c.open_source.eventually_mem hs,
      (c.continuousAt hs).snd.eventually (d.open_target.eventually_mem ht)] with a ha hb
    have hd' := (contMDiffAt_symm_of_mem_maximalAtlas hmax hb).of_le
      (show (∞ : ℕ∞ω) ≤ ⊤ from le_top)
    have hr : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,H 2) ∞ d.symm (c a).2 := by
      rw [contMDiffAt_iff] at hd' ⊢
      exact ⟨hd'.1, hd'.2.restrict_scalars ℝ⟩
    exact hr.comp a (contDiff_snd.contMDiff.contMDiffAt.comp a
      (hc.contMDiffAt (c.open_source.mem_nhds ha)))
  · filter_upwards [d.open_source.eventually_mem hu,he] with v hv hv'
    rw [hv']
    exact d.left_inv hv

/-- Restrict the ambient motion, retaining the source on which both
endpoints lie in the open tubes. -/
private theorem restrict [∀ z, Nonempty (F z)] (E : Translation Y P) (z y : Circle) :
    let e := E.e ((y : ℂ) - z)
    ∃ f : OpenPartialHomeomorph (F z) (F y),
      (∀ x, x ∈ f.source ↔ M.total z x ∈ e.source ∧ e (M.total z x) ∈ B.tube) ∧
      (∀ x ∈ f.source, M.total y (f x) = e (M.total z x)) ∧
      (∀ u ∈ f.target, M.total z (f.symm u) = e.symm (M.total y u)) ∧
      (∀ x, f x = Function.invFun (M.total y) (e (M.total z x))) ∧
      (∀ u, f.symm u = Function.invFun (M.total z) (e.symm (M.total y u))) := by
  intro e
  let S := M.total z ⁻¹' (e.source ∩ e ⁻¹' B.tube)
  let R := M.total y ⁻¹' (e.target ∩ e.symm ⁻¹' B.tube)
  let f := fun x => Function.invFun (M.total y) (e (M.total z x))
  let g := fun u => Function.invFun (M.total z) (e.symm (M.total y u))
  have hf (x) (hx : x ∈ S) : M.total y (f x) = e (M.total z x) := by
    apply Function.invFun_eq
    apply (B.image y).symm.subset
    refine ⟨hx.2,?_⟩
    change P (E.e _ (M.total z x)) = y
    rw [E.base _ _ hx.1,(B.proj z x).2]
    abel
  have hg (u) (hu : u ∈ R) : M.total z (g u) = e.symm (M.total y u) := by
    apply Function.invFun_eq
    apply (B.image z).symm.subset
    refine ⟨hu.2,?_⟩
    have he : P (e (e.symm (M.total y u))) = P (e.symm (M.total y u)) + ((y : ℂ) - z) :=
      E.base _ _ (e.map_target hu.1)
    rw [e.right_inv hu.1,(B.proj y u).2] at he
    change P (e.symm (M.total y u)) = z
    rw [← add_left_inj ((y : ℂ) - z),← he]
    abel
  have h₁ : MapsTo f S R := by
    intro x hx
    change M.total y (f x) ∈ e.target ∩ e.symm ⁻¹' B.tube
    rw [hf x hx]
    exact ⟨e.map_source hx.1,by rw [mem_preimage,e.left_inv hx.1]; exact (B.proj z x).1⟩
  have h₂ : MapsTo g R S := by
    intro u hu
    change M.total z (g u) ∈ e.source ∩ e ⁻¹' B.tube
    rw [hg u hu]
    exact ⟨e.map_target hu.1,by rw [mem_preimage,e.right_inv hu.1]; exact (B.proj y u).1⟩
  let p : OpenPartialHomeomorph (F z) (F y) :=
    { toFun := f
      invFun := g
      source := S
      target := R
      map_source' := h₁
      map_target' := h₂
      left_inv' := by
        intro x hx
        apply (emb M z).injective
        rw [hg _ (h₁ hx),hf x hx,e.left_inv hx.1]
      right_inv' := by
        intro u hu
        apply (emb M y).injective
        rw [hf _ (h₂ hu),hg u hu,e.right_inv hu.1]
      open_source := (e.isOpen_inter_preimage B.isOpen).preimage (emb M z).continuous
      open_target := (e.symm.isOpen_inter_preimage B.isOpen).preimage (emb M y).continuous
      continuousOn_toFun := by
        apply (emb M y).isInducing.continuousOn_iff.mpr
        exact (e.continuousOn.comp (emb M z).continuous.continuousOn
          (show MapsTo (M.total z) S e.source from fun _ hx => hx.1)).congr (fun x hx => hf x hx)
      continuousOn_invFun := by
        apply (emb M z).isInducing.continuousOn_iff.mpr
        exact (e.symm.continuousOn.comp (emb M y).continuous.continuousOn
          (show MapsTo (M.total y) R e.target from fun _ hu => hu.1)).congr (fun u hu => hg u hu) }
  exact ⟨p,fun _ => Iff.rfl,hf,hg,fun _ => rfl,fun _ => rfl⟩

variable [∀ z, IsManifold 𝓘(ℂ,H 2) ⊤ (F z)] [T2Space A]

private theorem identify (E : Translation Y P) : M.LocalIdentifications := by
  let _ : ∀ z, T2Space (F z) := fun z => (emb M z).t2Space
  let _ : ∀ z, Nonempty (F z) := fun z => ⟨(T.square z).geometry.2.nonempty.choose⟩
  intro z U _ _ _
  choose f hs hf hg hv hw using B.restrict E z
  have hid : f z = OpenPartialHomeomorph.refl (F z) := by
    apply OpenPartialHomeomorph.ext
    · intro x
      rw [hv,sub_self,E.zero]
      exact Function.leftInverse_invFun (emb M z).injective x
    · intro x
      rw [hw,sub_self,E.zero]
      exact Function.leftInverse_invFun (emb M z).injective x
    · apply eq_univ_of_forall
      intro x
      rw [hs,sub_self,E.zero]
      exact ⟨mem_univ _,(B.proj z x).1⟩
  let q (p : Circle × F z) := ((p.1 : ℂ) - z,M.total z p.2)
  have hq (x : F z) : Tendsto q (𝓝 (z,x)) (𝓝 (0,M.total z x)) := by
    have h : Continuous q :=
      ((continuous_subtypeVal.comp continuous_fst).sub continuous_const).prodMk
        ((emb M z).continuous.comp continuous_snd)
    simpa only [q,sub_self] using h.tendsto (z,x)
  have hc (x : F z) : Tendsto (fun p => E.e (q p).1 (q p).2)
      (𝓝 (z,x)) (𝓝 (M.total z x)) := (E.cont _).comp (hq x)
  have hd (x : F z) : ∀ᶠ p : Circle × F z in 𝓝 (z,x), p.2 ∈ (f p.1).source := by
    filter_upwards [(hq x).eventually (E.defined _),
      (hc x).eventually (B.isOpen.eventually_mem (B.proj z x).1)] with p h₁ h₂
    exact (hs p.1 p.2).mpr ⟨h₁,h₂⟩
  refine ⟨f,hid,?_,?_⟩
  · intro x _
    constructor
    · change Tendsto _ _ (𝓝 (M.total z (f z x)))
      rw [hid]
      apply (hc x).congr'
      filter_upwards [hd x] with p hp
      exact (hf p.1 p.2 hp).symm
    obtain ⟨r,hr,he⟩ := B.slice z x
    let g := fun a => (E.e (P a - z)).symm a
    have hb : ∀ᶠ a in 𝓝 (M.total z x), ContMDiffAt 𝓘(ℝ,H 3) 𝓘(ℝ,H 3) ∞ g a := by
      have h := E.back (M.total z x)
      rw [(B.proj z x).2] at h
      exact h
    have ht : Tendsto g (𝓝 (M.total z x)) (𝓝 (M.total z x)) := by
      have hz : g (M.total z x) = M.total z x := by
        simp [g,(B.proj z x).2,E.zero]
      simpa only [hz] using hb.self_of_nhds.continuousAt.tendsto
    refine ⟨r ∘ g,?_,?_⟩
    · filter_upwards [hb,ht.eventually hr] with a ha ha'
      exact ha'.comp a ha
    · filter_upwards [hd x,continuousAt_snd.eventually he.eventually_nhds] with p hp hpe
      have hm := (f p.1).map_source hp
      have hl : Tendsto (f p.1).symm (𝓝 (f p.1 p.2)) (𝓝 p.2) := by
        simpa only [(f p.1).left_inv hp] using ((f p.1).continuousAt_symm hm).tendsto
      refine ⟨hp,?_⟩
      filter_upwards [(f p.1).open_target.eventually_mem hm,hl.eventually hpe] with v hvt hvr
      change (f p.1).symm v = r ((E.e (P (M.total p.1 v) - z)).symm (M.total p.1 v))
      rw [(B.proj p.1 v).2,← hg _ _ hvt]
      exact hvr.symm
  · intro x hx
    have hy : M.total z x ∈ Y := (M.zero _).mpr hx
    filter_upwards [hd x,(hq x).eventually (E.divisor _ hy)] with p hp he
    rw [hf p.1 p.2 hp]
    exact he

/-- The flow argument of v7, lines 929–933. The input consists of the
adapted submersion charts. The two fields are patched by a partition of
unity. ANNS supplies their flows. The time domains, the inverse on the
threefold and preservation of the divisor are derived. -/
theorem localIdentifications [IsManifold 𝓘(ℝ,H 3) ∞ A] [SigmaCompactSpace A]
    [ChartedSpace (H 2) Y] [IsManifold 𝓘(ℝ,H 2) ∞ Y]
    (ha : AdaptedCharts Y P) : M.LocalIdentifications := by
  have hi := ha.inclusion
  have hP := ha.projection
  obtain ⟨r⟩ := (ha.localLifts 1).glue hi
  obtain ⟨i⟩ := (ha.localLifts Complex.I).glue hi
  obtain ⟨h⟩ := r.step hi hP
  obtain ⟨k⟩ := i.step hi hP
  exact B.identify (h.combine k hP)

end FiberAtlas
end TubeMap

/-- Theorem 1.2 with the local identifications of Lemma 3.1 obtained from
the parameter vector fields constructed in adapted charts. -/
theorem theorem_1_2_of_tangent_lifts
    [IsManifold 𝓘(ℂ,H 3) ∞ A] [T2Space A] [SigmaCompactSpace A]
    [ChartedSpace (H 2) Y] [IsManifold 𝓘(ℝ,H 2) ∞ Y]
    [∀ z, IsManifold 𝓘(ℂ,H 2) ⊤ (F z)]
    {I : Type} {U : I → Set A} {L : DivisorNeighborhoods.Flat.LineCocycle (E := H 3) U}
    (cover : ∀ a : A, ∃ i, a ∈ U i) (D : Equations Y L)
    (M : TubeMap T Y) (B : M.FiberAtlas P)
    (ha : AdaptedCharts Y P)
    (finiteType flat : Circle → Prop)
    (pshOn : ∀ z, Set (F z) → (F z → WithTop ℝ) → Prop)
    (hFinite : ∀ z, holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z)
    (hTube : ∀ z, finiteType z → LocalLineTube (T.curve z))
    (hUeda : ∀ z, finiteType z → UedaExpressions (T.curve z))
    (hInfinite : ∀ z, ¬ TorsionNormal z → ¬ finiteType z)
    (hFlat : ∀ z, flat z → ∃ V : Set (F z), IsOpen V ∧ T.curve z ⊆ V ∧
      ∀ U, Candidate (T.radial z) StrongBoundary U → ¬ closure U ⊆ V)
    (hKOiii : ∀ z, ClassGamma finiteType flat z → ¬ RootParameter z ∧ ¬ Linearizable z)
    (hKO : ∀ z, ¬ RootParameter z → ¬ Linearizable z → BoundedPSH (T.radial z) (pshOn z)) :
    Dense {z : Circle | ¬ RootParameter z ∧ ¬ TorsionNormal z ∧
      SquareCurve (T.curve z) ∧ ConnectedSpace (F z) ∧ NoncompactSpace (F z) ∧
      ClassGamma finiteType flat z ∧ HasBasis (T.radial z) StrongBoundary ∧
      BoundedPSH (T.radial z) (pshOn z)} := by
  let : IsManifold 𝓘(ℝ,H 3) ∞ A := Gluing.real_manifold (H 3) A
  exact theorem_1_2_of_family_tube cover D M B.submersionCharts
    (B.localIdentifications ha) finiteType flat pshOn hFinite hTube hUeda hInfinite
      hFlat hKOiii hKO

end DivisorNeighborhoods.Gamma
