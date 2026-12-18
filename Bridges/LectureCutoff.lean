module

public import Bridges.LectureMass

/-!
# One fixed truncation for Lemma 4.2

Keep the growth constant, vanish near the outer boundary, and recover
the original ANNS Hessian on the high region. No regularity of the
outer boundary is required.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Lecture Kahler Filter Set Ueda
open scoped Topology ContDiff Manifold ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

variable {X : Type} [TopologicalSpace X] {U Y : Set X}
    {Φ : X → ℝ} {x : X} {n : ℕ}

namespace Lecture

theorem truncate_hessian [ChartedSpace (H n) X]
    (hs : SmoothAt (H n) Φ x) {c : ℝ} (hc : c+1 < Φ x) :
    complexHessian n (Cutoff.truncate c ∘ Φ) x = complexHessian n Φ x := by
  rw [matrix_comparison (hs.comp (Cutoff.smooth_truncate c)),matrix_comparison hs]
  unfold leviMatrix
  rw [hs.truncate_eq hc]

variable [T2Space X]

theorem choose_level [LocallyCompactSpace X] (hY : IsCompact Y)
    (hU : IsOpen U) (hu : Y ⊆ U) (hs : ContinuousOn Φ (U \ Y)) :
    ∃ V : Set X, IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      ∃ c : ℝ, 0 < c ∧ OuterZero (Cutoff.truncate c ∘ Φ) V Y := by
  obtain ⟨K,hK,hi,hsub⟩ := exists_compact_between hY hU hu
  let V := interior K
  have ho : IsOpen V := isOpen_interior
  have hcl : closure V ⊆ K := closure_minimal interior_subset hK.isClosed
  have hsub' : K \ V ⊆ U \ Y := sdiff_subset_sdiff hsub hi
  obtain ⟨B,hB⟩ := (hK.diff ho).bddAbove_image (hs.mono hsub')
  let c := max B 0 + 1
  refine ⟨V,ho,hi,hK.of_isClosed_subset isClosed_closure hcl,hcl.trans hsub,
    c,by unfold c; linarith [le_max_right B (0:ℝ)],?_⟩
  intro y hy
  have hy' : y ∈ K \ V := ⟨hcl hy.1,fun h => hy.2 (ho.interior_eq.symm ▸ h)⟩
  have hlt : Φ y < c :=
    lt_of_le_of_lt (hB ⟨y,hy',rfl⟩) (by unfold c; linarith [le_max_left B (0:ℝ)])
  have ht := hs.continuousAt ((hU.sdiff hY.isClosed).mem_nhds (hsub' hy'))
  exact Cutoff.comp_zero ((ht.eventually (gt_mem_nhds hlt)).filter_mono
    nhdsWithin_le_nhds |>.mono fun _ hz => le_of_lt hz)

theorem truncate_psh [ChartedSpace (H n) X] (hY : IsCompact Y)
    (hU : IsOpen U) (hΦ : SmoothPsh (H n) Φ (U \ Y)) (c : ℝ) :
    SmoothPsh (H n) (Cutoff.truncate c ∘ Φ) (U \ Y) := by
  refine ⟨(Cutoff.smooth_truncate c).contMDiff.comp_contMDiffOn hΦ.smooth,?_⟩
  exact fun x hx => (hΦ.at_point (hU.sdiff hY.isClosed) hx).truncate_pos (hΦ.semipos x hx) c

end Lecture

namespace VersionSeven

variable [T2Space X] [SigmaCompactSpace X] {A : ComplexGeometry.Atlas X}
    {h : A.Pure n} (a : Fundamental.Metric h)
    {β : ℝ} {μ : ℕ} {J : Type} {W : J → Set X}

/-- A single metric satisfying (4.5) at a sufficiently high order
forces the actual exterior square of Φ to vanish near the divisor. -/
theorem square_near_ANNS (ha : a.Kahler) (hn : 2 ≤ n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ {L : Flat.LineCocycle (E := H n) W} (cover : ∀ x : X, ∃ j, x ∈ W j)
      (D : Equations Y L) (H₀ Hμ : Reference L),
      IsCompact Y → Y.Nonempty → IsOpen U → Y ⊆ U →
      ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
      (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
      Tendsto Φ (punctured Y) atTop → 0 < β →
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y, Φ y ≤ B * H₀.radius cover D y ^ (-β)) →
      β + 1 < (μ : ℝ) → estimates a Y (Hμ.weight cover D) (H₀.radius cover D) μ →
      ∀ᶠ x in punctured Y, square a Φ x = 0 := by
  let := h.charted
  let := h.complex ∞
  intro L cover D H₀ Hμ hY hne hU hu hs hp ht hb hg hμ hest
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  obtain ⟨V,ho,hy,hc,hsub,c,hc',hz⟩ := choose_level hY hU hu hs.continuousOn
  have hv : V \ Y ⊆ U \ Y := sdiff_subset_sdiff_left (subset_closure.trans hsub)
  have hΦ := (psh_iff (ho.sdiff hY.isClosed)).mpr ⟨hs.mono hv,fun y h => hp y (hv h)⟩
  have htr := truncate_psh hY ho hΦ c
  obtain ⟨hs',hp'⟩ := (psh_iff (ho.sdiff hY.isClosed)).mp htr
  obtain ⟨B,hB,hb'⟩ := hg
  have hg' : ∀ᶠ y in punctured Y, (Cutoff.truncate c ∘ Φ) y ≤ B * H₀.radius cover D y ^ (-β) := by
    filter_upwards [hb',ht.eventually (eventually_ge_atTop c)] with y hy' hcy
    exact (Cutoff.truncate_le_sub hcy).trans ((sub_le_self _ hc'.le).trans hy')
  obtain ⟨⟨ν,hν,_⟩,hm⟩ := lemma_4_2_ANNS a ha hn cover D H₀ Hμ hY hne ho hy hc hs' hp'
    (fun _ _ => Cutoff.truncate_nonneg _ _) hz hb ⟨B,hB,hg'⟩ hμ hest
  have hw := (hm ν hν).2.2.2
  filter_upwards [eventually_punctured ho hy,ht.eventually (eventually_gt_atTop (c+1))]
    with x hx hx'
  have hf := hΦ.at_point (ho.sdiff hY.isClosed) hx
  have hd : ddcu n (Cutoff.truncate c ∘ Φ) x = ddcu n Φ x :=
    congrArg (fun M => (2 * (Real.pi:ℂ))⁻¹ • Bidegree.ppForm OneOne.singleRow M)
      (truncate_hessian hf hx')
  have he := (hw x hx).1
  unfold square at he ⊢
  rw [hd] at he
  exact he

end VersionSeven
end DivisorNeighborhoods
