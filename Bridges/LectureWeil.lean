module

public import Bridges.WeilJet
public import Bridges.LectureBasis

/-!
# Theorem 1.3(1) starting from a Weil divisor and a positive Kähler form

All objects on the analytic side are constructed from ANNS Chapter III.
The power bound can be given on arbitrary neighborhoods in arbitrary
defining equations. The common order is m_max(2μ+1)−1 for all
identifications on the chosen divisor cover. We then construct the comparison cover from
the flat structure as in v7.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Kahler Assembly Filter Set Ueda
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n) (w : Fundamental.PositiveForm h)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}
    {I : Type} {Z : I → Set X}
    {t : Ueda.Flat.Cocycle (fun i => (Subtype.val : supportOf A D → X) ⁻¹' Z i)}

/-- Lemma 4.1 with v7's multiplicity and a single lift, for any reference
metric and any identification. Here the line bundle and the equations
are obtained directly from the given effective divisor. -/
theorem lemma_4_1_Weil (hw : w.Kahler) (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) {μ : ℕ} (hμ : 0 < μ) :
    letI := h.charted
    letI := h.complex ∞
    let Y := supportOf A D
    let F := WeilFrames.choose A hd
    let L := F.frames.bundle h
    let G := F.frames.equations h
    ∀ (H₀ : Reference L) {R : Type} (p : Flat.NeighborhoodCocycleExtension Y Z t R)
      (j : R → X) (hj : ∀ i, p.domain i ⊆ F.frames.W (j i))
      (τ : Flat.CenterGenerator Y (Flat.comparison L p j hj)),
      Extension τ (Ideals.orderFor (mMax D hY) μ) → ∃ Hμ : Reference L,
        estimates w.metric Y (Hμ.weight F.cover G) (H₀.radius F.cover G) μ := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : SigmaCompactSpace X := inferInstance
  let F := WeilFrames.choose A hd
  intro _ _ _ _ H₀ R p j hj τ jet
  obtain ⟨B,_,hB⟩ := F.jet_data h hY hne
  exact lemma_4_1_of_data_ANNS h w.metric (w.kahler_iff.mp hw) F.cover
    (F.frames.equations h) H₀ hB hY hμ p j hj τ jet

/-- Uniform finite-order obstruction. A point of rank ≥ 2 arbitrarily near
the support suffices. The order is chosen before the flat data. -/
theorem first_obstruction_Weil (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    letI := h.complex ∞
    let Y := supportOf A D
    let F := (WeilFrames.choose A hd).frames
    let L := F.bundle h
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∃ᶠ x in punctured Y, 2 ≤ (complexHessian n Φ x).rank) →
    0 < mMax D hY ∧ ∀ μ : ℕ, β + 1 < (μ : ℝ) →
      ∀ {K : Type} {V : K → Set X}
        {c : Ueda.Flat.Cocycle (fun i => (Subtype.val : Y → X) ⁻¹' V i)}
        (R : Type) (p : Flat.NeighborhoodCocycleExtension Y V c R)
        (j : R → X) (hj : ∀ i, p.domain i ⊆ F.W (j i))
        (τ : Flat.CenterGenerator Y (Flat.comparison L p j hj)),
        0 < obstructionOrder τ ∧ obstructionOrder τ ≤ (Ideals.orderFor (mMax D hY) μ : ℝ≥0∞) ∧
        (∀ k ≥ Ideals.orderFor (mMax D hY) μ, IsEmpty (Extension τ k)) ∧ ¬ Assembly.InfiniteType τ := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : SigmaCompactSpace X := inferInstance
  let Y := supportOf A D
  let F := WeilFrames.choose A hd
  intro _ _ _ hs hp ht hb hg hr
  obtain ⟨H₀,hbnd⟩ := F.exists_reference h hY hg
  have hr' := hr.and_eventually (eventually_punctured hU hu)
  obtain ⟨z,hz,_⟩ := hr'.exists
  have hn : 2 ≤ n := hz.trans
    ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin n))
  have hsq : ∃ᶠ x in punctured Y, square w.metric Φ x ≠ 0 := by
    have hΦ := (psh_iff (hU.sdiff hY.isClosed)).mpr ⟨hs,hp⟩
    apply hr'.mono
    rintro x ⟨hrk,hx⟩ he
    have hf := hΦ.at_point (hU.sdiff hY.isClosed) hx
    exact (show 1 < (complexHessian n Φ x).rank from hrk).not_ge
      ((square_zero_at w.metric hn hf (hp x hx)).mp he)
  have hne : D ≠ 0 := by
    intro h0
    have hn' : (punctured Y).NeBot := ⟨fun he => by simp [he] at hsq⟩
    have hy : Y = ∅ := (Weil.support_empty D).mpr h0
    exact punctured_nontrivial.mp hn' (hy.symm ▸ isOpen_empty)
  obtain ⟨B,_,hB⟩ := F.jet_data h hY hne
  exact ⟨B.positive,uniform_obstruction_of_data_ANNS h w.metric (w.kahler_iff.mp hw) hn
    F.cover (F.frames.equations h) H₀ hB hY hU hu hs hp ht hb hbnd hsq⟩

/-- Theorem 1.3(1) for an effective nonzero Weil divisor. The order works
for all flat extensions and all choices of the fixed generator. -/
theorem theorem_1_3_1_Weil (hw : w.Kahler) (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    letI := h.complex ∞
    let Y := supportOf A D
    let F := (WeilFrames.choose A hd).frames
    let L := F.bundle h
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
    ∃ k : ℕ, 1 ≤ k ∧ ∀ (R : Type) (p : Flat.NeighborhoodCocycleExtension Y Z t R)
      (j : R → X) (hj : ∀ i, p.domain i ⊆ F.W (j i))
      (τ : Flat.CenterGenerator Y (Flat.comparison L p j hj)),
      IsEmpty (Extension τ k) ∧ ¬ Assembly.InfiniteType τ := by
  let := h.charted
  let := h.complex ∞
  intro _ _ _ hs hp ht hb hg hr
  let F := WeilFrames.choose A hd
  have : (punctured (supportOf A D)).NeBot := punctured_nontrivial.mpr fun ho => by
    obtain ⟨z,hz,hz'⟩ := (F.frames.equations h).puncture_nonempty F.cover
      (support_nonempty A hne) ho Subset.rfl
    exact hz' hz
  have hfreq := (eventually_punctured hU hu).frequently.mono hr
  let m := mMax D hY
  obtain ⟨hm,hfail⟩ := first_obstruction_Weil h w hd hw hY hU hu hs hp ht hb hg hfreq
  obtain ⟨μ,hμ,hpos⟩ := choose_order hm hb
  refine ⟨Ideals.orderFor m μ,hpos,?_⟩
  intro R p j hj τ
  have hv := (hfail μ hμ R p j hj τ).2.2
  exact ⟨hv.1 _ le_rfl,hv.2⟩

/-- Starting with the unitary flat structure, construct the comparison
cover and the center generator used in the obstruction. -/
theorem from_flat_Weil (hw : w.Kahler) (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    letI := h.complex ∞
    let Y := supportOf A D
    let F := (WeilFrames.choose A hd).frames
    let L := F.bundle h
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
    (∀ i, IsOpen (Z i)) → Y ⊆ ⋃ i, Z i →
    ∀ ident : Flat.Identification Y Z t L,
    ∃ (R : Type) (_ : Fintype R) (p : Flat.NeighborhoodCocycleExtension Y Z t R)
      (j : R → X) (hj : ∀ i, p.domain i ⊆ F.W (j i))
      (τ : Flat.CenterGenerator Y (Flat.comparison L p j hj)),
      (∀ i, τ.a i = ident.a (p.source i) (j i)) ∧
      (∃ k : ℕ, 1 ≤ k ∧ IsEmpty (Extension τ k)) ∧ ¬ Assembly.InfiniteType τ := by
  let := h.charted
  let := h.complex ∞
  intro _ _ _ hs hp ht hb hg hr hZ hc ident
  let F := WeilFrames.choose A hd
  obtain ⟨R,hR,p,j,hj,τ,hτ⟩ := Flat.exists_comparison (F.frames.bundle h) hY hZ hc
    (fun x _ => mem_iUnion.mpr (F.cover x)) ident
  obtain ⟨k,hk,hk'⟩ := theorem_1_3_1_Weil h w hd (t := t) hw hne hY hU hu hs hp ht hb hg hr
  exact ⟨R,hR,p,j,hj,τ,hτ,⟨k,hk,(hk' R p j hj τ).1⟩,(hk' R p j hj τ).2⟩

/-- Corollary 4.3 together with a basis whose frontiers are high regular
levels. The conclusion holds for the original, unmodified Φ. -/
theorem corollary_4_3_Weil (hw : w.Kahler) (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    letI := h.complex ∞
    let Y := supportOf A D
    let F := (WeilFrames.choose A hd).frames
    let L := F.bundle h
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    ∀ {R : Type} (p : Flat.NeighborhoodCocycleExtension Y Z t R)
      (j : R → X) (hj : ∀ i, p.domain i ⊆ F.W (j i))
      (τ : Flat.CenterGenerator Y (Flat.comparison L p j hj)),
      Assembly.InfiniteType τ →
      ∃ V : Set X, IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
        (∀ x ∈ V \ Y, (complexHessian n Φ x).rank ≤ 1) ∧
        (∀ᶠ s : ℝ in atTop, RegularValue (H n) Φ (V \ Y) s →
          let S := levelSet Φ (V \ Y) s
          S.Nonempty ∧ IsCompact S ∧ LeviLeaf.SmoothHypersurface A S ∧
            LeviLeaf.Flat A S ∧ LeviLeaf.Involutive A S) ∧
        ∃ s, IsLeviFlatBasis h Φ V Y s := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : SigmaCompactSpace X := inferInstance
  let F := WeilFrames.choose A hd
  intro _ _ _ hs hp ht hb hg R p j hj τ hi
  obtain ⟨H₀,hbnd⟩ := F.exists_reference h hY hg
  obtain ⟨V,ho,hy,hk,hv,hr,hl⟩ := corollary_4_3_ANNS h w.metric (w.kahler_iff.mp hw)
    F.cover (F.frames.equations h) H₀ hY (support_nonempty A hne) hU hu hs hp ht hb hbnd
    p j hj τ hi
  exact ⟨V,ho,hy,hk,hv,hr,hl,basis_of_high_levels h hY.isClosed hU ho hy hk hv ht hs hl⟩

end DivisorNeighborhoods.VersionSeven
