module

public import Bridges.LectureLevels
public import Bridges.LectureCutoff
public import Bridges.Corollary43

/-!
# Version 7 on an ANNS complex manifold

Use the atlas, its Kähler metric and the ordinary complex Hessian
from ANNS Chapter III. The conclusion concerns the given generator
of the actual comparison bundle. A single finite-order lift gives
the metric of Lemma 4.1 and a vanishing exterior square by Lemma 4.2.
For the level sets we also obtain the ANNS smooth hypersurface and
involutivity statements.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Lecture Kahler Assembly Filter Set Ueda
open scoped Topology ContDiff Manifold ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n) (a : Fundamental.Metric h)
    {Y U : Set X} {Φ : X → ℝ} {β : ℝ} {J : Type} {W : J → Set X}
    {I : Type} {Z : I → Set X}
    {t : Ueda.Flat.Cocycle (fun i => (Subtype.val : Y → X) ⁻¹' Z i)}
    {R : Type}

/-- The metric of Lemma 4.1 from one lift, at a specified multiplicity bound. -/
theorem lemma_4_1_of_data_ANNS (ha : a.Kahler) :
    letI := h.charted
    letI := h.complex ∞
    ∀ {L : Flat.LineCocycle (E := H n) W} (cover : ∀ x : X, ∃ j, x ∈ W j)
      (D : Equations Y L) (H₀ : Reference L) {m : ℕ} {B : Jet.DivisorData (E := H n) Y m},
      (∀ (j : J) (y : Y) (hj : y.val ∈ W j), B.ideal y = Ideal.span {D.germ j y.val hj}) →
      IsCompact Y → ∀ {μ : ℕ}, 0 < μ →
      ∀ (p : Flat.NeighborhoodCocycleExtension Y Z t R)
        (j : R → J) (hj : ∀ i, p.domain i ⊆ W (j i))
        (τ : Flat.CenterGenerator Y (Flat.comparison L p j hj)),
        Extension τ (Ideals.orderFor m μ) → ∃ Hμ : Reference L,
          estimates a Y (Hμ.weight cover D) (H₀.radius cover D) μ := by
  let := h.charted
  let := h.complex ∞
  intro L cover D H₀ m B hB hY μ hμ p j hj τ jet
  obtain ⟨Ω,he⟩ := ((Lecture.kahler_iff a).mp ha).realize
  obtain ⟨Hμ,hb⟩ := D.metric_of_data cover hY hB Ω.toBackground H₀ hμ
    (EqualNormRefinement.comparison L p j hj) p.covers τ jet
  exact ⟨Hμ,(estimates_iff a Ω he (fun _ hx => Hμ.weight_smooth cover D hx)).mpr hb⟩

/-- Use the same bound in the metric construction and the obstruction. -/
theorem uniform_obstruction_of_data_ANNS (ha : a.Kahler) (hn : 2 ≤ n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ {L : Flat.LineCocycle (E := H n) W} (cover : ∀ x : X, ∃ j, x ∈ W j)
      (D : Equations Y L) (H₀ : Reference L) {m : ℕ} {B : Jet.DivisorData (E := H n) Y m},
      (∀ (j : J) (y : Y) (hj : y.val ∈ W j), B.ideal y = Ideal.span {D.germ j y.val hj}) →
      IsCompact Y → IsOpen U → Y ⊆ U →
      ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
      (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
      Tendsto Φ (punctured Y) atTop → 0 < β →
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y, Φ y ≤ B * H₀.radius cover D y ^ (-β)) →
      (∃ᶠ x in punctured Y, Lecture.square a Φ x ≠ 0) →
      ∀ μ : ℕ, β + 1 < (μ : ℝ) →
        ∀ {K : Type} {V : K → Set X}
          {c : Ueda.Flat.Cocycle (fun i => (Subtype.val : Y → X) ⁻¹' V i)}
          (R : Type) (p : Flat.NeighborhoodCocycleExtension Y V c R)
          (j : R → J) (hj : ∀ i, p.domain i ⊆ W (j i))
          (τ : Flat.CenterGenerator Y (Flat.comparison L p j hj)),
          0 < obstructionOrder τ ∧ obstructionOrder τ ≤ (Ideals.orderFor m μ : ℝ≥0∞) ∧
          (∀ k ≥ Ideals.orderFor m μ, IsEmpty (Extension τ k)) ∧ ¬ Assembly.InfiniteType τ := by
  let := h.charted
  let := h.complex ∞
  intro L cover D H₀ m B hB hY hU hu hs hp ht hb hg hw
  have hne : Y.Nonempty := by
    by_contra h0
    have ho : IsOpen Y := (Set.not_nonempty_iff_eq_empty.mp h0).symm ▸ isOpen_empty
    have hn' : (punctured Y).NeBot := ⟨fun he => by simp [he] at hw⟩
    exact (punctured_nontrivial.mp hn') ho
  intro μ hμ K V c R p j hj τ
  have hfail : IsEmpty (Extension τ (Ideals.orderFor m μ)) := by
    refine ⟨fun jet => ?_⟩
    have hpos : 0 < μ := by exact_mod_cast (show (0 : ℝ) < μ by linarith)
    obtain ⟨Hμ,hs'⟩ := lemma_4_1_of_data_ANNS h a ha cover D H₀ hB hY hpos p j hj τ jet
    have hz := square_near_ANNS a ha hn cover D H₀ Hμ hY hne hU hu hs hp ht hb hg hμ hs'
    obtain ⟨_,hne',hz'⟩ := (hw.and_eventually hz).exists
    exact hne' hz'
  have h₁ := failed_iff_le.mp hfail
  refine ⟨order_positive τ,h₁,fun _ hk => Extension.failure_mono hk hfail,?_⟩
  exact fun hi => (hi _).elim hfail.false

/-- A nonzero exterior square arbitrarily close to the support already
gives a uniform obstruction for all flat structures, refinements and generators. -/
theorem uniform_obstruction_of_square_ANNS (ha : a.Kahler) (hn : 2 ≤ n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ {L : Flat.LineCocycle (E := H n) W} (cover : ∀ x : X, ∃ j, x ∈ W j)
      (D : Equations Y L) (H₀ : Reference L),
      IsCompact Y → IsOpen U → Y ⊆ U →
      ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
      (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
      Tendsto Φ (punctured Y) atTop → 0 < β →
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y, Φ y ≤ B * H₀.radius cover D y ^ (-β)) →
      (∃ᶠ x in punctured Y, Lecture.square a Φ x ≠ 0) →
      ∃ m : ℕ, 0 < m ∧ ∀ μ : ℕ, β + 1 < (μ : ℝ) →
        ∀ {K : Type} {V : K → Set X}
          {c : Ueda.Flat.Cocycle (fun i => (Subtype.val : Y → X) ⁻¹' V i)}
          (R : Type) (p : Flat.NeighborhoodCocycleExtension Y V c R)
          (j : R → J) (hj : ∀ i, p.domain i ⊆ W (j i))
          (τ : Flat.CenterGenerator Y (Flat.comparison L p j hj)),
          0 < obstructionOrder τ ∧ obstructionOrder τ ≤ (Ideals.orderFor m μ : ℝ≥0∞) ∧
          (∀ k ≥ Ideals.orderFor m μ, IsEmpty (Extension τ k)) ∧ ¬ Assembly.InfiniteType τ := by
  let := h.charted
  let := h.complex ∞
  intro L cover D H₀ hY hU hu hs hp ht hb hg hw
  obtain ⟨m,B,hB⟩ := D.divisor_data hY (fun x _ => mem_iUnion.mpr (cover x))
  exact ⟨m,B.positive,uniform_obstruction_of_data_ANNS h a ha hn cover D H₀ hB
    hY hU hu hs hp ht hb hg hw⟩

/-- Specialize the same obstruction to a given flat structure. -/
theorem first_obstruction_of_square_ANNS (ha : a.Kahler) (hn : 2 ≤ n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ {L : Flat.LineCocycle (E := H n) W} (cover : ∀ x : X, ∃ j, x ∈ W j)
      (D : Equations Y L) (H₀ : Reference L),
      IsCompact Y → IsOpen U → Y ⊆ U →
      ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
      (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
      Tendsto Φ (punctured Y) atTop → 0 < β →
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y, Φ y ≤ B * H₀.radius cover D y ^ (-β)) →
      (∃ᶠ x in punctured Y, Lecture.square a Φ x ≠ 0) →
      ∃ m : ℕ, 0 < m ∧ ∀ μ : ℕ, β + 1 < (μ : ℝ) →
        ∀ (R : Type) (p : Flat.NeighborhoodCocycleExtension Y Z t R)
          (j : R → J) (hj : ∀ i, p.domain i ⊆ W (j i))
          (τ : Flat.CenterGenerator Y (Flat.comparison L p j hj)),
          0 < obstructionOrder τ ∧ obstructionOrder τ ≤ (Ideals.orderFor m μ : ℝ≥0∞) ∧
          (∀ k ≥ Ideals.orderFor m μ, IsEmpty (Extension τ k)) ∧ ¬ Assembly.InfiniteType τ := by
  let := h.charted
  let := h.complex ∞
  intro L cover D H₀ hY hU hu hs hp ht hb hg hw
  obtain ⟨m,hm,hf⟩ := uniform_obstruction_of_square_ANNS h a ha hn cover D H₀
    hY hU hu hs hp ht hb hg hw
  exact ⟨m,hm,fun μ hμ R p j hj τ => hf μ hμ R p j hj τ⟩

/-- Theorem 1.3(1), stated using ANNS III.2.6 and III.1.11. -/
theorem theorem_1_3_1_ANNS (ha : a.Kahler) :
    letI := h.charted
    letI := h.complex ∞
    ∀ {L : Flat.LineCocycle (E := H n) W} (cover : ∀ x : X, ∃ j, x ∈ W j)
      (D : Equations Y L) (H₀ : Reference L),
      IsCompact Y → Y.Nonempty → IsOpen U → Y ⊆ U →
      ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
      (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
      Tendsto Φ (punctured Y) atTop → 0 < β →
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y, Φ y ≤ B * H₀.radius cover D y ^ (-β)) →
      ∀ (p : Flat.NeighborhoodCocycleExtension Y Z t R)
        (j : R → J) (hj : ∀ i, p.domain i ⊆ W (j i))
        (τ : Flat.CenterGenerator Y (Flat.comparison L p j hj)),
        (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
        ∃ k : ℕ, 1 ≤ k ∧ IsEmpty (Extension τ k) := by
  let := h.charted
  let := h.complex ∞
  intro L cover D H₀ hY hne hU hu hs hp ht hb hg p j hj τ hr
  have hΦ := (psh_iff (hU.sdiff hY.isClosed)).mpr ⟨hs,hp⟩
  have : (punctured Y).NeBot := punctured_nontrivial.mpr fun ho => by
    obtain ⟨z,hz,hz'⟩ := D.puncture_nonempty cover hne ho (Subset.rfl)
    exact hz' hz
  obtain ⟨z,hz⟩ := D.puncture_nonempty cover hne hU hu
  have hn : 2 ≤ n := (hr z hz).trans
    ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin n))
  have hw : ∃ᶠ x in punctured Y, square a Φ x ≠ 0 := by
    apply (eventually_punctured hU hu).frequently.mono
    intro x hx he
    have hf := hΦ.at_point (hU.sdiff hY.isClosed) hx
    exact (show 1 < (complexHessian n Φ x).rank from hr x hx).not_ge
      ((square_zero_at a hn hf (hp x hx)).mp he)
  obtain ⟨m,hm,hfail⟩ :=
    first_obstruction_of_square_ANNS h a ha hn (t := t) cover D H₀ hY hU hu hs hp ht hb hg hw
  obtain ⟨μ,hμ,hpos⟩ := choose_order hm hb
  exact ⟨Ideals.orderFor m μ,hpos,(hfail μ hμ R p j hj τ).2.2.1 _ le_rfl⟩

/-- Corollary 4.3 in every chart of the ANNS atlas. -/
theorem corollary_4_3_ANNS (ha : a.Kahler) :
    letI := h.charted
    letI := h.complex ∞
    ∀ {L : Flat.LineCocycle (E := H n) W} (cover : ∀ x : X, ∃ j, x ∈ W j)
      (D : Equations Y L) (H₀ : Reference L),
      IsCompact Y → Y.Nonempty → IsOpen U → Y ⊆ U →
      ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
      (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
      Tendsto Φ (punctured Y) atTop → 0 < β →
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y, Φ y ≤ B * H₀.radius cover D y ^ (-β)) →
      ∀ (p : Flat.NeighborhoodCocycleExtension Y Z t R)
        (j : R → J) (hj : ∀ i, p.domain i ⊆ W (j i))
        (τ : Flat.CenterGenerator Y (Flat.comparison L p j hj)),
        Assembly.InfiniteType τ →
        ∃ U₀ : Set X, IsOpen U₀ ∧ Y ⊆ U₀ ∧ IsCompact (closure U₀) ∧ closure U₀ ⊆ U ∧
          (∀ x ∈ U₀ \ Y, (complexHessian n Φ x).rank ≤ 1) ∧
          ∀ᶠ s : ℝ in atTop, RegularValue (H n) Φ (U₀ \ Y) s →
            let S := levelSet Φ (U₀ \ Y) s
            S.Nonempty ∧ IsCompact S ∧ LeviLeaf.SmoothHypersurface A S ∧
              LeviLeaf.Flat A S ∧ LeviLeaf.Involutive A S := by
  let := h.charted
  let := h.complex ∞
  intro L cover D H₀ hY hne hU hu hs hp ht hb hg p j hj τ hi
  have hΦ := (psh_iff (hU.sdiff hY.isClosed)).mpr ⟨hs,hp⟩
  obtain ⟨Ω,_⟩ := ((Lecture.kahler_iff a).mp ha).realize
  obtain ⟨V,ho,hy,hc,hv,hr,hl⟩ :=
    corollary_4_3 cover Ω D H₀ hY hne hU hu hΦ ht hb hg p j hj τ (fun k _ => hi k)
  have hsub : V \ Y ⊆ U \ Y := sdiff_subset_sdiff_left (subset_closure.trans hv)
  refine ⟨V,ho,hy,hc,hv,?_,?_⟩
  · intro x hx
    rw [hessian_rank (hΦ.at_point (hU.sdiff hY.isClosed) (hsub hx))]
    exact hr x hx
  · filter_upwards [hl] with s hs'
    intro hreg
    have hlevel := hs' hreg
    exact ⟨hlevel.nonempty,hlevel.compact,
      level_geometry h (ho.sdiff hY.isClosed) (hs.mono hsub) hlevel⟩

end DivisorNeighborhoods.VersionSeven
