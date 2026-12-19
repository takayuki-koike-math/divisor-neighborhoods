module

public import Bridges.CurveChartsV7

/-!
# The local growth inputs for Theorem 1.3 (2)

The comparison order is the first failure of the prescribed generator
to lift. Use Ueda's two cited assertions only at a positive finite
order. Their functions live on punctured open neighborhoods.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
open Bundle Asymptotics
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

section Geometry
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X} (h : A.Pure 2)

section Punctured
variable {Y : Set X} (hY : IsClosed Y) (d : X → ℝ) (m : ℕ)

/-- The cited existence result on a punctured open set. The distance d
will be the Riemannian distance to the curve. The two bounds need only
hold close to the curve. -/
def UedaUpper : Prop :=
  ∀ β : ℝ, (m : ℝ) < β →
    ∃ U : Set X, ∃ hU : IsOpen U, Y ⊆ U ∧
      let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY⟩
      letI := (Atlas.open_pure h P).charted
      let p := (Subtype.val : P → X)
      ∃ Φ : P → ℝ, ContMDiff 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ Φ ∧
        (∀ x, (complexHessian 2 Φ x).PosDef) ∧
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x in comap p (𝓝ˢ Y),
          c * d (p x) ^ (-β) ≤ Φ x ∧ Φ x ≤ C * d (p x) ^ (-β)

/-- The cited constancy result for plurisubharmonic functions on
punctured neighborhoods. The conclusion holds after shrinking. -/
def UedaLower : Prop :=
  ∀ c : ℝ, 0 < c → c < (m : ℝ) →
    ∀ U : Set X, ∀ hU : IsOpen U, Y ⊆ U →
      let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY⟩
      let p := (Subtype.val : P → X)
      ∀ Φ : P → ℝ, Plurisubharmonic (Atlas.open_pure h P) Φ univ →
        Φ =o[comap p (𝓝ˢ Y)] (fun x => d (p x) ^ (-c)) →
        ∃ V : Set X, IsOpen V ∧ Y ⊆ V ∧ V ⊆ U ∧
          ∃ a : ℝ, ∀ x : P, p x ∈ V → Φ x = a

/-- Off the curve the bounds of Ueda's construction imply the upper
big-O and the lower estimate used in the infimum argument. -/
theorem UedaUpper.toOrder (hd : ∀ x, 0 ≤ d x) (ho : UedaUpper h hY d m) :
    Order.UedaExistence (punctured Y) d (strictNear h Y hY) m := by
  intro β hβ
  obtain ⟨U,hU,hu,Φ,hs,hp,c,C,hc,_,hb⟩ := ho β hβ
  let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY⟩
  let p := (Subtype.val : P → X)
  let f := Function.extend p Φ (fun _ => 0)
  have hf : f ∘ p = Φ := Function.extend_comp Subtype.val_injective _ _
  have hm : map p (comap p (𝓝ˢ Y)) = punctured Y := map_approach hY hU hu
  refine ⟨f,⟨U,hU,hu,?_⟩,?_,c,hc,?_⟩
  · let := (Atlas.open_pure h P).charted
    change ContMDiff 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ (f ∘ p) ∧
      ∀ x : P, (complexHessian 2 (f ∘ p) x).PosDef
    rw [hf]
    exact ⟨hs,hp⟩
  · rw [← hm,isBigO_map,hf]
    refine isBigO_iff.mpr ⟨C,?_⟩
    filter_upwards [hb] with x hx
    have hnonneg := Real.rpow_nonneg (hd (p x)) (-β)
    have hpos : 0 ≤ Φ x := (mul_nonneg hc.le hnonneg).trans hx.1
    change ‖Φ x‖ ≤ C * ‖d (p x) ^ (-β)‖
    rw [Real.norm_of_nonneg hpos,Real.norm_of_nonneg hnonneg]
    exact hx.2
  · rw [← hm,eventually_map]
    filter_upwards [hb] with x hx
    change _ ≤ (f ∘ p) x
    rw [hf]
    exact hx.1

/-- Positive definite complex Hessian gives the disc condition needed
for the constancy theorem. Pull back the little-o estimate to the
punctured open submanifold on which the potential is actually defined. -/
theorem UedaLower.toOrder (hl : UedaLower h hY d m) :
    Order.UedaConstancy (punctured Y) d (strictNear h Y hY) m := by
  intro c hc hcm Φ hΦ he
  obtain ⟨U,hU,hu,hs,hpos⟩ := hΦ
  let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY⟩
  let p := (Subtype.val : P → X)
  let g := Atlas.open_pure h P
  let := g.charted
  have hp : Plurisubharmonic g (Φ ∘ p) univ := by
    have hpsh : SmoothPsh (H 2) (Φ ∘ p) univ :=
      (psh_iff isOpen_univ).mpr ⟨hs.contMDiffOn,fun x _ => (hpos x).posSemidef⟩
    intro S hS γ hdγ hγ
    exact ((smooth_psh_iff g isOpen_univ).mp hpsh).2 hS γ hdγ hγ
  have hm : map p (comap p (𝓝ˢ Y)) = punctured Y := map_approach hY hU hu
  rw [← hm,isLittleO_map] at he
  obtain ⟨V,hV,hv,hvu,a,ha⟩ := hl c hc hcm U hU hu (Φ ∘ p) hp he
  refine ⟨a,?_⟩
  rw [punctured,eventually_inf_principal]
  filter_upwards [hV.mem_nhdsSet.mpr hv] with x hx
  exact fun hxy => ha ⟨x,hvu hx,hxy⟩ hx

end Punctured

section Comparison
variable [T2Space X] [SecondCountableTopology X]
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0))

/-- A prescribed generator already solves the lifting problem at order zero. -/
theorem lift_zero (hτ : Line.Generates τ₀) : ¬ liftFails h hd ho hc b τ₀ 0 := by
  intro h0
  refine h0 ⟨τ₀,hτ,?_⟩
  let := h.charted
  let := h.complex ∞
  apply Line.Frames.jet_ext h
  intro i
  unfold restrictComparison
  rw [Line.Frames.jet_down]
  apply Subtype.ext
  funext p
  simp [Formal.truncate,Formal.pointTruncate,Ideal.Quotient.factor_eq]

/-- A successful lift at any higher order also works at every lower order.
The identity on the reduced center is preserved under restriction. -/
theorem liftFails_mono {m n : ℕ} (hmn : m ≤ n) (hm : liftFails h hd ho hc b τ₀ m) :
    liftFails h hd ho hc b τ₀ n := by
  rintro ⟨u,hu,he⟩
  apply hm
  refine ⟨Line.Frames.down (hy := supportAnalytic A D)
    (hc := (Line.divisorCommon h hd ho hc b).covers) hmn u,
    Line.Frames.down_generates (hy := supportAnalytic A D)
      (hc := (Line.divisorCommon h hd ho hc b).covers) hmn hu,?_⟩
  unfold restrictComparison
  rw [Line.Frames.down_comp]
  exact he

/-- The finite first failed order is a successor. Its predecessor has a
generating lift with the prescribed reduction. Conversely the two adjacent
orders suffice to recognize the first failure, by restriction. -/
theorem comparisonType_succ_iff (k : ℕ) :
    comparisonType h hd ho hc b τ₀ = ((k+1 : ℕ) : ℝ≥0∞) ↔
      ¬ liftFails h hd ho hc b τ₀ k ∧ liftFails h hd ho hc b τ₀ (k+1) := by
  classical
  unfold comparisonType
  split
  · rename_i ex
    rw [Nat.cast_inj]
    constructor
    · intro he
      exact ⟨Nat.find_min ex (by omega),he ▸ Nat.find_spec ex⟩
    · rintro ⟨hk,hk'⟩
      have hle := Nat.find_min' ex hk'
      have hn : ¬ Nat.find ex ≤ k := fun hle =>
        hk (liftFails_mono h hd ho hc b τ₀ hle (Nat.find_spec ex))
      omega
  · rename_i hn
    exact iff_of_false (ENNReal.natCast_ne_top _).symm (fun h => hn ⟨_,h.2⟩)

theorem finite_comparison_succ (hτ : Line.Generates τ₀)
    (hfin : comparisonType h hd ho hc b τ₀ ≠ ⊤) :
    ∃ k : ℕ, comparisonType h hd ho hc b τ₀ = ((k+1 : ℕ) : ℝ≥0∞) := by
  classical
  unfold comparisonType at *
  split at hfin
  · rename_i ex
    have hp : Nat.find ex ≠ 0 := fun he =>
      lift_zero h hd ho hc b τ₀ hτ (he ▸ Nat.find_spec ex)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp
    exact ⟨k,by simp [ex,hk]⟩
  · exact False.elim (hfin rfl)

end Comparison

section ReferenceNorm

/-- In lines 335–337, use the norm of the potential in the one-sided
estimate. This gives invariance of the full set in the infimum formula. -/
theorem curveExponents_metric {Y : Set X} (hY : IsClosed Y) (hk : IsCompact Y)
    {J : Type} {W : J → Set X} (cover : ∀ x : X, ∃ i, x ∈ W i) :
    letI := h.charted
    ∀ {L : DivisorNeighborhoods.Flat.LineCocycle (E := H 2) W}
      (D : Equations Y L) (g k : Reference L),
      curveExponents h Y hY (g.radius cover D) = curveExponents h Y hY (k.radius cover D) := by
  let := h.charted
  intro L D g k
  rw [curveExponents_eq,curveExponents_eq]
  have he (u : X → ℝ) (β : ℝ) (r : Reference L) :
      u =O[punctured Y] Order.power (r.radius cover D) β ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in punctured Y, ‖u x‖ ≤ C * r.radius cover D x ^ (-β) := by
    have hp (x : X) : 0 ≤ Order.power (r.radius cover D) β x :=
      Real.rpow_nonneg ((r.metric cover).metricNorm_nonneg x _) _
    constructor
    · intro hu
      obtain ⟨C,hC,hb⟩ := hu.exists_pos
      refine ⟨C,hC,?_⟩
      filter_upwards [hb.bound] with x hx
      rwa [Real.norm_of_nonneg (hp x)] at hx
    · rintro ⟨C,_,hb⟩
      refine isBigO_iff.mpr ⟨C,?_⟩
      filter_upwards [hb] with x hx
      rw [Real.norm_of_nonneg (hp x)]
      exact hx
  unfold Order.exponents
  congr 1
  ext β
  simp only [mem_ofPred_eq,Order.Admissible,he]
  exact and_congr_right fun _ => exists_congr fun Φ =>
    and_congr_right fun _ => and_congr_right fun _ => g.power_independent cover D k hk

end ReferenceNorm

end Geometry

section LocalInput
variable {X : Type} [MetricSpace X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure 2)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)

/-- Theorem 1.3 (2) for a smooth reduced equation on a surface.
Invoke the two local statements only at the first failed lift. In the
infinite case no such pair of consecutive orders exists. -/
theorem theorem_1_3_2_local_v7 (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0)) (hτ : Line.Generates τ₀) :
    letI := h.charted
    letI := h.complex ∞
    letI : IsManifold 𝓘(ℝ,H 2) ∞ X := Gluing.real_manifold (H 2) X
    letI : IsManifold 𝓘(ℝ,H 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    let d := fun p => Metric.infDist p Y
    let ℓ := comparisonType h hd ho hc b τ₀
    ∀ H₀ : Reference (F.frames.bundle h),
    (F.frames.equations h).SmoothReduced →
    ∀ [Bundle.RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,H 2) x)]
      [IsContinuousRiemannianBundle (H 2) (fun x : X => TangentSpace 𝓘(ℝ,H 2) x)]
      [IsRiemannianManifold 𝓘(ℝ,H 2) X],
    (∀ k : ℕ, ¬ liftFails h hd ho hc b τ₀ k → liftFails h hd ho hc b τ₀ (k+1) →
      UedaUpper h hY.isClosed d (k+1) ∧ UedaLower h hY.isClosed d (k+1)) →
    ℓ = sInf (curveExponents h Y hY.isClosed (H₀.radius F.cover (F.frames.equations h))) := by
  let := h.charted
  let := h.complex ∞
  let : IsManifold 𝓘(ℝ,H 2) ∞ X := Gluing.real_manifold (H 2) X
  let : IsManifold 𝓘(ℝ,H 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  intro F Y d ℓ H₀ hreg R hcont hr hu
  have input (hfin : ℓ ≠ ⊤) :
      Order.UedaExistence (punctured Y) d (strictNear h Y hY.isClosed) ℓ.toReal ∧
      Order.UedaConstancy (punctured Y) d (strictNear h Y hY.isClosed) ℓ.toReal := by
    obtain ⟨k,hk'⟩ := finite_comparison_succ h hd ho hc b τ₀ hτ hfin
    obtain ⟨hp,hf⟩ := (comparisonType_succ_iff h hd ho hc b τ₀ k).mp hk'
    obtain ⟨hup,hlo⟩ := hu k hp hf
    unfold ℓ
    rw [hk', ENNReal.toReal_natCast]
    exact ⟨UedaUpper.toOrder h hY.isClosed d (k+1) (fun _ => Metric.infDist_nonneg) hup,
      UedaLower.toOrder h hY.isClosed d (k+1) hlo⟩
  exact theorem_1_3_2_smooth_v7 h hd hne hk hY hcY ho hc b τ₀ hτ H₀ hreg
    (fun hfin => (input hfin).1) (fun hfin => (input hfin).2)

end LocalInput

variable {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure 2)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)

/-- Start with the flat identification on the reduced curve in v7.
Generators and smooth reference metrics exist, and the formula holds for
every such choice. A Riemannian bundle determines the distance since
the ambient surface is connected. -/
theorem theorem_1_3_2_from_flat_v7
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (he : Nonempty (Line.onDivisor h hd 0 ≅ Line.onFlat h (Line.supportAnalytic A D) ho hc b 0)) :
    letI := h.charted
    letI := h.complex ∞
    letI : IsManifold 𝓘(ℝ,H 2) ∞ X := Gluing.real_manifold (H 2) X
    letI : IsManifold 𝓘(ℝ,H 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
    letI := ChartedSpace.locallyCompactSpace (H 2) X
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    ∀ [Bundle.RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,H 2) x)]
      [IsContinuousRiemannianBundle (H 2) (fun x : X => TangentSpace 𝓘(ℝ,H 2) x)],
    letI := EMetricSpace.ofRiemannianMetric 𝓘(ℝ,H 2) X
    letI := EMetricSpace.toMetricSpace (fun x y : X =>
      isPreconnected_univ.edist_ne_top (mem_univ x) (mem_univ y))
    (F.frames.equations h).SmoothReduced →
    let d := fun p => Metric.infDist p Y
    let T := Line.H0 (Line.comparisonModule h hd ho hc b 0)
    (∀ τ₀ : T, Line.Generates τ₀ → ∀ k : ℕ,
      ¬ liftFails h hd ho hc b τ₀ k → liftFails h hd ho hc b τ₀ (k+1) →
      UedaUpper h hY.isClosed d (k+1) ∧ UedaLower h hY.isClosed d (k+1)) →
    (∃ τ₀ : T, Line.Generates τ₀) ∧ Nonempty (Reference (F.frames.bundle h)) ∧
    ∀ τ₀ : T, Line.Generates τ₀ → ∀ H₀ : Reference (F.frames.bundle h),
      comparisonType h hd ho hc b τ₀ =
        sInf (curveExponents h Y hY.isClosed (H₀.radius F.cover (F.frames.equations h))) := by
  let := h.charted
  let := h.complex ∞
  let : IsManifold 𝓘(ℝ,H 2) ∞ X := Gluing.real_manifold (H 2) X
  let : IsManifold 𝓘(ℝ,H 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  let := ChartedSpace.locallyCompactSpace (H 2) X
  intro F Y R hcont
  let := EMetricSpace.ofRiemannianMetric 𝓘(ℝ,H 2) X
  let := EMetricSpace.toMetricSpace (fun x y : X =>
    isPreconnected_univ.edist_ne_top (mem_univ x) (mem_univ y))
  let : IsRiemannianManifold 𝓘(ℝ,H 2) X := ⟨fun _ _ => rfl⟩
  intro hreg d T hu
  have hne : D ≠ 0 := fun hz => hcY.nonempty.ne_empty ((Weil.support_empty D).mpr hz)
  have hr := (F.frames.bundle h).exists_reference F.cover
  refine ⟨(Line.isomorphic_iff h hd ho hc b 0).mp he,hr,?_⟩
  intro τ₀ hτ H₀
  obtain ⟨g⟩ := hr
  rw [curveExponents_metric h hY.isClosed hY F.cover (F.frames.equations h) H₀ g]
  exact theorem_1_3_2_local_v7 h hd hne hk hY hcY ho hc b τ₀ hτ g hreg (hu τ₀ hτ)

end DivisorNeighborhoods.VersionSeven
