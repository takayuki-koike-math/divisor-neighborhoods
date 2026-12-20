module

public import Bridges.CurveGrowthV7
public import Bridges.Normalized.Levi
public import Bridges.Normalized.Transverse
public import ANNSUedaBridge.Theorem46

/-!
# Strict potentials for Theorem 1.3 (2)

Use ANNS V.4.6(i) in transverse coordinates. Restrict one potential to the
punctured open manifold and transport strict positivity to its own atlas.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent Hypersurface ComplexGeometry
open ANNS.ChapterIV.SmoothCurve
open Lecture Kahler Coefficients Set Filter
open scoped Topology Manifold ContDiff Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4400

attribute [local instance] Gamma.SurfaceModel.paired Gamma.SurfaceModel.manifold

/-- Strict version of the diagonal calculation in the comparison
of the two normalizations of the complex Hessian. -/
private theorem strict_matrix {f : H 2 → ℝ} {z : H 2} (hf : ContDiffAt ℝ 2 f z)
    (hp : ∀ u ≠ 0, 0 < thetaEntry (Connection.ddc f z) u) :
    (Levi.hessian (Hypersurface.lift f) z).PosDef := by
  have ht : (Levi.hessian (Hypersurface.lift f) z)ᵀ.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
      (Levi.hessian_real (smooth_lift hf) (.of_forall (lift_real f))).transpose
    intro u hu
    change 0 < OneOne.h (Levi.hessian (Hypersurface.lift f) z) u u
    have he : OneOne.h (Levi.hessian (Hypersurface.lift f) z) u u =
        Hypersurface.form f z u u := (Levi.levi_matrix (smooth_lift hf) u u).symm
    rw [he,Complex.pos_iff,levi_diagonal hf]
    exact ⟨mul_pos Real.pi_pos (hp u hu), by rw [form_real_diag hf, Complex.ofReal_im]⟩
  simpa using ht.transpose

variable {X : Type} [TopologicalSpace X] {A : Atlas X} (h : A.Pure 2)

/-- The two open submanifold charts give the same Levi form at the
point. This transports the sign on every nonzero tangent vector. -/
private theorem strong_restrict (O : TopologicalSpace.Opens X) (φ : X → ℝ) :
    letI := h.charted
    letI := (Atlas.open_pure h O).charted
    ANNS.ChapterV.Strong (O : Set X) φ →
    ContMDiff 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ (φ ∘ (Subtype.val : O → X)) ∧
      ∀ x : O, (complexHessian 2 (φ ∘ Subtype.val) x).PosDef := by
  let := h.charted
  let := (Atlas.open_pure h O).charted
  intro hp
  have hs (x : O) : SmoothAt (H 2) (φ ∘ Subtype.val) x := by
    apply (Native.open_jet h φ x).1.mpr
    apply Coordinates.smooth_pull
    exact (hp.1.contMDiffAt (O.isOpen.mem_nhds x.property)).comp
      (f := (id : X → X)) x.val (Gamma.SurfaceModel.toPairReal x.val)
  constructor
  · intro x
    rw [contMDiffAt_iff]
    simp only [extChartAt_model_space_eq_id, modelWithCornersSelf_coe, range_id,
      contDiffWithinAt_univ]
    exact ⟨(hs x).continuous,hs x⟩
  · intro x
    apply strict_matrix (hs x).two
    change ∀ u ≠ 0, 0 < thetaEntry (levi (H 2) (φ ∘ Subtype.val) x) u
    rw [(Native.open_jet h φ x).2.2]
    exact Gamma.SurfaceModel.levi_pos O.isOpen hp x.property

/-- Apply the existence theorem for every real exponent above the type.
For the two-sided estimate, take the defining equation in a member of
the ANNS system of order m through the given point. -/
theorem upper_of_anns [T2Space X] {Y : Set X} (hY : IsClosed Y) (m : ℕ)
    (hc : IsConnected Y) (hk : IsCompact Y) :
    letI := h.charted
    letI := h.complex ∞
    Smooth Y → FiniteType Y m → UedaUpperTransverse h hY m := by
  let := h.charted
  let := h.complex ∞
  intro hs hf β hβ
  obtain ⟨U,φ,hU,hu,hφ,_,ht⟩ := ANNS.ChapterV.theorem_4_6_factor hs hk hc hf hβ
  refine ⟨U,hU,hu,?_⟩
  intro P
  let := (Atlas.open_pure h P).charted
  intro p
  obtain ⟨hsφ,hpos⟩ := strong_restrict h P φ hφ
  refine ⟨φ ∘ p,hsφ,hpos,?_⟩
  obtain ⟨J,Ω,S,_⟩ := hf.2.1
  intro y hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp (S.covers hy)
  let D := ANNS.ChapterV.equation S.toCover j ⟨y,hy⟩ hj
  obtain ⟨c,C,hc',hC,hb⟩ := (ht _ D).bounds
  refine ⟨Gamma.SurfaceModel.transverse hs S j,hj,c,C,hc',hC,?_⟩
  have ha : Tendsto p (comap p (𝓝 y)) (𝓝[Yᶜ] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap,Eventually.of_forall fun x => x.property.2⟩
  exact (ha.eventually hb).mono fun _ hx => hx.2

end DivisorNeighborhoods.VersionSeven
