module

public import Bridges.TraceSublevelErrorV7

/-!
# Boundary forms and the two integrations by parts in Lemma 2.3
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter Bidegree OneOne
open scoped Manifold Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ}

open Coefficients Forms

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H n) X}
    {m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))}

variable {U : Set X} {P : SteinPotential n U} {l : ℕ}

/-- Read the top degree coefficient after multiplying by the outward
conormal of the regular level. -/
def outward (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n)))
    (P : SteinPotential n U) (l : ℕ) (w : m.B) (x : frontier (P.sublevel l)) : ℝ :=
  (m.top x.val (P.normal l x * m.ev x.val w)).re

/-- The two Stokes maps on all ambient forms. The measure includes
1/(n−2)! and the normal is dρ, as in the boundary computation of Lemma 2.2. -/
structure BoundaryIntegration (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n)))
    (P : SteinPotential n U) (l : ℕ) where
  σ : Measure (frontier (P.sublevel l))
  topC : frontier (P.sublevel l) → Total (H n) →+ ℝ
  stokes : ∀ w, bulk m (P.compactly_contained l).1 (m.D.d w) =
    ∫ x, outward m P l w x ∂σ
  stokesC : ∀ w, bulk m (P.compactly_contained l).1 (m.D.dc w) =
    ∫ x, topC x (m.ev x.val w) ∂σ

namespace BoundaryIntegration

variable (G : BoundaryIntegration m P l) (u : smoothTests (H n) X)
    {φ : X → ℝ} (hφ : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ φ)

include hφ in
theorem rules (h0 : ∀ x ∈ frontier (P.sublevel l), u.val x = 0)
    (G : BoundaryIntegration m P l) :
    DirichletStokes m.D (m.lift u.val) (m.lift φ) (m.Ω ^ (n-2))
      (bulk m (P.compactly_contained l).1) := by
  have hu : Regular (H n) (id : X → X) u.val := fun x => Coordinates.smooth_pull (u.val.contMDiff x)
  have hv : Regular (H n) (id : X → X) φ := fun x => Coordinates.smooth_pull (hφ x)
  have hz (x : frontier (P.sublevel l)) : m.ev x.val (m.lift u.val) = 0 := by
    rw [m.value hu,id_eq,h0 x.val x.property,Complex.ofReal_zero,put_scalar,map_zero]
  refine ⟨m.d_omega_power _,dc_power m _,m.even hu,m.even hv,?_,?_,?_,?_⟩
  · apply m.faithful
    intro x
    rw [map_mul,map_neg,map_mul,m.dc hu,m.d hv,one_swap]
  · apply m.faithful
    intro x
    rw [map_mul,map_mul,m.ddc hu,m.ddc hv]
    exact (two_commute _ _).eq
  · intro w
    rw [G.stokes]
    simp [outward,hz]
  · intro w
    rw [G.stokesC]
    simp [hz]

variable {Ω : TopologicalSpace.Opens X} [ChartedSpace (H n) Ω]
    [IsManifold 𝓘(ℂ,H n) ∞ Ω] {κ : Kahler.Form (H n) Ω}

include G hφ in
/-- Record the boundary term with its sign before using pseudoconvexity. -/
theorem weighted (hn : 2 ≤ n) (hω : Restriction k κ) (hi : U ⊆ Ω)
    (h0 : ∀ x ∈ frontier (P.sublevel l), u.val x = 0) :
    (∫ x in P.sublevel l, φ x * density κ (u.val ∘ Subtype.val) x ∂μ) =
      (∫ x, φ x.val * outward m P l (m.D.dc (m.lift u.val) *
        (m.D.ddc (m.lift u.val) * m.Ω ^ (n-2))) x ∂G.σ) -
      bulk m (P.compactly_contained l).1 (errorFormAt m u.val φ) := by
  have hv : Regular (H n) (id : X → X) φ := fun x => Coordinates.smooth_pull (hφ x)
  have h := quadratic_integrals m hn hω (P.sublevel_open l) (P.compactly_contained l).1
    (fun _ hx => hi hx.1) u.val.contMDiff hφ
  rw [h.2,squareForm,weighted_dirichlet_stokes (rules u hφ h0 G),G.stokes,errorFormAt]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [outward,outward,map_mul (m.ev x.val),m.value hv,id_eq,put_scalar,← Algebra.smul_def,
    mul_smul_comm,map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero]

include G hφ in
/-- Construct the input of the v7 boundary sign calculation using the
ambient forms, the true sublevel integral and the actual level frontier. -/
theorem sublevel (hn : 2 ≤ n) (hω : Restriction k κ) (hi : U ⊆ Ω)
    (h0 : ∀ x ∈ frontier (P.sublevel l), u.val x = 0) (hp : ∀ x, 0 ≤ φ x)
    {e : ℝ} (he : e = bulk m (P.compactly_contained l).1 (errorFormAt m u.val φ)) :
    Nonempty (SublevelStokes P l
      (∫ x in P.sublevel l, density κ (u.val ∘ Subtype.val) x ∂μ)
      (∫ x in P.sublevel l, φ x * density κ (u.val ∘ Subtype.val) x ∂μ) e) := by
  have hu : Regular (H n) (id : X → X) u.val := fun x => Coordinates.smooth_pull (u.val.contMDiff x)
  have hv : Regular (H n) (id : X → X) φ := fun x => Coordinates.smooth_pull (hφ x)
  have h := quadratic_integrals m hn hω (P.sublevel_open l) (P.compactly_contained l).1
    (fun _ hx => hi hx.1) u.val.contMDiff hφ
  have hs := rules u hφ h0 G
  refine ⟨{
    dimension := hn
    A := m.B
    D := m.D
    u := m.lift u.val
    φ := m.lift φ
    B := m.Ω ^ (n-2)
    I := bulk m (P.compactly_contained l).1
    closed := hs.closed
    closedC := hs.closedC
    even_u := hs.even_u
    even_φ := hs.even_φ
    cross := hs.cross
    commute := hs.commute
    quadratic := h.1
    quadratic_weight := h.2
    remainder := he
    σ := G.σ
    ev := fun x => m.ev x.val
    b := fun x => k.frame (LinearEquiv.refl ℂ (H n)) x.val
    top := fun x => Complex.reCLM.toLinearMap.toAddMonoidHom.comp (m.top x.val).toAddMonoidHom
    topC := G.topC
    normalized := ?_
    stokes := G.stokes
    stokesC := G.stokesC
    f := fun x => localFn (H n) u.val x.val
    smooth := fun x => (hu x.val).two
    vanish := ?_
    value := ?_
    dc := fun x => m.dc hu x.val
    ddc := fun x => m.ddc hu x.val
    omega := ?_
    weight := fun x => φ x.val
    weight_nonneg := fun x => hp _
    weight_value := fun x => m.value hv x.val }⟩
  · intro x a
    change (m.top x.val ((a : ℂ) • vol _)).re = a
    have hw := m.omega_eval x.val
    rw [id_eq] at hw
    rw [map_smul,vol,← hw,m.normal,smul_eq_mul,mul_one,Complex.ofReal_re]
  · intro x
    exact Eventually.of_forall fun y hy => h0 _ hy
  · intro x
    rw [m.value hu,SteinPotential.center,localFn_center]
    rfl
  · intro x
    rw [map_pow,m.omega_eval]
    rfl

end BoundaryIntegration

end DivisorNeighborhoods.Trace.Tensor
