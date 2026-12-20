module

public import Bridges.Normalized.NormalBundle
public import Bridges.Normalized.TubePartition

/-!
# Smooth transverse coordinates for the tubular chart of Lemma 3.1

Average the first-order equations in one normal frame using a smooth
partition near the curve. The quadratic remainder ensures that the
normal derivative is unchanged.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Tube
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ChapterIV.SmoothCurve
open Set Filter Bundle
open scoped Bundle Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4500

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X] {C : Set X}

/-- The map to the normal bundle in coordinates over the given projection. -/
structure Coordinates (C : Set X) (r : X → C) where
  J : Type
  U : J → Set C
  opened : ∀ j, IsOpen (U j)
  index : C → J
  member : ∀ b, b ∈ U (index b)
  t : Ueda.Flat.Cocycle U
  u : J → VersionSeven.CurveEquations.Transverse C
  sub : ∀ j (b : C), b ∈ U j → b.val ∈ (u j).V
  w : J → X → ℂ
  change : ∀ j k x, r x ∈ U j → r x ∈ U k →
    w j x = t.toComplex U j k (r x) * w k x
  factor : ∀ j (b : C), b ∈ U j →
    ∃ g : X → ℂ, (∀ᶠ x in 𝓝 b.val, ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,ℂ) ∞ g x) ∧
      g b.val = 1 ∧ ∀ᶠ y in 𝓝 b.val, w j y = (u j).f y * g y

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

variable [IsManifold 𝓘(ℂ,H 2) ∞ X] [T2Space X]

theorem coordinates (r : X → C) (hr : Continuous r) (fixr : ∀ b : C, r b.val = b)
    (hs : Smooth C) (hc : IsCompact C) (h₁ : HasOrder C 1) :
    Nonempty (Coordinates C r) := by
  classical
  let := Gluing.real_manifold (H 2) X
  obtain ⟨J,Ω,A,hA⟩ := h₁
  obtain ⟨s,hs'⟩ := hc.elim_finite_subcover A.domain A.isOpen A.covers
  let U : ↥s → Set C := fun j => Subtype.val ⁻¹' A.domain j.val
  have ho (j : ↥s) : IsOpen (U j) := (A.isOpen j.val).preimage continuous_subtypeVal
  have cover (x : C) : ∃ j, x ∈ U j := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs' x.property)
    exact ⟨⟨i,hi⟩,hx⟩
  choose i hi using cover

  let t := Ueda.Flat.Cocycle.ofComplex U (fun j k y => A.transition j.val k.val y.val)
    (fun j k y hj hk => A.unit_norm _ _ _ ⟨hj,hk⟩)
    (fun j k => (A.locally_constant j.val k.val).comp_continuous
      (f := fun x : ↥(U j ∩ U k) => (⟨x.val.val,x.property⟩ :
        ↥(A.domain j.val ∩ A.domain k.val)))
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _))
    (fun _ _ _ _ hj hk hl => A.cocycle _ _ _ _ ⟨⟨hj,hk⟩,hl⟩)
  let V (j : ↥s) := A.domain j.val ∩ r ⁻¹' U j
  have hV (j : ↥s) : IsOpen (V j) := (A.isOpen j.val).inter ((ho j).preimage hr)
  have hcov : C ⊆ ⋃ j, V j := by
    intro x hx
    let b : C := ⟨x,hx⟩
    refine mem_iUnion.mpr ⟨i b,hi b,?_⟩
    change r b.val ∈ U (i b)
    rw [fixr]
    exact hi b
  obtain ⟨K,_,ι,ρ,hρ⟩ := partition hc V hV hcov
  let a (j : ↥s) := SurfaceModel.transverse hs A j.val
  let w (j : ↥s) (x : X) :=
    ∑ l : K, ρ l x • (t.toComplex U j (ι l) (r x) * (a (ι l)).f x)
  refine ⟨⟨↥s,U,ho,i,hi,t,a,fun _ _ h => h,w,?_,?_⟩⟩
  · intro j k x hj hk
    unfold w
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : ρ l x = 0
    · simp [hl]
    have hm : r x ∈ U (ι l) := (hρ l (subset_tsupport _ hl)).2
    rw [mul_smul_comm,← mul_assoc,t.toComplex_law U j k (ι l) _ ⟨⟨hj,hk⟩,hm⟩]
  intro j b hj
  have hz := ((a j).locus b.val hj).mp b.property
  have hu : ∀ᶠ x in 𝓝 b.val, ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,ℂ) ∞ (a j).f x :=
    ((a j).isOpen.eventually_mem hj).mono fun _ hx =>
      Patching.real_smooth ((a j).hol.contMDiffAt ((a j).isOpen.mem_nhds hx))
  have hterm (l : K) : ∃ g : X → ℂ,
      (∀ᶠ x in 𝓝 b.val, ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,ℂ) ∞ g x) ∧ g b.val = 1 ∧
      ∀ᶠ x in 𝓝 b.val, ρ l x • (t.toComplex U j (ι l) (r x) * (a (ι l)).f x) =
        (a j).f x * (ρ l x • g x) := by
    let k := ι l
    by_cases hh : b.val ∈ tsupport (ρ l)
    · have hk : b ∈ U k := (hρ l hh).1
      have hx : b.val ∈ C ∩ (A.domain j.val ∩ A.domain k.val) := ⟨b.property,hj,hk⟩
      obtain ⟨g,hg,he⟩ :=
        (SurfaceModel.order_iff A.toCover j.val k.val b.val hx _ 1).mp (hA _ _ _ hx)
      have ht : ∀ᶠ y in 𝓝 b.val, t.toComplex U j k (r y) = A.transition j.val k.val b.val := by
        have hr' : Tendsto r (𝓝 b.val) (𝓝 b) := by
          simpa only [fixr] using (hr.continuousAt (x := b.val)).tendsto
        filter_upwards [hr'.eventually (locally ho t j k b hj hk)] with y hy
        rw [hy,t.toComplex_on U _ _ _ hj hk]
        rfl
      refine ⟨fun x => 1 + (a j).f x * g x,?_,by simp [hz],?_⟩
      · filter_upwards [hu,hg] with x hux hgx
        have hm : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) := contDiff_fst.mul contDiff_snd
        exact contMDiffAt_const.add (hm.contDiffAt.comp_contMDiffAt
          (hux.prodMk_space (Patching.real_smooth hgx)))
      filter_upwards [ht,he] with x htx hex
      rw [htx,mul_smul_comm]
      congr 1
      change A.transition j.val k.val b.val * A.coord k.val x =
        A.coord j.val x * (1 + A.coord j.val x * g x)
      rw [sub_eq_iff_eq_add.mp hex]
      ring
    refine ⟨fun _ => 1,Eventually.of_forall fun _ => contMDiffAt_const,rfl,?_⟩
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hh] with x hx
    simp [show ρ l x = 0 from hx]
  choose g hg h1 he using hterm
  refine ⟨fun x => ∑ k, ρ k x • g k x,?_,?_,?_⟩
  · filter_upwards [eventually_all.mpr hg] with x hx
    exact ContMDiffAt.sum fun k _ => ((ρ k).contMDiff x).smul (hx k)
  · simp_rw [h1]
    rw [← Finset.sum_smul,← finsum_eq_sum_of_fintype,ρ.sum_eq_one b.property,one_smul]
  filter_upwards [eventually_all.mpr he] with x hx
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => hx k

end DivisorNeighborhoods.Gamma.Tube
