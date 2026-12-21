module

public import Bridges.Normalized.SmoothCurve
public import ANNSUeda.Order

/-!
# Local factorization in the definition of order

The chosen equation generates the ideal of the curve in the local ring.
Represent the quotient by a holomorphic function near the overlap point
and compare the two preferred models of the same surface.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.SurfaceModel
open ANNS.ChapterIII ComplexTangent ANNS.ChapterIV.SmoothCurve Filter Set
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

attribute [local instance] paired manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    [IsManifold 𝓘(ℂ,H 2) ∞ X] {C Ω : Set X} {J : Type}

/-- The pointwise condition in ANNS (311) is the local equation of
order n in the paper, with exactly the same multiplier at the chosen point. -/
theorem order_iff (A : Cover C J Ω) (j k : J) (x : X)
    (h : x ∈ C ∩ (A.domain j ∩ A.domain k)) (c : ℂ) (n : ℕ) :
    scalar x c * germ A k x h.2.2 - germ A j x h.2.1 ∈ ideal C x ^ (n+1) ↔
    ∃ g : X → ℂ, (∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ g y) ∧
      ∀ᶠ y in 𝓝 x, c * A.coord k y - A.coord j y = (A.coord j y)^(n+1) * g y := by
  have hgen : ideal C x = Ideal.span {germ A j x h.2.1} :=
    (A.generates j x ⟨h.1,h.2.1⟩).symm
  rw [hgen,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  unfold germ
  rw [← Ueda.Main.scalarPointGerm_pow]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨g,hg,hol⟩ := q.property
    refine ⟨g,?_,?_⟩
    · rw [nhdsSet_singleton] at hol
      exact hol.mono fun y hy => hy.comp y (toPair y)
    · have he := congrArg Subtype.val hq
      change ((fun y => c * A.coord k y - A.coord j y) : Germ (𝓝ˢ ({x} : Set X)) ℂ) =
        ((fun y => A.coord j y ^ (n+1)) : Germ (𝓝ˢ ({x} : Set X)) ℂ) * q.val at he
      rw [← hg] at he
      change ((fun y => c * A.coord k y - A.coord j y) : Germ (𝓝ˢ ({x} : Set X)) ℂ) =
        ((fun y => A.coord j y ^ (n+1) * g y) : Germ (𝓝ˢ ({x} : Set X)) ℂ) at he
      simpa only [nhdsSet_singleton,Filter.EventuallyEq] using (Germ.coe_eq.mp he)
  · rintro ⟨g,hg,he⟩
    have hol : ∀ᶠ y in 𝓝ˢ ({x} : Set X), ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g y := by
      rw [nhdsSet_singleton]
      exact hg.mono fun y hy => hy.comp y (ofPair y)
    refine ⟨⟨↑g,g,rfl,hol⟩,?_⟩
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    change ∀ᶠ y in 𝓝ˢ ({x} : Set X), c * A.coord k y - A.coord j y = A.coord j y ^ (n+1) * g y
    rwa [nhdsSet_singleton]

end DivisorNeighborhoods.Gamma.SurfaceModel
