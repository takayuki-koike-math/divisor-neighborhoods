module

public import Bridges.ProofV7Integrals

/-!
# Rigidity above a fixed level in the open Kähler neighborhood

All functions and their growth radii may live on this open manifold.
The relatively compact domain is chosen even before the function.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic FlatNear onDivisor FlatOnSupport)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}

open MeasureTheory Exterior
variable {u : X → ℝ} {Y : Set X} {μ : ℕ}

variable {O : TopologicalSpace.Opens X} {V : Set O} {v : O → ℝ}


variable {L : Set O}

/-- The threshold is independent of the two metrics and both exponents.
Each power of the divisor is tested separately. -/
theorem rigidity_local (hne : D ≠ 0) (hn : 2 ≤ n)
    (hO : supportOf A D ⊆ O) (w : Fundamental.PositiveForm (Atlas.open_pure h O)) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hL : IsOpen L) (hi : Shrink.inside O (supportOf A D) ⊆ L) :
    let g := Atlas.open_pure h O
    letI := g.charted
    let Y := Shrink.inside O (supportOf A D)
    ∃ V : Set O, IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ L ∧
      ∀ Φ : O → ℝ, ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (L \ Y) →
      Plurisubharmonic g Φ (L \ Y) →
      ∃ C : ℝ, 0 < C ∧ ∀ (m₀ : (lineOver A D O).data.Metric) (μ : ℕ) (β : ℝ), 0 ≤ β →
        (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y, Φ x ≤ B * radiusOver O hd m₀ x ^ (-β)) →
        β + 1 ≤ (μ : ℝ) → Line.classThick A D (2*μ) ∈ Line.unitaryThickClasses h hd (2*μ) →
        ∀ x ∈ V \ Y, C < Φ x → LeviConstraint n Φ x ∧
          (diff (H n) Φ x ≠ 0 → ∃! r : ℝ, 0 ≤ r ∧
            levi (H n) Φ x = (r : ℂ) • radialForm (diff (H n) Φ x)) := by
  intro g
  let := g.charted
  intro Y
  obtain ⟨hex,_,_,V,_,ho,hy,hK,hl,_,_,_,_,hall⟩ :=
    localForms_and_mass h hd hne hn hO w hw hY hL hi
  refine ⟨V,ho,hy,hK,hl,?_⟩
  intro Φ hs hp
  obtain ⟨b,hb,hh⟩ := hall Φ hs
  refine ⟨b+1,by positivity,?_⟩
  intro m₀ μ β hβ hg hgap he x hx hc
  have hμ : 0 < μ := by exact_mod_cast (show (0:ℝ) < (μ:ℝ) by linarith)
  obtain ⟨m,hm⟩ := hex μ hμ he
  have hxL : x ∈ L \ Y := ⟨hl (subset_closure hx.1),hx.2⟩
  have hLY := hL.sdiff (Shrink.compact hO hY).isClosed
  have hu := (smooth_psh_iff g hLY).mpr ⟨hs,hp⟩
  have hf := hu.at_point hLY hxL
  have hn' := hu.semipos x hxL
  have hr : (complexHessian n Φ x).rank ≤ 1 ∧ RegularFlat (H n) Φ x := by
    rw [hessian_rank hf,hf.complexRank_eq]
    apply hf.high hn' _ hc
    intro c hcb
    obtain ⟨⟨ν,hν,_⟩,hν'⟩ :=
      ((hh c hcb).2.2.2.2 hp).2 m₀ m μ β hm hβ hg hgap
    have h := (((hν' ν hν).2.2.2 x hx).2.1)
    have hf' := hf.comp (Cutoff.smooth_truncate c)
    rwa [hessian_rank hf',hf'.complexRank_eq] at h
  exact ⟨(constraint_iff_flat hf hn').mpr hr,(regularFlat_iff hf hn').mp hr.2⟩

end DivisorNeighborhoods.VersionSeven
