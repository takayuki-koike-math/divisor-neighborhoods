module

public import Bridges.SupportLocalTopology
public import Bridges.SupportLimit
public import Bridges.SupportDescent

/-! # Comparison on the possibly singular reduced support

This verifies the hypothesis of ANNS II.3.81 for the space that carries
the restricted divisor line. The only retractions used are local, in
coordinates. ANNS III.2.57 gives the length bound for their construction.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace

open Set Filter Topology
open ANNS ANNS.ChapterII ANNS.ChapterIII
open OrderedCech OrderedCech.TopologicalComparison
open ComplexTangent ComplexGeometry AnalyticGeometry Lecture
attribute [local instance] OrderedCech.has_ext
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000

/-- The coordinate space of the divisor has the product norm. Use a
Euclidean norm for the gradient and transport the local retraction back. -/
private theorem retract_in_coordinates (n : ℕ) : AnalyticZeroRetracts (H n) := by
  intro a f hf ha hn
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ (H n))) ≃L[ℝ] H n :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let b := e.symm a
  have he : e b = a := e.apply_symm_apply a
  have hf' : AnalyticAt ℝ (f ∘ e) b :=
    (show AnalyticAt ℝ f (e b) by rwa [he]).comp (e.analyticAt b)
  have h0 : (f ∘ e) b = 0 := by rw [Function.comp_apply,he,ha]
  obtain ⟨T,φ,hp,hz,hs⟩ := analytic_descent_step hf' h0 (fun x => hn (e x))
  obtain ⟨r,hr⟩ := retract_of_descent h0 T φ hp hz hs
  refine ⟨e ∘ r ∘ e.symm,?_⟩
  filter_upwards [(e.symm.continuous.tendsto a).eventually hr] with x hx
  refine ⟨e.continuous.continuousAt.comp (hx.1.comp e.symm.continuous.continuousAt),
    hx.2.1,fun h => ?_⟩
  have h' : (f ∘ e) (e.symm x) = 0 := by
    rwa [Function.comp_apply,e.apply_symm_apply]
  simp only [Function.comp_apply,hx.2.2 h',e.apply_symm_apply]

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (p : A.Pure n) (D : Weil.Divisor A.object)
    (hd : Weil.Effective D) (hk : IsCompact (supportOf A D))

include p hd in
/-- No smoothness or irreducibility is required of the zero set. -/
theorem divisor_support_locally_contractible : LocallyContractibleSpace (supportOf A D) :=
  support_lc p D hd (retract_in_coordinates n)

include p hd in
/-- Apply ANNS II.3.81 to the same comparison map as in the definition of
the singular Chern class. -/
theorem compares_of_divisor : ComparesInDegreeTwo (supportOf A D) hk := by
  let : CompactSpace (supportOf A D) := isCompact_iff_compactSpace.mp hk
  exact (SingularEdge.sheafMap_bijective (X := TopCat.of (supportOf A D))
    (divisor_support_locally_contractible p D hd) ℝ 2).injective

/-- Equivalence of the two vanishing conditions on the reduced support. -/
theorem real_chern_zero_iff_singular :
    RealChernZero p D hd hk ↔ SingularRealChernZero p D hd hk :=
  ⟨real_to_singular p D hd hk,real_of_singular p D hd hk (compares_of_divisor p D hd hk)⟩

end DivisorNeighborhoods.Trace
