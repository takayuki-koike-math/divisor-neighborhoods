import DivisorNeighborhoods

/-!
Run with `lake env lean Audit.lean`. Inspect theorem types as well as axioms.
An explicit geometric hypothesis is part of a type and will not appear in
the output of `#print axioms`.
-/

open DivisorNeighborhoods MeasureTheory Filter
open scoped ENNReal Topology

#check Trace.DirichletExhaustion.toSmooth
#check Trace.intersection_of_dirichlet_exhaustions
#check Gamma.UedaChart.hasBasis
#check Gamma.lemma_3_1
#check Gamma.dense_gamma_parameters_v7
#print axioms Trace.dirichlet_convergence_of_mem_closure
#print axioms Trace.hessian_subsequence
#print axioms Trace.DirichletExhaustion.toSmooth
#print axioms Trace.hessian_nonneg_of_dirichlet_exhaustions
#print axioms Trace.intersection_of_dirichlet_exhaustions
#print axioms Gamma.UedaChart.normal_form
#print axioms Gamma.UedaChart.superlevel_eq
#print axioms Gamma.UedaChart.disk_eq
#print axioms Gamma.UedaChart.closure_disk
#print axioms Gamma.UedaChart.frontier_superlevel
#print axioms Gamma.UedaChart.hasBasis
#print axioms Gamma.FiniteTypeData.hasBasis
#print axioms Gamma.transport_of_fiberCharts
#print axioms Gamma.lemma_3_1
#print axioms Gamma.dense_gamma_parameters_v7

#check Trace.intersection_of_local_exhaustions
#check Gamma.dense_gamma_parameters
#check Growth.coverType_eq_top
#check Growth.coverType_eq_infimum
#check Growth.tangential_zero
#print axioms Trace.weak_dirichlet
#print axioms Trace.smooth_estimate
#print axioms Trace.intersection_of_local_exhaustions
#print axioms Levels.regular_level_basis
#print axioms Gamma.iterate_ne_id_germ
#print axioms Gamma.dense_gamma_parameters
#print axioms Gamma.BoundedPSH.ne_top
#print axioms Collar.radial_identity
#print axioms Collar.connected_high_levels
#print axioms Collar.compact_high_levels
#print axioms Ideals.restrict_at_order
#print axioms Frames.restrict
#print axioms Cutoff.exists_truncation
#print axioms Forms.Calculus.band_identity
#print axioms Transfer.band_estimates
#print axioms Growth.MetricInput.of_forms
#print axioms Mass.mass_zero_of_power_growth
#print axioms Mass.regular_tendsto
#print axioms Mass.regular_zero
#print axioms Growth.coverType_eq_top
#print axioms Growth.finite_type
#print axioms Growth.coverType_eq_infimum
#print axioms Growth.tangential_zero
/- Small checks of the conventions and of the distinction in (4.17). -/

-- With maximum multiplicity 3 and μ = 4, the reduced order is 26.
example : Ideals.orderFor 3 4 = 26 := by decide

-- The empty set of growth exponents has infimum ∞.
example : sInf (∅ : Set ℝ≥0∞) = ∞ := sInf_empty

-- At the scalar level monotone convergence alone need not give zero.
-- This is a test of the measure argument, not a geometric example.
example :
    Tendsto (fun t : ℝ =>
      ∫⁻ _x in {_x : ℝ | (0 : ℝ) < t}, (1 : ℝ≥0∞) ∂Measure.dirac (0 : ℝ))
      atTop (𝓝 1) := by
  simpa using Mass.sublevel_tendsto (Measure.dirac (0 : ℝ)) (fun _ => 1) (fun _ => 0)
