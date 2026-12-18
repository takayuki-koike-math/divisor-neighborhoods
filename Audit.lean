import DivisorNeighborhoods

/-!
Run with `lake env lean Audit.lean`. Inspect theorem types as well as axioms.
An explicit geometric hypothesis is part of a type and will not appear in
the output of `#print axioms`.
-/

open DivisorNeighborhoods MeasureTheory Filter
open scoped ENNReal Topology

#check Trace.intersection_of_local_exhaustions
#check Gamma.dense_gamma_parameters
#check Growth.obstruction_at_order
#check Growth.coverType_eq_infimum
#check Growth.tangential_zero
#check Mass.BandData.key_on_band
#check Mass.mass_zero_at_endpoint
#check Growth.MetricInput.endpoint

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
#print axioms Growth.obstruction_at_order
#print axioms Growth.finite_type
#print axioms Growth.coverType_eq_infimum
#print axioms Growth.tangential_zero
#print axioms Mass.measurable_band
#print axioms Mass.band_measure_tendsto
#print axioms Mass.band_volume_tendsto
#print axioms Mass.second_on_band
#print axioms Mass.BandData.radial_bound
#print axioms Mass.BandData.trace_bound
#print axioms Mass.BandData.key_on_band
#print axioms Mass.height_empty
#print axioms Mass.height_bounds
#print axioms Mass.BandData.exponential_on_band
#print axioms Mass.weighted_band_tendsto
#print axioms Mass.mass_zero_of_weighted_bands
#print axioms Mass.mass_zero_at_endpoint
#print axioms Growth.MetricInput.band_power
#print axioms Growth.MetricInput.endpoint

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
