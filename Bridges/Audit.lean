module

import Bridges.Reduction
import Bridges.Assembly
import Bridges.Comparison
import Bridges.Curvature
import Bridges.Tube
import Bridges.Weights

/-! Entry points for the cross-library build. Hypotheses must be checked
in the types, independently of the axiom list. -/

open DivisorNeighborhoods

#check Flat.exists_comparison_jet
#check Comparison.transition_near
#check Tube.hasBasis_of_normal
#check Curvature.band_bounds
#check Atlas.tangential_zero
#check Assembly.obstruction
#check Gluing.lemma_4_1
#check Reduction.obstruction
#check Reduction.finite_type

#print axioms Flat.exists_comparison_jet
#print axioms Flat.LineCocycle.analytic
#print axioms Flat.CenterGenerator.restriction_preserves_generator
#print axioms Jet.exists_unitLift
#print axioms Jet.DivisorData.fromStalk_surjective
#print axioms Jet.Generator.finite_lifts
#print axioms Jet.Generator.transition_factorization
#print axioms Germs.reduced_eq_radical
#print axioms Germs.cofinal
#print axioms Comparison.stalkEquiv
#print axioms Comparison.divisorData
#print axioms Comparison.cofinal
#print axioms Comparison.transition_near
#print axioms Weights.metric_change
#print axioms Weights.log_of_transition
#print axioms Weights.potential_factor
#print axioms Weights.dbar_factor
#print axioms Weights.dbar_glue
#print axioms Curvature.curvature_bound
#print axioms Curvature.weight_bound
#print axioms Curvature.band_bounds
#print axioms Metric.squared_comparison
#print axioms Metric.band_approach
#print axioms Metric.exponents_eq
#print axioms Metric.metricInput_of_forms
#print axioms Tube.high_levels_of_normal
#print axioms Tube.hasBasis_of_normal
#print axioms Atlas.Representation.transfer
#print axioms Atlas.smooth_estimate
#print axioms Atlas.tangential_zero
#print axioms Assembly.adapted_of_extension
#print axioms Assembly.obstruction

#print axioms Patching.t_law
#print axioms Patching.t_center
#print axioms Patching.t_factor_on
#print axioms Patching.metric_change
#print axioms Patching.smoothOn
#print axioms Coordinates.analytic_pull
#print axioms Gluing.exists_partition
#print axioms Gluing.scale_sq
#print axioms Gluing.Presentation.factor_smooth
#print axioms Gluing.Presentation.unchanged
#print axioms Gluing.Presentation.patch
#print axioms Gluing.Presentation.section_metric
#print axioms Connection.eta_factor
#print axioms Connection.iTheta_eq_extDeriv
#print axioms Connection.theta_eq_ddc_weight
#print axioms Connection.curvature_bound
#print axioms Connection.band_bounds
#print axioms Connection.potential_glue
#print axioms Connection.theta_closed
#print axioms Connection.ddc_pullback
#print axioms Gluing.Presentation.local_potential
#print axioms Gluing.Presentation.chart_bound
#print axioms Gluing.Presentation.uniform
#print axioms Gluing.Presentation.smooth_closed_in_chart
#print axioms Gluing.Presentation.curvature_on_overlaps
#print axioms Gluing.Presentation.smooth_on_cover
#print axioms Gluing.Presentation.reference_bounds_unit
#print axioms Gluing.lemma_4_1
#print axioms Coefficients.Length.bound
#print axioms Coefficients.cutoff_bounds
#print axioms Coefficients.Evaluation.off_band
#print axioms Coefficients.Frame.wedges
#print axioms Coefficients.Axes.wedges
#print axioms Coefficients.levels_of_axes
#print axioms Reduction.chart_estimates
#print axioms Reduction.obstruction
#print axioms Reduction.finite_type
