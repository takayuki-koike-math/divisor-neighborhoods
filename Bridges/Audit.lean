module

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
