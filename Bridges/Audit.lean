module

import Bridges.Corollary43
import Bridges.Calibration
import Bridges.UniformOrder
import Bridges.Equation417
import Bridges.Reduction
import Bridges.Assembly
import Bridges.Comparison
import Bridges.Curvature
import Bridges.Tube
import Bridges.Weights

/-! Entry points for the cross-library build. Hypotheses must be checked
in the types, independently of the axiom list. -/

open DivisorNeighborhoods

#check VersionSeven.theorem_1_3_1
#check VersionSeven.from_flat_structure
#check VersionSeven.rank_near
#check VersionSeven.first_obstruction
#check Equations.uniform_obstruction
#check Kahler.section_iff
#check Kahler.Constant.dimension_two
#check Assembly.extension_iff_lt
#check VersionSeven.equation_4_3
#check VersionSeven.equation_4_17
#check Kahler.Form.exists_unique_volume
#check Kahler.Boundary.dnfs_integral
#check Kahler.Boundary.dnfs_bulk
#check Kahler.Boundary.density_identity
#check Kahler.Boundary.high_regular
#check Equations.regular_levels
#check VersionSeven.lemma_4_2
#check Kahler.Form.zero_mass
#check Kahler.Model.localForms_of_vanish
#check VersionSeven.corollary_4_3
#check Kahler.Form.trace_identity
#check Kahler.Form.mixed_identity
#check Kahler.Form.square_identity
#check Kahler.Form.square_zero_iff
#check Kahler.lemma_4_2
#check Equations.rank_at_one_order
#check Flat.exists_comparison_jet
#check Comparison.transition_near
#check Tube.hasBasis_of_normal
#check Curvature.band_bounds
#check Atlas.tangential_zero
#check Assembly.obstruction
#check Gluing.lemma_4_1
#check Reduction.obstruction
#check Reduction.finite_type
#check Kahler.theorem13_one
#check Kahler.rank_of_extension
#check Kahler.trace_top
#check Kahler.mixed_top
#check Kahler.square_top
#check Kahler.Model.localForms
#check Kahler.Domain.finite_type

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

#print axioms Exterior.put_mul
#print axioms Exterior.Blocks.mark
#print axioms Exterior.Cells.double
#print axioms Kahler.Real11.recover
#print axioms Kahler.Real11.matrix_rank
#print axioms Kahler.Positive.unitary_spec
#print axioms Kahler.trace_top
#print axioms Kahler.mixed_top
#print axioms Kahler.square_top
#print axioms Kahler.volume_witness
#print axioms Kahler.readTop_eq
#print axioms Kahler.top_J
#print axioms Kahler.ddc_real
#print axioms Kahler.radial_entry
#print axioms Kahler.levi_chain
#print axioms Kahler.SmoothAt.truncate_pos
#print axioms Kahler.Reading.square
#print axioms Kahler.Reading.axes
#print axioms Kahler.Region.threshold
#print axioms Kahler.Region.common_cut
#print axioms Kahler.Model.level
#print axioms Kahler.Model.continuous_density
#print axioms Kahler.Model.localForms
#print axioms Kahler.rank_affine
#print axioms Kahler.rank_bound
#print axioms Kahler.obstruction
#print axioms Kahler.finite_type
#print axioms Kahler.rank_near
#print axioms Exterior.leibniz
#print axioms Exterior.GermD.unique
#print axioms Exterior.GermD.mul
#print axioms Forms.Pair.calculus
#print axioms Forms.Rule.closed_generator
#print axioms Kahler.PointFrames.primitive
#print axioms Kahler.PointFrames.primitiveC
#print axioms Kahler.PointFrames.top_continuous
#print axioms Kahler.VolumeCharts.compare
#print axioms Kahler.PointFrames.representation
#print axioms Kahler.Domain.tangent
#print axioms Kahler.Domain.d_scalar
#print axioms Kahler.Domain.d_conjugate
#print axioms Kahler.Domain.d_background
#print axioms Kahler.Domain.model
#print axioms Kahler.Domain.obstruction
#print axioms Kahler.Domain.finite_type

#print axioms Kahler.PositiveDensity.overlap
#print axioms Kahler.PositiveDensity.exists_measure
#print axioms Kahler.Domain.compatible
#print axioms Kahler.Domain.oriented
#print axioms Kahler.Domain.exists_volume
#print axioms Kahler.divided_continuous
#print axioms Kahler.volume_basis
#print axioms Kahler.window_exists
#print axioms Kahler.Window.regular
#print axioms Kahler.Window.volume_chart
#print axioms Kahler.oriented_domain
#print axioms Kahler.Region.rank_bound
#print axioms Kahler.Region.map_nearZeros
#print axioms Kahler.rank_of_extension
#print axioms Kahler.ambient_obstruction
#print axioms Kahler.finite_type_frequently
#print axioms Kahler.ambient_rank_near
#print axioms Kahler.punctured_of_ideal
#print axioms Kahler.theorem13_one

#print axioms Kahler.Form.smooth
#print axioms Kahler.Form.d_zero
#print axioms Kahler.Form.transport
#print axioms Kahler.Form.isKahler
#print axioms Kahler.SmoothAt.rank_in_basis
#print axioms Germs.slice_uniform
#print axioms Germs.multiplicity_le_order
#print axioms Germs.local_multiplicity_bound
#print axioms ChartStalk.pull_bijective
#print axioms ChartStalk.center_eq
#print axioms Equations.germ_span
#print axioms Equations.uniform_bound
#print axioms Equations.factors
#print axioms Equations.divisor_data
#print axioms Flat.LineCocycle.bundle
#print axioms Equations.zero_set
#print axioms Equations.section_continuous
#print axioms Reference.continuous_inner
#print axioms Reference.radius_sq
#print axioms EqualNormRefinement.presentation
#print axioms EqualNormRefinement.comparison
#print axioms Equations.prepare
#print axioms Equations.rank_at_one_order
#print axioms Equations.finite_type
#print axioms VersionSeven.theorem_1_3_1
#print axioms VersionSeven.from_flat_structure
#print axioms VersionSeven.rank_near

#print axioms Kahler.restore_section
#print axioms Kahler.Form.trace_identity
#print axioms Kahler.Form.square_identity
#print axioms Kahler.Form.mixed_identity
#print axioms Kahler.Form.volumeAt_ne_zero
#print axioms Kahler.Form.eigen_rank
#print axioms Kahler.Form.square_zero_iff
#print axioms Kahler.band_estimates
#print axioms Kahler.Model.bulkDensity_eq
#print axioms Kahler.lemma_4_2
#print axioms Kahler.wedge_zero_rank_le_one
#print axioms Kahler.Real11.tangent_null
#print axioms Kahler.active_truncation
#print axioms Kahler.SmoothAt.tangent
#print axioms Kahler.SmoothAt.high
#print axioms Kahler.high_levels
#print axioms Kahler.Region.high_levels
#print axioms Kahler.levels_compact
#print axioms Kahler.levels_nonempty
#print axioms Kahler.slice_of_regular
#print axioms VersionSeven.corollary_4_3

#print axioms Kahler.Model.vanish_inside_of_levi
#print axioms Kahler.Model.level_of_vanish
#print axioms Kahler.Model.mass_of_regular
#print axioms Kahler.Model.localForms_of_vanish
#print axioms Kahler.levi_of_zero
#print axioms Kahler.OuterZero.compact
#print axioms Kahler.Region.levi_cut
#print axioms Kahler.powers_on_band
#print axioms Kahler.size_I
#print axioms Kahler.unit_curvature
#print axioms Kahler.unit_gradient
#print axioms Kahler.SmallMetric.band
#print axioms Kahler.frame_of_units
#print axioms Kahler.band_estimates_of_cut
#print axioms Kahler.band_estimates_of_small
#print axioms Kahler.mass_zero_of_small
#print axioms Kahler.Form.coefficient_spec
#print axioms Kahler.Form.square_eq
#print axioms Kahler.Form.coefficient_nonneg
#print axioms Kahler.Form.exists_volume
#print axioms Kahler.Form.zero_mass
#print axioms Reference.smooth_potential
#print axioms VersionSeven.lemma_4_2

#print axioms Kahler.oriented_domain_bounded
#print axioms Kahler.Boundary.half_chart
#print axioms Kahler.Boundary.Rechart.exists_at
#print axioms Kahler.Boundary.refine_cover
#print axioms Kahler.Boundary.face_sign
#print axioms Kahler.Boundary.nonnegative_partition
#print axioms Kahler.Boundary.stokes_zero
#print axioms Kahler.Boundary.face_vanishes
#print axioms Kahler.Boundary.quadratic
#print axioms Kahler.Boundary.null_of_diagonal
#print axioms Kahler.Boundary.radial_square
#print axioms Kahler.Boundary.NormalAxis.exists_axis
#print axioms Kahler.Boundary.NormalAxis.tangent_iff
#print axioms Kahler.Boundary.NormalAxis.tangent_axis
#print axioms Kahler.Boundary.NormalAxis.tangent_span
#print axioms Kahler.Boundary.NormalAxis.trace_identity
#print axioms Kahler.Boundary.NormalAxis.trace_null
#print axioms Kahler.Boundary.outward
#print axioms Kahler.Boundary.wedge_face
#print axioms Kahler.Boundary.test_derivative
#print axioms Kahler.Boundary.density_identity
#print axioms Kahler.Boundary.density_sign
#print axioms Kahler.Boundary.ae_away
#print axioms Kahler.Boundary.restrict_integral
#print axioms Kahler.Boundary.dnfs_bulk
#print axioms Kahler.Boundary.test_support
#print axioms Kahler.Boundary.dnfs_zero
#print axioms Kahler.Boundary.regular_flat
#print axioms Kahler.Boundary.truncate_level
#print axioms Kahler.Boundary.diff_affine
#print axioms Kahler.Boundary.high_regular
#print axioms Kahler.Region.fixed_levels
#print axioms Kahler.fixed_neighborhood
#print axioms Equations.regular_levels

#print axioms VersionSeven.equation_4_3
#print axioms VersionSeven.equation_4_17
#print axioms Kahler.Form.exists_unique_volume
#print axioms Kahler.Boundary.dnfs_integral
#print axioms Kahler.VolumeCharts.compute
#print axioms Kahler.Domain.cross
#print axioms Kahler.Domain.cross_top
#print axioms Kahler.chart_weight
#print axioms Kahler.VolumeCharts.nonneg
#print axioms Kahler.VolumeCharts.transport
#print axioms Kahler.VolumeCharts.unique
#print axioms Kahler.Domain.charts
#print axioms Kahler.Domain.continuous_volume
#print axioms Kahler.Domain.volume_pos
#print axioms Kahler.Form.IsVolume.on_charts
#print axioms Kahler.Form.IsVolume.unique
#print axioms Kahler.Boundary.approach_integral
#print axioms Kahler.Boundary.approach_global
#print axioms Kahler.Boundary.strict_measure
#print axioms Kahler.Form.field_square
#print axioms Kahler.Form.chart_square
#print axioms Kahler.Form.IsVolume.continuous_coefficient
#print axioms Kahler.Boundary.flat_of_flux
#print axioms Kahler.Form.HasDNFS.integral
#print axioms Kahler.Form.IsVolume.dnfs
#print axioms Kahler.Form.HasDNFS.flat
#print axioms Kahler.Form.monotone_mass
#print axioms Kahler.Form.mass_tendsto
#print axioms Kahler.Form.HasDNFS.eq_mass
#print axioms Kahler.Form.HasDNFS.tendsto
#print axioms Kahler.OuterZero.zero_off
#print axioms Kahler.OuterZero.support_test
#print axioms Equations.puncture_nonempty

#print axioms VersionSeven.first_obstruction
#print axioms Equations.uniform_obstruction
#print axioms Kahler.section_iff
#print axioms Kahler.Constant.dimension_two
#print axioms Assembly.extension_iff_lt
#print axioms Kahler.Form.isKahlerSection
#print axioms Kahler.IsKahlerSection.adapted
#print axioms Kahler.IsKahlerSection.realize
#print axioms Kahler.omega_positive
#print axioms Kahler.Constant.chart
#print axioms Kahler.Constant.closed
#print axioms Kahler.Constant.B_symm
#print axioms Kahler.Constant.derivative
#print axioms Kahler.Constant.ddc
#print axioms Kahler.Form.coefficient_self
#print axioms Kahler.Constant.standard
#print axioms Assembly.Extension.zero
#print axioms Assembly.Extension.truncate
#print axioms Assembly.Extension.failure_mono
#print axioms Assembly.infiniteType_iff
#print axioms Assembly.obstructionOrder_eq_top
#print axioms Assembly.failed_iff_le
#print axioms Assembly.order_positive
