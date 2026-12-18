module

import Bridges.ProofV7Statement
import Bridges.ProofV7Final
import Bridges.CollarV7Mass
import Bridges.PrimitiveV7All
import Bridges.ThickCriterion
import Bridges.EdgeRigidity
import Bridges.EdgeOverPicard
import Bridges.EdgePicard
import Bridges.EdgeLocal
import Bridges.EdgeTheorem
import Bridges.BandANNS
import Bridges.CanonMetric
import Bridges.TwistTheorem
import Bridges.OpenPowers
import Bridges.LectureFirstTransfer
import Bridges.LectureSquareTest
import Bridges.LectureTraceIntegral
import Bridges.LectureCriterion
import Bridges.LectureLimit
import Bridges.LectureTheorem
import Bridges.LectureIdentity
import Bridges.LectureCharts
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

-- ANNS III, real-frame checks and the return to v7.
#check VersionSeven.theorem_1_3_1_ANNS
#check VersionSeven.first_obstruction_of_square_ANNS
#check VersionSeven.lemma_4_1_ANNS
#check VersionSeven.lemma_4_2_ANNS
#check VersionSeven.square_near_ANNS
#check VersionSeven.corollary_4_3_ANNS
#check Equations.uniform_metric
#check VersionSeven.lemma_4_1
#check Kahler.centered_iff
#check Lecture.kahler_iff
#check Lecture.positive_kahler_iff
#check Lecture.hessian_tests
#check Lecture.level_geometry
#check Lecture.evaluate_ddc
#check Lecture.realize_top_injective
#check Lecture.trace_identity
#check Lecture.mixed_identity
#check Lecture.square_identity
#check Lecture.square_zero_iff
#check Lecture.square_real_volume
#check Lecture.chart_integrand
#check Lecture.dimension_two
#check Kahler.orthonormal_axes
#check Kahler.twoNormSq_real
#check Kahler.equation_2_2
#check Lecture.equation_2_2
#check Lecture.mixed_normalized
#check Lecture.primitive_square

#print axioms Kahler.change_surjective
#print axioms Kahler.SmoothAt.levi_change
#print axioms Kahler.size_change
#print axioms Kahler.operatorBounds_iff
#print axioms Kahler.centered_iff
#print axioms Reference.rescale_radius
#print axioms Reference.weight_smooth
#print axioms Kahler.Estimates45.bounds
#print axioms Equations.scale_of_extension
#print axioms Equations.uniform_metric
#print axioms Equations.small_of_bounds
#print axioms VersionSeven.lemma_4_1
#print axioms Kahler.tr_square
#print axioms Kahler.frobenius_eq
#print axioms Kahler.frameBlock_eq
#print axioms Kahler.contraction_eq
#print axioms Kahler.twoNormSq_eq
#print axioms Kahler.equation_2_2
#print axioms Kahler.twoNormSq_nonneg
#print axioms Kahler.twoNormSq_zero_iff
#print axioms Kahler.contraction_congr
#print axioms Kahler.twoNormSq_congr
#print axioms Kahler.metric_pair
#print axioms Kahler.orthonormal_axes
#print axioms Kahler.axes_independent
#print axioms Kahler.axes_span
#print axioms Kahler.twoNormSq_real
#print axioms Lecture.fundamental_smooth
#print axioms Lecture.fundamental_real
#print axioms Lecture.fundamental_length
#print axioms Lecture.fundamental_positive
#print axioms Lecture.fundamental_polar
#print axioms Lecture.chartDifferential_eq
#print axioms Lecture.ddc_agrees
#print axioms Lecture.levi_pair
#print axioms Lecture.levi_diagonal
#print axioms Lecture.semipositive_iff
#print axioms Lecture.matrix_comparison
#print axioms Lecture.hessian_rank
#print axioms Lecture.psh_iff
#print axioms Lecture.ddc_sub_const
#print axioms Lecture.equation_smooth
#print axioms Lecture.tangent_equation_iff
#print axioms Lecture.equation_pair
#print axioms Lecture.annihilates_iff
#print axioms Lecture.flatAt_equation
#print axioms Lecture.defines_at_center
#print axioms Lecture.defining_transition
#print axioms Lecture.level_in_chart
#print axioms Lecture.level_geometry
#print axioms Lecture.section_evaluate
#print axioms Lecture.section_length
#print axioms Lecture.coordinate_section
#print axioms Lecture.coordinate_near
#print axioms Lecture.kahler_iff
#print axioms Lecture.positive_kahler_iff
#print axioms Lecture.realize_kahler
#print axioms Lecture.realize_hol
#print axioms Lecture.realize_anti
#print axioms Lecture.realize_matrix
#print axioms Lecture.realize_agrees
#print axioms Lecture.realize_volume
#print axioms Lecture.pair_mem
#print axioms Lecture.ofType_iff
#print axioms Lecture.paired_mul
#print axioms Lecture.matrix_mem
#print axioms Lecture.matrix_power_mem
#print axioms Lecture.top_density
#print axioms Lecture.realize_volume_ne
#print axioms Lecture.realize_top_injective
#print axioms Lecture.evaluate_ddc
#print axioms Lecture.complexLevi_mem
#print axioms Lecture.realize_ddc
#print axioms Lecture.levi_rank
#print axioms Lecture.realize_metric
#print axioms Lecture.realize_divided
#print axioms Lecture.coefficient
#print axioms Lecture.density_eq
#print axioms Lecture.trace_identity
#print axioms Lecture.mixed_mem
#print axioms Lecture.mixed_identity
#print axioms Lecture.square_identity
#print axioms Lecture.square_density
#print axioms Lecture.eigen_rank
#print axioms Lecture.square_zero_iff
#print axioms Lecture.alternating_real
#print axioms Lecture.quadratic_value
#print axioms Lecture.quadratic_ddc
#print axioms Lecture.quadratic_matrix
#print axioms Lecture.quadratic_form
#print axioms Lecture.euclidean_pos
#print axioms Lecture.euclidean_value
#print axioms Lecture.quadratic_square
#print axioms Lecture.dimension_two
#print axioms Lecture.recover11
#print axioms Lecture.real_matrix
#print axioms Lecture.realize_type11
#print axioms Lecture.type11_real
#print axioms Lecture.type11_quadratic
#print axioms Lecture.trace_normalized
#print axioms Lecture.equation_2_2
#print axioms Lecture.realize11_zero_iff
#print axioms Lecture.primitive_square
#print axioms Lecture.mixed_normalized
#print axioms Lecture.dimension
#print axioms Lecture.realize_at
#print axioms Lecture.realize_at_volume
#print axioms Lecture.realize_at_square
#print axioms Lecture.square_coefficient
#print axioms Lecture.square_real_volume
#print axioms Lecture.square_relative
#print axioms Lecture.square_ratio
#print axioms Lecture.square_zero_at
#print axioms Lecture.hessian_in_chart
#print axioms Lecture.hessian_tests
#print axioms Lecture.ddcu_in_chart
#print axioms Lecture.square_in_chart
#print axioms Lecture.metric_det
#print axioms Lecture.chart_density
#print axioms Lecture.chart_ratio
#print axioms Lecture.chart_integrand
#print axioms Lecture.unit_ball
#print axioms Lecture.boundsAt_iff
#print axioms Lecture.estimates_iff
#print axioms Lecture.volume_iff
#print axioms Lecture.mass_transfer
#print axioms VersionSeven.lemma_4_1_ANNS
#print axioms VersionSeven.lemma_4_2_ANNS
#print axioms Lecture.truncate_hessian
#print axioms Lecture.choose_level
#print axioms Lecture.truncate_psh
#print axioms VersionSeven.square_near_ANNS
#print axioms VersionSeven.first_obstruction_of_square_ANNS
#print axioms VersionSeven.theorem_1_3_1_ANNS
#print axioms VersionSeven.corollary_4_3_ANNS

/- ANNS volume and boundary, regular values, divisors, sheaves and disc tests. -/
#check VersionSeven.theorem_1_3_1_Weil
#check VersionSeven.first_obstruction_Weil
#check VersionSeven.from_flat_Weil
#check VersionSeven.corollary_4_3_Weil
#check VersionSeven.uniform_obstruction_of_square_ANNS
#check VersionSeven.lemma_4_2_charts
#check VersionSeven.equation_4_3_ANNS
#check VersionSeven.common_limit_ANNS
#check VersionSeven.equation_4_17_ANNS
#check VersionSeven.levi_flat_basis_ANNS
#check Lecture.WeilFrames.power_iff
#check Lecture.WeilFrames.exists_reference
#check Lecture.DivisorEquation.Local.support_iff
#check Lecture.DivisorEquation.Local.ratio_exists
#check Lecture.DivisorEquation.Local.power_iff
#check Lecture.WeilFrames.frames
#check Lecture.WeilPower
#check Flat.LineCocycle.exists_reference
#check Reference.power_independent
#check Lecture.volume_iff_law
#check Lecture.integrate_in_chart
#check Lecture.integral_in_chart
#check Lecture.Pieces.assemble
#check Lecture.eval_oriented
#check ScalarSard.critical_dimH
#check ScalarSard.critical_null
#check Kahler.almost_every_regular
#check Kahler.regular_neBot
#check Kahler.regular_sequence
#check Kahler.frontier_superlevel
#check Lecture.basis_of_high_levels
#check VersionSeven.lemma_4_1_Weil
#check Lecture.LocalToJet.equiv
#check Lecture.LocalToJet.inChart_germ
#check Lecture.LocalToJet.center_power
#check Lecture.WeilOrder.attained
#check Lecture.WeilOrder.branch_component
#check Lecture.WeilOrder.divisor_stalk
#check Lecture.WeilOrder.power_stalk
#check Lecture.WeilOrder.thickenings
#check Lecture.WeilOrder.equation_4_6
#check Lecture.WeilOrder.exact_exponent
#check Lecture.WeilOrder.factors_exactly
#check Lecture.WeilOrder.pullStalk_quotient
#check Lecture.WeilFrames.cofinal
#check Lecture.WeilFrames.jet_data
#check VersionSeven.theorem_1_3_1_Pic
#check VersionSeven.theorem_1_3_1_comparison
#check VersionSeven.theorem_1_3_1_sheaf
#check VersionSeven.first_obstruction_sheaf
#check VersionSeven.first_nonflat
#check VersionSeven.lemma_4_1_sheaf
#check VersionSeven.corollary_4_3_sheaf
#check Lecture.Line.FlatNear
#check Lecture.Line.FlatOnSupport
#check Lecture.Line.flatNear_zero
#check Lecture.Line.divisor_formula
#check Lecture.Line.System.Ratio.pic_eq
#check Lecture.Line.iso_iff
#check Lecture.Line.no_generator
#check Lecture.Line.firstFailure_eq
#check Lecture.Line.extensionEquiv
#check Lecture.Line.generating_lift
#check Lecture.Line.Frames.infinite_iff_thick
#check Lecture.Line.Frames.toPower_toThick
#check Lecture.Line.Frames.down_comp
#check Lecture.Line.generates_iff
#check Lecture.Neighborhood.sections
#check Lecture.Neighborhood.sections_truncate
#check Lecture.Neighborhood.stalk_truncate
#check Lecture.WeilOrder.germ_pull
#check VersionSeven.theorem_1_3_1_v7
#check VersionSeven.corollary_4_3_at_order
#check VersionSeven.obstruction_by_forms
#check Disc.laplacian_test
#check Disc.levi_as_average
#check Lecture.Plurisubharmonic
#check Lecture.disc_iff
#check Lecture.lines_in_charts
#check Lecture.line_average
#check Lecture.trace_by_means
#check Lecture.mixed_by_means
#check Lecture.chart_mean
#check Equations.regular_at_order
#check Lecture.HasKahlerNeighborhood
#check Shrink.at_order
#check VersionSeven.local_obstruction
#check VersionSeven.corollary_4_3_local
#check VersionSeven.theorem_1_3_1_near_Pic
#check VersionSeven.theorem_1_3_1_near
#check VersionSeven.finite_type_near
#check VersionSeven.first_nonflat_near
#check Lecture.Pencil.powers
#check Lecture.Pencil.mixed
#check Lecture.divided_powers
#check Lecture.matrix_trace
#check Lecture.matrix_mixed
#check Lecture.matrix_square
#check Lecture.trace_contraction
#check Lecture.trace_norm
#check Lecture.trace_pair
#check Lecture.levi_square_chart
#check Lecture.integral_matrix
#check Lecture.form_power_iff
#check Lecture.powers_minor
#check Lecture.square_test_iff
#check Lecture.SquareTest.cancellation
#check Lecture.radial_matrix
#check Lecture.matrix_values
#check Lecture.MatrixValues.cutoffs
#check Lecture.model_values
#check Lecture.integrations_ANNS
#check Lecture.first_ibp_ANNS
#check VersionSeven.theorem_1_3_1_square
#check VersionSeven.powers_vanish
#check Lecture.DivisorEquation.Local.expansion
#check Lecture.WeilFrames.zero_divisor
#check Lecture.WeilFrames.canonical_value
#check Lecture.WeilFrames.pull_cochain
#check Lecture.WeilFrames.restricted_iso
#check Lecture.Line.cartier_formula
#check Lecture.Line.classOn_mem_iff
#check Lecture.Line.difference
#check Lecture.Line.classOn_eq_iff_lift
#check VersionSeven.theorem_1_3_1_cartier
#check VersionSeven.first_nonflat_cartier
#check VersionSeven.obstruction_cartier
#check VersionSeven.no_generator_cartier
#check Lecture.open_estimates
#check VersionSeven.lemma_4_1_cartier
#check VersionSeven.localForms_ANNS
#check VersionSeven.localForms_on_domain
#check Lecture.localForms_matrix
#check Lecture.chart_values
#check Lecture.bands_of_charts
#check Lecture.squareCoefficient_trace
#check Lecture.uniform_of_volume
#check Lecture.UniformBands.tendsto_zero
#check VersionSeven.estimates_4_11_to_16
#check VersionSeven.lemma_4_2_endpoint
#check VersionSeven.equation_4_17_endpoint
#check VersionSeven.endpoint_order_saving
#check VersionSeven.endpoint_of_square
#check VersionSeven.theorem_1_3_1_endpoint
#check VersionSeven.estimates_4_11_to_16_supported
#check VersionSeven.lemma_4_2_supported
#check Reference.gradient
#check Kahler.Real11.unit_iff
#check Reference.estimates_iff_lines
#check Reference.curvature_anns
#check Reference.estimates_iff_curvature
#check VersionSeven.lemma_4_2_upper
#check Lecture.chern_realize
#check Lecture.LineCharts.metric_reference
#check Lecture.LineCharts.independent
#check Lecture.WeilFrames.canonical_zero
#check Lecture.WeilFrames.chern_weight
#check Lecture.WeilFrames.smallOn_iff
#check VersionSeven.lemma_4_1_chern
#check VersionSeven.lemma_4_2_chern
#check Lecture.Native.bundle
#check Lecture.WeilFrames.canonical_continuous
#check Lecture.WeilFrames.hessian_chern
#check VersionSeven.chern_on_domain
#check VersionSeven.localForms_chern
#check Lecture.geometric_localForms
#check Lecture.Native.open_matrices
#check VersionSeven.chern_on_open
#check VersionSeven.ChernDataOn.mass
#check VersionSeven.localForms_near
#check VersionSeven.rank_above_of_class
#check VersionSeven.obstruction_above
#check VersionSeven.theorem_1_3_1_chern
#check Lecture.estimates_hermitian
#check Lecture.WeilFrames.chern_over
#check Lecture.WeilFrames.restrict_chern
#check Lecture.WeilFrames.power_over
#check Lecture.WeilFrames.smallOver_iff
#check VersionSeven.localForms_over
#check VersionSeven.lemma_4_1_over
#check VersionSeven.lemma_4_2_over
#check VersionSeven.theorem_1_3_1_over
#check Kahler.regularFlat_iff
#check Lecture.normal_coefficient
#check Lecture.real_mixed_form
#check Lecture.radial_test_iff
#check Lecture.radial_zero_iff
#check Lecture.square_reparam
#check Lecture.constraint_iff_truncations
#check Lecture.constraint_iff_compositions
#check VersionSeven.radial_above_of_class
#check VersionSeven.obstruction_radial
#check VersionSeven.rigidity_over
#check Lecture.Line.represent_unit
#check Lecture.Line.adapted_quotient
#check Lecture.Line.adapted_thick
#check Lecture.Line.thick_formula
#check Lecture.Line.to_thick
#check VersionSeven.lemma_4_1_thick
#check VersionSeven.obstruction_thick
#check Lecture.Line.paired_orders
#check Lecture.Line.paired_sections
#check VersionSeven.theorem_1_3_1_thick
#check Gluing.Partition.factor
#check Gluing.Partition.glue
#check Primitive.d_power
#check Primitive.DivisibleAt.derivative
#check Primitive.WithOrder.smoothD
#check EqualNormRefinement.corrected_primitive
#check VersionSeven.primitive_on_thick
#check VersionSeven.lemma_4_1_primitive
#check VersionSeven.lemma_4_1_from_power
#check Kahler.Region.compact_tail
#check Lecture.OnModel.integrations
#check Lecture.OnModel.localForms
#check Lecture.commonModel_of_volume
#check Lecture.HasLocalForms.uniform
#check VersionSeven.common_domain
#check VersionSeven.localForms_v7
#check VersionSeven.FixedForms.mass
#check Lecture.Native.restrict_exact
#check Lecture.WeilFrames.restrict_chernSection
#check Lecture.WeilFrames.restrict_primitive
#check VersionSeven.prepare_over
#check VersionSeven.localForms_and_mass
#check VersionSeven.rigidity_local
#check VersionSeven.failureOrders_iff
#check VersionSeven.obstruction_local
#check VersionSeven.theorem_1_3_1_local
#check VersionSeven.theorem_1_3_1_neighborhood
#check VersionSeven.map_approach
#check VersionSeven.theorem_1_3_1_punctured
#check VersionSeven.FailureOrders.first_failure
#check VersionSeven.local_test
#check VersionSeven.theorem_1_3_1_on_complement

#print axioms Lecture.same_background
#print axioms VersionSeven.uniform_obstruction_of_square_ANNS
#print axioms Lecture.pair_succ
#print axioms Lecture.split_pair
#print axioms Lecture.split_volume
#print axioms Lecture.combine_volume
#print axioms Lecture.combine_real
#print axioms Lecture.combine_imag
#print axioms Lecture.realize_area
#print axioms Lecture.eval_oriented
#print axioms Lecture.lebesgue_frame
#print axioms Lecture.LebesgueFrame.evaluate
#print axioms Lecture.LebesgueFrame.metric
#print axioms Lecture.onDomain_source
#print axioms Lecture.onDomain_symm
#print axioms Lecture.RealChart.target
#print axioms Lecture.RealChart.source
#print axioms Lecture.RealChart.source_iff
#print axioms Lecture.RealChart.point
#print axioms Lecture.RealChart.visible
#print axioms Lecture.RealChart.same_transition
#print axioms Lecture.RealChart.smooth_change
#print axioms Lecture.RealChart.smooth_transition
#print axioms Lecture.RealChart.transition_injective
#print axioms Lecture.RealChart.patch_derivative
#print axioms Lecture.RealChart.covers
#print axioms Lecture.RealChart.domain
#print axioms Kahler.restrict_of_tests
#print axioms Kahler.restrict_of_complex_tests
#print axioms Kahler.eq_of_local_restrict
#print axioms Lecture.volumeDensity_pos
#print axioms Lecture.RealChart.pull_metric
#print axioms Lecture.RealChart.density
#print axioms Lecture.RealChart.tests
#print axioms Lecture.RealChart.atlas_exists
#print axioms Lecture.in_coordinates
#print axioms Lecture.coordinate_unique
#print axioms Lecture.volume_iff_coordinates
#print axioms Lecture.volumeDensity_cont
#print axioms Lecture.localMass_integral
#print axioms Lecture.localMass_apply
#print axioms Lecture.restrict_chart
#print axioms Lecture.volume_law
#print axioms Lecture.tests_of_law
#print axioms Lecture.volume_iff_law
#print axioms Lecture.image_subset
#print axioms Lecture.image_borel
#print axioms Lecture.restrict_image
#print axioms Lecture.integrate_in_chart
#print axioms Lecture.relative_to_absolute
#print axioms Lecture.chart_bulk_eq
#print axioms Lecture.continuous_ratio
#print axioms Lecture.integral_in_chart
#print axioms Lecture.pieces_exist
#print axioms Lecture.Pieces.assemble
#print axioms VersionSeven.lemma_4_2_charts
#print axioms Lecture.flux_iff
#print axioms VersionSeven.equation_4_3_ANNS
#print axioms VersionSeven.common_limit_ANNS
#print axioms VersionSeven.equation_4_17_ANNS
#print axioms ScalarSard.Vanish.first
#print axioms ScalarSard.Vanish.deriv
#print axioms ScalarSard.Vanish.estimate
#print axioms ScalarSard.flat_holder
#print axioms ScalarSard.dimH_flat_power
#print axioms ScalarSard.dimH_flat
#print axioms ScalarSard.image_dimH_local
#print axioms ScalarSard.layers
#print axioms ScalarSard.slicing_function
#print axioms ScalarSard.dimH_stratum
#print axioms ScalarSard.critical_dimH_aux
#print axioms ScalarSard.critical_dimH
#print axioms ScalarSard.null_of_dimH_zero
#print axioms ScalarSard.critical_null
#print axioms Kahler.critical_values_dimH
#print axioms Kahler.almost_every_regular
#print axioms Kahler.regular_dense
#print axioms Kahler.regular_sequence
#print axioms Kahler.regular_neBot
#print axioms Kahler.subset_superlevel
#print axioms Kahler.open_superlevel
#print axioms Kahler.le_of_mem_closure_superlevel
#print axioms Kahler.high_closure_subset
#print axioms Kahler.frontier_superlevel
#print axioms Lecture.basis_of_high_levels
#print axioms VersionSeven.levi_flat_basis_ANNS
#print axioms PowerBoundAt.transfer
#print axioms powerBoundAt_iff
#print axioms uniform_power_iff
#print axioms Reference.radius_formula
#print axioms Reference.local_power_iff
#print axioms Reference.power_iff
#print axioms Reference.power_independent
#print axioms Flat.LineCocycle.exists_reference
#print axioms Lecture.section_holomorphic
#print axioms Lecture.section_unit_ne
#print axioms Lecture.HolomorphicFrames.zeros
#print axioms Lecture.HolomorphicFrames.nonzero_germ
#print axioms Lecture.HolomorphicFrames.equation
#print axioms Lecture.HolomorphicFrames.g_continuous
#print axioms Lecture.HolomorphicFrames.law
#print axioms Lecture.DivisorEquation.local_exists
#print axioms Lecture.DivisorEquation.support_eq
#print axioms Lecture.DivisorEquation.empty_interior
#print axioms Lecture.DivisorEquation.Local.associated
#print axioms Lecture.DivisorEquation.Local.support_iff
#print axioms Lecture.DivisorEquation.Local.ratio_exists
#print axioms Lecture.DivisorEquation.Local.relation
#print axioms Lecture.DivisorEquation.Local.value_relation
#print axioms Lecture.WeilFrames.cover
#print axioms Lecture.support_nonempty
#print axioms Lecture.DivisorEquation.Local.power_iff
#print axioms Lecture.WeilFrames.local_power
#print axioms Lecture.WeilFrames.power_iff
#print axioms Lecture.WeilFrames.exists_reference
#print axioms VersionSeven.first_obstruction_Weil
#print axioms VersionSeven.theorem_1_3_1_Weil
#print axioms VersionSeven.from_flat_Weil
#print axioms VersionSeven.corollary_4_3_Weil
#print axioms Lecture.LocalToJet.exists_rep
#print axioms Lecture.LocalToJet.common_rep
#print axioms Lecture.LocalToJet.cut_apply
#print axioms Lecture.LocalToJet.eq_iff
#print axioms Lecture.LocalToJet.scalar_iff
#print axioms Lecture.LocalToJet.all_scalars
#print axioms Lecture.LocalToJet.toJet_germ
#print axioms Lecture.LocalToJet.equiv_germ
#print axioms Lecture.LocalToJet.inChart_germ
#print axioms Lecture.WeilOrder.mem_components
#print axioms Lecture.WeilOrder.coeff_le
#print axioms Lecture.WeilOrder.attained
#print axioms Lecture.WeilOrder.positive
#print axioms Lecture.WeilOrder.prime_component
#print axioms Lecture.WeilOrder.branch_order
#print axioms Lecture.WeilOrder.branch_component
#print axioms Lecture.WeilOrder.bound
#print axioms Lecture.WeilOrder.power_stalk
#print axioms Lecture.WeilOrder.inclusion_iff
#print axioms Lecture.WeilOrder.powers_iff
#print axioms Lecture.WeilOrder.divisor_stalk
#print axioms Lecture.WeilOrder.divisor_local
#print axioms Lecture.WeilOrder.radical_eq
#print axioms Lecture.WeilOrder.hypersurface
#print axioms Lecture.WeilOrder.generates_power
#print axioms Lecture.WeilOrder.power_coherent
#print axioms Lecture.WeilOrder.divisor_coherent
#print axioms Lecture.WeilOrder.reduced_coherent
#print axioms Lecture.WeilOrder.power_support
#print axioms Lecture.WeilOrder.divisor_support
#print axioms Lecture.WeilOrder.reduced_support
#print axioms Lecture.WeilOrder.thickenings
#print axioms Lecture.WeilOrder.reduced_radical
#print axioms Lecture.WeilOrder.reduced_order
#print axioms Lecture.WeilOrder.left_stalk
#print axioms Lecture.WeilOrder.right_stalk
#print axioms Lecture.WeilOrder.necessary
#print axioms Lecture.WeilOrder.exact_exponent
#print axioms Lecture.WeilOrder.equation_4_6
#print axioms Lecture.WeilOrder.factors_iff
#print axioms Lecture.WeilOrder.embed_comp
#print axioms Lecture.WeilOrder.embed_trans
#print axioms Lecture.WeilOrder.embed_base
#print axioms Lecture.WeilOrder.stalkAt_congr
#print axioms Lecture.WeilOrder.stalkAt_comp
#print axioms Lecture.WeilOrder.embed_point
#print axioms Lecture.WeilOrder.pullStalk_germ
#print axioms Lecture.WeilOrder.pullStalk_quotient
#print axioms Lecture.WeilOrder.pullStalk_surjective
#print axioms Lecture.WeilOrder.factors_exactly
#print axioms Lecture.WeilOrder.restriction_comp
#print axioms Lecture.LocalToJet.mem_center
#print axioms Lecture.LocalToJet.center_eq
#print axioms Lecture.LocalToJet.center_power
#print axioms Lecture.WeilFrames.pointIdeal_eq
#print axioms Lecture.WeilFrames.bounded
#print axioms Lecture.WeilFrames.jet_data
#print axioms Lecture.WeilFrames.cofinal
#print axioms Equations.metric_of_data
#print axioms VersionSeven.lemma_4_1_of_data_ANNS
#print axioms VersionSeven.uniform_obstruction_of_data_ANNS
#print axioms VersionSeven.lemma_4_1_Weil
#print axioms Lecture.Neighborhood.support
#print axioms Lecture.Neighborhood.point_mk
#print axioms Lecture.Neighborhood.point_section
#print axioms Lecture.Neighborhood.le
#print axioms Lecture.Neighborhood.point_truncate
#print axioms Lecture.Neighborhood.stalk_germ
#print axioms Lecture.Neighborhood.stalk_truncate
#print axioms Lecture.Neighborhood.ambient_germ
#print axioms Lecture.Neighborhood.forward_apply
#print axioms Lecture.Neighborhood.forward_injective
#print axioms Lecture.Neighborhood.forward_surjective
#print axioms Lecture.Neighborhood.sections_apply
#print axioms Lecture.Neighborhood.sections_ambient
#print axioms Lecture.Neighborhood.sections_restrict
#print axioms Lecture.Neighborhood.sections_unit
#print axioms Lecture.WeilOrder.pull_trans
#print axioms Lecture.WeilOrder.pull_ambient
#print axioms Lecture.WeilOrder.pull_open
#print axioms Lecture.WeilOrder.germ_section
#print axioms Lecture.WeilOrder.germ_pull
#print axioms Lecture.Neighborhood.truncate_comp
#print axioms Lecture.Neighborhood.truncate_restrict
#print axioms Lecture.Neighborhood.truncate_ambient
#print axioms Lecture.Neighborhood.sections_truncate
#print axioms Lecture.Neighborhood.sections_germ
#print axioms Lecture.Line.System.cochain_edge
#print axioms Lecture.Line.System.closed
#print axioms Lecture.Line.System.transition
#print axioms Lecture.Line.System.invertible
#print axioms Lecture.Line.coefficient_res
#print axioms Lecture.Line.local_formula
#print axioms Lecture.Line.bijective
#print axioms Lecture.Line.of_coefficients
#print axioms Lecture.Line.coeff_of_generator
#print axioms Lecture.Line.generates_iff
#print axioms Lecture.Line.System.generates
#print axioms Lecture.Line.System.compatible
#print axioms Lecture.Line.System.coord_ext
#print axioms Lecture.Line.System.coord_assemble
#print axioms Lecture.Line.System.assemble_coord
#print axioms Lecture.Line.trivial_iff
#print axioms Lecture.Line.Frames.transition_self
#print axioms Lecture.Line.Frames.transition_mul
#print axioms Lecture.Line.Frames.overlap_apply
#print axioms Lecture.Line.Frames.overlap_mul
#print axioms Lecture.Line.Frames.overlap_inv
#print axioms Lecture.Line.Frames.compatible_iff
#print axioms Lecture.Line.Frames.component_law
#print axioms Lecture.Line.Frames.component_ext
#print axioms Lecture.Line.Frames.generates_iff
#print axioms Lecture.Line.Frames.pull_transition
#print axioms Lecture.Line.Frames.pull_compatible
#print axioms Lecture.Line.Frames.component_pull
#print axioms Lecture.Line.Frames.pull_generates
#print axioms Lecture.Line.Frames.pull_comp
#print axioms Lecture.Line.Frames.covers_power
#print axioms Lecture.Line.Frames.onPower_invertible
#print axioms Lecture.Line.Frames.down_component
#print axioms Lecture.Line.Frames.down_generates
#print axioms Lecture.Line.Frames.down_comp
#print axioms Lecture.Line.Frames.jet_unit
#print axioms Lecture.Line.Frames.jet_ext
#print axioms Lecture.Line.Frames.jet_down
#print axioms Lecture.Line.Frames.matches_iff
#print axioms Lecture.Line.Frames.jet_matches
#print axioms Lecture.Line.Frames.jet_exists
#print axioms Assembly.UnitJet.point_unit
#print axioms Assembly.UnitJet.reciprocal
#print axioms Assembly.UnitJet.unit_iff
#print axioms Assembly.UnitJet.truncate_unit
#print axioms Assembly.UnitJet.center_of_zero
#print axioms Lecture.Line.down_iff
#print axioms Lecture.Line.transition_germ
#print axioms Lecture.Line.overlaps
#print axioms Lecture.Line.center_exists
#print axioms Lecture.Line.generating_lift
#print axioms Lecture.Line.extension_ext
#print axioms Lecture.Line.extension_bijective
#print axioms Lecture.Line.lifts_iff
#print axioms Lecture.Line.infinite_iff
#print axioms Lecture.Line.center_section
#print axioms Lecture.Line.firstFailure_eq
#print axioms Lecture.Line.firstFailure_top
#print axioms Lecture.Line.firstFailure_pos
#print axioms Lecture.Line.lifts_below
#print axioms Lecture.Line.trivial_iff_extension
#print axioms Lecture.Line.no_generator
#print axioms Lecture.Line.System.pic_cech
#print axioms Lecture.Line.System.pic_eq
#print axioms Lecture.Line.System.pic_zero
#print axioms Lecture.Line.System.Ratio.add
#print axioms Lecture.Line.System.Ratio.cech
#print axioms Lecture.Line.System.Ratio.pic_eq
#print axioms Lecture.Line.System.Ratio.tensor_inverse
#print axioms Lecture.Line.System.Ratio.trivial_iff
#print axioms Lecture.Line.refine_apply
#print axioms Lecture.Line.comparison_formula
#print axioms Lecture.Line.iso_iff
#print axioms Lecture.Line.supportAnalytic
#print axioms Lecture.Line.intoThick
#print axioms Lecture.Line.outOfThick
#print axioms Lecture.Line.Frames.covers_thick
#print axioms Lecture.Line.Frames.toPower_generates
#print axioms Lecture.Line.Frames.toThick_generates
#print axioms Lecture.Line.Frames.toPower_toThick
#print axioms Lecture.Line.Frames.down_toPower
#print axioms Lecture.Line.Frames.of_lift
#print axioms Lecture.Line.Frames.of_thick
#print axioms Lecture.Line.Frames.infinite_iff_thick
#print axioms VersionSeven.lemma_4_1_sheaf
#print axioms VersionSeven.first_obstruction_sheaf
#print axioms VersionSeven.theorem_1_3_1_sheaf
#print axioms VersionSeven.corollary_4_3_sheaf
#print axioms Lecture.Line.covers_support
#print axioms Lecture.Line.divisor_invertible
#print axioms Lecture.Line.comparison_invertible
#print axioms Lecture.Line.divisor_formula
#print axioms Lecture.Line.isomorphic_iff
#print axioms Lecture.Line.flatNear_iff
#print axioms Lecture.Line.flat_iff_center
#print axioms Lecture.Line.flatNear_mono
#print axioms Lecture.Line.flatNear_of_ident
#print axioms Lecture.Line.flatNear_zero
#print axioms VersionSeven.obstruction_Pic
#print axioms VersionSeven.exponent_gt
#print axioms VersionSeven.exponent_min
#print axioms VersionSeven.order_positive_explicit
#print axioms VersionSeven.theorem_1_3_1_Pic
#print axioms VersionSeven.theorem_1_3_1_comparison
#print axioms VersionSeven.first_nonflat
#print axioms Disc.quadratic_derivative
#print axioms Disc.quadratic_error
#print axioms Disc.decompose
#print axioms Disc.quadratic_circle
#print axioms Disc.average_near
#print axioms Disc.defect_limit
#print axioms Disc.finite_upper
#print axioms Disc.mean
#print axioms Disc.finite_iff
#print axioms Disc.average_perturb
#print axioms Disc.perturb_subharmonic
#print axioms Disc.subharmonic_iff
#print axioms Disc.lap_eq
#print axioms Disc.laplacian_test
#print axioms Disc.second_comp
#print axioms Disc.disc_lap
#print axioms Disc.levi_as_average
#print axioms Disc.line_analytic
#print axioms Disc.line_deriv
#print axioms Disc.OnDiscs.lines
#print axioms Disc.OnLines.nonneg
#print axioms Disc.of_nonneg
#print axioms Disc.lines_iff_discs
#print axioms Disc.matrix_iff
#print axioms Lecture.chartPart_open
#print axioms Lecture.smooth_in_chart
#print axioms Lecture.Plurisubharmonic.coord
#print axioms Lecture.Plurisubharmonic.nonneg
#print axioms Lecture.disc_differential
#print axioms Lecture.disc_iff
#print axioms Lecture.smooth_psh_iff
#print axioms Lecture.admitted_inverse
#print axioms Lecture.Plurisubharmonic.in_chart
#print axioms Lecture.lines_in_charts
#print axioms Lecture.line_average
#print axioms Lecture.limit_meanEntry
#print axioms Lecture.limit_eigen
#print axioms Lecture.limit_pair
#print axioms Lecture.trace_by_means
#print axioms Lecture.mixed_by_means
#print axioms Lecture.square_by_means
#print axioms Lecture.chart_mean
#print axioms Equations.regular_at_order
#print axioms VersionSeven.obstruction_by_forms
#print axioms VersionSeven.theorem_1_3_1_v7
#print axioms VersionSeven.corollary_4_3_at_order
#print axioms Shrink.image_inside
#print axioms Shrink.compact
#print axioms Shrink.nonempty
#print axioms Shrink.map_punctured
#print axioms Shrink.germ
#print axioms Shrink.differential
#print axioms Shrink.form
#print axioms Shrink.rank
#print axioms Shrink.tangential
#print axioms Shrink.psh
#print axioms Shrink.covers
#print axioms Shrink.radius
#print axioms Shrink.weight
#print axioms Shrink.size_apply
#print axioms Shrink.operator
#print axioms Shrink.local_scale
#print axioms Shrink.metric
#print axioms Shrink.vanish
#print axioms Shrink.truncate_tendsto
#print axioms Shrink.near_of_bounds
#print axioms Shrink.regular
#print axioms Shrink.restore
#print axioms Shrink.at_order
#print axioms Lecture.open_coord
#print axioms Lecture.open_admitted
#print axioms Lecture.open_coordinate
#print axioms Lecture.open_section_kahler
#print axioms Lecture.HasKahlerNeighborhood.realize
#print axioms VersionSeven.shrink_at_order
#print axioms VersionSeven.local_obstruction
#print axioms VersionSeven.corollary_4_3_local
#print axioms VersionSeven.theorem_1_3_1_near_Pic
#print axioms VersionSeven.first_missing_section
#print axioms VersionSeven.theorem_1_3_1_near
#print axioms VersionSeven.finite_type_near
#print axioms VersionSeven.first_nonflat_near
#print axioms Lecture.Pencil.form_add_smul
#print axioms Lecture.Pencil.commute
#print axioms Lecture.Pencil.test_eval
#print axioms Lecture.Pencil.test_zero
#print axioms Lecture.Pencil.test_coeff
#print axioms Lecture.Pencil.test_one
#print axioms Lecture.Pencil.det_eval
#print axioms Lecture.Pencil.det_one
#print axioms Lecture.Pencil.det_factor
#print axioms Lecture.Pencil.ext
#print axioms Lecture.Pencil.test_omega
#print axioms Lecture.Pencil.powers
#print axioms Lecture.Pencil.trace
#print axioms Lecture.Pencil.test_mixed
#print axioms Lecture.Pencil.mixed
#print axioms Lecture.matrix11_form
#print axioms Lecture.form_relative
#print axioms Lecture.divided_powers
#print axioms Lecture.matrix_trace
#print axioms Lecture.matrix_mixed
#print axioms Lecture.matrix_square
#print axioms Lecture.volume_unique
#print axioms Lecture.trace_contraction
#print axioms Lecture.trace_norm
#print axioms Lecture.trace_pair
#print axioms Lecture.matrix11_mul
#print axioms Lecture.levi_matrix
#print axioms Lecture.levi_matrix_rank
#print axioms Lecture.relative_levi
#print axioms Lecture.levi_trace
#print axioms Lecture.levi_mixed
#print axioms Lecture.levi_square
#print axioms Lecture.levi_square_eigen
#print axioms Lecture.levi_square_density
#print axioms Lecture.levi_square_chart
#print axioms Lecture.levi_square_intrinsic
#print axioms Lecture.matrix_density
#print axioms Lecture.integral_matrix
#print axioms Lecture.RowColumn.hol
#print axioms Lecture.RowColumn.anti
#print axioms Lecture.RowColumn.row
#print axioms Lecture.RowColumn.form
#print axioms Lecture.RowColumn.pick_form
#print axioms Lecture.RowColumn.minor
#print axioms Lecture.RowColumn.factor
#print axioms Lecture.above_dimension
#print axioms Lecture.above_rank
#print axioms Lecture.powers_detect_rank
#print axioms Lecture.form_power_iff
#print axioms Lecture.powers_minor
#print axioms Lecture.levi_power_iff
#print axioms Lecture.square_test_iff
#print axioms Lecture.ddcu_power_iff
#print axioms Lecture.ddcu_nonzero_iff
#print axioms Lecture.covariant_hermitian
#print axioms Lecture.covariant_form
#print axioms Lecture.covariant_recover
#print axioms Lecture.covariant_realize
#print axioms Lecture.covariant_pos
#print axioms Lecture.covariant_levi
#print axioms Lecture.radial_matrix
#print axioms Lecture.radial_nonneg
#print axioms Lecture.radial_rank
#print axioms Lecture.trace_covariant
#print axioms Lecture.mixed_covariant
#print axioms Lecture.volume_covariant
#print axioms Lecture.read_trace
#print axioms Lecture.read_mixed
#print axioms Lecture.matrix_values
#print axioms Lecture.MatrixValues.cutoffs
#print axioms Lecture.transfer_pair
#print axioms Lecture.matrix_integrations
#print axioms Lecture.hessian_covariant
#print axioms Lecture.model_values
#print axioms Lecture.model_integrations
#print axioms Lecture.metric_covariant
#print axioms Lecture.bulk_square
#print axioms Lecture.integration_support
#print axioms Lecture.integrations_ANNS
#print axioms VersionSeven.obstruction_of_power
#print axioms VersionSeven.theorem_1_3_1_square
#print axioms VersionSeven.powers_vanish
#print axioms Lecture.SquareTest.surface
#print axioms Lecture.SquareTest.indefinite_hermitian
#print axioms Lecture.SquareTest.determinant
#print axioms Lecture.SquareTest.traces
#print axioms Lecture.SquareTest.zero_top
#print axioms Lecture.SquareTest.nonzero_square
#print axioms Lecture.SquareTest.cancellation
#print axioms Lecture.IntegralPair.nonnegative
#print axioms Lecture.MatrixIntegrations.eq_first
#print axioms Lecture.first_ibp_ANNS
#print axioms Lecture.DivisorEquation.Local.defines
#print axioms Lecture.DivisorEquation.Local.canonical
#print axioms Lecture.DivisorEquation.Local.canonical_cut
#print axioms Lecture.DivisorEquation.Local.expansion
#print axioms Lecture.DivisorEquation.Local.change
#print axioms Lecture.WeilFrames.effective_twist
#print axioms Lecture.WeilFrames.zero_divisor
#print axioms Lecture.WeilFrames.cover_eq
#print axioms Lecture.WeilFrames.canonical_value
#print axioms Lecture.WeilFrames.local_transition
#print axioms Lecture.WeilFrames.ambient_change
#print axioms Lecture.WeilFrames.pull_cochain
#print axioms Lecture.WeilFrames.restricted_class
#print axioms Lecture.WeilFrames.restricted_iso
#print axioms Lecture.Line.cartier_iso
#print axioms Lecture.Line.classOn_eq
#print axioms Lecture.Line.cartier_formula
#print axioms Lecture.Line.cartier_flat_iff
#print axioms Lecture.Line.unitary_invertible
#print axioms Lecture.Line.classOn_mem_iff
#print axioms Lecture.Line.difference
#print axioms Lecture.Line.classOn_eq_iff_lift
#print axioms VersionSeven.theorem_1_3_1_cartier
#print axioms VersionSeven.first_nonflat_cartier
#print axioms VersionSeven.obstruction_cartier
#print axioms VersionSeven.no_generator_cartier
#print axioms Lecture.open_at_center
#print axioms Lecture.open_unit_ball
#print axioms Lecture.open_localFn
#print axioms Lecture.open_operator
#print axioms Lecture.open_estimates
#print axioms VersionSeven.lemma_4_1_cartier
#print axioms VersionSeven.domain_sigma_ANNS
#print axioms VersionSeven.localForms_ANNS
#print axioms Lecture.bandBounds_of_operator
#print axioms Lecture.bands_of_charts
#print axioms Lecture.squareCoefficient_trace
#print axioms Lecture.zero_of_matrix
#print axioms Lecture.HasLocalForms.integrations
#print axioms Lecture.localForms_of_volume
#print axioms VersionSeven.estimates_4_11_to_16
#print axioms VersionSeven.lemma_4_2_endpoint
#print axioms VersionSeven.localForms_on_domain
#print axioms Lecture.expressions_of_level
#print axioms Lecture.MatrixBands.exists_data
#print axioms Lecture.radius_bands
#print axioms Lecture.radius_height
#print axioms Lecture.uniform_of_volume
#print axioms Lecture.BandExpressions.inequalities
#print axioms Lecture.MatrixBands.uniform
#print axioms Lecture.UniformBands.tendsto_zero
#print axioms Lecture.chart_values
#print axioms VersionSeven.equation_4_17_endpoint
#print axioms Lecture.localForms_matrix
#print axioms Lecture.bandBounds_of_metric
#print axioms Lecture.model_bands
#print axioms Lecture.bands_of_volume
#print axioms Lecture.zero_of_uniform
#print axioms VersionSeven.endpoint_ge
#print axioms VersionSeven.endpoint_min
#print axioms VersionSeven.endpoint_le
#print axioms VersionSeven.endpoint_integer
#print axioms VersionSeven.endpoint_noninteger
#print axioms VersionSeven.order_positive_endpoint
#print axioms VersionSeven.endpoint_order_le
#print axioms VersionSeven.endpoint_order_saving
#print axioms VersionSeven.endpoint_of_square
#print axioms VersionSeven.theorem_1_3_1_endpoint
#print axioms VersionSeven.estimates_4_11_to_16_supported
#print axioms VersionSeven.lemma_4_2_supported
#print axioms Reference.curvature_bound_at
#print axioms Reference.small_iff_lines
#print axioms Reference.estimates_iff_curvature
#print axioms Reference.curvature_zero
#print axioms Lecture.WeilFrames.smallChern_iff
#print axioms Lecture.WeilFrames.open_curvature
#print axioms Lecture.WeilFrames.open_small_iff
#print axioms Lecture.WeilFrames.smallOn_iff
#print axioms Lecture.WeilFrames.smallOn_zero
#print axioms Lecture.chernIn_type
#print axioms Lecture.chernAt_type
#print axioms Lecture.LineCharts.read_chern
#print axioms Lecture.LineCharts.read_center
#print axioms Lecture.LineCharts.read_reference
#print axioms Lecture.LineCharts.independent
#print axioms Lecture.LineCharts.weight_ddc
#print axioms Lecture.LineCharts.chern_coordinate
#print axioms Lecture.LineCharts.chern_at
#print axioms Lecture.chern_evaluate
#print axioms Lecture.chern_realize
#print axioms Lecture.chern_ddc
#print axioms Kahler.levi_log_mul
#print axioms Reference.frameWeight_smooth
#print axioms Reference.curvature_frame
#print axioms Reference.curvature_real
#print axioms Reference.curvature_off
#print axioms Reference.derivatives_iff_lines
#print axioms Reference.radius_comparison
#print axioms Reference.estimates_iff_lines
#print axioms VersionSeven.metricConclusion_of_estimates
#print axioms VersionSeven.lemma_4_1_chern
#print axioms VersionSeven.canonical_power
#print axioms VersionSeven.outer_iff
#print axioms VersionSeven.lemma_4_2_chern
#print axioms Lecture.LineCharts.base
#print axioms Lecture.LineCharts.read
#print axioms Lecture.LineCharts.read_basis
#print axioms Lecture.LineCharts.span
#print axioms Lecture.LineCharts.read_ne
#print axioms Lecture.LineCharts.pair_apply
#print axioms Lecture.LineCharts.pair_diag
#print axioms Lecture.LineCharts.symmetric
#print axioms Lecture.LineCharts.positive
#print axioms Reference.local_gradient
#print axioms Reference.gradient
#print axioms Lecture.LineCharts.smooth_entry
#print axioms Lecture.LineCharts.pair_smooth
#print axioms Lecture.LineCharts.lengthSq
#print axioms Lecture.LineCharts.weight
#print axioms Lecture.LineCharts.length_smooth
#print axioms Lecture.LineCharts.reference_metric
#print axioms Lecture.LineCharts.metric_reference_apply
#print axioms Lecture.LineCharts.form_ext
#print axioms Lecture.LineCharts.metric_reference
#print axioms Lecture.LineCharts.metric_eq_iff
#print axioms Lecture.WeilFrames.log_reference
#print axioms Lecture.WeilFrames.log_metric
#print axioms Lecture.WeilFrames.weight_regular
#print axioms Lecture.WeilFrames.chern_log
#print axioms Lecture.WeilFrames.chern_weight
#print axioms Kahler.OuterZero.levi
#print axioms Reference.radius_small
#print axioms Reference.upper_truncations
#print axioms Kahler.Real11.line_sum
#print axioms Kahler.Real11.line_diff
#print axioms Kahler.Real11.mixed_estimate
#print axioms Kahler.Real11.unit_iff
#print axioms Lecture.WeilFrames.norm_global
#print axioms Lecture.WeilFrames.section_radius
#print axioms Lecture.WeilFrames.section_radius_reference
#print axioms Lecture.WeilFrames.canonical_coordinates
#print axioms Lecture.WeilFrames.canonical_zero
#print axioms Reference.curvatureForm_off
#print axioms Reference.curvature_coordinate
#print axioms Reference.curvature_near
#print axioms Reference.curvature_smooth_closed
#print axioms Reference.curvature_anns
#print axioms VersionSeven.lower_cuts
#print axioms VersionSeven.lemma_4_2_upper
#print axioms Lecture.WeilFrames.vector_transition
#print axioms Lecture.WeilFrames.read_transition
#print axioms Lecture.WeilFrames.norm_section
#print axioms Lecture.Native.topology_eq
#print axioms Lecture.Native.bundle
#print axioms Lecture.Native.continuous_inner
#print axioms Lecture.WeilFrames.canonical_continuous
#print axioms Lecture.WeilFrames.support_eq
#print axioms Lecture.WeilFrames.radius_native
#print axioms Lecture.WeilFrames.potential_native
#print axioms Lecture.WeilFrames.hessian_chern
#print axioms Lecture.WeilFrames.canonical_region
#print axioms Lecture.WeilFrames.small_native
#print axioms VersionSeven.chern_on_domain
#print axioms VersionSeven.truncate_power
#print axioms VersionSeven.localForms_chern
#print axioms Lecture.geometric_localForms
#print axioms Lecture.Native.section_continuous
#print axioms Lecture.Native.pair_continuous
#print axioms Lecture.Native.pull_radius
#print axioms Lecture.Native.pull_weight
#print axioms Lecture.Native.open_germ
#print axioms Lecture.Native.open_jet
#print axioms Lecture.Native.open_matrices
#print axioms Lecture.WeilFrames.zero_on
#print axioms Lecture.WeilFrames.continuous_on
#print axioms Lecture.WeilFrames.potential_on
#print axioms Lecture.WeilFrames.regular_on
#print axioms Lecture.WeilFrames.bundle_on
#print axioms VersionSeven.chern_on_open
#print axioms VersionSeven.ChernDataOn.mass
#print axioms VersionSeven.localForms_near
#print axioms VersionSeven.rank_restrict
#print axioms VersionSeven.rank_of_mass
#print axioms VersionSeven.rank_above
#print axioms VersionSeven.rank_above_of_class
#print axioms VersionSeven.obstruction_above
#print axioms VersionSeven.theorem_1_3_1_chern
#print axioms VersionSeven.truncation_tail
#print axioms Lecture.WeilFrames.inclusion_smooth
#print axioms Lecture.WeilFrames.inclusion_hol
#print axioms Lecture.WeilFrames.localCover
#print axioms Lecture.WeilFrames.display_base
#print axioms Lecture.WeilFrames.read_on
#print axioms Lecture.WeilFrames.section_coordinates
#print axioms Lecture.WeilFrames.restrictMetric_apply
#print axioms Lecture.WeilFrames.radius_restrict
#print axioms Lecture.WeilFrames.radius_local
#print axioms Lecture.WeilFrames.weight_local
#print axioms Lecture.WeilFrames.smooth_over
#print axioms Lecture.WeilFrames.curvature_over
#print axioms Lecture.WeilFrames.chern_over
#print axioms Lecture.WeilFrames.over_zero
#print axioms Lecture.WeilFrames.over_continuous
#print axioms Lecture.WeilFrames.over_potential
#print axioms Lecture.hermitian_diagonal
#print axioms Lecture.bounds_hermitian
#print axioms Lecture.estimates_hermitian
#print axioms Lecture.WeilFrames.smallOver_background
#print axioms Lecture.WeilFrames.smallOver_reference
#print axioms Lecture.WeilFrames.smallOver_iff
#print axioms Lecture.WeilFrames.power_over
#print axioms VersionSeven.localForms_over
#print axioms VersionSeven.lemma_4_2_over
#print axioms Lecture.WeilFrames.restrict_chern
#print axioms Lecture.WeilFrames.small_restrict
#print axioms Lecture.WeilFrames.over_comparison
#print axioms Lecture.WeilFrames.change_reference
#print axioms VersionSeven.lemma_4_1_over
#print axioms VersionSeven.theorem_1_3_1_over
#print axioms Kahler.split_tangent
#print axioms Kahler.determine_by_normal
#print axioms Kahler.radial_tangent
#print axioms Kahler.Real11.normal_multiple
#print axioms Kahler.regularFlat_iff
#print axioms Lecture.normal_coefficient
#print axioms Lecture.normal_mixed
#print axioms Lecture.unitary_covariant
#print axioms Lecture.mixed_tangent_iff
#print axioms Lecture.radial_type
#print axioms Lecture.realize_radial
#print axioms Lecture.radial_nilpotent
#print axioms Lecture.radial_critical
#print axioms Lecture.radial_multiple
#print axioms Lecture.radial_wedge_of_flat
#print axioms Lecture.radial_coefficient_iff
#print axioms Lecture.real_mixed_form
#print axioms Lecture.real_trace_form
#print axioms Lecture.radial_real_form
#print axioms Lecture.hessian_read
#print axioms Lecture.real_ddcu
#print axioms Lecture.radial_top
#print axioms Lecture.radial_test_iff
#print axioms Lecture.radial_zero_iff
#print axioms Lecture.levi_reparam
#print axioms Lecture.hessian_reparam
#print axioms Lecture.ddcu_form
#print axioms Lecture.ddcu_reparam
#print axioms Lecture.square_reparam
#print axioms Lecture.LeviConstraint.comp
#print axioms Lecture.constraint_iff_truncations
#print axioms Lecture.constraint_iff_compositions
#print axioms Lecture.constraint_low
#print axioms Lecture.constraint_iff_flat
#print axioms VersionSeven.radial_above_of_class
#print axioms VersionSeven.obstruction_radial
#print axioms Kahler.levi_of_constant
#print axioms Kahler.OuterZero.truncate_levi
#print axioms VersionSeven.rigidity_over
#print axioms Lecture.Line.project_scalar
#print axioms Lecture.Line.project_zero
#print axioms Lecture.Line.nonzero_of_unit
#print axioms Lecture.Line.represent_unit
#print axioms Lecture.Line.project_transition
#print axioms Lecture.Line.adapted_quotient
#print axioms Lecture.Line.adapted_thick
#print axioms Lecture.Line.thick_formula
#print axioms Lecture.Line.classThick_mem_iff
#print axioms Lecture.Line.thick_le
#print axioms Lecture.Line.Frames.thickDown_generates
#print axioms Lecture.Line.Frames.thickDown_zero
#print axioms Lecture.Line.Frames.liftsOnThick_mono
#print axioms Lecture.Line.thick_mono
#print axioms Lecture.Line.to_thick
#print axioms Lecture.Line.from_thick
#print axioms Shrink.scale_of_adapted
#print axioms Shrink.metric_of_adapted
#print axioms VersionSeven.estimates_of_thick
#print axioms VersionSeven.lemma_4_1_thick
#print axioms VersionSeven.radial_above_of_thick
#print axioms VersionSeven.obstruction_thick
#print axioms Lecture.Line.paired_orders
#print axioms Lecture.Line.paired_classes
#print axioms Lecture.Line.paired_sections
#print axioms VersionSeven.theorem_1_3_1_thick
#print axioms Weights.potential_factor_near
#print axioms Gluing.Partition.smooth_partition
#print axioms Gluing.Partition.factor
#print axioms Gluing.Partition.smooth_potential
#print axioms Gluing.Partition.transition_one
#print axioms Gluing.Partition.agreement
#print axioms Gluing.Partition.select_near
#print axioms Primitive.bar_apply
#print axioms Primitive.coordinate_part
#print axioms Primitive.Regular.chart
#print axioms Primitive.Smooth.add
#print axioms Primitive.Smooth.adapted
#print axioms Primitive.Smooth.realize
#print axioms Primitive.Smooth.d_chart
#print axioms Primitive.scale_coordinate
#print axioms Primitive.smooth_scale
#print axioms Primitive.cutoff_inside
#print axioms Primitive.cutoff_pair
#print axioms Gluing.Partition.part_near
#print axioms Gluing.Partition.regular_near
#print axioms Gluing.Partition.Represents.scale
#print axioms Gluing.Partition.glue
#print axioms Reference.curvature_potential
#print axioms Reference.curvature_d_pair
#print axioms Primitive.equal_at
#print axioms Primitive.exact_of_charts
#print axioms Primitive.ExactNear.smoothD
#print axioms Primitive.DivisibleAt.of_factor
#print axioms Primitive.DivisibleAt.change
#print axioms Primitive.DivisibleAt.type_near
#print axioms Primitive.DivisibleAt.zero
#print axioms EqualNormRefinement.corrected_frame
#print axioms EqualNormRefinement.corrected_chart
#print axioms EqualNormRefinement.original_equation
#print axioms Primitive.WithOrder.smoothD
#print axioms EqualNormRefinement.corrected_primitive
#print axioms Lecture.WeilFrames.chernSection_metric
#print axioms Lecture.WeilFrames.chernSection_reference
#print axioms Lecture.WeilFrames.localChange_metric
#print axioms Primitive.d_one
#print axioms Primitive.d_power
#print axioms Primitive.DivisibleAt.derivative
#print axioms Gluing.Partition.mul_support
#print axioms Gluing.Partition.exists_inside
#print axioms EqualNormRefinement.corrected_outside
#print axioms VersionSeven.primitive_on_thick
#print axioms VersionSeven.lemma_4_1_from_power
#print axioms VersionSeven.lemma_4_1_primitive
#print axioms Kahler.Region.compact_below
#print axioms Kahler.Region.compact_tail
#print axioms Kahler.Region.trim
#print axioms Lecture.OnModel.integrations
#print axioms Lecture.OnModel.localForms
#print axioms Lecture.onModel_of_compact
#print axioms Lecture.CommonModel.compact_tail
#print axioms Lecture.CommonModel.realize
#print axioms Lecture.commonModel_of_volume
#print axioms Lecture.HasLocalForms.uniform
#print axioms Lecture.CommonModel.radii
#print axioms VersionSeven.pullback_region
#print axioms VersionSeven.common_domain
#print axioms VersionSeven.CommonDomain.read
#print axioms Lecture.fixed_collar
#print axioms Lecture.truncate_collar
#print axioms Lecture.truncate_upper
#print axioms VersionSeven.localForms_v7
#print axioms VersionSeven.FixedForms.mass
#print axioms Lecture.Native.inverse_germ
#print axioms Lecture.Native.restrict_coordinate
#print axioms Primitive.ExactNear.chart
#print axioms Lecture.Native.restrict_smooth
#print axioms Lecture.Native.restrict_divisible
#print axioms Lecture.Native.restrict_exact
#print axioms Lecture.WeilFrames.restrict_chernSection
#print axioms Lecture.WeilFrames.restrict_primitive
#print axioms VersionSeven.prepare_over
#print axioms VersionSeven.localForms_and_mass
#print axioms VersionSeven.rigidity_local
#print axioms VersionSeven.failureOrders_iff
#print axioms VersionSeven.obstruction_local
#print axioms VersionSeven.theorem_1_3_1_local
#print axioms VersionSeven.theorem_1_3_1_neighborhood
#print axioms VersionSeven.map_approach
#print axioms VersionSeven.smooth_descend
#print axioms VersionSeven.psh_descend
#print axioms VersionSeven.theorem_1_3_1_punctured
#print axioms VersionSeven.FailureOrders.first_failure
#print axioms VersionSeven.psh_to_open
#print axioms VersionSeven.local_test
#print axioms VersionSeven.theorem_1_3_1_on_complement
