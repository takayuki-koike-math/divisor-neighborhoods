module

import Bridges.AfterTheorem11
import Bridges.ProofV7Statement
import Bridges.FlatExtensionV7
import Bridges.TraceMetricV7
import Bridges.GammaV7
import Bridges.GrowthV7
import Bridges.TraceEqualityV7
import Bridges.TraceLogV7
import Bridges.TraceStokesV7
import Bridges.TracePoissonV7
import Bridges.GammaNormalV7
import Bridges.CurveInputV7
import Bridges.TraceConclusionV7
import Bridges.TraceBoundaryV7
import Bridges.TraceSmoothV7
import Bridges.TracePartitionV7
import Bridges.TraceKahlerV7
import Bridges.GammaMotionV7
import Bridges.CurveGeometryV7
import Bridges.TraceSteinV7
import Bridges.TraceTensorProofV7
import Bridges.TraceBoundaryProofV7
import Bridges.TraceStokesProofV7
import Bridges.TraceAmbientProofV7
import Bridges.TraceRestrictionProofV7
import Bridges.TraceLaplacianProofV7
import Bridges.TracePoincareProofV7
import Bridges.TraceDegreeProofV7
import Bridges.TraceSurfaceProofV7
import Bridges.TraceResolutionProofV7
import Bridges.TraceGTProofV7
import Bridges.TraceGTSurfaceV7
import Bridges.TraceOperatorV7
import Bridges.TraceCotangentV7
import Bridges.TraceFramesV7
import Bridges.TracePotentialV7
import Bridges.GammaOrdersV7
import Bridges.CurveNormalV7
import Bridges.FiniteGrowth
import Bridges.TraceEllipticV7
import Bridges.TraceVolumeV7
import Bridges.GammaFlatV7
import Bridges.CurveIntrinsicV7
import Bridges.TraceRealizeV7
import Bridges.TracePatchV7
import Bridges.TraceDifferentialV7
import Bridges.TraceTransportV7
import Bridges.GammaGluingV7
import Bridges.CurveGrowthV7
import Bridges.TraceBoundsV7
import Bridges.TraceChartFormsV7
import Bridges.GammaProductV7
import Bridges.CurveComparisonV7
import Bridges.TraceEnergyV7
import Bridges.GammaSubmersionV7
import Bridges.CurveLocalDataV7
import Bridges.TraceMixedV7
import Bridges.TraceErrorV7
import Bridges.TraceDivisorV7
import Bridges.TraceMultipliersV7
import Bridges.GammaHolonomyV7
import Bridges.CurveUedaV7
import Bridges.GammaSuspensionV7
import Bridges.CurveFlatV7
import Bridges.GammaFamilyV7
import Bridges.CurveTypeV7
import Bridges.GammaStabilityV7
import Bridges.CurveChartsV7
import Bridges.LectureFirstTransfer
import Bridges.LectureTraceIntegral

/-! Selected statements and axiom checks for version 7.
Read the types to see the geometric hypotheses. -/

open DivisorNeighborhoods

/- Check the argument list as well as the axioms. Keep the earlier
interface and check the v7 conclusion with boundary regularity discharged. -/
section
open ANNS.ChapterIII ComplexGeometry AnalyticGeometry
example {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] {A : ComplexGeometry.Atlas X} (p : A.Pure n)
    (D : Weil.Divisor A.object) (Ω : TopologicalSpace.Opens X)
    (hn : 2 ≤ n) (hdD : Weil.Effective D)
    (hk : IsCompact (Lecture.supportOf A D)) (hy : IsConnected (Lecture.supportOf A D))
    (hi : Lecture.supportOf A D ⊆ Ω) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty) :
    Trace.ResolvedConclusion p D Ω hn hdD hc :=
  Trace.theorem_1_1_direct_v7 p D Ω hn hdD hk hy hi hc hkΩ he
example {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] {A : ComplexGeometry.Atlas X} (p : A.Pure n)
    (D : Weil.Divisor A.object) (Ω : TopologicalSpace.Opens X)
    (hn : 2 ≤ n) (hdD : Weil.Effective D)
    (hk : IsCompact (Lecture.supportOf A D)) (hy : IsConnected (Lecture.supportOf A D))
    (hi : Lecture.supportOf A D ⊆ Ω) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty) :
    Trace.DegreeAndNeighborhoods p D Ω hn hdD hc :=
  Trace.theorem_1_1_v7_complete p D Ω hn hdD hk hy hi hc hkΩ he
end

/- Theorem 1.1 in dimension two and ANNS III.2.144. -/
#check Trace.Surface.curvature_of_unit
#check Trace.Surface.adapted_inside
#check Trace.Surface.integral_chart
#check Trace.chern_weight
#check Trace.chern_value
#check Trace.Surface.square_integral
#check Trace.Surface.selfIntersection
#check Trace.Surface.selfIntersection_components
#check Trace.Surface.currentDegree
#check Trace.Surface.currentDegree_eq
#check Trace.Surface.currentDegree_realized
#check Trace.Surface.chern_square
#check Trace.Surface.density_eq
#check Trace.Surface.qOmega_selfIntersection
#check Trace.surfaceDensity
#check Trace.surface_integral_chart
#check Trace.surface_integral
#check Trace.Surface.equation
#check Trace.Surface.divisorDisplay
#check Trace.Surface.coefficient_eq
#check Trace.Surface.normSq
#check Trace.Surface.normSq_eq
#check Trace.Surface.normSq_smooth
#check Trace.Surface.reference
#check Trace.Surface.reference_weight
#check Trace.pairing_second_metric
#check Trace.theorem_1_1_surface_v7
#check Trace.PL.SingularResolution
#check Trace.PL.SingularResolution.of_anns
#check Trace.PL.modification_of_resolution
#check Trace.PL.Frame.singularSources_of_resolution
#check Trace.PL.Frame.sources_of_resolution
#check Trace.PL.Frame.ComponentMaps
#check Trace.PL.Frame.componentMaps
#check Trace.PL.Frame.component_integral
#check Trace.PL.Frame.resolvedSum
#check Trace.PL.Frame.divisor_eq_sum
#check Trace.PL.Frame.resolvedSum_independent
#check Trace.PL.IntegrationData.unique_current
#check Trace.PL.IntegrationData.action_components
#check Trace.PL.unique_of_integration
#check Trace.ResolvedConclusion
#check Trace.theorem_1_1_direct_v7

/- Lemma 2.3 and Theorem 1.1 with boundary regularity. -/
#check Trace.Tensor.HalfBallProblem
#check Trace.Tensor.HalfBallProblem.second_weak
#check Trace.Tensor.HalfBallProblem.boundary_regular
#check Trace.Tensor.HalfBallProblem.representative
#check Trace.Tensor.frontier_smoothness_v7
#check Trace.DegreeAndNeighborhoods
#check Trace.theorem_1_1_v7_complete
#check Trace.theorem_1_1_surface_v7_complete

#print axioms Trace.Tensor.HalfBallProblem.NearTest.mul
#print axioms Trace.Tensor.HalfBallProblem.Regular.add
#print axioms Trace.Tensor.HalfBallProblem.Regular.mul
#print axioms Trace.Tensor.HalfBallProblem.Regular.sub
#print axioms Trace.Tensor.HalfBallProblem.Regular.smooth
#print axioms Trace.Tensor.HalfBallProblem.Regular.sum
#print axioms Trace.Tensor.HalfBallProblem.tangential_approx
#print axioms Trace.Tensor.HalfBallProblem.tangential_bound
#print axioms Trace.Tensor.OrientedLevel.hasVolume
#print axioms Trace.Tensor.OrientedLevel.half_ball
#print axioms Trace.Tensor.HalfBallProblem.forward_partial
#print axioms Trace.Tensor.HalfBallProblem.weighted_partial
#print axioms Trace.Tensor.HalfBallProblem.uniform_bounds
#print axioms Trace.Tensor.HalfBallProblem.young_bound
#print axioms Trace.Tensor.HalfBallProblem.coercive
#print axioms Trace.Tensor.HalfBallProblem.convex_sequence
#print axioms Trace.Tensor.HalfBallProblem.weighted_strong
#print axioms Trace.Tensor.HalfBallProblem.tangential_diagonal
#print axioms Trace.Tensor.HalfBallProblem.differentiatedLoad
#print axioms Trace.Tensor.HalfBallProblem.differentiatedLoad_memLp
#print axioms Trace.Tensor.HalfBallProblem.differentiated_equation
#print axioms Trace.Tensor.HalfBallProblem.differentiated_load_exists
#print axioms Trace.Tensor.HalfBallProblem.smooth_of_closed_derivatives
#print axioms Trace.Tensor.ball_duality
#print axioms Trace.Tensor.ball_graph_bound
#print axioms Trace.Tensor.HalfBallProblem.tangential_estimate
#print axioms Trace.Tensor.HalfBallProblem.reflection_series
#print axioms Trace.Tensor.HalfBallProblem.translated_inside
#print axioms Trace.Tensor.HalfBallProblem.StrongLimit.on_shift
#print axioms Trace.Tensor.HalfBallProblem.StrongLimit.on_forward
#print axioms Trace.Tensor.HalfBallProblem.scalar_strong
#print axioms Trace.Tensor.HalfBallProblem.partial_strong
#print axioms Trace.Tensor.HalfBallProblem.flux_strong
#print axioms Trace.Tensor.HalfBallProblem.NearTest
#print axioms Trace.Tensor.HalfBallProblem.NearEq
#print axioms Trace.Tensor.HalfBallProblem.NearD
#print axioms Trace.Tensor.HalfBallProblem.NearL2
#print axioms Trace.Tensor.HalfBallProblem.Regular
#print axioms Trace.Tensor.HalfBallProblem.NearTest.mono
#print axioms Trace.Tensor.HalfBallProblem.NearTest.partial
#print axioms Trace.Tensor.HalfBallProblem.NearTest.pair
#print axioms Trace.Tensor.HalfBallProblem.Regular.base
#print axioms Trace.Tensor.HalfBallProblem.Regular.down
#print axioms Trace.Tensor.HalfBallProblem.NearD.unique
#print axioms Trace.Tensor.HalfBallProblem.NearD.congr_left
#print axioms Trace.Tensor.HalfBallProblem.Regular.of_eq
#print axioms Trace.Tensor.HalfBallProblem.Regular.derivative
#print axioms Trace.Tensor.HalfBallProblem.NearD.commute
#print axioms Trace.Tensor.HalfBallProblem.mixed_eq
#print axioms Trace.Tensor.HalfBallProblem.normal_formula
#print axioms Trace.Tensor.HalfBallProblem.hessian_bound
#print axioms Trace.Tensor.HalfBallProblem.load_regular
#print axioms Trace.Tensor.HalfBallProblem.boundary_regular
#print axioms Trace.Tensor.HalfBallProblem.all_orders
#print axioms Trace.Tensor.HalfBallProblem.all_orders_at
#print axioms Trace.Tensor.HalfBallProblem.Jets
#print axioms Trace.Tensor.HalfBallProblem.jets
#print axioms Trace.Tensor.HalfBallProblem.value_l2
#print axioms Trace.Tensor.HalfBallProblem.Jets.d₁
#print axioms Trace.Tensor.HalfBallProblem.Jets.d₂
#print axioms Trace.Tensor.HalfBallProblem.Jets.regular_one
#print axioms Trace.Tensor.HalfBallProblem.Jets.regular_two
#print axioms Trace.Tensor.HalfBallProblem.regular_two
#print axioms Trace.Tensor.HalfBallProblem.StrongLimit
#print axioms Trace.Tensor.HalfBallProblem.StrongLimit.congr
#print axioms Trace.Tensor.HalfBallProblem.StrongLimit.add
#print axioms Trace.Tensor.HalfBallProblem.StrongLimit.sub
#print axioms Trace.Tensor.HalfBallProblem.StrongLimit.sum
#print axioms Trace.Tensor.HalfBallProblem.StrongLimit.mono
#print axioms Trace.Tensor.HalfBallProblem.StrongLimit.translate
#print axioms Trace.Tensor.HalfBallProblem.StrongLimit.mul
#print axioms Trace.Tensor.HalfBallProblem.StrongLimit.pair
#print axioms Trace.Tensor.HalfBallProblem.StrongLimit.integrable
#print axioms Trace.Tensor.HalfBallProblem.load_bound
#print axioms Trace.Tensor.HalfBallProblem.localized_memLp
#print axioms Trace.Tensor.HalfBallProblem.localize_derivative
#print axioms Trace.Tensor.HalfBallProblem.side
#print axioms Trace.Tensor.HalfBallProblem.mirror
#print axioms Trace.Tensor.HalfBallProblem.mirror_apply
#print axioms Trace.Tensor.HalfBallProblem.mirror_inverse
#print axioms Trace.Tensor.HalfBallProblem.mirror_face
#print axioms Trace.Tensor.HalfBallProblem.mirror_compact
#print axioms Trace.Tensor.HalfBallProblem.mirror_partial
#print axioms Trace.Tensor.HalfBallProblem.mirror_map
#print axioms Trace.Tensor.HalfBallProblem.reflected
#print axioms Trace.Tensor.HalfBallProblem.reflected_mem
#print axioms Trace.Tensor.HalfBallProblem.mirror_integral
#print axioms Trace.Tensor.HalfBallProblem.reflected_pair
#print axioms Trace.Tensor.HalfBallProblem.mixed_step
#print axioms Trace.Tensor.HalfBallProblem.mixed_bound
#print axioms Trace.Tensor.normal_test
#print axioms Trace.Tensor.normal_test_identity
#print axioms Trace.Tensor.normal_pair_limit
#print axioms Trace.Tensor.HalfBallProblem
#print axioms Trace.DegreeAndNeighborhoods
#print axioms Trace.theorem_1_1_v7_complete
#print axioms Trace.Tensor.HalfBallProblem.recover
#print axioms Trace.Tensor.HalfBallProblem.Extends
#print axioms Trace.Tensor.HalfBallProblem.extends_derivative
#print axioms Trace.Tensor.HalfBallProblem.of_limit
#print axioms Trace.Tensor.HalfBallProblem.restrict_ball
#print axioms Trace.Tensor.HalfBallProblem.shrink
#print axioms Trace.Tensor.HalfBallProblem.recenter
#print axioms Trace.Tensor.ball_ae
#print axioms Trace.Tensor.ball_representative
#print axioms Trace.Tensor.HalfBallProblem.hessian_representatives
#print axioms Trace.Tensor.HalfBallProblem.mixed_weak_bound
#print axioms Trace.Tensor.HalfBallProblem.second_weak
#print axioms Trace.Tensor.ball_graph_sequence
#print axioms Trace.Tensor.HalfBallProblem.translated_integral_le
#print axioms Trace.Tensor.HalfBallProblem.forward_integral_le
#print axioms Trace.Tensor.HalfBallProblem.uniform_shift_bound
#print axioms Trace.Tensor.HalfBallProblem.smooth_extension
#print axioms Trace.Tensor.HalfBallProblem.representative
#print axioms Trace.Tensor.HalfBallProblem.smooth_tempered
#print axioms Trace.Tensor.HalfBallProblem.Jets.tangent
#print axioms Trace.Tensor.HalfBallProblem.local_load
#print axioms Trace.Tensor.half_ball_problem
#print axioms Trace.Tensor.frontier_smoothness_v7
#print axioms Trace.theorem_1_1_surface_v7_complete
#print axioms Trace.Tensor.HalfBallProblem.forward
#print axioms Trace.Tensor.HalfBallProblem.backward
#print axioms Trace.Tensor.HalfBallProblem.weightedDifference
#print axioms Trace.Tensor.HalfBallProblem.tangentialTest
#print axioms Trace.Tensor.HalfBallProblem.weighted_smooth
#print axioms Trace.Tensor.HalfBallProblem.weighted_support
#print axioms Trace.Tensor.HalfBallProblem.tangential_admissible
#print axioms Trace.Tensor.HalfBallProblem.tangential_dual
#print axioms Trace.Tensor.HalfBallProblem.integrate_partial
#print axioms Trace.Tensor.HalfBallProblem.difference_pair
#print axioms Trace.Tensor.HalfBallProblem.tangential_transfer
#print axioms Trace.Tensor.HalfBallProblem.memLp_ball
#print axioms Trace.Tensor.HalfBallProblem.limit_sq
#print axioms Trace.Tensor.HalfBallProblem.ae_subsequence
#print axioms Trace.Tensor.HalfBallProblem.memLp
#print axioms Trace.Tensor.HalfBallProblem.partial_memLp
#print axioms Trace.Tensor.HalfBallProblem.scalar_limit
#print axioms Trace.Tensor.HalfBallProblem.zero_ae
#print axioms Trace.Tensor.HalfBallProblem.partial_limit
#print axioms Trace.Tensor.HalfBallProblem.pairing_limit
#print axioms Trace.Tensor.HalfBallProblem.op_support
#print axioms Trace.Tensor.HalfBallProblem.op_memLp
#print axioms Trace.Tensor.HalfBallProblem.dual_limit
#print axioms Trace.Tensor.HalfBallProblem.weak_partial
#print axioms Trace.Tensor.HalfBallProblem.reflection_weights
#print axioms Trace.Tensor.HalfBallProblem.face_test

#check Trace.PL.Frame.divisor_eq_regular_sum
#check Trace.PL.IntegrationData.action_regular
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96_direct
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.remark_2_98_direct
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.theorem_2_99_direct
#check Trace.theorem_1_1_resolved_v7
#check Trace.theorem_1_1_of_anns_resolution
#check Trace.pairing_closed_test
#check Trace.surface_square
#check Trace.qOmega_surface
#check Trace.Surface.scalar_square
#check Trace.Surface.chart_square
#check Trace.Surface.chart_volume_real
#check Trace.square_on_open
#check Trace.qOmega_adapted

#print axioms Trace.Surface.curvature_of_unit
#print axioms Trace.Surface.adapted_inside
#print axioms Trace.Surface.integral_chart
#print axioms Trace.chern_weight
#print axioms Trace.chern_value
#print axioms Trace.Surface.square_integral
#print axioms Trace.Surface.selfIntersection
#print axioms Trace.Surface.selfIntersection_components
#print axioms Trace.Surface.currentDegree
#print axioms Trace.Surface.currentDegree_eq
#print axioms Trace.Surface.currentDegree_realized
#print axioms Trace.Surface.chern_square
#print axioms Trace.Surface.density_eq
#print axioms Trace.Surface.qOmega_selfIntersection
#print axioms Trace.surfaceDensity
#print axioms Trace.surface_integral_chart
#print axioms Trace.surface_integral
#print axioms Trace.Surface.equation
#print axioms Trace.Surface.divisorDisplay
#print axioms Trace.Surface.coefficient_eq
#print axioms Trace.Surface.normSq
#print axioms Trace.Surface.normSq_eq
#print axioms Trace.Surface.normSq_smooth
#print axioms Trace.Surface.reference
#print axioms Trace.Surface.reference_weight
#print axioms Trace.pairing_second_metric
#print axioms Trace.theorem_1_1_surface_v7
#print axioms Trace.PL.SingularResolution
#print axioms Trace.PL.SingularResolution.of_anns
#print axioms Trace.PL.modification_of_resolution
#print axioms Trace.PL.Frame.singularSources_of_resolution
#print axioms Trace.PL.Frame.sources_of_resolution
#print axioms Trace.PL.Frame.ComponentMaps
#print axioms Trace.PL.Frame.componentMaps
#print axioms Trace.PL.Frame.component_integral
#print axioms Trace.PL.Frame.resolvedSum
#print axioms Trace.PL.Frame.divisor_eq_sum
#print axioms Trace.PL.Frame.resolvedSum_independent
#print axioms Trace.PL.IntegrationData.unique_current
#print axioms Trace.PL.IntegrationData.action_components
#print axioms Trace.PL.unique_of_integration
#print axioms Trace.ResolvedConclusion
#print axioms Trace.theorem_1_1_direct_v7
#print axioms Trace.PL.Frame.divisor_eq_regular_sum
#print axioms Trace.PL.IntegrationData.action_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96_direct
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.remark_2_98_direct
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.theorem_2_99_direct
#print axioms Trace.theorem_1_1_resolved_v7
#print axioms Trace.theorem_1_1_of_anns_resolution
#print axioms Trace.pairing_closed_test
#print axioms Trace.surface_square
#print axioms Trace.qOmega_surface
#print axioms Trace.Surface.scalar_square
#print axioms Trace.Surface.chart_square
#print axioms Trace.Surface.chart_volume_real
#print axioms Trace.square_on_open
#print axioms Trace.qOmega_adapted

/- Theorem 1.1, the degree in the introduction and (2.9). -/
#check Trace.ambientCurvature
#check Trace.ambientCurvature_eval
#check Trace.ambientCurvature_closed
#check Trace.qOmega
#check Trace.qOmega_independent
#check Trace.divisor_closed
#check Trace.divisor_ddc_zero
#check Trace.OnOpen.restrict_coord
#check Trace.OnOpen.restrict_derivative
#check Trace.OnOpen.restrict_forms
#check Trace.OnOpen.restrictForm
#check Trace.OnOpen.restrictForm_d
#check Trace.DivisorPush
#check Trace.DivisorPush.unique
#check Trace.DivisorPush.vanish
#check Trace.DivisorPush.closed
#check Trace.ambient_divisor
#check Trace.qOmega_eq
#check Trace.ratio_near_support
#check Trace.degree_test
#check Trace.inside_connected
#check Trace.theorem_1_1_degree_v7
#check Trace.divisor_test
#check Trace.push_divisor
#check Trace.localize_derivative
#check Trace.OnOpen.inclusionHolomorphic
#check Trace.OnOpen.inclusionSmooth
#check Trace.OnOpen.restrictLine
#check Trace.OnOpen.restrictEquations
#check Trace.OnOpen.restrictCover
#check Trace.OnOpen.restrictReference
#check Trace.OnOpen.restrict_curvature
#check Trace.divisor_vanish

#print axioms Trace.ambientCurvature
#print axioms Trace.ambientCurvature_eval
#print axioms Trace.ambientCurvature_closed
#print axioms Trace.qOmega
#print axioms Trace.qOmega_independent
#print axioms Trace.divisor_closed
#print axioms Trace.divisor_ddc_zero
#print axioms Trace.OnOpen.restrict_coord
#print axioms Trace.OnOpen.restrict_derivative
#print axioms Trace.OnOpen.restrict_forms
#print axioms Trace.OnOpen.restrictForm
#print axioms Trace.OnOpen.restrictForm_d
#print axioms Trace.DivisorPush
#print axioms Trace.DivisorPush.unique
#print axioms Trace.DivisorPush.vanish
#print axioms Trace.DivisorPush.closed
#print axioms Trace.ambient_divisor
#print axioms Trace.qOmega_eq
#print axioms Trace.ratio_near_support
#print axioms Trace.degree_test
#print axioms Trace.inside_connected
#print axioms Trace.theorem_1_1_degree_v7
#print axioms Trace.divisor_test
#print axioms Trace.push_divisor
#print axioms Trace.localize_derivative
#print axioms Trace.OnOpen.inclusionHolomorphic
#print axioms Trace.OnOpen.inclusionSmooth
#print axioms Trace.OnOpen.restrictLine
#print axioms Trace.OnOpen.restrictEquations
#print axioms Trace.OnOpen.restrictCover
#print axioms Trace.OnOpen.restrictReference
#print axioms Trace.OnOpen.restrict_curvature
#print axioms Trace.divisor_vanish

/- Unitary flat extension on a neighborhood of the reduced support. -/
#check Lecture.Line.Unitary.phase
#check Lecture.Line.Unitary.neighborhood
#check Lecture.Line.Unitary.flatOnDomain
#check Lecture.Line.Unitary.domainValue
#check Lecture.Line.Unitary.trace_transition
#check Lecture.Line.Unitary.restrictionIso_one
#check Lecture.Line.Unitary.generator_coord
#check VersionSeven.initialSection_generates
#check VersionSeven.flat_extension_v7
#check VersionSeven.theorem_1_3_1_of_retraction_v7
#check VersionSeven.corollary_4_3_of_retraction_v7

#print axioms Lecture.Line.Unitary.ambientSystem
#print axioms Lecture.Line.Unitary.ambientValue
#print axioms Lecture.Line.Unitary.matrixValue
#print axioms Lecture.Line.Unitary.ambientFlat
#print axioms Lecture.Line.Unitary.domainOpen
#print axioms Lecture.Line.Unitary.domainCover
#print axioms Lecture.Line.Unitary.onDomain
#print axioms Lecture.Line.Unitary.flatOnDomain
#print axioms Lecture.Line.Unitary.domainValue
#print axioms Lecture.Line.Unitary.onCenter
#print axioms Lecture.Line.Unitary.patches
#print axioms Lecture.Line.Unitary.neighborhood
#print axioms Lecture.Line.Unitary.patches_open
#print axioms Lecture.Line.Unitary.patches_cover
#print axioms Lecture.Line.Unitary.extend
#print axioms Lecture.Line.Unitary.systemOfFlat
#print axioms Lecture.Line.Unitary.transition_value
#print axioms Lecture.Line.Unitary.restricted
#print axioms Lecture.Line.Unitary.trace_open
#print axioms Lecture.Line.Unitary.trace_transition
#print axioms Lecture.Line.Unitary.restrictionIso
#print axioms Lecture.Line.Unitary.restrictionIso_one
#print axioms Lecture.Line.Unitary.comparisonRatio
#print axioms Lecture.Line.Unitary.comparisonGenerator
#print axioms Lecture.Line.Unitary.comparisonGenerator_generates
#print axioms VersionSeven.DivisorFlat
#print axioms VersionSeven.initialSection
#print axioms VersionSeven.initialSection_generates
#print axioms VersionSeven.flat_extension_v7
#print axioms VersionSeven.theorem_1_3_1_of_retraction_v7
#print axioms VersionSeven.corollary_4_3_of_retraction_v7
#print axioms Lecture.Line.Unitary.frameChange
#print axioms Lecture.Line.Unitary.identifyFrames
#print axioms Lecture.Line.Unitary.frameIso
#print axioms Lecture.Line.Unitary.frameIso_coord
#print axioms Lecture.Line.Unitary.frameIso_one
#print axioms Lecture.Line.Unitary.flatOverlap
#print axioms Lecture.Line.Unitary.rankFrames
#print axioms Lecture.Line.Unitary.rankEntry
#print axioms Lecture.Line.Unitary.generatorCoefficient
#print axioms Lecture.Line.Unitary.generatorCoefficient_compatible
#print axioms Lecture.Line.Unitary.generator
#print axioms Lecture.Line.Unitary.generator_coord
#print axioms Lecture.Line.Unitary.generator_generates
#print axioms Lecture.Line.Unitary.generator_unique
#print axioms Lecture.Line.Unitary.center_ideal
#print axioms Lecture.Line.Unitary.center_value
#print axioms Lecture.Line.Unitary.center_space
#print axioms Lecture.Line.Unitary.center_reduced
#print axioms Lecture.Line.Unitary.center_ext
#print axioms Lecture.Line.Unitary.Retraction
#print axioms Lecture.Line.Unitary.Retraction.patch
#print axioms Lecture.Line.Unitary.Retraction.opened
#print axioms Lecture.Line.Unitary.Retraction.member
#print axioms Lecture.Line.Unitary.Retraction.image_mem
#print axioms Lecture.Line.Unitary.Retraction.slice
#print axioms Lecture.Line.Unitary.Retraction.union
#print axioms Lecture.Line.Unitary.Retraction.covers
#print axioms Lecture.Line.Unitary.Retraction.pull
#print axioms Lecture.Line.Unitary.Retraction.pull_apply
#print axioms Lecture.Line.Unitary.Retraction.agrees
#print axioms Lecture.Line.Unitary.line_entry
#print axioms Lecture.Line.Unitary.scalar
#print axioms Lecture.Line.Unitary.scalar_eq
#print axioms Lecture.Line.Unitary.norm_entry
#print axioms Lecture.Line.Unitary.phase
#print axioms Lecture.Line.Unitary.phase_apply
#print axioms Lecture.Line.Unitary.phase_restrict

#check Oka.Stein.SteinManifold.embedding
#check Trace.SteinPotential.of_stein
#check Trace.cotangent_top
#check Trace.MetricFrame.exists_frame
#check Trace.MetricFrame.poincare
#check Trace.Divergence.elliptic
#check Trace.OperatorChart.tests
#check Trace.LocalOperatorCharts.elliptic
#check Trace.LocalOperatorCharts.borel
#check Gamma.SuspensionCharts.infinite_type
#check Gamma.theorem_1_2_of_orders
#check VersionSeven.unitaryOnCurve_of_normal
#check VersionSeven.theorem_1_3_2_normal_v7

#check ANNS.EllipticLocal.smooth_L2_of_duality
#check Trace.MetricFrame.weak_laplace
#check Trace.EllipticChart.duality
#check Trace.LocalEllipticCharts.regularity
#check Trace.PL.Patch.matrix_metric
#check Trace.PL.Patch.volume_eq
#check Trace.PL.Patch.metricChart
#check Trace.PL.borel_of_charts
#check Gamma.FlatNeighborhood.exclusion
#check Gamma.SuspensionCharts.fiber_retraction
#check Gamma.theorem_1_2_of_suspension
#check VersionSeven.intrinsicOrder_iff_lift
#check VersionSeven.theorem_1_3_2_intrinsic_v7
#check VersionSeven.theorem_1_3_2_on_curve_v7

#check Lecture.smooth_field_exists
#check Trace.PL.frame_compatible
#check Trace.PL.ChartTest.read_d
#check Trace.PL.ChartTest.read_dc
#check Trace.PL.MetricChart.forms
#check Trace.PL.MetricData.forms
#check Gamma.SuspensionCharts.submersive
#check Gamma.theorem_1_2_of_gluing
#check VersionSeven.transverse_distance
#check VersionSeven.UedaUpperLocal.transverse
#check VersionSeven.UedaLowerLocal.transverse
#check VersionSeven.theorem_1_3_2_growth_v7

#check Trace.MetricFrame.error_bounds
#check Trace.PL.ChartTest.coefficient
#check Trace.PL.FormChart.mixed
#check Trace.PL.FormData.testData
#check Gamma.Projection.product_sections
#check Gamma.Projection.openFiber
#check Gamma.Projection.divisorEquations
#check Gamma.theorem_1_2_of_product
#check VersionSeven.uedaOrder_iff_transverseOrder
#check VersionSeven.theorem_1_3_2_transverse_v7
#check VersionSeven.theorem_1_3_2_fixed_v7

#check Trace.ErrorPairing.cancellation
#check Trace.ErrorPairing.cut
#check Trace.MetricFrame.errorCoeff_gradient
#check Trace.PL.TestData.localData
#check Gamma.Projection.simultaneous
#check Gamma.Projection.fiberAtlas
#check Gamma.theorem_1_2_of_submersions
#check VersionSeven.theorem_1_3_2_local_data_v7

#check Trace.LocalInteriorRegularity.global
#check Trace.PL.frame
#check Trace.PL.unique_on_compact
#check Trace.PL.divisor
#check Trace.gradient_product
#check Trace.MetricFrame.green
#check Trace.MetricFrame.divergence
#check Trace.MetricFrame.operators
#check Gamma.AdaptedCharts.projection
#check Gamma.AdaptedCharts.inclusion
#check Gamma.AdaptedCharts.localLifts
#check Gamma.LocalLifts.glue
#check Gamma.TubeMap.FiberAtlas.localIdentifications
#check Gamma.theorem_1_2_of_tangent_lifts
#check VersionSeven.CurveEquations.Matches.normalize
#check VersionSeven.CurveEquations.pointOrder_iff
#check VersionSeven.uedaOrder_iff_lift
#check VersionSeven.comparisonType_eq_uedaSystemType
#check VersionSeven.comparisonType_iff_uedaOrder
#check VersionSeven.theorem_1_3_2_ueda_v7

#check Trace.log_measure
#check Trace.PL.Row.chart_integral
#check Trace.PL.IntegrationData.formula
#check Trace.PL.localPL
#check Gamma.FamilyTube.compact
#check Gamma.TubeMap.localMotion
#check Gamma.theorem_1_2_of_family_tube
#check VersionSeven.CurveEquations.discrepancy_iff
#check VersionSeven.curveOrder_iff_lift
#check VersionSeven.comparisonType_eq_curveSystemType
#check VersionSeven.theorem_1_3_2_system_v7

#check Trace.stein_cover
#check Trace.metric_current
#check Trace.flat_log_current
#check Trace.equation_2_8
#check Trace.CutoffOperators.weak_cut
#check Trace.CutoffOperators.agrees_on_weight
#check Trace.SteinPotential.compactly_contained
#check Trace.SteinPotential.frontier_eq
#check Trace.ErrorField.integralForm_eq
#check Trace.SublevelStokes.smooth_data
#check Trace.ErrorField.cutoff_error
#check Trace.local_poincare
#check Trace.local_load
#check Trace.CutoffOperators.exhaustion
#check Trace.theorem_1_1_of_local_pseudoconvexity
#check Trace.Tensor.contract_normalize
#check Trace.Tensor.inner_normalize
#check Trace.Tensor.normalize_inj
#check Trace.Tensor.levi_mem
#check Trace.Tensor.curvature_mem
#check Trace.Tensor.reader_exists
#check Trace.Tensor.Reader.injective
#check Trace.Tensor.Reader.lift
#check Trace.Tensor.trace_weight
#check Trace.Tensor.Reader.pairing
#check Trace.Tensor.Reader.identify
#check Trace.Tensor.Sublevels.toSteinData
#check Trace.Tensor.SmoothUpTo.form
#check Trace.Tensor.Reader.realize
#check Trace.Tensor.Solutions.toSublevels
#check Trace.theorem_1_1_of_tensor_tests
#check Trace.Tensor.transfer_integral
#check Trace.Tensor.Approximants.identify
#check Trace.Tensor.sublevel_graph
#check Trace.Tensor.FiniteProblems.steinData
#check Trace.Tensor.interior_equation
#check Trace.theorem_1_1_of_boundary_data
#check Trace.Tensor.error_integral
#check Trace.Tensor.BoundaryIntegration.weighted
#check Trace.theorem_1_1_of_level_charts
#check Trace.Faces.derivative_change
#check Trace.Tensor.capped_normal
#check Trace.Tensor.OrientedLevel.reads
#check Trace.Tensor.level_charts
#check Trace.theorem_1_1_of_ambient_volume
#check Trace.OnOpen.restrict_form
#check Trace.OnOpen.oriented
#check Trace.OnOpen.restrict_tests
#check Trace.OnOpen.restrict_volume
#check Trace.OnOpen.restriction
#check Trace.OnOpen.operator_volume
#check Trace.OnOpen.density_spec
#check Trace.OnOpen.CoordinateDivergence
#check Trace.OnOpen.operator_charts
#check Trace.theorem_1_1_of_restriction
#check Trace.Divergence.matrix_positive
#check Trace.Divergence.matrix_metric
#check Trace.Divergence.flux_divergence
#check Trace.Divergence.matrix_smooth
#check Trace.Divergence.laplacian_eq
#check Trace.Divergence.laplacian_trace
#check Trace.Divergence.coordinate_divergence
#check Trace.Ambient.realize
#check Trace.theorem_1_1_of_kahler_form
#check Trace.Poincare.centered_ball
#check Trace.Poincare.global_bound
#check Trace.Poincare.derivative_bound
#check Trace.Poincare.energy_poincare
#check Trace.PL.Frame.sources
#check Trace.PL.Frame.singularSources_of_smooth
#check Trace.PL.Frame.sources_of_surface
#check Trace.PL.Frame.sources_of_dimension
#check Trace.Tensor.trace_zero
#check Trace.Tensor.sublevel_harmonic
#check Trace.MetricFrame.laplacian_smooth
#check Trace.Tensor.sublevel_laplace_test
#check Trace.Tensor.sublevel_weak
#check Trace.Tensor.sublevel_load
#check Trace.Tensor.FrontierSmoothness.smooth
#check Trace.Tensor.graph_eq_of_ae
#check Trace.lemma_2_1_of_kahler_form
#check Trace.theorem_1_1_of_frontier_smoothness
#check Trace.Faces.Charts.stokes
#check Trace.Tensor.LevelCharts.integration
#check Gamma.LineTube.transverse
#check Gamma.SquareCurve.geometry
#check Gamma.torsionNormal_iff
#check Gamma.HasLineTube.surface
#check Gamma.UedaPotential.tubular
#check Gamma.theorem_1_2_of_suspension_data
#check VersionSeven.curve_retraction
#check VersionSeven.curve_restriction_iso
#check VersionSeven.curveType_iff_lifts
#check VersionSeven.theorem_1_3_2_curve_v7

#print axioms Trace.LocalOperatorCharts.borel
#print axioms Trace.Divergence.partialR
#print axioms Trace.Divergence.realOp
#print axioms Trace.Divergence.op
#print axioms Trace.Divergence.principal
#print axioms Trace.Divergence.expression
#print axioms Trace.Divergence.coefficients
#print axioms Trace.Divergence.elliptic
#print axioms Trace.Divergence.component
#print axioms Trace.Divergence.realOp_congr
#print axioms Trace.LocalOperatorCharts
#print axioms Trace.OperatorChart.extend_test
#print axioms Trace.OperatorChart.tests
#print axioms Trace.OperatorChart.coord
#print axioms Trace.OperatorChart.point
#print axioms Trace.OperatorChart.weight
#print axioms Trace.OperatorChart.point_val
#print axioms Trace.OperatorChart.coord_meas
#print axioms Trace.OperatorChart.point_meas
#print axioms Trace.OperatorChart.weight_meas
#print axioms Trace.OperatorChart.integral_chart
#print axioms Trace.OperatorChart.restrict_chart
#print axioms Trace.OperatorChart.small_target
#print axioms Trace.OperatorChart.elliptic
#print axioms Trace.LocalOperatorCharts.elliptic
#print axioms Trace.cotangent_top
#print axioms Trace.MetricFrame.measurable_axes
#print axioms Trace.MetricFrame.Tangent
#print axioms Trace.MetricFrame.exists_frame
#print axioms Trace.MetricFrame.EnergyPoincare
#print axioms Trace.MetricFrame.poincare
#print axioms Trace.SteinPotential.embedding_derivative
#print axioms Trace.SteinPotential.square_compact
#print axioms Trace.SteinPotential.strict_pull
#print axioms Trace.SteinPotential.of_stein
#print axioms Gamma.SuspensionCharts.correction
#print axioms Gamma.SuspensionCharts.infinite_type
#print axioms Gamma.theorem_1_2_of_orders
#print axioms VersionSeven.unitaryOnCurve_of_normal
#print axioms VersionSeven.theorem_1_3_2_normal_v7

#print axioms Trace.LocalInteriorRegularity
#print axioms Trace.MetricFrame.laplaceTest
#print axioms Trace.MetricFrame.laplaceTest_ae
#print axioms Trace.MetricFrame.green_graph
#print axioms Trace.MetricFrame.weak_laplace
#print axioms Trace.LocalEllipticCharts
#print axioms Trace.EllipticChart.chartMeasure
#print axioms Trace.EllipticChart.domination
#print axioms Trace.EllipticChart.pull_mem
#print axioms Trace.EllipticChart.read
#print axioms Trace.EllipticChart.read_ae
#print axioms Trace.EllipticChart.read_pair
#print axioms Trace.EllipticChart.rhs
#print axioms Trace.EllipticChart.rhs_smooth
#print axioms Trace.EllipticChart.rhs_pair
#print axioms Trace.EllipticChart.duality
#print axioms Trace.EllipticChart.local_regular
#print axioms Trace.LocalEllipticCharts.regularity
#print axioms Trace.PL.Patch.complexChart
#print axioms Trace.PL.Patch.inverseFrame
#print axioms Trace.PL.Patch.inverseFrame_I
#print axioms Trace.PL.Patch.inChart
#print axioms Trace.PL.Patch.inChart_pos
#print axioms Trace.PL.Patch.matrix
#print axioms Trace.PL.Patch.matrix_pos
#print axioms Trace.PL.Patch.matrix_metric
#print axioms Trace.PL.Patch.realChart
#print axioms Trace.PL.Patch.real_target
#print axioms Trace.PL.Patch.real_source
#print axioms Trace.PL.Patch.real_derivative
#print axioms Trace.PL.Patch.realDomain
#print axioms Trace.PL.Patch.density
#print axioms Trace.PL.Patch.density_pos
#print axioms Trace.PL.Patch.read_top
#print axioms Trace.PL.Patch.density_cont
#print axioms Trace.PL.Patch.continuous_top
#print axioms Trace.PL.Patch.positive_volume
#print axioms Trace.PL.Patch.integral_chart
#print axioms Trace.PL.Patch.volume_eq
#print axioms Trace.PL.Patch.metricChart
#print axioms Trace.PL.Frame.Sources
#print axioms Trace.PL.Frame.MeasurableCharts
#print axioms Trace.PL.Frame.measurableCharts
#print axioms Trace.PL.borel_of_charts
#print axioms Gamma.FlatNeighborhood.leaf_minimum
#print axioms Gamma.FlatNeighborhood.regular_near
#print axioms Gamma.FlatNeighborhood.no_maximum
#print axioms Gamma.FlatNeighborhood
#print axioms Gamma.FlatNeighborhood.exclusion
#print axioms Gamma.pshRestriction
#print axioms Gamma.bound_of_finite
#print axioms Gamma.SquareRetraction
#print axioms Gamma.SuspensionCharts.fiber_retraction
#print axioms Gamma.theorem_1_2_of_suspension
#print axioms VersionSeven.intrinsicOrder
#print axioms VersionSeven.intrinsicType
#print axioms VersionSeven.transverseOrder.intrinsic
#print axioms VersionSeven.CurveEquations.Transverse.normal
#print axioms VersionSeven.CurveEquations.Transverse.normal_mul
#print axioms VersionSeven.CurveEquations.Transverse.normal_transition
#print axioms VersionSeven.intrinsicOrder.fixed
#print axioms VersionSeven.intrinsicType_eq_transverseType
#print axioms VersionSeven.intrinsicOrder_iff_lift
#print axioms VersionSeven.UedaGrowthAtType
#print axioms VersionSeven.theorem_1_3_2_intrinsic_v7
#print axioms VersionSeven.theorem_1_3_2_on_curve_v7

#print axioms Lecture.realize_density
#print axioms Lecture.realize_injective
#print axioms Lecture.realize_surjective
#print axioms Lecture.realizeEquiv
#print axioms Lecture.realizeEquiv_apply
#print axioms Lecture.realize_symm_apply
#print axioms Lecture.realize_symm_realize
#print axioms Lecture.smooth_field_exists
#print axioms Trace.PL.Patch.coordinate
#print axioms Trace.PL.Patch.coordinate_apply
#print axioms Trace.PL.Patch.Compatible
#print axioms Trace.PL.openPatch_compatible
#print axioms Trace.PL.frame_compatible
#print axioms Trace.PL.ChartTest.readForm
#print axioms Trace.PL.ChartTest.scalar_times
#print axioms Trace.PL.ChartTest.dz
#print axioms Trace.PL.ChartTest.dbar
#print axioms Trace.PL.ChartTest.real_split
#print axioms Trace.PL.ChartTest.read_hol
#print axioms Trace.PL.ChartTest.read_anti
#print axioms Trace.PL.ChartTest.turn_dz
#print axioms Trace.PL.ChartTest.turn_dbar
#print axioms Trace.PL.ChartTest.read_d
#print axioms Trace.PL.ChartTest.read_dc
#print axioms Trace.PL.ChartTest.pull_germ
#print axioms Trace.PL.Patch.tangent
#print axioms Trace.PL.Patch.tangent_turn
#print axioms Trace.PL.Patch.transition
#print axioms Trace.PL.Patch.compare_derivative
#print axioms Trace.PL.Patch.smooth_chart
#print axioms Trace.PL.field_exists
#print axioms Trace.PL.MetricChart.forms
#print axioms Trace.PL.MetricData.forms
#print axioms Gamma.SuspensionChange
#print axioms Gamma.SuspensionCharts.model
#print axioms Gamma.SuspensionCharts.regular_normal
#print axioms Gamma.SuspensionCharts.compatible
#print axioms Gamma.SuspensionCharts.atlas
#print axioms Gamma.SuspensionCharts.pure
#print axioms Gamma.SuspensionCharts.forward
#print axioms Gamma.SuspensionCharts.backward
#print axioms Gamma.SuspensionCharts.base
#print axioms Gamma.SuspensionCharts.base_eq
#print axioms Gamma.SuspensionCharts.base_symm
#print axioms Gamma.SuspensionCharts.regular_base
#print axioms Gamma.SuspensionCharts.projection
#print axioms Gamma.SuspensionCharts.good_projection
#print axioms Gamma.SuspensionCharts.zero
#print axioms Gamma.SuspensionCharts.zero_eq
#print axioms Gamma.SuspensionCharts.base_zero
#print axioms Gamma.SuspensionCharts.regular_zero
#print axioms Gamma.SuspensionCharts.embedding
#print axioms Gamma.SuspensionCharts.smooth
#print axioms Gamma.SuspensionCharts.product
#print axioms Gamma.SuspensionCharts.projection_product
#print axioms Gamma.SuspensionCharts.submersive
#print axioms Gamma.theorem_1_2_of_gluing
#print axioms VersionSeven.transverse_radius
#print axioms VersionSeven.surfaceDistance_radius
#print axioms VersionSeven.transverse_distance
#print axioms VersionSeven.UedaUpperTransverse
#print axioms VersionSeven.UedaLowerTransverse
#print axioms VersionSeven.UedaUpperTransverse.distance
#print axioms VersionSeven.UedaUpperLocal.transverse
#print axioms VersionSeven.UedaLowerLocal.transverse
#print axioms VersionSeven.UedaLowerTransverse.le_of_admissible
#print axioms VersionSeven.theorem_1_3_2_growth_v7

#print axioms Trace.MetricFrame.test_differential
#print axioms Trace.MetricFrame.test_gradient
#print axioms Trace.MetricFrame.error_entry
#print axioms Trace.MetricFrame.error_bounds
#print axioms Trace.PL.ChartTest.complement
#print axioms Trace.PL.ChartTest.coefficient
#print axioms Trace.PL.ChartTest.component_value
#print axioms Trace.PL.ChartTest.toTest
#print axioms Trace.PL.ChartTest.tests
#print axioms Trace.PL.ChartTest.word_degree
#print axioms Trace.PL.ChartTest.top_degree
#print axioms Trace.PL.ChartTest.top_density
#print axioms Trace.PL.FormChart.jac
#print axioms Trace.PL.FormChart.jac_complex
#print axioms Trace.PL.FormChart.jac_pos
#print axioms Trace.PL.FormChart.read_density
#print axioms Trace.PL.FormChart.scaled_top
#print axioms Trace.PL.FormChart.jac_continuous
#print axioms Trace.PL.FormChart.volume
#print axioms Trace.PL.FormChart.complement_zero
#print axioms Trace.PL.FormChart.mixed
#print axioms Trace.PL.chartCoordinates
#print axioms Trace.PL.FormData.testData
#print axioms Gamma.Projection.square_discrete
#print axioms Gamma.Projection.squareProjection
#print axioms Gamma.Projection.square_cover
#print axioms Gamma.Projection.liftPoint
#print axioms Gamma.Projection.liftChart
#print axioms Gamma.Projection.lift_mem
#print axioms Gamma.Projection.translations
#print axioms Gamma.Projection.squareAtlas
#print axioms Gamma.Projection.square_pure
#print axioms Gamma.Projection.curveFamily
#print axioms Gamma.Projection.curve_pure
#print axioms Gamma.Projection.product_sections
#print axioms Gamma.Projection.levelFrame
#print axioms Gamma.Projection.level
#print axioms Gamma.Projection.openFiber
#print axioms Gamma.Projection.divisorFrame
#print axioms Gamma.Projection.divisor_empty_interior
#print axioms Gamma.Projection.patch_exists
#print axioms Gamma.Projection.DefiningPatch.local_ratio
#print axioms Gamma.Projection.DefiningPatch.cancel
#print axioms Gamma.Projection.DefiningPatch.ratio
#print axioms Gamma.Projection.DefiningPatch.ratio_eq
#print axioms Gamma.Projection.DefiningPatch.ratio_good
#print axioms Gamma.Projection.DefiningPatch.ratio_inv
#print axioms Gamma.Projection.divisorEquations
#print axioms Gamma.theorem_1_2_of_product
#print axioms VersionSeven.CurveEquations.Transverse
#print axioms VersionSeven.CurveEquations.factor_ne_of_transverse
#print axioms VersionSeven.CurveEquations.quotient
#print axioms VersionSeven.transverseOrder
#print axioms VersionSeven.transverse_factor
#print axioms VersionSeven.uedaOrder_iff_transverseOrder
#print axioms VersionSeven.transverseType
#print axioms VersionSeven.TransverseFormula
#print axioms VersionSeven.CurveLocalFormula.transverse
#print axioms VersionSeven.theorem_1_3_2_transverse_v7
#print axioms VersionSeven.theorem_1_3_2_fixed_v7

#print axioms Trace.localGradients
#print axioms Trace.localGradients.complete
#print axioms Trace.localTest
#print axioms Trace.localTest_dense
#print axioms Trace.localGradients.member
#print axioms Trace.weightOperator
#print axioms Trace.ErrorPairing.field
#print axioms Trace.ErrorPairing.term
#print axioms Trace.ErrorPairing.integral
#print axioms Trace.ErrorPairing.integrable
#print axioms Trace.ErrorPairing.cancellation
#print axioms Trace.ErrorPairing.form
#print axioms Trace.ErrorPairing.form_eq
#print axioms Trace.MetricFrame.grad_cut_ae
#print axioms Trace.ErrorPairing.cut
#print axioms Trace.MetricFrame.coordinates
#print axioms Trace.MetricFrame.covector
#print axioms Trace.MetricFrame.covector_gradient
#print axioms Trace.MetricFrame.errorDensity
#print axioms Trace.MetricFrame.densityLinear
#print axioms Trace.MetricFrame.densityOp
#print axioms Trace.MetricFrame.densityOp_apply
#print axioms Trace.MetricFrame.errorCoeff
#print axioms Trace.MetricFrame.errorCoeff_gradient
#print axioms Trace.MetricFrame.errorOp
#print axioms Trace.MetricFrame.errors
#print axioms Trace.PL.polarized_mixed
#print axioms Trace.PL.Rows.zero
#print axioms Trace.PL.Rows.congr
#print axioms Trace.PL.Rows.sum
#print axioms Trace.PL.Rows.directional
#print axioms Trace.PL.Rows.mixed
#print axioms Trace.PL.Patch.chartEmbedding
#print axioms Trace.PL.Patch.chartSigmaFinite
#print axioms Trace.PL.Patch.chart
#print axioms Trace.PL.mixed_rows
#print axioms Trace.PL.mixed_integrable
#print axioms Trace.PL.rows_of_chart
#print axioms Trace.PL.Patch.Volume.embedding
#print axioms Trace.PL.Patch.Volume.absolute
#print axioms Trace.PL.Patch.Volume.rows
#print axioms Trace.PL.MixedCoordinates.chart_rows
#print axioms Trace.PL.MixedCoordinates.rows
#print axioms Trace.PL.MixedCoordinates.display
#print axioms Trace.PL.TestData.localData
#print axioms Gamma.Projection.ParameterSections.submersive
#print axioms Gamma.Projection.adapted
#print axioms Gamma.Projection.parameter
#print axioms Gamma.Projection.simultaneous
#print axioms Gamma.Projection.fiber_chart
#print axioms Gamma.Projection.fiberAtlas
#print axioms Gamma.theorem_1_2_of_submersions
#print axioms VersionSeven.UedaUpperLocal.uniform
#print axioms VersionSeven.UedaLowerLocal.uniform
#print axioms VersionSeven.UnitaryOnCurve.good_transition
#print axioms VersionSeven.UnitaryOnCurve.locally_constant
#print axioms VersionSeven.UnitaryOnCurve.cocycle
#print axioms VersionSeven.UedaFormula.local_inputs
#print axioms VersionSeven.theorem_1_3_2_local_data_v7

#print axioms Trace.LocalInteriorRegularity.global
#print axioms Trace.equation_2_8_frame_integral
#print axioms Trace.PL.openPatch
#print axioms Trace.PL.frame
#print axioms Trace.PL.LocalData.identify
#print axioms Trace.PL.IntegrationData.localData
#print axioms Trace.PL.unique_on_compact
#print axioms Trace.PL.divisor
#print axioms Trace.CutoffField.Bounded.mem
#print axioms Trace.CutoffField.Bounded.mul
#print axioms Trace.CutoffField.Bounded.ae
#print axioms Trace.CutoffField.adjoint_ae
#print axioms Trace.gradient_product
#print axioms Trace.MetricFrame.lap_continuous
#print axioms Trace.MetricFrame.lap_constant
#print axioms Trace.MetricFrame.lap_compact
#print axioms Trace.MetricFrame.norm_continuous
#print axioms Trace.MetricFrame.norm_compact
#print axioms Trace.MetricFrame.bound
#print axioms Trace.MetricFrame.mem
#print axioms Trace.MetricFrame.grad_ae
#print axioms Trace.MetricFrame.green
#print axioms Trace.MetricFrame.first_ae
#print axioms Trace.MetricFrame.divergence
#print axioms Trace.MetricFrame.operators
#print axioms Gamma.AdaptedCharts.projection
#print axioms Gamma.AdaptedCharts.inclusion
#print axioms Gamma.AdaptedCharts.localLifts
#print axioms Gamma.LocalLifts.glue
#print axioms Gamma.TubeMap.FiberAtlas.submersionCharts
#print axioms Gamma.TubeMap.FiberAtlas.localIdentifications
#print axioms Gamma.theorem_1_2_of_tangent_lifts
#print axioms VersionSeven.CurveEquations.Matches.value
#print axioms VersionSeven.CurveEquations.Matches.scale
#print axioms VersionSeven.CurveEquations.Matches.normalize
#print axioms VersionSeven.CurveEquations.pointOrder_iff
#print axioms VersionSeven.uedaOrder_iff_lift
#print axioms VersionSeven.comparisonType_eq_uedaSystemType
#print axioms VersionSeven.comparisonType_iff_uedaOrder
#print axioms VersionSeven.theorem_1_3_2_ueda_v7

#print axioms Trace.LocallyPseudoconvex
#print axioms Trace.stein_inter
#print axioms Trace.stein_coordinate
#print axioms Trace.stein_at_closure
#print axioms Trace.stein_cover
#print axioms Trace.metricLog
#print axioms Trace.metricLog_frame
#print axioms Trace.metricLog_support
#print axioms Trace.metricLog_local
#print axioms Trace.metricLog_integrable
#print axioms Trace.logCurrent
#print axioms Trace.metricLog_test
#print axioms Trace.equation_2_8_frame
#print axioms Trace.localize_test
#print axioms Trace.metric_current
#print axioms Trace.flat_log_current
#print axioms Trace.equation_2_8
#print axioms Trace.SteinCover.cutTest
#print axioms Trace.SteinCover.cutTest_in
#print axioms Trace.SteinCover.cutScalar
#print axioms Trace.SteinCover.cutScalar_ae
#print axioms Trace.SteinCover.cutScalar_continuous
#print axioms Trace.SteinCover.cut_test_val
#print axioms Trace.SteinCover.cut_symmetric
#print axioms Trace.CutoffOperators.cut
#print axioms Trace.CutoffOperators.graph
#print axioms Trace.CutoffOperators.source
#print axioms Trace.CutoffOperators.weak_cut
#print axioms Trace.CutoffOperators.rhs
#print axioms Trace.CutoffOperators.rhs_ae
#print axioms Trace.CutoffOperators.supported
#print axioms Trace.CutoffOperators.test_equation
#print axioms Trace.CutoffOperators.agrees_on_weight
#print axioms Trace.SteinPotential.levels
#print axioms Trace.SteinPotential.levels_spec
#print axioms Trace.SteinPotential.sublevel
#print axioms Trace.SteinPotential.sublevel_open
#print axioms Trace.SteinPotential.sublevel_mono
#print axioms Trace.SteinPotential.exhaust
#print axioms Trace.SteinPotential.closed_sublevel
#print axioms Trace.SteinPotential.compactly_contained
#print axioms Trace.SteinPotential.frontier_regular
#print axioms Trace.SteinPotential.frontier_eq
#print axioms Trace.SteinPotential.defining
#print axioms Trace.SteinPotential.boundary_density
#print axioms Trace.ErrorField.bounded
#print axioms Trace.ErrorField.apply_memLp
#print axioms Trace.ErrorField.applyLinear
#print axioms Trace.ErrorField.multiply
#print axioms Trace.ErrorField.integralForm
#print axioms Trace.ErrorField.integralForm_eq
#print axioms Trace.ErrorField.integrable
#print axioms Trace.SteinPotential.center
#print axioms Trace.SteinPotential.normal
#print axioms Trace.SublevelStokes.level_zero
#print axioms Trace.SublevelStokes.zero
#print axioms Trace.SublevelStokes.rules
#print axioms Trace.SublevelStokes.smooth_data
#print axioms Trace.SteinPotential.space
#print axioms Trace.SteinPotential.space_mono
#print axioms Trace.SteinPotential.space_complete
#print axioms Trace.SteinPotential.space_member
#print axioms Trace.ErrorField.of_weight
#print axioms Trace.ErrorField.cutoff_error
#print axioms Trace.local_poincare
#print axioms Trace.local_inclusion
#print axioms Trace.local_load
#print axioms Trace.SteinData.boundary
#print axioms Trace.SteinData.boundary_rhs
#print axioms Trace.CutoffOperators.exhaustion
#print axioms Trace.log_in_complex_chart
#print axioms Trace.log_measure_near
#print axioms Trace.log_measure
#print axioms Trace.PL.Patch
#print axioms Trace.PL.Chart
#print axioms Trace.PL.Row
#print axioms Trace.PL.Row.test
#print axioms Trace.PL.Row.horizontal
#print axioms Trace.PL.Row.top
#print axioms Trace.PL.Row.density
#print axioms Trace.PL.Row.transport
#print axioms Trace.PL.Row.chart_integral
#print axioms Trace.PL.Row.integral
#print axioms Trace.PL.Display
#print axioms Trace.PL.Frame
#print axioms Trace.PL.Frame.regular
#print axioms Trace.PL.IntegrationData
#print axioms Trace.PL.IntegrationData.formula
#print axioms Trace.PL.localPL
#print axioms Gamma.FamilyTube.continuous_base
#print axioms Gamma.FamilyTube.continuous_length
#print axioms Gamma.FamilyTube.compact
#print axioms Gamma.FamilyTube.fiber
#print axioms Gamma.FamilyTube.outer
#print axioms Gamma.FamilyTube.square
#print axioms Gamma.FamilyTube.surface
#print axioms Gamma.smooth_section_sq
#print axioms Gamma.TubeMap.section_zero
#print axioms Gamma.TubeMap.closed
#print axioms Gamma.TubeMap.curve
#print axioms Gamma.TubeMap.metric
#print axioms Gamma.TubeMap.LocalMotion.transport
#print axioms Gamma.TubeMap.localMotion
#print axioms Gamma.UedaPotential.localTube
#print axioms Gamma.UedaExpressions.finite
#print axioms Gamma.theorem_1_2_of_family_tube
#print axioms VersionSeven.CurveEquations.cancel_equation
#print axioms VersionSeven.CurveEquations.Matches.local_eq
#print axioms VersionSeven.CurveEquations.extension_iff
#print axioms VersionSeven.CurveEquations.coordinate_hol
#print axioms VersionSeven.CurveEquations.coordinate_zero
#print axioms VersionSeven.CurveEquations.coordinate_germ
#print axioms VersionSeven.CurveEquations.coordinate_ideal
#print axioms VersionSeven.CurveEquations.discrepancy_iff
#print axioms VersionSeven.CurveEquations.flat_germ
#print axioms VersionSeven.CurveEquations.order_iff
#print axioms VersionSeven.curveOrder_iff_lift
#print axioms VersionSeven.lt_curveSystemType_iff
#print axioms VersionSeven.comparisonType_eq_curveSystemType
#print axioms VersionSeven.theorem_1_3_2_system_v7
#print axioms Trace.theorem_1_1_of_local_pseudoconvexity
#print axioms Trace.Tensor.contract_normalize
#print axioms Trace.Tensor.inner_normalize
#print axioms Trace.Tensor.normalize_inj
#print axioms Trace.Tensor.levi_mem
#print axioms Trace.Tensor.curvature_mem
#print axioms Trace.Tensor.readAt_cont
#print axioms Trace.Tensor.readAt_contract
#print axioms Trace.Tensor.readAt_inner
#print axioms Trace.Tensor.readAt_zero
#print axioms Trace.Tensor.reader_exists
#print axioms Trace.Tensor.Reader.norm_continuous
#print axioms Trace.Tensor.Reader.extend_measurable
#print axioms Trace.Tensor.Reader.field_ae
#print axioms Trace.Tensor.Reader.injective
#print axioms Trace.Tensor.Reader.lift
#print axioms Trace.Tensor.trace_cont
#print axioms Trace.Tensor.trace_ae
#print axioms Trace.Tensor.root_measurable
#print axioms Trace.Tensor.weight_mem
#print axioms Trace.Tensor.weight_ae
#print axioms Trace.Tensor.weight_symm
#print axioms Trace.Tensor.trace_weight
#print axioms Trace.Tensor.localWeight_ae
#print axioms Trace.Tensor.Reader.pairing
#print axioms Trace.Tensor.Reader.extend_continuous
#print axioms Trace.Tensor.Reader.identify
#print axioms Trace.Tensor.Sublevels.toSteinData
#print axioms Trace.Tensor.SmoothUpTo.form
#print axioms Trace.Tensor.Reader.realize
#print axioms Trace.Tensor.Solutions.toSublevels
#print axioms Trace.theorem_1_1_of_tensor_tests
#print axioms Trace.Tensor.single_change
#print axioms Trace.Tensor.SmoothUpTo.extension
#print axioms Trace.Tensor.unitTrace_inner
#print axioms Trace.Tensor.mixedDirection_inner
#print axioms Trace.Tensor.dc_power
#print axioms Trace.Tensor.transfer_integral
#print axioms Trace.Tensor.trace_test
#print axioms Trace.Tensor.mixed_test
#print axioms Trace.Tensor.on_open
#print axioms Trace.Tensor.put_test
#print axioms Trace.Tensor.TestDirection.functional
#print axioms Trace.Tensor.TestDirection.detect
#print axioms Trace.Tensor.Approximants.detect
#print axioms Trace.Tensor.Approximants.orthogonal
#print axioms Trace.Tensor.Approximants.identify
#print axioms Trace.Tensor.Approximants.steinData
#print axioms Trace.Tensor.function_of_gradient
#print axioms Trace.Tensor.sublevel_graph
#print axioms Trace.Tensor.FiniteProblems.approximants
#print axioms Trace.Tensor.cut_agrees
#print axioms Trace.Tensor.FiniteProblems.steinData
#print axioms Trace.Tensor.laplace_coefficient
#print axioms Trace.Tensor.trace_continuous
#print axioms Trace.Tensor.scalar_transfer
#print axioms Trace.Tensor.Restriction.restrict_test
#print axioms Trace.Tensor.interior_equation
#print axioms Trace.Tensor.BoundaryProblems.finite
#print axioms Trace.theorem_1_1_of_boundary_data
#print axioms Trace.Tensor.mixed_change
#print axioms Trace.Tensor.SmoothUpTo.glue
#print axioms Trace.Tensor.Restriction.restrict_levi
#print axioms Trace.Tensor.gradient_exterior
#print axioms Trace.Tensor.gradient_interior
#print axioms Trace.Tensor.bulk_apply
#print axioms Trace.Tensor.square_coefficient
#print axioms Trace.Tensor.Restriction.density_eq
#print axioms Trace.Tensor.quadratic_integrals
#print axioms Trace.Tensor.error_coefficient
#print axioms Trace.Tensor.error_integral
#print axioms Trace.Tensor.BoundaryIntegration.rules
#print axioms Trace.Tensor.BoundaryIntegration.weighted
#print axioms Trace.Tensor.BoundaryIntegration.sublevel
#print axioms Trace.Tensor.BoundaryRegularity.test
#print axioms Trace.Tensor.boundary_problems
#print axioms Trace.theorem_1_1_of_level_charts
#print axioms Kahler.PointFrames.scalar_integrable
#print axioms Kahler.PointFrames.integral_eq
#print axioms Kahler.PointFrames.representation
#print axioms Kahler.Domain.model
#print axioms Trace.Faces.derivative_change
#print axioms Trace.Faces.smooth_real
#print axioms Trace.Faces.real_boundary
#print axioms Trace.Faces.real_derivative
#print axioms Trace.Tensor.exists_capped
#print axioms Trace.Tensor.capped_smooth
#print axioms Trace.Tensor.capped_agrees
#print axioms Trace.Tensor.capped_le
#print axioms Trace.Tensor.capped_frontier
#print axioms Trace.Tensor.capped_diff
#print axioms Trace.Tensor.capped_regular
#print axioms Trace.Tensor.capped_normal
#print axioms Trace.Tensor.oriented_level
#print axioms Trace.Tensor.OrientedLevel.coefficient
#print axioms Trace.Tensor.OrientedLevel.density_real
#print axioms Trace.Tensor.OrientedLevel.reads
#print axioms Trace.Tensor.top_turn
#print axioms Trace.Tensor.level_charts
#print axioms Trace.theorem_1_1_of_ambient_volume
#print axioms Trace.OnOpen.pure
#print axioms Trace.OnOpen.forward
#print axioms Trace.OnOpen.inverse
#print axioms Trace.OnOpen.change_eq
#print axioms Trace.OnOpen.coordinate_eq
#print axioms Trace.OnOpen.coordinate_germ
#print axioms Trace.OnOpen.at_center
#print axioms Trace.OnOpen.isKahlerSection
#print axioms Trace.OnOpen.inclusion_germ
#print axioms Trace.OnOpen.restrict_form
#print axioms Trace.OnOpen.real_inverse
#print axioms Trace.OnOpen.target_iff
#print axioms Trace.OnOpen.oriented
#print axioms Trace.OnOpen.restrict_tests
#print axioms Trace.OnOpen.patch_germ
#print axioms Trace.OnOpen.restrict_domain
#print axioms Trace.OnOpen.top_eq
#print axioms Trace.OnOpen.restrict_volume
#print axioms Trace.OnOpen.restriction
#print axioms Trace.OnOpen.back_eq
#print axioms Trace.OnOpen.back_val
#print axioms Trace.OnOpen.measurable_back
#print axioms Trace.OnOpen.operator_volume
#print axioms Trace.OnOpen.coord_smooth
#print axioms Trace.OnOpen.inverse_smooth
#print axioms Trace.OnOpen.density_spec
#print axioms Trace.OnOpen.density_smooth
#print axioms Trace.OnOpen.operator_charts
#print axioms Trace.theorem_1_1_of_restriction
#print axioms Kahler.Domain.positive_density
#print axioms Trace.MetricFrame.axes_apply
#print axioms Trace.MetricFrame.energy
#print axioms Trace.Divergence.axes_metric
#print axioms Trace.Divergence.dual_pair
#print axioms Trace.Divergence.dual_independent
#print axioms Trace.Divergence.positive
#print axioms Trace.Divergence.expand
#print axioms Trace.Divergence.inverse_metric
#print axioms Trace.Divergence.matrix_eq
#print axioms Trace.Divergence.matrix_positive
#print axioms Trace.Divergence.matrix_metric
#print axioms Trace.Divergence.gradient_eq
#print axioms Trace.Divergence.gradient_expand
#print axioms Trace.Divergence.row
#print axioms Trace.Divergence.coordinate_gradient
#print axioms Trace.Divergence.coordinate_test
#print axioms Trace.Divergence.component_smooth
#print axioms Trace.Divergence.flux_smooth
#print axioms Trace.Divergence.top_real
#print axioms Trace.Divergence.flux_pair
#print axioms Trace.Divergence.flux_divergence
#print axioms Trace.Divergence.derivative
#print axioms Trace.Divergence.flux_gradient
#print axioms Trace.Divergence.matrix_smooth
#print axioms Trace.Divergence.laplacian_eq
#print axioms Trace.Divergence.laplacian_trace
#print axioms Trace.Divergence.coordinate_divergence
#print axioms Trace.Ambient.measure
#print axioms Trace.Ambient.realize
#print axioms Trace.theorem_1_1_of_kahler_form
#print axioms Trace.Poincare.ball
#print axioms Trace.Poincare.centered_ball
#print axioms Trace.Poincare.global_bound
#print axioms Trace.Poincare.quadratic
#print axioms Trace.Poincare.lower_bound
#print axioms Trace.Poincare.energySq
#print axioms Trace.Poincare.chart_energy
#print axioms Trace.Poincare.derivative_bound
#print axioms Trace.Poincare.ball_integral
#print axioms Trace.Poincare.energy_eq
#print axioms Trace.Poincare.energy_integrable
#print axioms Trace.Poincare.energy_continuous
#print axioms Trace.Poincare.weight_continuous
#print axioms Trace.Poincare.ball_estimate
#print axioms Trace.Poincare.local_estimate
#print axioms Trace.Poincare.energy_poincare
#print axioms Trace.PL.Frame.zeros_eq
#print axioms Trace.PL.Frame.support_eq
#print axioms Trace.PL.Frame.component_iff
#print axioms Trace.PL.Frame.component_germ
#print axioms Trace.PL.Frame.singular_subset
#print axioms Trace.PL.Frame.SingularSources
#print axioms Trace.PL.Frame.sources
#print axioms Trace.PL.Frame.singularSources_of_smooth
#print axioms Trace.PL.Frame.sources_of_surface
#print axioms Trace.PL.Frame.sources_of_dimension
#print axioms Trace.EllipticChart.continuous_harmonic
#print axioms Trace.EllipticChart.smooth_harmonic
#print axioms Trace.Tensor.harmonic_cut
#print axioms Trace.Tensor.reciprocal_test
#print axioms Trace.Tensor.exterior_limit
#print axioms Trace.Tensor.no_jump
#print axioms Trace.Tensor.BoundarySmoothness
#print axioms Trace.Tensor.trace_zero
#print axioms Trace.Tensor.BoundarySmoothness.regularity
#print axioms Trace.Tensor.LocalRepresentative
#print axioms Trace.Tensor.glue_local
#print axioms Trace.Tensor.sublevel_harmonic
#print axioms Trace.Tensor.FrontierSmoothness
#print axioms Trace.Tensor.interior_sublevel
#print axioms Trace.MetricFrame.laplacian_smooth
#print axioms Trace.Tensor.sublevel_laplace_test
#print axioms Trace.Tensor.sublevel_weak
#print axioms Trace.Tensor.sublevel_load
#print axioms Trace.Tensor.FrontierSmoothness.smooth
#print axioms Trace.OnOpen.smooth_ambient
#print axioms Trace.SteinCover.cut_smooth
#print axioms Trace.Tensor.graph_eq_of_ae
#print axioms Trace.lemma_2_1_of_kahler_form
#print axioms Trace.theorem_1_1_of_frontier_smoothness
#print axioms Trace.Faces.exists_measure
#print axioms Trace.Faces.Charts.stokes
#print axioms Trace.Tensor.capped_continuous
#print axioms Trace.Tensor.capped_strict
#print axioms Trace.Tensor.capped_compact
#print axioms Trace.Tensor.LevelCharts.integration
#print axioms Gamma.foot
#print axioms Gamma.ray
#print axioms Gamma.NormalFrames.continuous_foot
#print axioms Gamma.NormalFrames.continuous_length
#print axioms Gamma.NormalFrames.unitChart
#print axioms Gamma.NormalFrames.open_foot
#print axioms Gamma.NormalFrames.fiber
#print axioms Gamma.NormalFrames.compact
#print axioms Gamma.NormalFrames.hausdorff
#print axioms Gamma.NormalFrames.continuous_ray
#print axioms Gamma.LineTube.center
#print axioms Gamma.LineTube.smoothTube
#print axioms Gamma.LineTube.transverse
#print axioms Gamma.UedaCover.smoothOff
#print axioms Gamma.LineTube.potential
#print axioms Gamma.squareLattice
#print axioms Gamma.SquareCurve
#print axioms Gamma.SquareCurve.geometry
#print axioms Gamma.TorsionNormal
#print axioms Gamma.torsionNormal_iff
#print axioms Gamma.HasLineTube
#print axioms Gamma.HasLineTube.surface
#print axioms Gamma.UedaPotential
#print axioms Gamma.UedaPotential.tubular
#print axioms Gamma.theorem_1_2_of_suspension_data
#print axioms VersionSeven.curve_retraction
#print axioms VersionSeven.curve_frames_of_unitary
#print axioms VersionSeven.curve_representative
#print axioms VersionSeven.curve_identification
#print axioms VersionSeven.curve_restriction_iso
#print axioms VersionSeven.curveType_iff_lifts
#print axioms VersionSeven.surfaceDistance
#print axioms VersionSeven.CurveTypeFormula
#print axioms VersionSeven.CurveTypeFormula.of_ueda_type
#print axioms VersionSeven.theorem_1_3_2_curve_v7

#check Trace.dirichlet_boundary_jet
#check Trace.dirichlet_boundary_sign
#check Trace.dirichlet_primitive
#check Trace.weighted_dirichlet_stokes
#check Trace.BoundaryDensity.nonneg
#check Trace.SmoothDirichlet.estimates
#check Trace.equation_2_4
#check Trace.tests_eventually_inside
#check Trace.dense_dirichlet_exhaustion
#check Trace.LocalDirichlet.of_boundary
#check Trace.curvatureTrace_smooth
#check Trace.trace_difference
#check Trace.extendScalar_integral
#check Trace.finite_volume
#check Trace.mixed_of_L2
#check Trace.local_weights
#check Trace.LocalWeights.cancellation
#check Trace.LocalWeights.root_on
#check Trace.LocalWeights.product_mem
#check Trace.LocalWeights.weight_ae
#check Trace.LocalWeights.weight_symmetric
#check Trace.LocalWeights.weight_squares
#check Trace.BoundaryExhaustion.dirichlet
#check Trace.BoundaryExhaustion.weighted_rhs
#check Trace.theorem_1_1_of_kahler
#check Gamma.SmoothTube.variation
#check Gamma.SmoothTube.toNormalTube
#check Gamma.SmoothTubularPotential.toTubularPotential
#check Gamma.MovingCoordinates.movingLevi
#check Gamma.ClosedTubes.continuous_normSq
#check Gamma.ClosedTubes.nonneg_normSq
#check Gamma.ClosedTubes.rescale
#check Gamma.ClosedTubes.zero_set
#check Gamma.ClosedTubes.continuous_radius
#check Gamma.ClosedTubes.nonneg_radius
#check Gamma.ClosedTubes.compact_radius
#check Gamma.JointTransport.smoothFiberCharts
#check Gamma.theorem_1_2_of_joint_transport
#check VersionSeven.curve_coordinate_factor
#check VersionSeven.transverse_of_submanifold
#check VersionSeven.curve_equation_regular
#check VersionSeven.smoothReduced_of_submanifold
#check VersionSeven.surface_metric
#check VersionSeven.theorem_1_3_2_submanifold_v7
#check VersionSeven.flatExtension
#check VersionSeven.theorem_1_3_2_of_retraction_v7

#print axioms Trace.dirichlet_boundary_jet
#print axioms Trace.dirichlet_boundary_sign
#print axioms Trace.dirichlet_primitive
#print axioms Trace.weighted_dirichlet_stokes
#print axioms Trace.BoundaryDensity.nonneg
#print axioms Trace.SmoothDirichlet.estimates
#print axioms Trace.equation_2_4
#print axioms Trace.tests_eventually_inside
#print axioms Trace.dense_dirichlet_exhaustion
#print axioms Trace.LocalDirichlet.of_boundary
#print axioms Trace.curvatureTrace_smooth
#print axioms Trace.trace_difference
#print axioms Trace.extendScalar_integral
#print axioms Trace.finite_volume
#print axioms Trace.mixed_of_L2
#print axioms Trace.local_weights
#print axioms Trace.LocalWeights.cancellation
#print axioms Trace.LocalWeights.root_on
#print axioms Trace.LocalWeights.product_mem
#print axioms Trace.LocalWeights.weight_ae
#print axioms Trace.LocalWeights.weight_symmetric
#print axioms Trace.LocalWeights.weight_squares
#print axioms Trace.BoundaryExhaustion.dirichlet
#print axioms Trace.BoundaryExhaustion.weighted_rhs
#print axioms Trace.theorem_1_1_of_kahler
#print axioms Gamma.SmoothTube.variation
#print axioms Gamma.SmoothTube.toNormalTube
#print axioms Gamma.SmoothTubularPotential.toTubularPotential
#print axioms Gamma.MovingCoordinates.movingLevi
#print axioms Gamma.ClosedTubes.continuous_normSq
#print axioms Gamma.ClosedTubes.nonneg_normSq
#print axioms Gamma.ClosedTubes.rescale
#print axioms Gamma.ClosedTubes.zero_set
#print axioms Gamma.ClosedTubes.continuous_radius
#print axioms Gamma.ClosedTubes.nonneg_radius
#print axioms Gamma.ClosedTubes.compact_radius
#print axioms Gamma.JointTransport.smoothFiberCharts
#print axioms Gamma.theorem_1_2_of_joint_transport
#print axioms VersionSeven.curve_coordinate_factor
#print axioms VersionSeven.transverse_of_submanifold
#print axioms VersionSeven.curve_equation_regular
#print axioms VersionSeven.smoothReduced_of_submanifold
#print axioms VersionSeven.surface_metric
#print axioms VersionSeven.theorem_1_3_2_submanifold_v7
#print axioms VersionSeven.flatExtension
#print axioms VersionSeven.theorem_1_3_2_of_retraction_v7

#check Trace.sectionLog_poles
#check Trace.unit_equation
#check Trace.sectionLog_psh
#check Trace.sectionLog_pluriharmonic
#check Kahler.Domain.closed_curvature
#check Kahler.Domain.realize_curvature
#check Kahler.Model.d_omega_power
#check Kahler.Model.curvature_pairings
#check Trace.wedge_integral
#check Trace.equation_2_9
#check Trace.exists_regular_domain
#check Trace.poincare_closure
#check Trace.gradient_antilipschitz
#check Trace.weak_poisson_of_poincare
#check Trace.test_memLp
#check Trace.poincare_zero_extension
#check Trace.lemma_2_1_v7
#check Trace.test_inner
#check Trace.weak_poisson_iff_tests
#check Trace.weak_poisson_iff_integral
#check Trace.lemma_2_1_integral
#check Trace.SmoothRepresentative.smul
#check Trace.smooth_poisson
#check Trace.theorem_1_1_of_poisson
#check Trace.theorem_1_1_of_currents
#check Gamma.normal_quadratic
#check Gamma.NormalTube.smooth_extension
#check Gamma.NormalTube.increasing
#check Gamma.NormalTube.normalized
#check Gamma.TubularPotential.strictPotential
#check Gamma.theorem_1_2_of_tubular_potential
#check VersionSeven.UedaUpper.toOrder
#check VersionSeven.UedaLower.toOrder
#check VersionSeven.lift_zero
#check VersionSeven.liftFails_mono
#check VersionSeven.comparisonType_succ_iff
#check VersionSeven.finite_comparison_succ
#check VersionSeven.curveExponents_metric
#check VersionSeven.theorem_1_3_2_local_v7
#check VersionSeven.theorem_1_3_2_from_flat_v7

#print axioms Trace.sectionLog_poles
#print axioms Trace.unit_equation
#print axioms Trace.sectionLog_psh
#print axioms Trace.sectionLog_pluriharmonic
#print axioms Kahler.Domain.closed_curvature
#print axioms Kahler.Domain.realize_curvature
#print axioms Kahler.Model.d_omega_power
#print axioms Kahler.Model.curvature_pairings
#print axioms Trace.wedge_integral
#print axioms Trace.equation_2_9
#print axioms Trace.exists_regular_domain
#print axioms Trace.poincare_closure
#print axioms Trace.gradient_antilipschitz
#print axioms Trace.weak_poisson_of_poincare
#print axioms Trace.test_memLp
#print axioms Trace.poincare_zero_extension
#print axioms Trace.lemma_2_1_v7
#print axioms Trace.test_inner
#print axioms Trace.weak_poisson_iff_tests
#print axioms Trace.weak_poisson_iff_integral
#print axioms Trace.lemma_2_1_integral
#print axioms Trace.SmoothRepresentative.smul
#print axioms Trace.smooth_poisson
#print axioms Trace.theorem_1_1_of_poisson
#print axioms Trace.theorem_1_1_of_currents
#print axioms Gamma.normal_quadratic
#print axioms Gamma.NormalTube.smooth_extension
#print axioms Gamma.NormalTube.increasing
#print axioms Gamma.NormalTube.normalized
#print axioms Gamma.TubularPotential.strictPotential
#print axioms Gamma.theorem_1_2_of_tubular_potential
#print axioms VersionSeven.UedaUpper.toOrder
#print axioms VersionSeven.UedaLower.toOrder
#print axioms VersionSeven.lift_zero
#print axioms VersionSeven.liftFails_mono
#print axioms VersionSeven.comparisonType_succ_iff
#print axioms VersionSeven.finite_comparison_succ
#print axioms VersionSeven.curveExponents_metric
#print axioms VersionSeven.theorem_1_3_2_local_v7
#print axioms VersionSeven.theorem_1_3_2_from_flat_v7

#check Trace.LocalDirichlet.representative
#check Trace.local_representatives
#check Trace.HessianPartition.sum_squares
#check Trace.lemma_2_2_v7
#check Trace.basis_of_local_dirichlet
#check Trace.trace_projection
#check Trace.trace_strong_of_exhaustion
#check Trace.approx_rhs_of_exhaustion
#check Trace.LocalDirichlet.of_exhaustion
#check Trace.holomorphic_weight
#check Trace.local_unit_frame
#check Trace.unitary_frames
#check Trace.UnitaryFrames.curvature_zero
#check Trace.unitary_iff_flat_metric
#check Trace.metric_ratio
#check Trace.initial_metric
#check Trace.theorem_1_1_v7
#check Gamma.ContinuousLeviData.persist
#check Gamma.strongBoundary_persists
#check Gamma.SmoothFiberCharts.toFiberCharts
#check Gamma.theorem_1_2_of_smooth_motion
#check Equations.distanceCharts_of_smoothReduced
#check Equations.chartDistance_of_riemannian
#check VersionSeven.theorem_1_3_2_smooth_v7

#print axioms Trace.LocalDirichlet.representative
#print axioms Trace.local_representatives
#print axioms Trace.HessianPartition.sum_squares
#print axioms Trace.lemma_2_2_v7
#print axioms Trace.basis_of_local_dirichlet
#print axioms Trace.trace_projection
#print axioms Trace.trace_strong_of_exhaustion
#print axioms Trace.approx_rhs_of_exhaustion
#print axioms Trace.LocalDirichlet.of_exhaustion
#print axioms Trace.holomorphic_weight
#print axioms Trace.local_unit_frame
#print axioms Trace.unitary_frames
#print axioms Trace.UnitaryFrames.curvature_zero
#print axioms Trace.unitary_iff_flat_metric
#print axioms Trace.metric_ratio
#print axioms Trace.initial_metric
#print axioms Trace.theorem_1_1_v7
#print axioms Gamma.ContinuousLeviData.persist
#print axioms Gamma.strongBoundary_persists
#print axioms Gamma.SmoothFiberCharts.toFiberCharts
#print axioms Gamma.theorem_1_2_of_smooth_motion
#print axioms Equations.distanceCharts_of_smoothReduced
#print axioms Equations.chartDistance_of_riemannian
#print axioms VersionSeven.theorem_1_3_2_smooth_v7

#check Trace.levi_flat_basis
#check Trace.corrected_curvature
#check Trace.basis_of_dirichlet_exhaustions
#check Gamma.UedaChart.regular
#check Gamma.UedaChart.strictLevels
#check Gamma.FiniteTypeData.of_strict_potential
#check Gamma.theorem_1_2_v7
#check VersionSeven.distance_comparison
#check VersionSeven.comparisonType_eq_top
#check VersionSeven.surface_criterion_v7
#check VersionSeven.curveExponents_eq
#check VersionSeven.curveExponents_empty
#check VersionSeven.theorem_1_3_2_v7
#print axioms Trace.levi_flat_basis
#print axioms Trace.corrected_curvature
#print axioms Trace.basis_of_dirichlet_exhaustions
#print axioms Gamma.UedaChart.regular
#print axioms Gamma.UedaChart.strictLevels
#print axioms Gamma.FiniteTypeData.of_strict_potential
#print axioms Gamma.theorem_1_2_v7
#print axioms VersionSeven.distance_comparison
#print axioms VersionSeven.comparisonType_eq_top
#print axioms VersionSeven.surface_criterion_v7
#print axioms VersionSeven.curveExponents_eq
#print axioms VersionSeven.curveExponents_empty
#print axioms VersionSeven.theorem_1_3_2_v7

#check Kahler.Model.localForms_of_vanish
#print axioms Kahler.Model.localForms_of_vanish

#check Comparison.transition_near
#check Curvature.band_bounds
#check Disc.laplacian_test
#check Disc.levi_as_average
#check EqualNormRefinement.corrected_primitive
#check Equations.uniform_metric
#check Flat.LineCocycle.exists_reference
#check Gluing.Partition.factor
#check Gluing.Partition.glue
#check Gluing.lemma_4_1
#check Kahler.Boundary.density_identity
#check Kahler.Boundary.dnfs_bulk
#check Kahler.Boundary.dnfs_integral
#check Kahler.Boundary.high_regular
#check Kahler.Form.exists_unique_volume
#check Kahler.Form.mixed_identity
#check Kahler.Form.square_identity
#check Kahler.Form.square_zero_iff
#check Kahler.Form.trace_identity
#check Kahler.Form.zero_mass
#check Kahler.almost_every_regular
#check Kahler.centered_iff
#check Kahler.equation_2_2
#check Kahler.frontier_superlevel
#check Kahler.lemma_4_2
#check Kahler.mixed_top
#check Kahler.orthonormal_axes
#check Kahler.regular_neBot
#check Kahler.regular_sequence
#check Kahler.section_iff
#check Kahler.square_top
#check Kahler.trace_top
#check Kahler.twoNormSq_real
#check Lecture.DivisorEquation.Local.power_iff
#check Lecture.DivisorEquation.Local.ratio_exists
#check Lecture.DivisorEquation.Local.support_iff
#check Lecture.Line.Frames.down_comp
#check Lecture.Line.Frames.toPower_toThick
#check Lecture.Line.System.Ratio.pic_eq
#check Lecture.Line.adapted_quotient
#check Lecture.Line.adapted_thick
#check Lecture.Line.divisor_formula
#check Lecture.Line.generates_iff
#check Lecture.Line.generating_lift
#check Lecture.Line.represent_unit
#check Lecture.LocalToJet.center_power
#check Lecture.LocalToJet.inChart_germ
#check Lecture.MatrixValues.cutoffs
#check Lecture.Neighborhood.sections_truncate
#check Lecture.Neighborhood.stalk_truncate
#check Lecture.Pencil.mixed
#check Lecture.Pencil.powers
#check Lecture.Pieces.assemble
#check Lecture.WeilFrames.cofinal
#check Lecture.WeilFrames.exists_reference
#check Lecture.WeilFrames.jet_data
#check Lecture.WeilFrames.power_iff
#check Lecture.WeilOrder.attained
#check Lecture.WeilOrder.branch_component
#check Lecture.WeilOrder.divisor_stalk
#check Lecture.WeilOrder.equation_4_6
#check Lecture.WeilOrder.germ_pull
#check Lecture.WeilOrder.power_stalk
#check Lecture.WeilOrder.pullStalk_quotient
#check Lecture.WeilOrder.thickenings
#check Lecture.chart_integrand
#check Lecture.dimension_two
#check Lecture.disc_iff
#check Lecture.divided_powers
#check Lecture.equation_2_2
#check Lecture.eval_oriented
#check Lecture.evaluate_ddc
#check Lecture.first_ibp_ANNS
#check Lecture.hessian_tests
#check Lecture.integral_in_chart
#check Lecture.integral_matrix
#check Lecture.integrate_in_chart
#check Lecture.integrations_ANNS
#check Lecture.kahler_iff
#check Lecture.level_geometry
#check Lecture.levi_square_chart
#check Lecture.matrix_mixed
#check Lecture.matrix_square
#check Lecture.matrix_trace
#check Lecture.matrix_values
#check Lecture.mixed_identity
#check Lecture.mixed_normalized
#check Lecture.model_values
#check Lecture.positive_kahler_iff
#check Lecture.primitive_square
#check Lecture.radial_matrix
#check Lecture.realize_top_injective
#check Lecture.square_identity
#check Lecture.square_real_volume
#check Lecture.square_zero_iff
#check Lecture.trace_contraction
#check Lecture.trace_identity
#check Lecture.trace_norm
#check Lecture.trace_pair
#check Lecture.volume_iff_law
#check Primitive.DivisibleAt.derivative
#check Primitive.WithOrder.smoothD
#check Primitive.d_power
#check Reference.curvature_anns
#check Reference.power_independent
#check ScalarSard.critical_dimH
#check ScalarSard.critical_null
#check VersionSeven.common_limit_ANNS
#check VersionSeven.corollary_4_3_v7
#check VersionSeven.domain_sigma
#check VersionSeven.equation_4_17
#check VersionSeven.equation_4_17_ANNS
#check VersionSeven.equation_4_3
#check VersionSeven.equation_4_3_ANNS
#check VersionSeven.infinite_of_positive
#check VersionSeven.lemma_4_1
#check VersionSeven.lemma_4_1_ANNS
#check VersionSeven.lemma_4_1_v7
#check VersionSeven.lemma_4_2
#check VersionSeven.lemma_4_2_ANNS
#check VersionSeven.lemma_4_2_charts
#check VersionSeven.map_approach
#check VersionSeven.psh_descend
#check VersionSeven.rank_and_levels
#check VersionSeven.rank_restrict
#check VersionSeven.smooth_descend
#check VersionSeven.square_near_ANNS
#check VersionSeven.theorem_1_3_1_v7

#print axioms Assembly.Extension.failure_mono
#print axioms Assembly.UnitJet.center_of_zero
#print axioms Assembly.UnitJet.point_unit
#print axioms Assembly.UnitJet.reciprocal
#print axioms Assembly.UnitJet.truncate_unit
#print axioms Assembly.UnitJet.unit_iff
#print axioms Assembly.adapted_of_extension
#print axioms Assembly.infiniteType_iff
#print axioms Atlas.Representation.transfer
#print axioms ChartStalk.center_eq
#print axioms ChartStalk.pull_bijective
#print axioms Coefficients.Length.bound
#print axioms Coefficients.cutoff_bounds
#print axioms Comparison.cofinal
#print axioms Comparison.transition_near
#print axioms Connection.band_bounds
#print axioms Connection.curvature_bound
#print axioms Connection.ddc_pullback
#print axioms Connection.eta_factor
#print axioms Connection.iTheta_eq_extDeriv
#print axioms Connection.potential_glue
#print axioms Connection.theta_closed
#print axioms Connection.theta_eq_ddc_weight
#print axioms Coordinates.analytic_pull
#print axioms Curvature.band_bounds
#print axioms Curvature.curvature_bound
#print axioms Curvature.weight_bound
#print axioms Disc.OnDiscs.lines
#print axioms Disc.OnLines.nonneg
#print axioms Disc.average_near
#print axioms Disc.average_perturb
#print axioms Disc.decompose
#print axioms Disc.defect_limit
#print axioms Disc.disc_lap
#print axioms Disc.finite_iff
#print axioms Disc.finite_upper
#print axioms Disc.lap_eq
#print axioms Disc.laplacian_test
#print axioms Disc.levi_as_average
#print axioms Disc.line_analytic
#print axioms Disc.line_deriv
#print axioms Disc.lines_iff_discs
#print axioms Disc.matrix_iff
#print axioms Disc.mean
#print axioms Disc.of_nonneg
#print axioms Disc.perturb_subharmonic
#print axioms Disc.quadratic_circle
#print axioms Disc.quadratic_derivative
#print axioms Disc.quadratic_error
#print axioms Disc.second_comp
#print axioms Disc.subharmonic_iff
#print axioms EqualNormRefinement.corrected_chart
#print axioms EqualNormRefinement.corrected_frame
#print axioms EqualNormRefinement.corrected_outside
#print axioms EqualNormRefinement.corrected_primitive
#print axioms EqualNormRefinement.original_equation
#print axioms Equations.divisor_data
#print axioms Equations.factors
#print axioms Equations.germ_span
#print axioms Equations.metric_of_data
#print axioms Equations.prepare
#print axioms Equations.puncture_nonempty
#print axioms Equations.scale_of_extension
#print axioms Equations.section_continuous
#print axioms Equations.small_of_bounds
#print axioms Equations.uniform_bound
#print axioms Equations.uniform_metric
#print axioms Equations.zero_set
#print axioms Exterior.Blocks.mark
#print axioms Exterior.Cells.double
#print axioms Exterior.GermD.mul
#print axioms Exterior.GermD.unique
#print axioms Exterior.leibniz
#print axioms Exterior.put_mul
#print axioms Flat.LineCocycle.analytic
#print axioms Flat.LineCocycle.exists_reference
#print axioms Forms.Rule.closed_generator
#print axioms Germs.cofinal
#print axioms Germs.local_multiplicity_bound
#print axioms Germs.multiplicity_le_order
#print axioms Germs.reduced_eq_radical
#print axioms Germs.slice_uniform
#print axioms Gluing.Partition.Represents.scale
#print axioms Gluing.Partition.agreement
#print axioms Gluing.Partition.exists_inside
#print axioms Gluing.Partition.factor
#print axioms Gluing.Partition.glue
#print axioms Gluing.Partition.mul_support
#print axioms Gluing.Partition.part_near
#print axioms Gluing.Partition.regular_near
#print axioms Gluing.Partition.select_near
#print axioms Gluing.Partition.smooth_partition
#print axioms Gluing.Partition.smooth_potential
#print axioms Gluing.Partition.transition_one
#print axioms Gluing.Presentation.chart_bound
#print axioms Gluing.Presentation.curvature_on_overlaps
#print axioms Gluing.Presentation.local_potential
#print axioms Gluing.Presentation.reference_bounds_unit
#print axioms Gluing.Presentation.smooth_closed_in_chart
#print axioms Gluing.Presentation.smooth_on_cover
#print axioms Gluing.lemma_4_1
#print axioms Gluing.scale_sq
#print axioms Kahler.Boundary.NormalAxis.exists_axis
#print axioms Kahler.Boundary.NormalAxis.tangent_axis
#print axioms Kahler.Boundary.NormalAxis.tangent_iff
#print axioms Kahler.Boundary.NormalAxis.tangent_span
#print axioms Kahler.Boundary.NormalAxis.trace_identity
#print axioms Kahler.Boundary.NormalAxis.trace_null
#print axioms Kahler.Boundary.Rechart.exists_at
#print axioms Kahler.Boundary.ae_away
#print axioms Kahler.Boundary.approach_global
#print axioms Kahler.Boundary.approach_integral
#print axioms Kahler.Boundary.density_identity
#print axioms Kahler.Boundary.density_sign
#print axioms Kahler.Boundary.diff_affine
#print axioms Kahler.Boundary.dnfs_bulk
#print axioms Kahler.Boundary.dnfs_integral
#print axioms Kahler.Boundary.dnfs_zero
#print axioms Kahler.Boundary.face_sign
#print axioms Kahler.Boundary.face_vanishes
#print axioms Kahler.Boundary.flat_of_flux
#print axioms Kahler.Boundary.half_chart
#print axioms Kahler.Boundary.high_regular
#print axioms Kahler.Boundary.nonnegative_partition
#print axioms Kahler.Boundary.null_of_diagonal
#print axioms Kahler.Boundary.outward
#print axioms Kahler.Boundary.quadratic
#print axioms Kahler.Boundary.radial_square
#print axioms Kahler.Boundary.regular_flat
#print axioms Kahler.Boundary.restrict_integral
#print axioms Kahler.Boundary.stokes_zero
#print axioms Kahler.Boundary.strict_measure
#print axioms Kahler.Boundary.test_derivative
#print axioms Kahler.Boundary.test_support
#print axioms Kahler.Boundary.truncate_level
#print axioms Kahler.Boundary.wedge_face
#print axioms Kahler.Constant.B_symm
#print axioms Kahler.Constant.chart
#print axioms Kahler.Constant.closed
#print axioms Kahler.Constant.ddc
#print axioms Kahler.Constant.derivative
#print axioms Kahler.Domain.charts
#print axioms Kahler.Domain.compatible
#print axioms Kahler.Domain.continuous_volume
#print axioms Kahler.Domain.cross
#print axioms Kahler.Domain.cross_top
#print axioms Kahler.Domain.d_background
#print axioms Kahler.Domain.exists_volume
#print axioms Kahler.Domain.oriented
#print axioms Kahler.Domain.tangent
#print axioms Kahler.Domain.volume_pos
#print axioms Kahler.Estimates45.bounds
#print axioms Kahler.Form.HasDNFS.eq_mass
#print axioms Kahler.Form.HasDNFS.flat
#print axioms Kahler.Form.HasDNFS.integral
#print axioms Kahler.Form.HasDNFS.tendsto
#print axioms Kahler.Form.IsVolume.continuous_coefficient
#print axioms Kahler.Form.IsVolume.dnfs
#print axioms Kahler.Form.IsVolume.on_charts
#print axioms Kahler.Form.IsVolume.unique
#print axioms Kahler.Form.chart_square
#print axioms Kahler.Form.coefficient_nonneg
#print axioms Kahler.Form.coefficient_spec
#print axioms Kahler.Form.d_zero
#print axioms Kahler.Form.eigen_rank
#print axioms Kahler.Form.exists_unique_volume
#print axioms Kahler.Form.exists_volume
#print axioms Kahler.Form.field_square
#print axioms Kahler.Form.isKahler
#print axioms Kahler.Form.isKahlerSection
#print axioms Kahler.Form.mass_tendsto
#print axioms Kahler.Form.mixed_identity
#print axioms Kahler.Form.monotone_mass
#print axioms Kahler.Form.smooth
#print axioms Kahler.Form.square_eq
#print axioms Kahler.Form.square_identity
#print axioms Kahler.Form.square_zero_iff
#print axioms Kahler.Form.trace_identity
#print axioms Kahler.Form.transport
#print axioms Kahler.Form.volumeAt_ne_zero
#print axioms Kahler.Form.zero_mass
#print axioms Kahler.IsKahlerSection.adapted
#print axioms Kahler.IsKahlerSection.realize
#print axioms Kahler.Model.bulkDensity_eq
#print axioms Kahler.Model.level
#print axioms Kahler.Model.level_of_vanish
#print axioms Kahler.Model.vanish_inside_of_levi
#print axioms Kahler.OuterZero.compact
#print axioms Kahler.OuterZero.support_test
#print axioms Kahler.OuterZero.zero_off
#print axioms Kahler.PointFrames.primitive
#print axioms Kahler.PointFrames.primitiveC
#print axioms Kahler.PointFrames.top_continuous
#print axioms Kahler.Positive.unitary_spec
#print axioms Kahler.PositiveDensity.exists_measure
#print axioms Kahler.Reading.axes
#print axioms Kahler.Reading.square
#print axioms Kahler.Real11.matrix_rank
#print axioms Kahler.Real11.recover
#print axioms Kahler.Region.common_cut
#print axioms Kahler.Region.levi_cut
#print axioms Kahler.Region.map_nearZeros
#print axioms Kahler.Region.threshold
#print axioms Kahler.SmoothAt.levi_change
#print axioms Kahler.SmoothAt.rank_in_basis
#print axioms Kahler.SmoothAt.truncate_pos
#print axioms Kahler.VolumeCharts.compare
#print axioms Kahler.VolumeCharts.compute
#print axioms Kahler.VolumeCharts.nonneg
#print axioms Kahler.VolumeCharts.transport
#print axioms Kahler.VolumeCharts.unique
#print axioms Kahler.Window.regular
#print axioms Kahler.Window.volume_chart
#print axioms Kahler.almost_every_regular
#print axioms Kahler.axes_independent
#print axioms Kahler.axes_span
#print axioms Kahler.band_estimates
#print axioms Kahler.band_estimates_of_cut
#print axioms Kahler.band_estimates_of_small
#print axioms Kahler.centered_iff
#print axioms Kahler.change_surjective
#print axioms Kahler.chart_weight
#print axioms Kahler.contraction_congr
#print axioms Kahler.contraction_eq
#print axioms Kahler.critical_values_dimH
#print axioms Kahler.ddc_real
#print axioms Kahler.divided_continuous
#print axioms Kahler.eq_of_local_restrict
#print axioms Kahler.equation_2_2
#print axioms Kahler.frameBlock_eq
#print axioms Kahler.frobenius_eq
#print axioms Kahler.frontier_superlevel
#print axioms Kahler.high_closure_subset
#print axioms Kahler.le_of_mem_closure_superlevel
#print axioms Kahler.lemma_4_2
#print axioms Kahler.levels_compact
#print axioms Kahler.levels_nonempty
#print axioms Kahler.levi_chain
#print axioms Kahler.levi_log_mul
#print axioms Kahler.levi_of_zero
#print axioms Kahler.mass_zero_of_small
#print axioms Kahler.metric_pair
#print axioms Kahler.mixed_top
#print axioms Kahler.omega_positive
#print axioms Kahler.open_superlevel
#print axioms Kahler.operatorBounds_iff
#print axioms Kahler.oriented_domain
#print axioms Kahler.oriented_domain_bounded
#print axioms Kahler.orthonormal_axes
#print axioms Kahler.powers_on_band
#print axioms Kahler.radial_entry
#print axioms Kahler.rank_affine
#print axioms Kahler.readTop_eq
#print axioms Kahler.regular_dense
#print axioms Kahler.regular_neBot
#print axioms Kahler.regular_sequence
#print axioms Kahler.restore_section
#print axioms Kahler.restrict_of_complex_tests
#print axioms Kahler.restrict_of_tests
#print axioms Kahler.section_iff
#print axioms Kahler.size_I
#print axioms Kahler.size_change
#print axioms Kahler.slice_of_regular
#print axioms Kahler.square_top
#print axioms Kahler.subset_superlevel
#print axioms Kahler.top_J
#print axioms Kahler.tr_square
#print axioms Kahler.trace_top
#print axioms Kahler.twoNormSq_congr
#print axioms Kahler.twoNormSq_eq
#print axioms Kahler.twoNormSq_nonneg
#print axioms Kahler.twoNormSq_real
#print axioms Kahler.twoNormSq_zero_iff
#print axioms Kahler.unit_curvature
#print axioms Kahler.unit_gradient
#print axioms Kahler.volume_basis
#print axioms Kahler.volume_witness
#print axioms Kahler.wedge_zero_rank_le_one
#print axioms Kahler.window_exists
#print axioms Lecture.DivisorEquation.Local.associated
#print axioms Lecture.DivisorEquation.Local.power_iff
#print axioms Lecture.DivisorEquation.Local.ratio_exists
#print axioms Lecture.DivisorEquation.Local.relation
#print axioms Lecture.DivisorEquation.Local.support_iff
#print axioms Lecture.DivisorEquation.Local.value_relation
#print axioms Lecture.DivisorEquation.empty_interior
#print axioms Lecture.DivisorEquation.local_exists
#print axioms Lecture.DivisorEquation.support_eq
#print axioms Lecture.HasKahlerNeighborhood.realize
#print axioms Lecture.HolomorphicFrames.equation
#print axioms Lecture.HolomorphicFrames.g_continuous
#print axioms Lecture.HolomorphicFrames.law
#print axioms Lecture.HolomorphicFrames.nonzero_germ
#print axioms Lecture.HolomorphicFrames.zeros
#print axioms Lecture.IntegralPair.nonnegative
#print axioms Lecture.LebesgueFrame.evaluate
#print axioms Lecture.LebesgueFrame.metric
#print axioms Lecture.Line.Frames.compatible_iff
#print axioms Lecture.Line.Frames.component_ext
#print axioms Lecture.Line.Frames.component_law
#print axioms Lecture.Line.Frames.component_pull
#print axioms Lecture.Line.Frames.covers_power
#print axioms Lecture.Line.Frames.covers_thick
#print axioms Lecture.Line.Frames.down_comp
#print axioms Lecture.Line.Frames.down_component
#print axioms Lecture.Line.Frames.down_generates
#print axioms Lecture.Line.Frames.generates_iff
#print axioms Lecture.Line.Frames.jet_down
#print axioms Lecture.Line.Frames.jet_exists
#print axioms Lecture.Line.Frames.jet_ext
#print axioms Lecture.Line.Frames.jet_matches
#print axioms Lecture.Line.Frames.jet_unit
#print axioms Lecture.Line.Frames.matches_iff
#print axioms Lecture.Line.Frames.onPower_invertible
#print axioms Lecture.Line.Frames.overlap_apply
#print axioms Lecture.Line.Frames.overlap_inv
#print axioms Lecture.Line.Frames.overlap_mul
#print axioms Lecture.Line.Frames.pull_comp
#print axioms Lecture.Line.Frames.pull_compatible
#print axioms Lecture.Line.Frames.pull_generates
#print axioms Lecture.Line.Frames.pull_transition
#print axioms Lecture.Line.Frames.toPower_generates
#print axioms Lecture.Line.Frames.toPower_toThick
#print axioms Lecture.Line.Frames.toThick_generates
#print axioms Lecture.Line.Frames.transition_mul
#print axioms Lecture.Line.Frames.transition_self
#print axioms Lecture.Line.System.Ratio.add
#print axioms Lecture.Line.System.Ratio.cech
#print axioms Lecture.Line.System.Ratio.pic_eq
#print axioms Lecture.Line.System.Ratio.tensor_inverse
#print axioms Lecture.Line.System.Ratio.trivial_iff
#print axioms Lecture.Line.System.assemble_coord
#print axioms Lecture.Line.System.closed
#print axioms Lecture.Line.System.cochain_edge
#print axioms Lecture.Line.System.compatible
#print axioms Lecture.Line.System.coord_assemble
#print axioms Lecture.Line.System.coord_ext
#print axioms Lecture.Line.System.generates
#print axioms Lecture.Line.System.invertible
#print axioms Lecture.Line.System.pic_cech
#print axioms Lecture.Line.System.pic_eq
#print axioms Lecture.Line.System.pic_zero
#print axioms Lecture.Line.System.transition
#print axioms Lecture.Line.adapted_quotient
#print axioms Lecture.Line.adapted_thick
#print axioms Lecture.Line.bijective
#print axioms Lecture.Line.center_exists
#print axioms Lecture.Line.center_section
#print axioms Lecture.Line.coeff_of_generator
#print axioms Lecture.Line.coefficient_res
#print axioms Lecture.Line.comparison_formula
#print axioms Lecture.Line.comparison_invertible
#print axioms Lecture.Line.covers_support
#print axioms Lecture.Line.divisor_formula
#print axioms Lecture.Line.divisor_invertible
#print axioms Lecture.Line.down_iff
#print axioms Lecture.Line.extension_bijective
#print axioms Lecture.Line.extension_ext
#print axioms Lecture.Line.generates_iff
#print axioms Lecture.Line.generating_lift
#print axioms Lecture.Line.infinite_iff
#print axioms Lecture.Line.intoThick
#print axioms Lecture.Line.isomorphic_iff
#print axioms Lecture.Line.lifts_iff
#print axioms Lecture.Line.local_formula
#print axioms Lecture.Line.nonzero_of_unit
#print axioms Lecture.Line.of_coefficients
#print axioms Lecture.Line.outOfThick
#print axioms Lecture.Line.overlaps
#print axioms Lecture.Line.project_scalar
#print axioms Lecture.Line.project_transition
#print axioms Lecture.Line.project_zero
#print axioms Lecture.Line.refine_apply
#print axioms Lecture.Line.represent_unit
#print axioms Lecture.Line.supportAnalytic
#print axioms Lecture.Line.transition_germ
#print axioms Lecture.Line.trivial_iff
#print axioms Lecture.LocalToJet.all_scalars
#print axioms Lecture.LocalToJet.center_eq
#print axioms Lecture.LocalToJet.center_power
#print axioms Lecture.LocalToJet.common_rep
#print axioms Lecture.LocalToJet.cut_apply
#print axioms Lecture.LocalToJet.eq_iff
#print axioms Lecture.LocalToJet.equiv_germ
#print axioms Lecture.LocalToJet.exists_rep
#print axioms Lecture.LocalToJet.inChart_germ
#print axioms Lecture.LocalToJet.mem_center
#print axioms Lecture.LocalToJet.scalar_iff
#print axioms Lecture.LocalToJet.toJet_germ
#print axioms Lecture.MatrixIntegrations.eq_first
#print axioms Lecture.MatrixValues.cutoffs
#print axioms Lecture.Native.open_germ
#print axioms Lecture.Native.open_jet
#print axioms Lecture.Neighborhood.ambient_germ
#print axioms Lecture.Neighborhood.forward_apply
#print axioms Lecture.Neighborhood.forward_injective
#print axioms Lecture.Neighborhood.forward_surjective
#print axioms Lecture.Neighborhood.le
#print axioms Lecture.Neighborhood.point_mk
#print axioms Lecture.Neighborhood.point_section
#print axioms Lecture.Neighborhood.point_truncate
#print axioms Lecture.Neighborhood.sections_ambient
#print axioms Lecture.Neighborhood.sections_apply
#print axioms Lecture.Neighborhood.sections_germ
#print axioms Lecture.Neighborhood.sections_restrict
#print axioms Lecture.Neighborhood.sections_truncate
#print axioms Lecture.Neighborhood.sections_unit
#print axioms Lecture.Neighborhood.stalk_germ
#print axioms Lecture.Neighborhood.stalk_truncate
#print axioms Lecture.Neighborhood.support
#print axioms Lecture.Neighborhood.truncate_ambient
#print axioms Lecture.Neighborhood.truncate_comp
#print axioms Lecture.Neighborhood.truncate_restrict
#print axioms Lecture.Pencil.commute
#print axioms Lecture.Pencil.det_eval
#print axioms Lecture.Pencil.det_factor
#print axioms Lecture.Pencil.det_one
#print axioms Lecture.Pencil.ext
#print axioms Lecture.Pencil.form_add_smul
#print axioms Lecture.Pencil.mixed
#print axioms Lecture.Pencil.powers
#print axioms Lecture.Pencil.test_coeff
#print axioms Lecture.Pencil.test_eval
#print axioms Lecture.Pencil.test_mixed
#print axioms Lecture.Pencil.test_omega
#print axioms Lecture.Pencil.test_one
#print axioms Lecture.Pencil.test_zero
#print axioms Lecture.Pencil.trace
#print axioms Lecture.Pieces.assemble
#print axioms Lecture.Plurisubharmonic.coord
#print axioms Lecture.Plurisubharmonic.nonneg
#print axioms Lecture.RealChart.atlas_exists
#print axioms Lecture.RealChart.covers
#print axioms Lecture.RealChart.density
#print axioms Lecture.RealChart.domain
#print axioms Lecture.RealChart.patch_derivative
#print axioms Lecture.RealChart.point
#print axioms Lecture.RealChart.pull_metric
#print axioms Lecture.RealChart.same_transition
#print axioms Lecture.RealChart.smooth_change
#print axioms Lecture.RealChart.smooth_transition
#print axioms Lecture.RealChart.source
#print axioms Lecture.RealChart.source_iff
#print axioms Lecture.RealChart.target
#print axioms Lecture.RealChart.tests
#print axioms Lecture.RealChart.transition_injective
#print axioms Lecture.RealChart.visible
#print axioms Lecture.WeilFrames.bounded
#print axioms Lecture.WeilFrames.cofinal
#print axioms Lecture.WeilFrames.cover
#print axioms Lecture.WeilFrames.exists_reference
#print axioms Lecture.WeilFrames.jet_data
#print axioms Lecture.WeilFrames.local_power
#print axioms Lecture.WeilFrames.pointIdeal_eq
#print axioms Lecture.WeilFrames.power_iff
#print axioms Lecture.WeilOrder.attained
#print axioms Lecture.WeilOrder.bound
#print axioms Lecture.WeilOrder.branch_component
#print axioms Lecture.WeilOrder.branch_order
#print axioms Lecture.WeilOrder.coeff_le
#print axioms Lecture.WeilOrder.divisor_coherent
#print axioms Lecture.WeilOrder.divisor_local
#print axioms Lecture.WeilOrder.divisor_stalk
#print axioms Lecture.WeilOrder.divisor_support
#print axioms Lecture.WeilOrder.embed_base
#print axioms Lecture.WeilOrder.embed_comp
#print axioms Lecture.WeilOrder.embed_point
#print axioms Lecture.WeilOrder.embed_trans
#print axioms Lecture.WeilOrder.equation_4_6
#print axioms Lecture.WeilOrder.factors_iff
#print axioms Lecture.WeilOrder.generates_power
#print axioms Lecture.WeilOrder.germ_pull
#print axioms Lecture.WeilOrder.germ_section
#print axioms Lecture.WeilOrder.hypersurface
#print axioms Lecture.WeilOrder.inclusion_iff
#print axioms Lecture.WeilOrder.left_stalk
#print axioms Lecture.WeilOrder.mem_components
#print axioms Lecture.WeilOrder.positive
#print axioms Lecture.WeilOrder.power_coherent
#print axioms Lecture.WeilOrder.power_stalk
#print axioms Lecture.WeilOrder.power_support
#print axioms Lecture.WeilOrder.powers_iff
#print axioms Lecture.WeilOrder.prime_component
#print axioms Lecture.WeilOrder.pullStalk_germ
#print axioms Lecture.WeilOrder.pullStalk_quotient
#print axioms Lecture.WeilOrder.pullStalk_surjective
#print axioms Lecture.WeilOrder.pull_ambient
#print axioms Lecture.WeilOrder.pull_open
#print axioms Lecture.WeilOrder.pull_trans
#print axioms Lecture.WeilOrder.radical_eq
#print axioms Lecture.WeilOrder.reduced_coherent
#print axioms Lecture.WeilOrder.reduced_order
#print axioms Lecture.WeilOrder.reduced_radical
#print axioms Lecture.WeilOrder.reduced_support
#print axioms Lecture.WeilOrder.restriction_comp
#print axioms Lecture.WeilOrder.right_stalk
#print axioms Lecture.WeilOrder.stalkAt_comp
#print axioms Lecture.WeilOrder.stalkAt_congr
#print axioms Lecture.WeilOrder.thickenings
#print axioms Lecture.alternating_real
#print axioms Lecture.annihilates_iff
#print axioms Lecture.boundsAt_iff
#print axioms Lecture.bulk_square
#print axioms Lecture.chartDifferential_eq
#print axioms Lecture.chartPart_open
#print axioms Lecture.chart_bulk_eq
#print axioms Lecture.chart_density
#print axioms Lecture.chart_integrand
#print axioms Lecture.chart_ratio
#print axioms Lecture.choose_level
#print axioms Lecture.coefficient
#print axioms Lecture.combine_imag
#print axioms Lecture.combine_real
#print axioms Lecture.combine_volume
#print axioms Lecture.complexLevi_mem
#print axioms Lecture.continuous_ratio
#print axioms Lecture.coordinate_near
#print axioms Lecture.coordinate_section
#print axioms Lecture.coordinate_unique
#print axioms Lecture.covariant_form
#print axioms Lecture.covariant_hermitian
#print axioms Lecture.covariant_levi
#print axioms Lecture.covariant_pos
#print axioms Lecture.covariant_realize
#print axioms Lecture.covariant_recover
#print axioms Lecture.ddc_agrees
#print axioms Lecture.ddc_sub_const
#print axioms Lecture.ddcu_in_chart
#print axioms Lecture.defines_at_center
#print axioms Lecture.defining_transition
#print axioms Lecture.density_eq
#print axioms Lecture.dimension
#print axioms Lecture.dimension_two
#print axioms Lecture.disc_differential
#print axioms Lecture.disc_iff
#print axioms Lecture.divided_powers
#print axioms Lecture.eigen_rank
#print axioms Lecture.equation_2_2
#print axioms Lecture.equation_pair
#print axioms Lecture.equation_smooth
#print axioms Lecture.estimates_iff
#print axioms Lecture.euclidean_pos
#print axioms Lecture.euclidean_value
#print axioms Lecture.eval_oriented
#print axioms Lecture.evaluate_ddc
#print axioms Lecture.first_ibp_ANNS
#print axioms Lecture.flatAt_equation
#print axioms Lecture.flux_iff
#print axioms Lecture.form_relative
#print axioms Lecture.fundamental_length
#print axioms Lecture.fundamental_polar
#print axioms Lecture.fundamental_positive
#print axioms Lecture.fundamental_real
#print axioms Lecture.fundamental_smooth
#print axioms Lecture.hessian_covariant
#print axioms Lecture.hessian_in_chart
#print axioms Lecture.hessian_rank
#print axioms Lecture.hessian_tests
#print axioms Lecture.image_borel
#print axioms Lecture.image_subset
#print axioms Lecture.in_coordinates
#print axioms Lecture.integral_in_chart
#print axioms Lecture.integral_matrix
#print axioms Lecture.integrate_in_chart
#print axioms Lecture.integration_support
#print axioms Lecture.integrations_ANNS
#print axioms Lecture.kahler_iff
#print axioms Lecture.lebesgue_frame
#print axioms Lecture.level_geometry
#print axioms Lecture.level_in_chart
#print axioms Lecture.levi_diagonal
#print axioms Lecture.levi_matrix
#print axioms Lecture.levi_matrix_rank
#print axioms Lecture.levi_mixed
#print axioms Lecture.levi_pair
#print axioms Lecture.levi_rank
#print axioms Lecture.levi_square
#print axioms Lecture.levi_square_chart
#print axioms Lecture.levi_square_density
#print axioms Lecture.levi_square_eigen
#print axioms Lecture.levi_square_intrinsic
#print axioms Lecture.levi_trace
#print axioms Lecture.localMass_apply
#print axioms Lecture.localMass_integral
#print axioms Lecture.mass_transfer
#print axioms Lecture.matrix11_form
#print axioms Lecture.matrix11_mul
#print axioms Lecture.matrix_comparison
#print axioms Lecture.matrix_density
#print axioms Lecture.matrix_integrations
#print axioms Lecture.matrix_mem
#print axioms Lecture.matrix_mixed
#print axioms Lecture.matrix_power_mem
#print axioms Lecture.matrix_square
#print axioms Lecture.matrix_trace
#print axioms Lecture.matrix_values
#print axioms Lecture.metric_covariant
#print axioms Lecture.metric_det
#print axioms Lecture.mixed_covariant
#print axioms Lecture.mixed_identity
#print axioms Lecture.mixed_mem
#print axioms Lecture.mixed_normalized
#print axioms Lecture.model_integrations
#print axioms Lecture.model_values
#print axioms Lecture.ofType_iff
#print axioms Lecture.onDomain_source
#print axioms Lecture.onDomain_symm
#print axioms Lecture.open_admitted
#print axioms Lecture.open_coord
#print axioms Lecture.open_coordinate
#print axioms Lecture.open_section_kahler
#print axioms Lecture.pair_mem
#print axioms Lecture.pair_succ
#print axioms Lecture.paired_mul
#print axioms Lecture.pieces_exist
#print axioms Lecture.positive_kahler_iff
#print axioms Lecture.primitive_square
#print axioms Lecture.psh_iff
#print axioms Lecture.quadratic_ddc
#print axioms Lecture.quadratic_form
#print axioms Lecture.quadratic_matrix
#print axioms Lecture.quadratic_square
#print axioms Lecture.quadratic_value
#print axioms Lecture.radial_matrix
#print axioms Lecture.radial_nonneg
#print axioms Lecture.radial_rank
#print axioms Lecture.read_mixed
#print axioms Lecture.read_trace
#print axioms Lecture.real_matrix
#print axioms Lecture.realize11_zero_iff
#print axioms Lecture.realize_agrees
#print axioms Lecture.realize_anti
#print axioms Lecture.realize_area
#print axioms Lecture.realize_at
#print axioms Lecture.realize_at_square
#print axioms Lecture.realize_at_volume
#print axioms Lecture.realize_ddc
#print axioms Lecture.realize_divided
#print axioms Lecture.realize_hol
#print axioms Lecture.realize_kahler
#print axioms Lecture.realize_matrix
#print axioms Lecture.realize_metric
#print axioms Lecture.realize_top_injective
#print axioms Lecture.realize_type11
#print axioms Lecture.realize_volume
#print axioms Lecture.realize_volume_ne
#print axioms Lecture.recover11
#print axioms Lecture.relative_levi
#print axioms Lecture.relative_to_absolute
#print axioms Lecture.restrict_chart
#print axioms Lecture.restrict_image
#print axioms Lecture.same_background
#print axioms Lecture.section_evaluate
#print axioms Lecture.section_holomorphic
#print axioms Lecture.section_length
#print axioms Lecture.section_unit_ne
#print axioms Lecture.semipositive_iff
#print axioms Lecture.smooth_in_chart
#print axioms Lecture.smooth_psh_iff
#print axioms Lecture.split_pair
#print axioms Lecture.split_volume
#print axioms Lecture.square_coefficient
#print axioms Lecture.square_density
#print axioms Lecture.square_identity
#print axioms Lecture.square_in_chart
#print axioms Lecture.square_ratio
#print axioms Lecture.square_real_volume
#print axioms Lecture.square_relative
#print axioms Lecture.square_zero_at
#print axioms Lecture.square_zero_iff
#print axioms Lecture.support_nonempty
#print axioms Lecture.tangent_equation_iff
#print axioms Lecture.tests_of_law
#print axioms Lecture.top_density
#print axioms Lecture.trace_contraction
#print axioms Lecture.trace_covariant
#print axioms Lecture.trace_identity
#print axioms Lecture.trace_norm
#print axioms Lecture.trace_normalized
#print axioms Lecture.trace_pair
#print axioms Lecture.transfer_pair
#print axioms Lecture.truncate_hessian
#print axioms Lecture.truncate_psh
#print axioms Lecture.type11_quadratic
#print axioms Lecture.type11_real
#print axioms Lecture.unit_ball
#print axioms Lecture.volumeDensity_cont
#print axioms Lecture.volumeDensity_pos
#print axioms Lecture.volume_covariant
#print axioms Lecture.volume_iff
#print axioms Lecture.volume_iff_coordinates
#print axioms Lecture.volume_iff_law
#print axioms Lecture.volume_law
#print axioms Lecture.volume_unique
#print axioms Metric.band_approach
#print axioms Metric.exponents_eq
#print axioms Metric.metricInput_of_forms
#print axioms Metric.squared_comparison
#print axioms Patching.metric_change
#print axioms Patching.smoothOn
#print axioms Patching.t_center
#print axioms Patching.t_factor_on
#print axioms Patching.t_law
#print axioms PowerBoundAt.transfer
#print axioms Primitive.DivisibleAt.change
#print axioms Primitive.DivisibleAt.derivative
#print axioms Primitive.DivisibleAt.of_factor
#print axioms Primitive.DivisibleAt.type_near
#print axioms Primitive.DivisibleAt.zero
#print axioms Primitive.ExactNear.smoothD
#print axioms Primitive.Regular.chart
#print axioms Primitive.Smooth.adapted
#print axioms Primitive.Smooth.add
#print axioms Primitive.Smooth.d_chart
#print axioms Primitive.Smooth.realize
#print axioms Primitive.WithOrder.smoothD
#print axioms Primitive.bar_apply
#print axioms Primitive.coordinate_part
#print axioms Primitive.cutoff_inside
#print axioms Primitive.cutoff_pair
#print axioms Primitive.d_one
#print axioms Primitive.d_power
#print axioms Primitive.equal_at
#print axioms Primitive.exact_of_charts
#print axioms Primitive.scale_coordinate
#print axioms Primitive.smooth_scale
#print axioms Reduction.chart_estimates
#print axioms Reference.continuous_inner
#print axioms Reference.curvatureForm_off
#print axioms Reference.curvature_anns
#print axioms Reference.curvature_coordinate
#print axioms Reference.curvature_d_pair
#print axioms Reference.curvature_frame
#print axioms Reference.curvature_near
#print axioms Reference.curvature_off
#print axioms Reference.curvature_potential
#print axioms Reference.curvature_real
#print axioms Reference.curvature_smooth_closed
#print axioms Reference.frameWeight_smooth
#print axioms Reference.local_power_iff
#print axioms Reference.power_iff
#print axioms Reference.power_independent
#print axioms Reference.radius_formula
#print axioms Reference.radius_sq
#print axioms Reference.rescale_radius
#print axioms Reference.smooth_potential
#print axioms Reference.weight_smooth
#print axioms ScalarSard.Vanish.deriv
#print axioms ScalarSard.Vanish.estimate
#print axioms ScalarSard.Vanish.first
#print axioms ScalarSard.critical_dimH
#print axioms ScalarSard.critical_dimH_aux
#print axioms ScalarSard.critical_null
#print axioms ScalarSard.dimH_flat
#print axioms ScalarSard.dimH_flat_power
#print axioms ScalarSard.dimH_stratum
#print axioms ScalarSard.flat_holder
#print axioms ScalarSard.image_dimH_local
#print axioms ScalarSard.layers
#print axioms ScalarSard.null_of_dimH_zero
#print axioms ScalarSard.slicing_function
#print axioms Shrink.compact
#print axioms Shrink.covers
#print axioms Shrink.differential
#print axioms Shrink.form
#print axioms Shrink.germ
#print axioms Shrink.image_inside
#print axioms Shrink.map_punctured
#print axioms Shrink.metric_of_adapted
#print axioms Shrink.near_of_bounds
#print axioms Shrink.nonempty
#print axioms Shrink.of_metric
#print axioms Shrink.operator
#print axioms Shrink.psh
#print axioms Shrink.radius
#print axioms Shrink.rank
#print axioms Shrink.regular
#print axioms Shrink.restore
#print axioms Shrink.scale_of_adapted
#print axioms Shrink.size_apply
#print axioms Shrink.tangential
#print axioms Shrink.truncate_tendsto
#print axioms Shrink.vanish
#print axioms Shrink.weight
#print axioms VersionSeven.common_limit_ANNS
#print axioms VersionSeven.corollary_4_3_v7
#print axioms VersionSeven.domain_sigma
#print axioms VersionSeven.equation_4_17
#print axioms VersionSeven.equation_4_17_ANNS
#print axioms VersionSeven.equation_4_3
#print axioms VersionSeven.equation_4_3_ANNS
#print axioms VersionSeven.infinite_of_positive
#print axioms VersionSeven.lemma_4_1
#print axioms VersionSeven.lemma_4_1_ANNS
#print axioms VersionSeven.lemma_4_1_v7
#print axioms VersionSeven.lemma_4_2
#print axioms VersionSeven.lemma_4_2_ANNS
#print axioms VersionSeven.lemma_4_2_charts
#print axioms VersionSeven.map_approach
#print axioms VersionSeven.psh_descend
#print axioms VersionSeven.rank_and_levels
#print axioms VersionSeven.rank_restrict
#print axioms VersionSeven.smooth_descend
#print axioms VersionSeven.square_near_ANNS
#print axioms VersionSeven.theorem_1_3_1_v7
#print axioms Weights.dbar_factor
#print axioms Weights.dbar_glue
#print axioms Weights.log_of_transition
#print axioms Weights.metric_change
#print axioms Weights.potential_factor
#print axioms Weights.potential_factor_near
#print axioms powerBoundAt_iff
#print axioms uniform_power_iff

-- The two finite-type results from ANNS V.4.6 and the three formulations.
#check VersionSeven.intrinsic_of_hasOrder
#check VersionSeven.hasOrder_of_intrinsic
#check VersionSeven.smooth_curve_anns
#check VersionSeven.intrinsicType_le_iff
#check VersionSeven.finiteType_iff_intrinsic
#check VersionSeven.upper_of_anns
#check VersionSeven.lower_of_anns
#check VersionSeven.uedaGrowthAtType_of_anns
#check VersionSeven.theorem_1_3_2
#check VersionSeven.theorem_1_3_2_fixed
#check VersionSeven.theorem_1_3_2_normal

#print axioms VersionSeven.intrinsic_of_hasOrder
#print axioms VersionSeven.hasOrder_of_intrinsic
#print axioms VersionSeven.smooth_curve_anns
#print axioms VersionSeven.intrinsicType_le_iff
#print axioms VersionSeven.finiteType_iff_intrinsic
#print axioms VersionSeven.upper_of_anns
#print axioms VersionSeven.lower_of_anns
#print axioms VersionSeven.uedaGrowthAtType_of_anns
#print axioms VersionSeven.theorem_1_3_2
#print axioms VersionSeven.theorem_1_3_2_fixed
#print axioms VersionSeven.theorem_1_3_2_normal

/- The paragraph following Theorem 1.1. -/
#check Trace.RealClass.pull_trace
#check Trace.RealClass.zero_near
#check Trace.RealClass.complex_zero_iff_real
#check Trace.RealClass.comparison_real
#check Trace.RealClass.comparison_injective_of_retract
#check Trace.RealClass.smoothFlatNear_of_complex_zero
#check Trace.RealClass.unitary_of_definition_2_123
#check Trace.RealChernZero
#check Trace.SingularRealChernZero
#check Trace.ComparesInDegreeTwo
#check Trace.real_to_singular
#check Trace.real_of_singular
#check Trace.compares_of_smooth
#check Trace.compares_of_retraction
#check Trace.real_of_unitary
#check Trace.smoothFlatNear_of_real
#check Trace.SmoothFlatNear.primitive
#check Trace.qOmega_zero_of_smoothFlatNear
#check Trace.AmbientQZero
#check Trace.ambient_q_zero
#check Trace.q_zero_of_real_chern
#check ANNS.ChapterIII.GradientGraph.formula_164
#check ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge.sheafMap_bijective
#check Trace.power_step_bound
#check Trace.analytic_descent_step
#check Trace.retract_of_descent
#check Trace.lc_of_local_chart_retraction
#check Trace.support_lc
#check Trace.divisor_support_locally_contractible
#check Trace.compares_of_divisor
#check Trace.real_chern_zero_iff_singular
#check Trace.q_zero_of_singular_chern_of_comparison
#check Trace.q_zero_of_singular_chern
#check Trace.q_zero_of_singular_chern_smooth
#check Trace.q_zero_of_singular_chern_retraction
#check Trace.unitary_and_levi_basis
#check Trace.TopologicallyTrivialNormal
#check Trace.normal_iff_trivial
#check Trace.pseudoconvex_of_flat
#check Trace.intrinsicOrder_of_flatNear
#check Trace.intrinsicType_of_flatNear
#check Trace.ClassBeta
#check Trace.HasPseudoconvexNeighborhood
#check Trace.classBeta_iff

#print axioms Trace.RealClass.pull_trace
#print axioms Trace.RealClass.zero_near
#print axioms Trace.RealClass.complex_zero_iff_real
#print axioms Trace.RealClass.comparison_real
#print axioms Trace.RealClass.comparison_injective_of_retract
#print axioms Trace.RealClass.smoothFlatNear_of_complex_zero
#print axioms Trace.RealClass.unitary_of_definition_2_123
#print axioms Trace.RealChernZero
#print axioms Trace.SingularRealChernZero
#print axioms Trace.ComparesInDegreeTwo
#print axioms Trace.real_to_singular
#print axioms Trace.real_of_singular
#print axioms Trace.compares_of_smooth
#print axioms Trace.compares_of_retraction
#print axioms Trace.real_of_unitary
#print axioms Trace.smoothFlatNear_of_real
#print axioms Trace.SmoothFlatNear.primitive
#print axioms Trace.qOmega_zero_of_smoothFlatNear
#print axioms Trace.AmbientQZero
#print axioms Trace.ambient_q_zero
#print axioms Trace.q_zero_of_real_chern
#print axioms ANNS.ChapterIII.GradientGraph.formula_164
#print axioms ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge.sheafMap_bijective
#print axioms Trace.power_step_bound
#print axioms Trace.analytic_descent_step
#print axioms Trace.retract_of_descent
#print axioms Trace.lc_of_local_chart_retraction
#print axioms Trace.support_lc
#print axioms Trace.divisor_support_locally_contractible
#print axioms Trace.compares_of_divisor
#print axioms Trace.real_chern_zero_iff_singular
#print axioms Trace.q_zero_of_singular_chern_of_comparison
#print axioms Trace.q_zero_of_singular_chern
#print axioms Trace.q_zero_of_singular_chern_smooth
#print axioms Trace.q_zero_of_singular_chern_retraction
#print axioms Trace.unitary_and_levi_basis
#print axioms Trace.TopologicallyTrivialNormal
#print axioms Trace.normal_iff_trivial
#print axioms Trace.pseudoconvex_of_flat
#print axioms Trace.intrinsicOrder_of_flatNear
#print axioms Trace.intrinsicType_of_flatNear
#print axioms Trace.ClassBeta
#print axioms Trace.HasPseudoconvexNeighborhood
#print axioms Trace.classBeta_iff
