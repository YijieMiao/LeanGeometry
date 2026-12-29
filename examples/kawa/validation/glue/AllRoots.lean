import LeanGeometry
import LeanGeometry.KahlerRicciFlow
import KAWASection35
import KAWASection4
import KAWANull
import KAWARegular
import KAWAMass
import KAWAYau
import KAWAElliptic
import KAWALocus
import KAWAPoles
import KAWAGlue
import Mathlib.Util.AssertNoSorry

/-! # Root compatibility and axiom inspection of major public results -/

assert_no_sorry KAWA.LocalRegularization.PositiveCurrent.exists_strict_regularization
#print axioms KAWA.LocalRegularization.PositiveCurrent.exists_strict_regularization

assert_no_sorry KAWA.CT.exists_finite_normal_extension
#print axioms KAWA.CT.exists_finite_normal_extension

assert_no_sorry KAWA.CT.normalCrossing_diffAt_of_restriction
#print axioms KAWA.CT.normalCrossing_diffAt_of_restriction

assert_no_sorry KAWA.CT.richberg_models
#print axioms KAWA.CT.richberg_models

assert_no_sorry KAWA.CT.exterior_of_local_products
#print axioms KAWA.CT.exterior_of_local_products

assert_no_sorry KAWA.CT.log_barrier_properties
#print axioms KAWA.CT.log_barrier_properties

assert_no_sorry KAWA.CT.analytic_ae_compl
#print axioms KAWA.CT.analytic_ae_compl

assert_no_sorry KAWA.CT.immersed_integral
#print axioms KAWA.CT.immersed_integral

assert_no_sorry KAWA.CT.image_singular_of_vanishing
#print axioms KAWA.CT.image_singular_of_vanishing

assert_no_sorry KAWA.CT.endpoint_positive_of_finite
#print axioms KAWA.CT.endpoint_positive_of_finite

assert_no_sorry KAWA.CT.flow_from_covered_model
#print axioms KAWA.CT.flow_from_covered_model

assert_no_sorry KAWA.CT.integral_every_partition
#print axioms KAWA.CT.integral_every_partition

assert_no_sorry KAWA.CT.regularIntegral_class
#print axioms KAWA.CT.regularIntegral_class

assert_no_sorry KAWA.CT.degree_comparison
#print axioms KAWA.CT.degree_comparison

assert_no_sorry KAWA.CT.singular_of_regular_zero
#print axioms KAWA.CT.singular_of_regular_zero

assert_no_sorry KAWA.CT.integralNull_of_zero
#print axioms KAWA.CT.integralNull_of_zero

assert_no_sorry KAWA.CT.collapsed_integralNull
#print axioms KAWA.CT.collapsed_integralNull

assert_no_sorry KAWA.CT.mem_integralNull_iff_vanishing
#print axioms KAWA.CT.mem_integralNull_iff_vanishing

assert_no_sorry KAWA.CT.regular_equality_from_barrier
#print axioms KAWA.CT.regular_equality_from_barrier

assert_no_sorry KAWA.CT.flow_on_regular_complement
#print axioms KAWA.CT.flow_on_regular_complement

assert_no_sorry KAWA.Mass.nef_realization
#print axioms KAWA.Mass.nef_realization

assert_no_sorry KAWA.Mass.ratio_realization
#print axioms KAWA.Mass.ratio_realization

assert_no_sorry KAWA.Mass.chartCurrent_overlap
#print axioms KAWA.Mass.chartCurrent_overlap

assert_no_sorry KAWA.Mass.chartCurrent_global_potential
#print axioms KAWA.Mass.chartCurrent_global_potential

assert_no_sorry KAWA.Mass.potential_trace_measure
#print axioms KAWA.Mass.potential_trace_measure

assert_no_sorry KAWA.Mass.eq_add_integral_of_trace_ddC_eq
#print axioms KAWA.Mass.eq_add_integral_of_trace_ddC_eq

assert_no_sorry KAWA.Mass.representable_iff_trace
#print axioms KAWA.Mass.representable_iff_trace

assert_no_sorry KAWA.Mass.exists_chart_regularization
#print axioms KAWA.Mass.exists_chart_regularization

assert_no_sorry KAWA.Mass.smooth_locus_lower
#print axioms KAWA.Mass.smooth_locus_lower

assert_no_sorry KAWA.Yau.heat_approximation
#print axioms KAWA.Yau.heat_approximation

assert_no_sorry KAWA.Yau.smooth_centered
#print axioms KAWA.Yau.smooth_centered

assert_no_sorry KAWA.Yau.balance
#print axioms KAWA.Yau.balance

assert_no_sorry KAWA.Yau.strict_lower
#print axioms KAWA.Yau.strict_lower

assert_no_sorry KAWA.Yau.to_withBot
#print axioms KAWA.Yau.to_withBot

assert_no_sorry KAWA.Yau.uniform_lower
#print axioms KAWA.Yau.uniform_lower

assert_no_sorry KAWA.Yau.path_test_limit
#print axioms KAWA.Yau.path_test_limit

assert_no_sorry KAWA.Yau.path_oscillation
#print axioms KAWA.Yau.path_oscillation

assert_no_sorry KAWA.Yau.path_equivalence
#print axioms KAWA.Yau.path_equivalence

assert_no_sorry KAWA.Yau.density_le_at_max
#print axioms KAWA.Yau.density_le_at_max

assert_no_sorry KAWA.Yau.self_density
#print axioms KAWA.Yau.self_density

assert_no_sorry KAWA.Yau.multiplier_on_clopen
#print axioms KAWA.Yau.multiplier_on_clopen

assert_no_sorry KAWA.Yau.incompatible_density
#print axioms KAWA.Yau.incompatible_density

assert_no_sorry KAWA.Yau.disjoint_density_counterexample
#print axioms KAWA.Yau.disjoint_density_counterexample

assert_no_sorry KAWA.Yau.path_matrix_equivalence
#print axioms KAWA.Yau.path_matrix_equivalence

assert_no_sorry KAWA.Yau.normalized_path_closure
#print axioms KAWA.Yau.normalized_path_closure

assert_no_sorry KAWA.Yau.subseq_of_equicontinuous
#print axioms KAWA.Yau.subseq_of_equicontinuous

assert_no_sorry KAWA.Yau.compare_at_contact
#print axioms KAWA.Yau.compare_at_contact

assert_no_sorry KAWA.Yau.strict_upper
#print axioms KAWA.Yau.strict_upper

assert_no_sorry KAWA.Yau.uniform_upper
#print axioms KAWA.Yau.uniform_upper

assert_no_sorry KAWA.Yau.kahler_of_chart_bound
#print axioms KAWA.Yau.kahler_of_chart_bound

assert_no_sorry KAWA.Yau.smooth_uniform_solution
#print axioms KAWA.Yau.smooth_uniform_solution

assert_no_sorry KAWA.Yau.exponential_control
#print axioms KAWA.Yau.exponential_control

assert_no_sorry KAWA.Yau.RepresentsCurrent
#print axioms KAWA.Yau.RepresentsCurrent

assert_no_sorry KAWA.Yau.HasGlobalPotential
#print axioms KAWA.Yau.HasGlobalPotential

assert_no_sorry KAWA.Yau.identify_potential
#print axioms KAWA.Yau.identify_potential

assert_no_sorry KAWA.Yau.curve_relativeDet
#print axioms KAWA.Yau.curve_relativeDet

assert_no_sorry KAWA.Yau.curve_kahler_of_trace
#print axioms KAWA.Yau.curve_kahler_of_trace

assert_no_sorry KAWA.Yau.curve_prescribed
#print axioms KAWA.Yau.curve_prescribed

assert_no_sorry KAWA.Yau.curve_ratio_realization
#print axioms KAWA.Yau.curve_ratio_realization

assert_no_sorry KAWA.Yau.curve_integralNull_empty
#print axioms KAWA.Yau.curve_integralNull_empty

assert_no_sorry KAWA.Yau.curve_positive
#print axioms KAWA.Yau.curve_positive

assert_no_sorry KAWA.Yau.curve_barrier
#print axioms KAWA.Yau.curve_barrier

assert_no_sorry KAWA.Yau.heat_density_of_pos
#print axioms KAWA.Yau.heat_density_of_pos

assert_no_sorry KAWA.Yau.heat_density
#print axioms KAWA.Yau.heat_density

assert_no_sorry KAWA.Yau.mixed_convergence
#print axioms KAWA.Yau.mixed_convergence

assert_no_sorry KAWA.Yau.equicontinuous_of_kernel
#print axioms KAWA.Yau.equicontinuous_of_kernel

assert_no_sorry KAWA.Yau.reverse_log
#print axioms KAWA.Yau.reverse_log

assert_no_sorry KAWA.Yau.equivalent_of_osc
#print axioms KAWA.Yau.equivalent_of_osc

assert_no_sorry KAWA.Yau.exp_lower
#print axioms KAWA.Yau.exp_lower

assert_no_sorry KAWA.Yau.flat_minimum
#print axioms KAWA.Yau.flat_minimum

assert_no_sorry KAWA.Yau.upper_at_smooth_germ
#print axioms KAWA.Yau.upper_at_smooth_germ

assert_no_sorry KAWA.Yau.RepresentsCurrent.upper_of_germ
#print axioms KAWA.Yau.RepresentsCurrent.upper_of_germ

assert_no_sorry KAWA.Yau.RepresentsCurrent.upper_of_log
#print axioms KAWA.Yau.RepresentsCurrent.upper_of_log

assert_no_sorry KAWA.Yau.global_of_local
#print axioms KAWA.Yau.global_of_local

assert_no_sorry KAWA.Yau.nef_potential
#print axioms KAWA.Yau.nef_potential

assert_no_sorry KAWA.Yau.ratio_potential
#print axioms KAWA.Yau.ratio_potential

assert_no_sorry KAWA.Yau.curve_ratio_potential
#print axioms KAWA.Yau.curve_ratio_potential

assert_no_sorry KAWA.Yau.heat_pairing_of_pos
#print axioms KAWA.Yau.heat_pairing_of_pos

assert_no_sorry KAWA.Yau.heat_pairing
#print axioms KAWA.Yau.heat_pairing

assert_no_sorry KAWA.Yau.integrated_kernel
#print axioms KAWA.Yau.integrated_kernel

assert_no_sorry KAWA.Yau.path_limit
#print axioms KAWA.Yau.path_limit

assert_no_sorry KAWA.Yau.normalized_path_limit
#print axioms KAWA.Yau.normalized_path_limit

assert_no_sorry KAWA.Yau.direct_path_closure
#print axioms KAWA.Yau.direct_path_closure

assert_no_sorry KAWA.Yau.log_derivative
#print axioms KAWA.Yau.log_derivative

assert_no_sorry KAWA.Yau.normalized_trace_unique
#print axioms KAWA.Yau.normalized_trace_unique

assert_no_sorry KAWA.Yau.normalized_log_derivative_unique
#print axioms KAWA.Yau.normalized_log_derivative_unique

assert_no_sorry KAWA.Yau.smoothed_lower
#print axioms KAWA.Yau.smoothed_lower

assert_no_sorry KAWA.Yau.potential_l1_of_trace_lower
#print axioms KAWA.Yau.potential_l1_of_trace_lower

assert_no_sorry KAWA.Yau.potential_l1
#print axioms KAWA.Yau.potential_l1

assert_no_sorry KAWA.Yau.trace_to_matrix
#print axioms KAWA.Yau.trace_to_matrix

assert_no_sorry KAWA.Yau.inverse_trace_to_matrix
#print axioms KAWA.Yau.inverse_trace_to_matrix

assert_no_sorry KAWA.Yau.maximum_mass
#print axioms KAWA.Yau.maximum_mass

assert_no_sorry KAWA.Yau.prescribed_iff_normalized
#print axioms KAWA.Yau.prescribed_iff_normalized

assert_no_sorry KAWA.Yau.normalize_max
#print axioms KAWA.Yau.normalize_max

assert_no_sorry KAWA.Yau.osc_of_exp_mass
#print axioms KAWA.Yau.osc_of_exp_mass

assert_no_sorry KAWA.Yau.integral_contMDiff
#print axioms KAWA.Yau.integral_contMDiff

assert_no_sorry KAWA.Yau.kernel_pairing
#print axioms KAWA.Yau.kernel_pairing

assert_no_sorry KAWA.Yau.bounded_smooth
#print axioms KAWA.Yau.bounded_smooth

assert_no_sorry KAWA.Yau.ricci_path
#print axioms KAWA.Yau.ricci_path

assert_no_sorry KAWA.Yau.path_log_bound
#print axioms KAWA.Yau.path_log_bound

assert_no_sorry KAWA.Yau.path_trace
#print axioms KAWA.Yau.path_trace

assert_no_sorry KAWA.Yau.positive_near
#print axioms KAWA.Yau.positive_near

assert_no_sorry KAWA.Yau.equicontinuous_of_trace
#print axioms KAWA.Yau.equicontinuous_of_trace

assert_no_sorry KAWA.Yau.path_subsequence
#print axioms KAWA.Yau.path_subsequence

assert_no_sorry KAWA.Yau.smooth_approximation
#print axioms KAWA.Yau.smooth_approximation

assert_no_sorry KAWA.Yau.RepresentsCurrent.smooth_approximation
#print axioms KAWA.Yau.RepresentsCurrent.smooth_approximation

assert_no_sorry KAWA.Yau.path_scale
#print axioms KAWA.Yau.path_scale

assert_no_sorry KAWA.Yau.density_of_lower
#print axioms KAWA.Yau.density_of_lower

assert_no_sorry KAWA.Yau.approximate_from_densities
#print axioms KAWA.Yau.approximate_from_densities

assert_no_sorry KAWA.Yau.path_smooth_limit
#print axioms KAWA.Yau.path_smooth_limit

assert_no_sorry KAWA.Yau.path_upper_limit
#print axioms KAWA.Yau.path_upper_limit

assert_no_sorry KAWA.Yau.strict_max_limit
#print axioms KAWA.Yau.strict_max_limit

assert_no_sorry KAWA.Yau.solve_with_mass
#print axioms KAWA.Yau.solve_with_mass

assert_no_sorry KAWA.Yau.test_decomposition
#print axioms KAWA.Yau.test_decomposition

assert_no_sorry KAWA.Yau.weak_convergence
#print axioms KAWA.Yau.weak_convergence

assert_no_sorry KAWA.Yau.log_ratio
#print axioms KAWA.Yau.log_ratio

assert_no_sorry KAWA.Yau.elliptic_log_trace
#print axioms KAWA.Yau.elliptic_log_trace

assert_no_sorry KAWA.Yau.reverse_at_max
#print axioms KAWA.Yau.reverse_at_max

assert_no_sorry KAWA.Yau.trace_estimate
#print axioms KAWA.Yau.trace_estimate

assert_no_sorry KAWA.Yau.density_mass
#print axioms KAWA.Yau.density_mass

assert_no_sorry KAWA.Yau.mass_positive
#print axioms KAWA.Yau.mass_positive

assert_no_sorry KAWA.Yau.multiplier_eq
#print axioms KAWA.Yau.multiplier_eq

assert_no_sorry KAWA.Yau.metric_unique
#print axioms KAWA.Yau.metric_unique

assert_no_sorry KAWA.Yau.prescribed_unique
#print axioms KAWA.Yau.prescribed_unique

assert_no_sorry KAWA.Yau.integrated_balance
#print axioms KAWA.Yau.integrated_balance

assert_no_sorry KAWA.Yau.upper_representative
#print axioms KAWA.Yau.upper_representative

assert_no_sorry KAWA.Yau.weak_poisson_ereal
#print axioms KAWA.Yau.weak_poisson_ereal

assert_no_sorry KAWA.Yau.weak_poisson
#print axioms KAWA.Yau.weak_poisson

assert_no_sorry KAWA.Yau.weak_limit
#print axioms KAWA.Yau.weak_limit

assert_no_sorry KAWA.Elliptic.elliptic_inverse_bound
#print axioms KAWA.Elliptic.elliptic_inverse_bound

assert_no_sorry KAWA.Elliptic.solve_near
#print axioms KAWA.Elliptic.solve_near

assert_no_sorry KAWA.Elliptic.local_log_ball
#print axioms KAWA.Elliptic.local_log_ball

assert_no_sorry KAWA.Elliptic.local_log_solution
#print axioms KAWA.Elliptic.local_log_solution

assert_no_sorry KAWA.Elliptic.path_calabi
#print axioms KAWA.Elliptic.path_calabi

assert_no_sorry KAWA.Elliptic.path_metric_first
#print axioms KAWA.Elliptic.path_metric_first

assert_no_sorry KAWA.Elliptic.graph_path_compact
#print axioms KAWA.Elliptic.graph_path_compact

assert_no_sorry KAWA.Elliptic.path_subsequence_holder
#print axioms KAWA.Elliptic.path_subsequence_holder

assert_no_sorry KAWA.Elliptic.path_limit_holder
#print axioms KAWA.Elliptic.path_limit_holder

assert_no_sorry KAWA.Elliptic.smooth_autonomous
#print axioms KAWA.Elliptic.smooth_autonomous

assert_no_sorry KAWA.Elliptic.smooth_of_trace_constraint
#print axioms KAWA.Elliptic.smooth_of_trace_constraint

assert_no_sorry KAWA.Elliptic.smooth_real_equation
#print axioms KAWA.Elliptic.smooth_real_equation

assert_no_sorry KAWA.Elliptic.smooth_real_local
#print axioms KAWA.Elliptic.smooth_real_local

assert_no_sorry KAWA.Elliptic.log_equation_regular
#print axioms KAWA.Elliptic.log_equation_regular

assert_no_sorry KAWA.Elliptic.kahler_regular
#print axioms KAWA.Elliptic.kahler_regular

assert_no_sorry KAWA.Elliptic.local_log_smooth
#print axioms KAWA.Elliptic.local_log_smooth

assert_no_sorry KAWA.Elliptic.smooth_path
#print axioms KAWA.Elliptic.smooth_path

assert_no_sorry KAWA.Elliptic.path_limit_smooth
#print axioms KAWA.Elliptic.path_limit_smooth

assert_no_sorry KAWA.Elliptic.prescribed_volume
#print axioms KAWA.Elliptic.prescribed_volume

assert_no_sorry KAWA.Elliptic.normalized_volume
#print axioms KAWA.Elliptic.normalized_volume

assert_no_sorry KAWA.Elliptic.ratio_realization
#print axioms KAWA.Elliptic.ratio_realization

assert_no_sorry KAWA.Elliptic.ratio_potential
#print axioms KAWA.Elliptic.ratio_potential

assert_no_sorry KAWA.Elliptic.strict_trace_approximation
#print axioms KAWA.Elliptic.strict_trace_approximation

assert_no_sorry KAWA.Elliptic.ratio_approximation
#print axioms KAWA.Elliptic.ratio_approximation
assert_no_sorry KAWA.CT.perfect_of_positive_regularPart
assert_no_sorry KAWA.CT.integralNull_no_isolated
assert_no_sorry KAWA.CT.integralNull_preperfect
#print axioms KAWA.CT.perfect_of_positive_regularPart
#print axioms KAWA.CT.integralNull_no_isolated
#print axioms KAWA.CT.integralNull_preperfect
assert_no_sorry KAWA.CT.holomorphicPullClass_nef
assert_no_sorry KAWA.CT.holomorphicPull_nef
#print axioms KAWA.CT.holomorphicPullClass_nef
#print axioms KAWA.CT.holomorphicPull_nef
assert_no_sorry KAWA.CT.strict_on_resolution
#print axioms KAWA.CT.strict_on_resolution
assert_no_sorry KAWA.CT.image_poles_of_top_zero
#print axioms KAWA.CT.image_poles_of_top_zero
assert_no_sorry KAWA.CT.poles_of_regular_zero
#print axioms KAWA.CT.poles_of_regular_zero
assert_no_sorry KAWA.CT.integralNull_subset_poles
#print axioms KAWA.CT.integralNull_subset_poles
assert_no_sorry KAWA.CT.current_off_poles
#print axioms KAWA.CT.current_off_poles
assert_no_sorry KAWA.CT.null_poles_of_current
#print axioms KAWA.CT.null_poles_of_current
assert_no_sorry KAWA.CT.null_poles_of_log_current
#print axioms KAWA.CT.null_poles_of_log_current
assert_no_sorry KAWA.CT.cut_bound
#print axioms KAWA.CT.cut_bound
assert_no_sorry KAWA.CT.exists_convex_cut
assert_no_sorry KAWA.CT.convex_cut_tail
#print axioms KAWA.CT.exists_convex_cut
#print axioms KAWA.CT.convex_cut_tail
assert_no_sorry KAWA.CT.smooth_cut_potential
#print axioms KAWA.CT.smooth_cut_potential
assert_no_sorry KAWA.CT.levi_cut_sub
#print axioms KAWA.CT.levi_cut_sub
assert_no_sorry KAWA.CT.levi_cut
#print axioms KAWA.CT.levi_cut
assert_no_sorry KAWA.CT.uniform_patch_integral
#print axioms KAWA.CT.uniform_patch_integral
assert_no_sorry KAWA.CT.positive_of_patch
#print axioms KAWA.CT.positive_of_patch
assert_no_sorry KAWA.CT.strict_superlevel
#print axioms KAWA.CT.strict_superlevel
assert_no_sorry KAWA.CT.volume_of_minorant
#print axioms KAWA.CT.volume_of_minorant
assert_no_sorry KAWA.CT.levi_blend
assert_no_sorry KAWA.CT.levi_shift
#print axioms KAWA.CT.levi_blend
#print axioms KAWA.CT.levi_shift
assert_no_sorry KAWA.CT.compact_regular_barrier
#print axioms KAWA.CT.compact_regular_barrier
assert_no_sorry KAWA.CT.kahler_of_pointwise_currents
#print axioms KAWA.CT.kahler_of_pointwise_currents
assert_no_sorry KAWA.CT.finite_log_barrier
#print axioms KAWA.CT.finite_log_barrier
assert_no_sorry KAWA.CT.exists_smooth_pair
#print axioms KAWA.CT.exists_smooth_pair
assert_no_sorry KAWA.CT.regularBound_of_model
#print axioms KAWA.CT.regularBound_of_model
assert_no_sorry KAWA.CT.RegularBound.smooth
#print axioms KAWA.CT.RegularBound.smooth
assert_no_sorry KAWA.CT.RegularBound.pair
#print axioms KAWA.CT.RegularBound.pair
assert_no_sorry KAWA.CT.RegularBound.finite_inter
#print axioms KAWA.CT.RegularBound.finite_inter
assert_no_sorry KAWA.CT.RegularBound
#print axioms KAWA.CT.RegularBound
assert_no_sorry KAWA.CT.pair_jet
#print axioms KAWA.CT.pair_jet
assert_no_sorry KAWA.CT.ChartLower
#print axioms KAWA.CT.ChartLower
