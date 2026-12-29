import LeanGeometry
import LeanGeometry.KahlerRicciFlow
import KAWASection35
import KAWASection4
import KAWANull
import KAWARegular
import KAWAMass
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
