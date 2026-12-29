import LeanGeometry
import LeanGeometry.KahlerRicciFlow
import KAWASection35
import KAWASection4
import KAWANull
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
