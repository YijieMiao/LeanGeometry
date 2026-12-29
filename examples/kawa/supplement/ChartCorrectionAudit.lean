module

import all ChartCorrection
import all ChartCorrectionClient
import Mathlib.Util.AssertNoSorry

assert_no_sorry KAWA.correct_source
assert_no_sorry KAWA.combine_patches
assert_no_sorry KAWA.SmoothMetricFamily.exists_heat_equiv_of_cutoffs

#print axioms KAWA.correct_source
#print axioms KAWA.combine_patches
#print axioms KAWA.SmoothMetricFamily.exists_heat_equiv_of_cutoffs
