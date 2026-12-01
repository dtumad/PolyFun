/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import ToCslib.MeasureTheory.Measure.TotalVariation.Variation

/-!
# Canaries for the statistical distance

`Measure.statEDist` is one on two distinct points, where Mathlib's variation distance `etvDist`
is two. On subprobability measures the two are not a constant multiple of each other: the zero
measure and a point mass are at statistical distance one and at variation distance one.
Deterministic post-processing cannot increase the statistical distance, and forgetting the
point that separates two measures brings it to zero.
-/

public section

open MeasureTheory Measure
open scoped ENNReal

namespace PolyFunTest.ToCslib.TotalVariation

example : (dirac true).statEDist (dirac false) = 1 :=
  statEDist_dirac_dirac_of_ne (by decide)

example : etvDist (dirac true) (dirac false) = 2 := by
  rw [etvDist_eq_two_mul_statEDist, statEDist_dirac_dirac_of_ne (by decide), mul_one]

example : (0 : Measure Bool).statEDist (dirac true) = 1 := by
  have h := two_mul_statEDist_eq_etvDist_add_absDiff (0 : Measure Bool) (dirac true)
  rw [etvDist_zero_left] at h
  norm_num [ENNReal.absDiff] at h
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 (h.trans (mul_one 2).symm)

example : etvDist (0 : Measure Bool) (dirac true) = 1 := by
  rw [etvDist_zero_left, measure_univ]

example (μ ν : Measure Bool) (f : Bool → Bool) :
    (μ.map f).statEDist (ν.map f) ≤ μ.statEDist ν :=
  statEDist_map_le μ ν f (measurable_of_finite f)

example : ((dirac true).map (fun _ : Bool => ())).statEDist
    ((dirac false).map (fun _ : Bool => ())) = 0 := by
  rw [statEDist_eq_zero_iff]
  simp

end PolyFunTest.ToCslib.TotalVariation
