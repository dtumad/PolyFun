/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler.Stateful.TestPullback

/-!
# Repeated tests and weighted residuals

The inner translation uses the same test twice and adds three. The outer translation
takes five copies and adds one. An input score of two gives one plus five times seven.
-/

public section

namespace PFunctor.TestPullbackTest

open WeightedPullback

/-- Use the same test twice with residual three. -/
@[expose] noncomputable def twice : WeightedPullback ℕ Unit Unit := pair id id (fun _ => 3)

/-- Scale a demand by five and add one. -/
@[expose] noncomputable def five : WeightedPullback ℕ Unit Unit :=
  ⟨fun _ => Finsupp.single () 5, fun _ => 1⟩

example : (five.comp twice).bound (fun _ => 2) () = 36 := by
  rw [bound_comp]
  simp [five, twice, bound, pair, Finsupp.linearCombination_single]

example : (five.comp twice).residual () = 16 := by
  simp [WeightedPullback.comp, five, twice, bound, pair, Finsupp.linearCombination_single]

end PFunctor.TestPullbackTest
