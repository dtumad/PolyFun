/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Dynamical.DynComputation.Bounded
public import PolyFun.PFunctor.Free.Path.Execution

/-!
# Bounded runs with fixed answers

For a fixed answer function, a bounded run retains the first `k` events of the selected path.
It returns the selected result as soon as that path fits in the fuel, even if another branch
still has unanswered queries. The same equations hold for any machine implementing the program.
-/

public section

universe uA uB uα uβ u

namespace PFunctor

variable {P : PFunctor.{uA, uB}} {β : Type uβ}

namespace FreeM

/-- A return costs no fuel. A cutoff occurs exactly when the selected path exceeds the fuel. -/
theorem output_ofHandler_truncate_toResumption (choose : (a : P.A) → P.B a)
    (program : FreeM P β) (k : ℕ) :
    output _ (Path.ofHandler choose (Resumption.truncate k program.toResumption)) =
      if Path.length program (Path.ofHandler choose program) ≤ k then
        some (output program (Path.ofHandler choose program)) else none := by
  induction program using FreeM.rec generalizing k with
  | pure value =>
    change _ = if 0 ≤ k then some value else none
    rw [ite_eq_left (Nat.zero_le k)]
    cases k <;> rfl
  | liftBind a next ih =>
    rw [Path.ofHandler_liftBind, Path.length_liftBind]
    cases k with
    | zero =>
      rw [ite_eq_right (Nat.not_succ_le_zero _)]
      rfl
    | succ k =>
      simp only [Nat.succ_le_succ_iff]
      exact ih (choose a) k

/-- At every fuel, including a cutoff, truncation keeps the selected trace up to that fuel. -/
theorem Path.trace_ofHandler_truncate_toResumption (choose : (a : P.A) → P.B a)
    (program : FreeM P β) (k : ℕ) :
    (Path.trace _ (Path.ofHandler choose (Resumption.truncate k program.toResumption))).toList =
      (Path.trace program (Path.ofHandler choose program)).toList.take k := by
  induction program using FreeM.rec generalizing k with
  | pure value => cases k <;> rfl
  | liftBind a next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      exact congrArg (List.cons (⟨a, choose a⟩ : P.Idx)) (ih (choose a) k)

end FreeM

namespace DynSystem.DynComputation

open FreeM

variable {α : Type uα} {M : DynComputation.{u} P α β} {program : α → FreeM P β}

/-- An implementation returns the selected result exactly when the selected path fits. -/
theorem Implements.output_ofHandler_run (h : M.Implements program)
    (choose : (a : P.A) → P.B a) (k : ℕ) (input : α) :
    output _ (Path.ofHandler choose (M.run k input)) =
      if Path.length _ (Path.ofHandler choose (program input)) ≤ k then
        some (output _ (Path.ofHandler choose (program input))) else none := by
  rw [M.run_eq_truncate, h input]
  exact output_ofHandler_truncate_toResumption choose (program input) k

/-- A bounded implementation run records the selected program's trace prefix, including repeats. -/
theorem Implements.trace_ofHandler_run (h : M.Implements program)
    (choose : (a : P.A) → P.B a) (k : ℕ) (input : α) :
    (Path.trace _ (Path.ofHandler choose (M.run k input))).toList =
      (Path.trace _ (Path.ofHandler choose (program input))).toList.take k := by
  rw [M.run_eq_truncate, h input]
  exact Path.trace_ofHandler_truncate_toResumption choose (program input) k

end DynSystem.DynComputation
end PFunctor
