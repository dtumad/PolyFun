/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.PFunctor.Free.DecisionTree.LowerBound
import Mathlib.Algebra.BigOperators.Fin

/-!
# Query lower bounds on a concrete program

`parity₂` asks both bits and returns their exclusive or. It computes the parity of two bits within
total roll bound `2`, and the parity lower bound rules out bound `1`.

A second function forces a full scan on a passing input. A third tree repeats a query,
so the set of visited coordinates, the number of visits and the structural depth differ.
-/

@[expose] public section

namespace PolyFunFrontierTest.LowerBound

open PFunctor Cslib Cslib.DecisionTree

/-- Ask both bits and return their exclusive or. -/
def parity₂ : (monomial (Fin 2) Bool).FreeM Bool :=
  (FreeM.lift (P := monomial (Fin 2) Bool) 0).bind fun a =>
    (FreeM.lift (P := monomial (Fin 2) Bool) 1).bind fun b => pure (xor a b)

theorem parity₂_computes (x : Fin 2 → Bool) :
    parity₂.foldFreeM id (fun i k => k (x i)) = parity 2 x := by
  revert x
  decide

example : parity₂.IsTotalRollBound 2 := by
  simp only [parity₂, FreeM.isTotalRollBound_lift_bind_iff, FreeM.isTotalRollBound_pure]
  decide

example : ¬ parity₂.IsTotalRollBound 1 := fun h => by
  have := le_of_isTotalRollBound_parity parity₂_computes h
  omega

/-- Three inputs pass this test. No single input is sensitive to all three bits. -/
def accepts (x : Fin 3 → Bool) := x 0 && (x 1 || x 2)

example (w : Fin 3 → ℕ) (d : ℕ) :
    (∃ t : DecisionTree (Fin 3) Bool, t.Computes accepts ∧
      ∀ x, accepts x = true → t.weightedCost w x ≤ d) ↔ w 0 + w 1 + w 2 ≤ d := by
  have h : Odd (Nat.card {x // accepts x = true}) := by
    rw [Nat.card_eq_fintype_card, Nat.odd_iff]
    decide
  simpa [Fin.sum_univ_succ, add_assoc] using
    exists_weightedCost_le_iff_of_odd_card (f := accepts) (· = true) h w d

/-- Only contradictory answers to the first two queries can reach the final node. -/
def repeated : DecisionTree (Fin 2) Bool :=
  .node 0 (.node 0 (.leaf false) (.node 1 (.leaf true) (.leaf false))) (.leaf true)

example (w : Fin 2 → ℕ) :
    FreeM.Path.charge w repeated.toFreeM (FreeM.Path.ofHandler (fun _ => false) repeated.toFreeM) =
      w 0 + w 0 := by
  rw [← weightedCost_eq_charge]
  simp [repeated]

example : repeated.queries (fun _ => false) = {0} ∧
    repeated.weightedCost ![3, 5] (fun _ => false) = 6 ∧ repeated.weightedDepth ![3, 5] = 11 := by
  decide

end PolyFunFrontierTest.LowerBound
