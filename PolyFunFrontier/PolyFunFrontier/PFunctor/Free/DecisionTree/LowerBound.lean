/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.DecisionTree.Cost
-- frontier: CslibFrontier.Computability.DecisionTree.Parity

public import CslibFrontier.Computability.DecisionTree.Cost
public import PolyFunFrontier.PFunctor.Free.DecisionTree
public import PolyFun.PFunctor.Free.Path.Charge
import PolyFun.PFunctor.Free.Path.Observation
public import PolyFun.PFunctor.Free.Path.Parity

/-!
# Query lower bounds for free programs

A free program over the Boolean query interface `monomial ι Bool` *computes* `f` when, answering
each query `i` from an input `x`, it returns `f x`. Its total roll bound `d`
(`PFunctor.FreeM.IsTotalRollBound`) bounds the number of queries it makes on every input. This file
transfers cslib-frontier's decision-tree lower bounds to such programs, through
`Cslib.DecisionTree.equivFreeM`.

- Every program computing `f` with total roll bound `d` has `complexity f ≤ d`, and some program
  attains `complexity f` (`Cslib.DecisionTree.complexity_le_of_isTotalRollBound`,
  `Cslib.DecisionTree.exists_isTotalRollBound_complexity`).
- **Parity needs every bit.** A program computing the parity of `n` bits has no total roll bound
  below `n`, and querying every bit once achieves `n`
  (`Cslib.DecisionTree.le_of_isTotalRollBound_parity`,
  `Cslib.DecisionTree.exists_isTotalRollBound_parity`).
- **Sensitivity.** If flipping each bit of `S` changes `f` at one input, every program computing `f`
  needs `#S` queries (`Cslib.DecisionTree.card_le_of_isTotalRollBound`). For parity under a partial
  assignment, the free bits must all be queried
  (`Cslib.DecisionTree.card_free_le_of_isTotalRollBound_parity_fill`).

These arguments are cslib-frontier's adversary arguments for decision trees
(`Cslib.DecisionTree.complexity_parity`,
`Cslib.DecisionTree.card_le_complexity_of_forall_update_ne`).

For the converse transfer, PolyFun's path records each visit to a coordinate. The set of
queried coordinates forgets repeats. The weighted cost on an input charges every visit.
If an odd number of inputs pass an output test, one passing input visits every variable.
Querying the variables once each attains the resulting weighted bound.

## Main results

* `Cslib.DecisionTree.complexity_le_of_isTotalRollBound`
* `Cslib.DecisionTree.exists_isTotalRollBound_complexity`
* `Cslib.DecisionTree.card_le_of_isTotalRollBound`
* `Cslib.DecisionTree.le_of_isTotalRollBound_parity`
* `Cslib.DecisionTree.exists_isTotalRollBound_parity`
* `Cslib.DecisionTree.card_free_le_of_isTotalRollBound_parity_fill`
* `Cslib.DecisionTree.queries_eq_positions`
* `Cslib.DecisionTree.weightedCost_eq_charge`
* `Cslib.DecisionTree.exists_queries_eq_univ_of_odd_card`
* `Cslib.DecisionTree.exists_weightedCost_le_iff_of_odd_card`
-/

@[expose] public section

universe u v

namespace Cslib.DecisionTree

open PFunctor Finset BitString

variable {ι : Type u} {β : Type v}

/-- A free program over finitely many Boolean coordinates that computes `f` within total roll
bound `d` shows that the decision tree complexity of `f` is at most `d`. -/
theorem complexity_le_of_isTotalRollBound [Finite ι] {f : (ι → Bool) → β}
    {p : (monomial ι Bool).FreeM β}
    (hp : ∀ x, p.foldFreeM id (fun i k => k (x i)) = f x) {d : ℕ}
    (hd : p.IsTotalRollBound d) : complexity f ≤ d :=
  (complexity_le_depth (t := ofFreeM p) fun x => (eval_ofFreeM p x).trans (hp x)).trans
    ((depth_ofFreeM_le_iff p d).2 hd)

/-- Over finitely many variables, some free program computes `f` within total roll bound
`complexity f`. -/
theorem exists_isTotalRollBound_complexity [Finite ι] (f : (ι → Bool) → β) :
    ∃ p : (monomial ι Bool).FreeM β,
      (∀ x, p.foldFreeM id (fun i k => k (x i)) = f x) ∧ p.IsTotalRollBound (complexity f) := by
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
  exact ⟨t.toFreeM, fun x => (eval_toFreeM t x).trans (ht x),
    (depth_le_iff_isTotalRollBound t _).1 hd.le⟩

/-- **Sensitivity lower bound.** If flipping each bit of `S` changes `f` at the input `x`, every
free program computing `f` has total roll bound at least `#S`. -/
theorem card_le_of_isTotalRollBound [Finite ι] [DecidableEq ι] {f : (ι → Bool) → β}
    {x : ι → Bool} {S : Finset ι} (hS : ∀ i ∈ S, f (Function.update x i (!x i)) ≠ f x)
    {p : (monomial ι Bool).FreeM β} (hp : ∀ y, p.foldFreeM id (fun i k => k (y i)) = f y)
    {d : ℕ} (hd : p.IsTotalRollBound d) : #S ≤ d :=
  (card_le_complexity_of_forall_update_ne hS).trans (complexity_le_of_isTotalRollBound hp hd)

variable {n : ℕ}

/-- **Parity needs every bit.** A free program that computes the parity of `n` bits has no total
roll bound below `n`. -/
theorem le_of_isTotalRollBound_parity {p : (monomial (Fin n) Bool).FreeM Bool}
    (hp : ∀ x, p.foldFreeM id (fun i k => k (x i)) = parity n x) {d : ℕ}
    (hd : p.IsTotalRollBound d) : n ≤ d := by
  simpa only [complexity_parity] using complexity_le_of_isTotalRollBound hp hd

/-- The parity bound is attained: some free program computes the parity of `n` bits within total
roll bound `n`. -/
theorem exists_isTotalRollBound_parity :
    ∃ p : (monomial (Fin n) Bool).FreeM Bool,
      (∀ x, p.foldFreeM id (fun i k => k (x i)) = parity n x) ∧ p.IsTotalRollBound n := by
  simpa only [complexity_parity] using exists_isTotalRollBound_complexity (parity n)

/-- **Restricted parity.** Under a partial assignment `ρ`, a free program that computes parity of
the filled input queries every free bit: its total roll bound is at least `#ρ.free`. -/
theorem card_free_le_of_isTotalRollBound_parity_fill (ρ : PartialAssignment (Fin n))
    {p : (monomial (Fin n) Bool).FreeM Bool}
    (hp : ∀ x, p.foldFreeM id (fun i k => k (x i)) = parity n (ρ.fill x)) {d : ℕ}
    (hd : p.IsTotalRollBound d) : #ρ.free ≤ d :=
  (card_free_le_complexity_parity_fill ρ).trans (complexity_le_of_isTotalRollBound hp hd)

/-! ## Cost on one input -/

open FreeM

/-- The set of queries forgets the order and repetitions of the visited positions. -/
theorem queries_eq_positions [DecidableEq ι] (t : DecisionTree ι β) (x : ι → Bool) :
    t.queries x = (Path.positions t.toFreeM (Path.ofHandler x t.toFreeM)).toFinset := by
  induction t with
  | leaf => rfl
  | node i l r hl hr =>
    rw [queries_node]
    change _ = (i :: Path.positions (cond (x i) r.toFreeM l.toFreeM)
      (Path.ofHandler x (cond (x i) r.toFreeM l.toFreeM))).toFinset
    rw [List.toFinset_cons]
    cases x i <;> simp only [Bool.cond_false, Bool.cond_true, hl, hr]

/-- Both counts charge every visit, including a repeated query. -/
theorem weightedCost_eq_charge (t : DecisionTree ι β) (w : ι → ℕ) (x : ι → Bool) :
    t.weightedCost w x = Path.charge w t.toFreeM (Path.ofHandler x t.toFreeM) := by
  induction t with
  | leaf => rfl
  | node i l r hl hr =>
    rw [weightedCost_node, Nat.add_comm]
    change _ = w i + Path.charge w (cond (x i) r.toFreeM l.toFreeM)
      (Path.ofHandler x (cond (x i) r.toFreeM l.toFreeM))
    cases x i <;> simp only [Bool.cond_false, Bool.cond_true, hl, hr]

/-- If an odd number of inputs pass an output test, some passing input visits all
variables. That same input witnesses the lower bound for every choice of prices. -/
theorem exists_queries_eq_univ_of_odd_card [Fintype ι] [DecidableEq ι]
    (t : DecisionTree ι β) (accept : β → Prop)
    (odd : Odd (Nat.card {x // accept (t.eval x)})) :
    ∃ x, accept (t.eval x) ∧ t.queries x = Finset.univ ∧
      ∀ w : ι → ℕ, ∑ i, w i ≤ t.weightedCost w x := by
  have stable (x y : ι → Bool) (same : Path.ofHandler y t.toFreeM = Path.ofHandler x t.toFreeM)
      (ok : accept (t.eval x)) : accept (t.eval y) := by
    have agree := (Path.ofHandler_eq_iff_agree_positions x y t.toFreeM).mp same
    rw [t.eval_eq_of_forall_mem_queries (x := x) (y := y) ?_]
    · exact ok
    intro i hi
    rw [queries_eq_positions, List.mem_toFinset] at hi
    exact agree i hi
  obtain ⟨x, hx, all⟩ := Path.exists_forall_mem_positions_of_odd_card
    (P := monomial ι Bool) (I := ι) id (fun x => x) t.toFreeM
    (fun x => accept (t.eval x)) (fun _ _ _ agree => agree) stable odd
  refine ⟨x, hx, ?_, fun w => ?_⟩
  · rw [queries_eq_positions, eq_univ_iff_forall]
    exact fun i => List.mem_toFinset.mpr (all i)
  · rw [weightedCost_eq_charge]
    refine Path.sum_le_charge_of_subset_positions (P := monomial ι Bool) w Finset.univ ?_
    exact fun i _ => all i

/-- Querying the coordinates in a list pays their total price, including repeats. -/
theorem weightedDepth_queryAll [DecidableEq ι] (f : (ι → Bool) → β)
    (l : List ι) (a : ι → Bool) (w : ι → ℕ) :
    (queryAll f l a).weightedDepth w = (l.map w).sum := by
  unfold queryAll
  induction l generalizing a with
  | nil => simp [graft]
  | cons i l ih =>
    rw [graft_cons, weightedDepth_node, ih, ih, max_self, List.map_cons, List.sum_cons,
      Nat.add_comm]

/-- The least budget on passing inputs is the sum of the weights. Correctness of
the tree is required on all inputs. The upper bound holds even on structural paths. -/
theorem exists_weightedCost_le_iff_of_odd_card [Fintype ι] {f : (ι → Bool) → β}
    (accept : β → Prop) (odd : Odd (Nat.card {x // accept (f x)})) (w : ι → ℕ) (d : ℕ) :
    (∃ t : DecisionTree ι β, t.Computes f ∧ ∀ x, accept (f x) → t.weightedCost w x ≤ d) ↔
      ∑ i, w i ≤ d := by
  classical
  constructor
  · rintro ⟨t, ht, bound⟩
    obtain rfl := computes_iff.mp ht
    obtain ⟨x, hx, _, lower⟩ := t.exists_queries_eq_univ_of_odd_card accept odd
    exact (lower w).trans (bound x hx)
  · intro h
    let t := queryAll f Finset.univ.toList (fun _ => false)
    refine ⟨t, fun x => by simp [t, eval_queryAll], fun x _ => ?_⟩
    apply (t.weightedCost_le_weightedDepth w x).trans
    dsimp only [t]
    rwa [weightedDepth_queryAll, Finset.sum_map_toList]

end Cslib.DecisionTree
