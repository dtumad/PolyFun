/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cursor.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Two specifications that differ on a set of operations

Two specifications `Φ₀` and `Φ₁` that agree off a set `charged` of operations read a program
differently only at the calls of those operations. This file compares the two readings one call
at a time.

Cut the program before call `k` of the operations in `charged`
(`PFunctor.FreeM.Cursor.atCallOf`), read the run up to the cut by `Φ₀` and the run after the call
by `Φ₁`. Reading the call itself by `Φ₁` gives the program in which the first `k` calls are read by
`Φ₀` and the others by `Φ₁`. Reading the call by `Φ₀` gives the same with `k + 1` calls. So the cut
programs interpolate between the two readings, and no counter in a state is needed to describe
them.

## Main definitions

* `PFunctor.FreeM.Cursor.atCallOf`: the rule that stops before call `n` of a set of operations.
* `PFunctor.FreeM.wpFoldHead`: the value of a program whose first request is read by one
  specification and whose later requests are read by another.

## Main statements

* `PFunctor.FreeM.wpFold_add_sum_wpFold_takeUntil_atCallOf`: for a program that calls the
  operations in `charged` at most `q` times, the two readings differ by a sum over `k < q` of the
  two readings of call `k`.
-/

public section

universe uA uB v w

namespace PFunctor

variable {P : PFunctor.{uA, uB}} {α : Type v} {l : Type w}

/-- An additive specification distributes over a term plus a finite sum. -/
theorem OpSpec.Additive.apply_add_sum [AddCommMonoid l] {Φ : OpSpec P l} (hΦ : Φ.Additive)
    {ι : Type*} (a : P.A) (s : Finset ι) (g : ι → P.B a → l) (f : P.B a → l) :
    Φ a (fun b => f b + ∑ i ∈ s, g i b) = Φ a f + ∑ i ∈ s, Φ a (g i) := by
  induction s using Finset.cons_induction generalizing f with
  | empty => simp only [Finset.sum_empty, add_zero]
  | cons i s hi ih =>
    simp only [Finset.sum_cons, ← add_assoc]
    rw [ih fun b => f b + g i b, hΦ a]

/-! ## Counting the calls of a set of operations in a trace -/

namespace TraceList

variable (charged : P.A → Prop) [DecidablePred charged]

/-- Number of events of an erased execution trace at the operations in `charged`. -/
@[expose] def occurrencesOf (events : TraceList P) : ℕ :=
  events.toList.countP fun (event : P.Idx) => decide (charged event.1)

@[simp]
theorem occurrencesOf_one : occurrencesOf charged (1 : TraceList P) = 0 :=
  rfl

/-- Counting after prepending an event tests only its operation. -/
theorem occurrencesOf_of_mul (event : P.Idx) (tail : TraceList P) :
    occurrencesOf charged (FreeMonoid.of event * tail) =
      occurrencesOf charged tail + if charged event.1 then 1 else 0 := by
  simp only [occurrencesOf, FreeMonoid.toList_of_mul, List.countP_cons, decide_eq_true_eq]

/-- Prepending an answer to an operation in `charged` adds one occurrence. -/
theorem occurrencesOf_cons_of_pos {a : P.A} (h : charged a) (answer : P.B a)
    (tail : TraceList P) :
    occurrencesOf charged (FreeMonoid.of (α := P.Idx) ⟨a, answer⟩ * tail) =
      occurrencesOf charged tail + 1 :=
  (occurrencesOf_of_mul charged ⟨a, answer⟩ tail).trans (congrArg (_ + ·) (ite_eq_left h))

/-- An answer to an operation outside `charged` does not contribute to the count. -/
theorem occurrencesOf_cons_of_neg {a : P.A} (h : ¬ charged a) (answer : P.B a)
    (tail : TraceList P) :
    occurrencesOf charged (FreeMonoid.of (α := P.Idx) ⟨a, answer⟩ * tail) =
      occurrencesOf charged tail :=
  (occurrencesOf_of_mul charged ⟨a, answer⟩ tail).trans (congrArg (_ + ·) (ite_eq_right h))

end TraceList

namespace FreeM

/-! ## The rule that stops before a call of a set of operations -/

namespace Cursor

variable (charged : P.A → Prop) [DecidablePred charged]

/-- The rule that stops before call `n` of the operations in `charged`: the residual program
starts with an operation in `charged`, and the prefix holds `n` calls of such operations. -/
@[expose] def atCallOf (n : ℕ) {program : FreeM P α} (cursor : Cursor program) : Bool :=
  (head? cursor.residual).any (fun a => decide (charged a)) &&
    decide (TraceList.occurrencesOf charged cursor.trace = n)

theorem atCallOf_root_pure (n : ℕ) (x : α) :
    atCallOf charged n (Cursor.root (pure x : FreeM P α)) = false :=
  rfl

theorem atCallOf_root_zero {a : P.A} (h : charged a) (next : P.B a → FreeM P α) :
    atCallOf charged 0 (Cursor.root (FreeM.liftBind a next)) = true := by
  change (decide (charged a) && decide (0 = 0)) = true
  simp [h]

theorem atCallOf_root_succ (n : ℕ) (a : P.A) (next : P.B a → FreeM P α) :
    atCallOf charged (n + 1) (Cursor.root (FreeM.liftBind a next)) = false := by
  change (decide (charged a) && decide (0 = n + 1)) = false
  simp

theorem atCallOf_root_of_not {a : P.A} (h : ¬ charged a) (n : ℕ) (next : P.B a → FreeM P α) :
    atCallOf charged n (Cursor.root (FreeM.liftBind a next)) = false := by
  change (decide (charged a) && decide (0 = n)) = false
  simp [h]

/-- Below an answer to an operation in `charged`, call `n + 1` of the node is call `n` of the
subtree. -/
theorem atCallOf_down_succ {a : P.A} (h : charged a) {next : P.B a → FreeM P α} (n : ℕ)
    (answer : P.B a) (cursor : Cursor (next answer)) :
    atCallOf charged (n + 1) (Cursor.down answer cursor) = atCallOf charged n cursor := by
  change ((head? cursor.residual).any (fun a => decide (charged a)) &&
    decide (TraceList.occurrencesOf charged
      (FreeMonoid.of (α := P.Idx) ⟨a, answer⟩ * cursor.trace) = n + 1)) = _
  rw [TraceList.occurrencesOf_cons_of_pos charged h]
  exact congrArg (_ && ·) (decide_eq_decide.2 Nat.succ_inj)

/-- Below an answer to an operation outside `charged`, the calls keep their indices. -/
theorem atCallOf_down_of_not {a : P.A} (h : ¬ charged a) {next : P.B a → FreeM P α} (n : ℕ)
    (answer : P.B a) (cursor : Cursor (next answer)) :
    atCallOf charged n (Cursor.down answer cursor) = atCallOf charged n cursor := by
  change ((head? cursor.residual).any (fun a => decide (charged a)) &&
    decide (TraceList.occurrencesOf charged
      (FreeMonoid.of (α := P.Idx) ⟨a, answer⟩ * cursor.trace) = n)) = _
  rw [TraceList.occurrencesOf_cons_of_neg charged h]
  rfl

end Cursor

/-! ## The value of a program whose first request is read apart -/

/-- The value of a program whose first request is read by `Ψ` and whose later requests are read
by `Φ`. -/
@[expose] def wpFoldHead (Ψ Φ : OpSpec P l) : FreeM P α → (α → l) → l
  | .pure x, post => post x
  | .liftBind a next, post => Ψ a fun b => wpFold Φ (next b) post

@[simp]
theorem wpFoldHead_pure (Ψ Φ : OpSpec P l) (x : α) (post : α → l) :
    wpFoldHead Ψ Φ (pure x : FreeM P α) post = post x :=
  rfl

theorem wpFoldHead_liftBind (Ψ Φ : OpSpec P l) (a : P.A) (next : P.B a → FreeM P α)
    (post : α → l) :
    wpFoldHead Ψ Φ (FreeM.liftBind a next) post = Ψ a fun b => wpFold Φ (next b) post :=
  rfl

/-- Reading the first request by the specification that reads the rest is the fold. -/
theorem wpFoldHead_self (Φ : OpSpec P l) : (x : FreeM P α) → (post : α → l) →
    wpFoldHead Φ Φ x post = wpFold Φ x post
  | .pure _, _ => rfl
  | .liftBind _ _, _ => rfl

/-- The fold over a run that does not stop at its first request reads that request and goes on
below each answer. -/
theorem wpFold_takeUntil_liftBind_of_not_stop (Φ : OpSpec P l) {a : P.A}
    {next : P.B a → FreeM P α} {stop : Cursor (FreeM.liftBind a next) → Bool}
    (h : stop (Cursor.root (FreeM.liftBind a next)) = false)
    (post : Cursor (FreeM.liftBind a next) → l) :
    wpFold Φ (takeUntil (FreeM.liftBind a next) stop) post =
      Φ a fun b => wpFold Φ (takeUntil (next b) fun cursor => stop (Cursor.down b cursor))
        fun cursor => post (Cursor.down b cursor) := by
  rw [takeUntil_liftBind_of_not_stop h, wpFold_liftBind]
  exact congrArg (Φ a) (funext fun b => wpFold_map' Φ _ _ _)

/-! ## The sum over the calls of a set of operations -/

/-- Two specifications that agree off the operations in `charged` differ by a sum over the calls
of those operations. Summand `k` cuts the program before call `k`, reads the run up to the cut by
`Φ₀` and the run after the call by `Φ₁`. On the left the call is read by `Φ₀`, and on the right
by `Φ₁`. -/
theorem wpFold_add_sum_wpFold_takeUntil_atCallOf [AddCommMonoid l] {Φ₀ : OpSpec P l}
    (hΦ₀ : Φ₀.Additive) (Φ₁ : OpSpec P l) (charged : P.A → Prop) [DecidablePred charged]
    (hagree : ∀ a, ¬ charged a → Φ₁ a = Φ₀ a) (post : α → l) (x : FreeM P α) (q : ℕ)
    (h : IsRollBound x q (fun a budget => ¬ charged a ∨ 0 < budget)
      fun a budget => if charged a then budget - 1 else budget) :
    wpFold Φ₁ x post + ∑ k ∈ Finset.range q,
        wpFold Φ₀ (takeUntil x (Cursor.atCallOf charged k)) (fun cursor =>
          wpFoldHead Φ₀ Φ₁ cursor.residual post) =
      wpFold Φ₀ x post + ∑ k ∈ Finset.range q,
        wpFold Φ₀ (takeUntil x (Cursor.atCallOf charged k)) (fun cursor =>
          wpFoldHead Φ₁ Φ₁ cursor.residual post) := by
  induction x using FreeM.rec generalizing q with
  | pure r => rfl
  | liftBind a next ih =>
    rw [isRollBound_liftBind_iff] at h
    -- the two readings below the first request, summed over the cuts
    have key : ∀ q' : ℕ, (∀ b, IsRollBound (next b) q' (fun a budget => ¬ charged a ∨ 0 < budget)
          fun a budget => if charged a then budget - 1 else budget) →
        Φ₀ a (fun b => wpFold Φ₁ (next b) post) + ∑ k ∈ Finset.range q',
            Φ₀ a (fun b => wpFold Φ₀ (takeUntil (next b) (Cursor.atCallOf charged k))
              fun cursor => wpFoldHead Φ₀ Φ₁ cursor.residual post) =
          Φ₀ a (fun b => wpFold Φ₀ (next b) post) + ∑ k ∈ Finset.range q',
            Φ₀ a (fun b => wpFold Φ₀ (takeUntil (next b) (Cursor.atCallOf charged k))
              fun cursor => wpFoldHead Φ₁ Φ₁ cursor.residual post) := fun q' hq' => by
      rw [← hΦ₀.apply_add_sum, ← hΦ₀.apply_add_sum]
      exact congrArg (Φ₀ a) (funext fun b => ih b q' (hq' b))
    by_cases hc : charged a
    · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 :=
        Nat.exists_eq_succ_of_ne_zero (h.1.resolve_left (not_not_intro hc)).ne'
      have hcut : ∀ (Ψ : OpSpec P l) (k : ℕ),
          wpFold Φ₀ (takeUntil (FreeM.liftBind a next) (Cursor.atCallOf charged (k + 1)))
              (fun cursor => wpFoldHead Ψ Φ₁ cursor.residual post) =
            Φ₀ a fun b => wpFold Φ₀ (takeUntil (next b) (Cursor.atCallOf charged k))
              fun cursor => wpFoldHead Ψ Φ₁ cursor.residual post := fun Ψ k => by
        rw [wpFold_takeUntil_liftBind_of_not_stop Φ₀ (Cursor.atCallOf_root_succ charged k a next)]
        simp only [Cursor.atCallOf_down_succ charged hc, Cursor.residual_down]
      have hzero : ∀ Ψ : OpSpec P l,
          wpFold Φ₀ (takeUntil (FreeM.liftBind a next) (Cursor.atCallOf charged 0))
              (fun cursor => wpFoldHead Ψ Φ₁ cursor.residual post) =
            Ψ a fun b => wpFold Φ₁ (next b) post := fun Ψ => by
        rw [takeUntil_liftBind_of_stop (Cursor.atCallOf_root_zero charged hc next)]
        rfl
      rw [Finset.sum_range_succ', Finset.sum_range_succ', hzero, hzero]
      simp only [hcut, wpFold_liftBind]
      rw [add_comm (∑ k ∈ Finset.range q, _) (Φ₀ a _),
        key q fun b => by simpa only [hc, ↓reduceIte, Nat.add_sub_cancel] using h.2 b,
        add_left_comm, add_comm (Φ₁ a _)]
    · have hcut : ∀ (Ψ : OpSpec P l) (k : ℕ),
          wpFold Φ₀ (takeUntil (FreeM.liftBind a next) (Cursor.atCallOf charged k))
              (fun cursor => wpFoldHead Ψ Φ₁ cursor.residual post) =
            Φ₀ a fun b => wpFold Φ₀ (takeUntil (next b) (Cursor.atCallOf charged k))
              fun cursor => wpFoldHead Ψ Φ₁ cursor.residual post := fun Ψ k => by
        rw [wpFold_takeUntil_liftBind_of_not_stop Φ₀
          (Cursor.atCallOf_root_of_not charged hc k next)]
        simp only [Cursor.atCallOf_down_of_not charged hc, Cursor.residual_down]
      simp only [hcut, wpFold_liftBind, hagree a hc]
      exact key q fun b => by simpa only [hc, ↓reduceIte] using h.2 b

end FreeM

end PFunctor
