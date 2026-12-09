/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.DynSystemBounded
public import PolyFun.Realizability.Substitute.Stateful
public import PolyFunTest.Realizability.PolyRunClosure

/-!
# Bounded dynamical-system checks

On the fixture `polySize` of `PolyFunTest/Realizability/PolyRunClosure.lean`:

- Two counters, each a closed system that adds one to its state, have bounded realizations with
  growth one. `BoundedRealization.choiceProd` interleaves them along a lens that picks a side, with
  the sum of the counts as measure and growth one per step, and the hypotheses of
  `IsBoundedRealizableBy.wrapChoiceProd` hold together. After `k` steps the counts sum to at most
  the first two plus `k`, and stepping each side once from `(0, 0)` reaches that bound. These checks
  fail if the choice product stops summing the measures, or if a step grows by more than the side
  that it advances.
- A responder over the interface of natural numbers keeps a cache of its answers. Each fresh query
  adds one entry, of size three times the query plus one, and a recorded query adds nothing, so
  the cache grows additively. A fresh query reaches that growth. Through
  `Handler.Stateful.growsAdditively_toFreeM_iff`, its pure stateful handler meets the hypothesis on
  growth of the stateful substitution rules. The check fails if the two notions of additive growth
  stop agreeing at handlers that make no call.
- The system `adder` exposes its state and adds the direction to it, so it grows additively by the
  direction. Closed with the section that answers `n` at `n`, it becomes `doubling`, which doubles
  its state. Each step of `doubling` is linear in the state before, but no growth makes it grow
  additively, and from `1` it reaches `2 ^ k` after `k` steps. These checks fail if
  `DynSystem.GrowsAdditively` is weakened to a polynomial bound on the next state in terms of the
  state before, or if `DynSystem.GrowsAdditively.wrap` drops its hypothesis on the outer growth.
-/

@[expose] public section

namespace PFunctor.DynSystemBoundedTest

open DynSystem StepClass PolyRunClosureTest

/-! ## Two interleaved counters -/

/-- A closed system that adds one to its state at each step. -/
def countUp : DynSystem ℕ y.{0, 0} :=
  DynSystem.mk' (fun _ => PUnit.unit) fun n _ => n + 1

/-- The interface `y` at `polySize`, with positions and indices of size zero. -/
def unitBoundary : Boundary polySize y.{0, 0} :=
  ⟨fun _ => 0, fun _ => 0⟩

/-- The counter with its state as the size and the measure of a state, and growth one. -/
def countUpBounded : BoundedRealization polySize unitBoundary countUp where
  state := id
  expose_mem := ⟨0, 0, fun _ => Nat.zero_le _⟩
  update? x := some (x.1 + 1)
  update_mem := ⟨1, 1, fun x => by
    change x.1 + 1 ≤ 1 * (x.1 + 0 + 1) ^ 1
    rw [pow_one, one_mul, Nat.add_zero]⟩
  update?_enabled _ _ := rfl
  inv _ := True
  measure := id
  growth _ := 1
  growsAdditively _ _ _ := ⟨trivial, le_rfl⟩
  growth_poly := isPolyBounded_const _ 1
  measure_poly := isPolyBounded_size (C := polySize) id
  size_le := ⟨1, 1, fun _ _ => le_one_mul_succ_pow_one le_rfl⟩

/-- One position, and a direction that picks the side to step. -/
def pick : PFunctor.{0, 0} :=
  ⟨PUnit, fun _ => Bool⟩

/-- `true` steps the left counter and `false` the right one. -/
def pickLens : Lens (PFunctor.prod y.{0, 0} y.{0, 0}) pick :=
  (fun _ => PUnit.unit) ⇆ fun _ b => cond b (Sum.inl PUnit.unit) (Sum.inr PUnit.unit)

/-- The interface `pick` at `polySize`, with positions and indices of size zero. -/
def pickBoundary : Boundary polySize pick :=
  ⟨fun _ => 0, fun _ => 0⟩

/-- `pickLens` routes each picked side admissibly. -/
def hpick : pickLens.IsChoiceAdmissible polySize unitBoundary unitBoundary pickBoundary where
  onPos := ⟨0, 0, fun _ => Nat.zero_le _⟩
  pull? x := some (cond x.2.2 (Sum.inl ⟨PUnit.unit, PUnit.unit⟩) (Sum.inr ⟨PUnit.unit, PUnit.unit⟩))
  onPull := ⟨0, 0, by rintro ⟨_, _, b⟩; cases b <;> exact Nat.zero_le _⟩
  pull?_enabled _ d := by cases d <;> rfl

/-- The two counters interleaved along `pickLens`. -/
abbrev interleave : DynSystem (ℕ × ℕ) pick :=
  (countUp.choiceProd countUp).wrap pickLens

/-- The interleaved counters, with the sum of the counts as measure and growth one per step. -/
def interleaveBounded : BoundedRealization polySize pickBoundary interleave :=
  countUpBounded.choiceProd countUpBounded hpick (growth := fun _ => 1) (isPolyBounded_const _ 1)
    fun _ _ _ _ d => by cases d <;> exact le_rfl

/-- The closure rule accepts the two counters with the sizes of `pickLens`. -/
example : IsBoundedRealizableBy polySize pickBoundary interleave :=
  IsBoundedRealizableBy.wrapChoiceProd ⟨countUpBounded⟩ ⟨countUpBounded⟩ hpick
    ⟨0, 0, fun _ d => by cases d <;> exact Nat.zero_le _⟩

/-- After `k` steps, the counts sum to at most the first two plus `k`. -/
example {k m n m' n' : ℕ} (h : interleave.ReachableIn k (m, n) (m', n')) :
    m' + n' ≤ m + n + k := by
  have hle := (interleaveBounded.growsAdditively.reachableIn (G := 1) (fun _ => le_rfl) h
    ⟨trivial, trivial⟩).2
  change m' + n' ≤ m + n + k * 1 at hle
  omega

/-- Stepping each side once from `(0, 0)` reaches `(1, 1)`, where the bound `0 + 0 + 2` holds with
equality. -/
example : interleave.ReachableIn 2 (0, 0) (1, 1) :=
  ⟨.step true (.step false .nil), rfl⟩

/-! ## A cache responder -/

/-- The answer that the cache computes for a fresh query. -/
def answerOf (n : ℕ) : ℕ :=
  2 * n

/-- Answer a recorded query from the cache, and record a fresh query with its answer. -/
def cacheResponder : Responder (List (ℕ × ℕ)) counter :=
  Responder.mk' (fun c n => (c.lookup n).getD (answerOf n))
    fun c n => if (c.lookup n).isSome then c else (n, answerOf n) :: c

/-- The size of a cache: the sum of its entries, plus one per entry. -/
def cacheSize (c : List (ℕ × ℕ)) : ℕ :=
  (c.map fun e => e.1 + e.2 + 1).sum

/-- Each fresh query adds one entry of size `3 * n + 1`, and a recorded query adds nothing. -/
theorem cacheResponder_growsAdditively :
    cacheResponder.GrowsAdditively (fun _ => True) cacheSize fun index => 3 * index.2.1 + 1 := by
  refine (Responder.growsAdditively_iff _ _ _ fun n => 3 * n + 1).2 fun c _ n => ⟨trivial, ?_⟩
  simp only [cacheResponder, Responder.next_mk']
  split_ifs
  · exact Nat.le_add_right _ _
  · simp only [cacheSize, answerOf, List.map_cons, List.sum_cons]
    omega

/-- A fresh query reaches the growth `3 * n + 1`. -/
example (n : ℕ) : cacheSize (cacheResponder.next [] n) = 3 * n + 1 := by
  simp only [cacheResponder, Responder.next_mk', cacheSize, answerOf, List.lookup_nil,
    Option.isSome_none, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

/-- The pure stateful handler of the cache meets the hypothesis on growth of the stateful
substitution rules, at any allowed answers. -/
example (allows : ∀ position, counter.B position → Prop) :
    (Handler.Stateful.toFreeM (r := counter) cacheResponder.toStateful).GrowsAdditively
      (fun _ => True) allows cacheSize fun n => 3 * n + 1 :=
  (Handler.Stateful.growsAdditively_toFreeM_iff _ _ _ _ _).2 cacheResponder_growsAdditively

/-! ## Doubling -/

/-- Expose the state, and add the direction to it. -/
def adder : DynSystem ℕ counter :=
  DynSystem.mk' id fun n m => n + m

/-- `adder` grows additively by its direction. -/
example : adder.GrowsAdditively (fun _ => True) id fun index => index.2 :=
  fun _ _ _ => ⟨trivial, le_rfl⟩

/-- The direction is polynomial in the size of the index under the boundary `bd`. -/
example : IsPolyBounded bd.idx fun index : counter.Idx => index.2 :=
  ⟨1, 1, fun index => le_one_mul_succ_pow_one (Nat.le_add_left index.2 index.1)⟩

/-- `adder` closed with the section that answers `n` at `n`. -/
def doubling :=
  adder.close id

/-- Each step of `doubling` is linear in the state before. -/
example (n : ℕ) : doubling.step n ≤ 2 * n := by
  change n + n ≤ 2 * n
  omega

/-- No growth makes `doubling` grow additively: from the state one more than the growth of its
only index, the step goes beyond. -/
example : ¬ ∃ growth, doubling.GrowsAdditively (fun _ => True) id growth := by
  rintro ⟨growth, h⟩
  have hle := (h (growth ⟨PUnit.unit, PUnit.unit⟩ + 1) trivial PUnit.unit).2
  change growth ⟨PUnit.unit, PUnit.unit⟩ + 1 + (growth ⟨PUnit.unit, PUnit.unit⟩ + 1) ≤
    growth ⟨PUnit.unit, PUnit.unit⟩ + 1 + growth ⟨PUnit.unit, PUnit.unit⟩ at hle
  omega

/-- From `1`, `doubling` reaches `2 ^ k` after `k` steps. -/
example (k : ℕ) : doubling.iterate 1 k = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Closed.iterate, Function.iterate_succ_apply', ← Closed.iterate, ih, pow_succ]
      change 2 ^ k + 2 ^ k = 2 ^ k * 2
      omega

end PFunctor.DynSystemBoundedTest
