/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Supply.Sample

/-!
# Sampling a supply first through ordinary imports

The bodies of `PFunctor.OpSpec.Commutative`, `PFunctor.OpSpec.Affine`, `PFunctor.Supply.sample`,
`PFunctor.Supply.runOr` and `PFunctor.Supply.forkAt` are public, and so is the body of
`PFunctor.Supply.cons` from `PolyFun.PFunctor.Supply`, which `sample` unfolds to. The first
examples evaluate them by `rfl`.

The last examples are the uses of a consumer whose programs live in `Type`, over countable
answers and probability measures: sampling a supply first and running against it gives the
output measure of the program, and the square of the mass of a set is at most the mass of the
fork against a cut supply on pairs in that set.
-/

universe uA uB v w

namespace PolyFunTest.ModuleAPI.SupplySample

open PFunctor MeasureTheory
open scoped ENNReal

/-! ## Public bodies -/

section Bodies

variable {P : PFunctor.{uA, uB}} {l : Type w} {α : Type v}

example (Φ : OpSpec P l) :
    Φ.Commutative ↔ ∀ (a b : P.A) (k : P.B a → P.B b → l),
      (Φ a fun u => Φ b fun v => k u v) = Φ b fun v => Φ a fun u => k u v :=
  Iff.rfl

example (Φ : OpSpec P l) : Φ.Affine ↔ ∀ (a : P.A) (t : l), (Φ a fun _ => t) = t :=
  Iff.rfl

variable [DecidableEq P.A]

example (s : Supply P) (a : P.A) (u : P.B a) :
    s.cons a u = Function.update s a (u :: s a) :=
  rfl

example (a : P.A) (positions : List P.A) :
    Supply.sample (a :: positions) =
      FreeM.liftBind a fun u => FreeM.map (fun s => s.cons a u) (Supply.sample positions) :=
  rfl

example (a : P.A) (next : P.B a → FreeM P α) (s : Supply P) (u : P.B a) (us : List (P.B a))
    (hs : s a = u :: us) :
    Supply.runOr (FreeM.liftBind a next) s = Supply.runOr (next u) (s.update a us) := by
  simp only [Supply.runOr, hs]

example (positions : List P.A) (x : FreeM P α) (i : P.A) (n : ℕ) :
    Supply.forkAt positions x i n =
      (Supply.sample positions).bind fun s => (FreeM.map Prod.fst (Supply.runOr x s)).bind
        fun a => FreeM.liftBind i fun u =>
          (FreeM.map Prod.fst (Supply.runOr x ((s.takeAt i n).addValues [u]))).bind fun b =>
            FreeM.pure (a, b) :=
  rfl

end Bodies

/-! ## Countable answers in `Type` -/

section Consumer

variable {P : PFunctor.{0, 0}} [DecidableEq P.A] [∀ a, MeasurableSpace (P.B a)]
  [∀ a, Countable (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
  (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsProbabilityMeasure (ν a)]
  {α : Type} [MeasurableSpace α]

example (positions : List P.A) (x : FreeM P α) :
    FreeM.measureFold ν ((Supply.sample positions).bind fun s =>
        FreeM.map Prod.fst (Supply.runOr x s)) =
      FreeM.measureFold ν x :=
  Supply.measureFold_sample_bind_runOr ν positions x

example (positions : List P.A) (x : FreeM P α) (i : P.A) (n : ℕ) {S : Set α}
    (hS : MeasurableSet S) :
    FreeM.measureFold ν x S ^ 2 ≤
      FreeM.measureFold ν (Supply.forkAt positions x i n) (S ×ˢ S) :=
  Supply.sq_measureFold_le_measureFold_forkAt ν positions x i n hS

end Consumer

end PolyFunTest.ModuleAPI.SupplySample

section

open PFunctor

-- The stored answer is consumed once. Any further requests go to the handler.
example {P : PFunctor.{uA, uB}} [DecidableEq P.A] {α : Type v} (a : P.A)
    (next : P.B a → FreeM P α) (u : P.B a) :
    Supply.runOr (FreeM.liftBind a next) ((∅ : Supply P).cons a u) =
      FreeM.map (fun x => (x, ∅)) (next u) := by
  simp [Supply.runOr_empty]

-- An arbitrary computation stays under runOr until the caller requests the map.
example {P : PFunctor.{uA, uB}} [DecidableEq P.A] {α : Type v}
    (x : FreeM P α) (q : FreeM P (α × Supply P) → Prop) (h : q (Supply.runOr x ∅)) :
    q (Supply.runOr x ∅) := by
  fail_if_success simp
  exact h

example (next : Nat → FreeM (Bool y^ Nat) Bool) (s : Supply (Bool y^ Nat)) (u : Nat) :
    Supply.runOr (FreeM.lift (P := Bool y^ Nat) true >>= next) (s.cons true u) =
      Supply.runOr (next u) s := by
  simp

example {P : PFunctor.{uA, uB}} [DecidableEq P.A] (s : Supply P) (a : P.A)
    (u : P.B a) (rest : Supply P) (h : (s.cons a u).pop a = some (u, rest)) :
    rest = s ∧ (rest.takeAt a 0).pop a = none := by
  grind

end
