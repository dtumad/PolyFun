/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Path.Kraft
import Mathlib.Data.Fintype.BigOperators

/-!
# An adaptive reader attaining the binary charge bound

The first request has a unique answer and width zero. The next two requests return natural
numbers, but only zero and one occur in this family. The reader stops after the first paid
request on the empty input. The three codewords are `0`, `10` and `11`.
-/

public section

open PFunctor FreeM Path

namespace PolyFunTest.Kraft

/-- A deterministic tick followed by requests for natural numbers. -/
abbrev requests : PFunctor.{0, 0} := ⟨Option Bool, fun
  | none => Unit
  | some _ => ℕ⟩

private def reader : FreeM requests (Option Bool) :=
  FreeM.liftBind none fun _ =>
  FreeM.liftBind (some false) fun n =>
    if n = 0 then pure none else
      FreeM.liftBind (some true) fun m => pure (some (decide (m = 1)))

private def bit (b : Bool) (x : Option Bool) : Bool :=
  if b then x.getD false else x.isSome

private def answer (x : Option Bool) : (a : requests.A) → requests.B a
  | none => ()
  | some b => (bit b x).toNat

private def width : Option Bool → ℕ
  | none => 0
  | some _ => 1

private def block : (a : Option Bool) → Option Bool → Vector Bool (width a)
  | none, _ => #v[]
  | some b, x => #v[bit b x]

private theorem separates (a : Option Bool) (x y : Option Bool) (e : block a x = block a y) :
    answer x a = answer y a := by
  cases a with
  | none => rfl
  | some b => exact congrArg (fun v : Vector Bool 1 => v[0].toNat) e

private theorem injective :
    Function.Injective fun x => output reader (ofHandler (answer x) reader) := by
  have recovers (x : Option Bool) : output reader (ofHandler (answer x) reader) = x := by
    cases x with
    | none => rfl
    | some b => cases b <;> rfl
  intro x y e
  exact (recovers x).symm.trans (e.trans (recovers y))

example : replyCode reader answer width block none = [false] := rfl
example : replyCode reader answer width block (some true) = [true, true] := rfl

example {b : ℕ} (bound : ∀ x, charge width reader (ofHandler (answer x) reader) ≤ b) :
    3 ≤ 2 ^ b := by
  simpa only [Fintype.card_option, Fintype.card_bool] using
    card_le_pow_of_injective reader answer width block separates injective bound

example : 5 ≤ ∑ x, charge width reader (ofHandler (answer x) reader) := by
  have h := mul_card_le_sum_charge_add_pow reader answer width block separates injective 2
  rw [Fintype.card_option, Fintype.card_bool] at h
  omega

example : (∑ x, charge width reader (ofHandler (answer x) reader)) = 5 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  rfl

end PolyFunTest.Kraft
