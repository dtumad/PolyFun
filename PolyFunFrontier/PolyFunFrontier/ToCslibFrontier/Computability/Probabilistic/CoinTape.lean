/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.CoinTape

public import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives

/-!
# Strict PPT deterministic programs are polynomial time

A deterministic polynomial-time certificate lifts to strict PPT
(`Turing.MultiTapeTM.ComputableInPolyTime.isPPTOn`). The converse holds for a program that returns
one value: the total seeded evaluator of a strict PPT program
(`Cslib.Probability.IsPPTOn.exists_total_seeded_evaluator`) returns a value in the program's support
on every seed, so on the empty seed it returns the one value, and it runs in deterministic
polynomial time. Pairing the input with the empty seed runs in polynomial time too.

## Main statements

* `Cslib.Probability.IsPPTOn.computableInPolyTime_of_pure`: a strict PPT program that returns
  `f a` at each input `a` computes `f` in deterministic polynomial time.
* `Cslib.Probability.isPPTOn_pure_iff`: strict PPT and deterministic polynomial time agree on
  programs that return one value.

## Implementation notes

This module stages results for `CslibFrontier.Computability.Probabilistic.CoinTape`, beside
`Cslib.Probability.IsPPTOn.exists_total_seeded_evaluator`.
-/

public section

namespace Cslib.Probability

open Turing Turing.MultiTapeTM

variable {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}

/-- A strict PPT program that returns `f a` at each input `a` computes `f` in deterministic
polynomial time: its total seeded evaluator, run on the empty seed. -/
theorem IsPPTOn.computableInPolyTime_of_pure {f : α → β}
    (h : IsPPTOn input output fun a => pure (f a)) : ComputableInPolyTime f input output := by
  obtain ⟨-, -, evaluate, hevaluate, hsupport, -⟩ := h.exists_total_seeded_evaluator
  have hseed : ComputableInPolyTime (fun a => (a, ([] : List Bool))) input
      (encPair input encBits) :=
    ComputableInPolyTime.id'.prod (ComputableInPolyTime.const [])
  refine (hevaluate.comp hseed).of_enc_eq fun a => ?_
  have h := hsupport a []
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
  exact congrArg output h.symm

/-- On programs that return one value, strict PPT is deterministic polynomial time. -/
theorem isPPTOn_pure_iff {f : α → β} :
    IsPPTOn input output (fun a => pure (f a)) ↔ ComputableInPolyTime f input output :=
  ⟨IsPPTOn.computableInPolyTime_of_pure, ComputableInPolyTime.isPPTOn⟩

end Cslib.Probability
