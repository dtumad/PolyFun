/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Category
public import PolyFunTest.Realizability.Substitute

/-!
# Polynomial runs as classes of arrows: checks

On the fixture of `PolyFunTest/Realizability/Substitute.lean`, the program `addAnswer` asks `n` and
returns `n` plus the answer. It has a polynomial run over the answers of `twoStep` (`hprogram`).
Its composite with itself has one by the multiplicative instance of `KleisliRep.polyRun`, and the
two inclusions carry the composite to a polynomial run with silent calls of its substitution by
`twoStep`, under `allows`.

The check fails if `KleisliRep.polyRun` stops being closed under composition at `polySize`, or if
`KleisliRep.polyRun_le_polyRunSilent` or `KleisliRep.polyRunSilent_le_inverseImage` asks for a
hypothesis at every pair of objects that `polySize` does not meet at the silent sizes.
-/

@[expose] public section

namespace PFunctor.RealizabilityCategoryTest

open CategoryTheory DynSystem.DynComputation StepClass StepClass.KleisliRep PolyRunClosureTest
  PolyRunLoopTest DerivationTest SubstituteTest

/-- The natural numbers as their own sizes. -/
abbrev nat : KleisliRep polySize counter := ⟨ℕ, id⟩

/-- Ask `n` and return `n` plus the answer. -/
def addAnswer : nat ⟶ nat :=
  ⟨fun n : ℕ => FreeM.lift (P := counter) n >>= fun direction => pure (n + direction)⟩

/-- Substituting `twoStep` into `addAnswer ≫ addAnswer` has a polynomial run with silent calls. -/
example : polyRunSilent silentPos silentIdx allows
    ((substitute twoStep).map (addAnswer ≫ addAnswer)) :=
  ((polyRun_le_polyRunSilent fun X Y => hinl X.rep Y.rep).trans
    (polyRunSilent_le_inverseImage himpl hpos hidx hsilent (hinl _ _)
      (fun _ => ⟨0, 0, fun _ => Nat.zero_le _⟩) fun X Y => htagSilent X.rep Y.rep)) _
    ((polyRun bd.pos bd.idx _).comp_mem addAnswer addAnswer hprogram hprogram)

end PFunctor.RealizabilityCategoryTest
