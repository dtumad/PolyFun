/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.DynComputation.Charge
public import PolyFun.PFunctor.Dynamical.DynComputation.Iterate
public import PolyFun.PFunctor.Dynamical.DynComputation.Trace

/-!
# Runs as iterations of one step: boundary cases

A machine that returns after one call on answer `false` and makes a second call on answer `true`
checks the hypotheses of `Implements.map_some_liftM_eq_map_result?_iterateM_stutterStep`. Along the
allowed answer `false` it returns within one round, and one step gives the handled program. With
zero steps, or with a handler that gives the disallowed answer `true`, the iteration differs from
the handled program. The examples fail if the theorem stops needing the round bound or
`Handler.CongrUnder`, or if it no longer holds at its hypotheses.
-/

@[expose] public section

open PFunctor

namespace PFunctor.DynSystem.DynComputation.IterateExamples

abbrev branchP : PFunctor := Bool y^ Bool

/-- Answer `false` returns after one call; answer `true` makes a second call first. -/
def branchProgram (_ : Unit) : FreeM branchP Nat :=
  FreeM.liftBind false fun answer : Bool =>
    if answer then FreeM.liftBind false fun _ => pure 0 else pure 1

def branchMachine : DynComputation branchP Unit Nat :=
  ofFreeM branchProgram

def answerFalse : Handler Id branchP where
  toFun _ := false

def answerTrue : Handler Id branchP where
  toFun _ := true

/-- Only the answer `false` is allowed. -/
def onlyFalse (_ : branchP.A) (answer : branchP.B false) : Prop :=
  answer = false

/-! ## The hypotheses of `Implements.map_some_liftM_eq_map_result?_iterateM_stutterStep`

Along the allowed answers the machine returns within one round, and the handler that answers
`false` satisfies `Handler.CongrUnder onlyFalse`. The theorem then says that one step gives the
handled program. The other two examples show that each hypothesis is needed. With zero steps the
run stops at the first call, so the round bound fails. With a handler that gives the disallowed
answer `true`, one step stops at the second call. In both cases the iteration differs from the
handled program. -/

theorem resolvesInUnder_branchMachine :
    branchMachine.ResolvesInUnder onlyFalse 1 (branchMachine.init ()) := by
  refine
    ((implements_ofFreeM branchProgram).resolvesInUnder_init_iff_costUnder_le onlyFalse 1 ()).mpr ?_
  simp only [branchProgram, FreeM.costUnder_liftBind]
  simp [onlyFalse]

theorem congrUnder_answerFalse : answerFalse.CongrUnder onlyFalse :=
  fun _ _ _ _ hfg => hfg _ rfl

/-- The same certificate from the answers the handler can return: it returns only `false`. -/
example : answerFalse.CongrUnder onlyFalse :=
  Handler.congrUnder_of_canReturn answerFalse fun _ _ h => Eq.symm h

/-- One step from the initial state stays among the states reachable along the allowed answers. -/
example :
    ∃ y : Id {target // branchMachine.ReachableUnder onlyFalse (branchMachine.init ()) target},
    Nat.iterateM 1 (branchMachine.stutterStep answerFalse) (branchMachine.init ()) =
      Subtype.val <$> y :=
  branchMachine.exists_iterateM_stutterStep_eq_val_map answerFalse congrUnder_answerFalse 1
    (.refl _)

example : branchMachine.result? <$>
    Nat.iterateM 1 (branchMachine.stutterStep answerFalse) (branchMachine.init ()) =
      (some <$> (branchProgram ()).liftM answerFalse : Id (Option Nat)) :=
  ((implements_ofFreeM branchProgram).map_some_liftM_eq_map_result?_iterateM_stutterStep answerFalse
    congrUnder_answerFalse resolvesInUnder_branchMachine).symm

example : Id.run (branchMachine.result? <$>
    Nat.iterateM 0 (branchMachine.stutterStep answerFalse) (branchMachine.init ())) ≠
      Id.run (some <$> (branchProgram ()).liftM answerFalse) := by
  decide

example : Id.run (branchMachine.result? <$>
    Nat.iterateM 1 (branchMachine.stutterStep answerTrue) (branchMachine.init ())) ≠
      Id.run (some <$> (branchProgram ()).liftM answerTrue) := by
  decide

/-! ## Trace prefixes on unequal branches

At one unit of fuel only the shorter execution returns. Both traces record the first reply. -/

open FreeM

example {M : DynComputation branchP Unit Nat} (h : M.Implements fun _ => FreeM.pure 7) :
    output _ (Path.ofHandler (fun _ => true) (M.run 0 ())) = some 7 :=
  (h.output_ofHandler_run (fun _ => true) 0 ()).trans rfl

variable {M : DynComputation branchP Unit Nat} (h : M.Implements branchProgram)

include h

example :
    output _ (Path.ofHandler (fun _ => false) (M.run 1 ())) = some 1 ∧
      (Path.trace _ (Path.ofHandler (fun _ => false) (M.run 1 ()))).toList = [⟨false, false⟩] :=
  ⟨(h.output_ofHandler_run (fun _ => false) 1 ()).trans rfl,
    (h.trace_ofHandler_run (fun _ => false) 1 ()).trans rfl⟩

example :
    output _ (Path.ofHandler (fun _ => true) (M.run 1 ())) = none ∧
      (Path.trace _ (Path.ofHandler (fun _ => true) (M.run 1 ()))).toList = [⟨false, true⟩] ∧
      output _ (Path.ofHandler (fun _ => true) (M.run 2 ())) = some 0 ∧
      (Path.trace _ (Path.ofHandler (fun _ => true) (M.run 3 ()))).toList =
        [⟨false, true⟩, ⟨false, true⟩] :=
  ⟨(h.output_ofHandler_run (fun _ => true) 1 ()).trans rfl,
    (h.trace_ofHandler_run (fun _ => true) 1 ()).trans rfl,
    (h.output_ofHandler_run (fun _ => true) 2 ()).trans rfl,
    (h.trace_ofHandler_run (fun _ => true) 3 ()).trans rfl⟩

end PFunctor.DynSystem.DynComputation.IterateExamples
