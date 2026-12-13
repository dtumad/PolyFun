/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Cursor.Stopping

/-!
# Stopping rules on a program whose shape depends on its answers

Two programs over an interface with two operations. In the nested one the answer to the first
call of `target` decides whether a second call follows. The examples cut paths before a call of
`target`, read the two paths of a fork, and evaluate `PFunctor.FreeM.forkBy` when the output of
the first run chooses the call. A rule that never holds on a path runs it to its end, and the fork
there returns the same path twice and asks nothing again.
-/

@[expose] public section

open PFunctor

namespace PFunctor.FreeM.Cursor

/-- Operations whose answer type genuinely depends on the selected position. -/
inductive ExampleOp
  | noise
  | target
  deriving DecidableEq

/-- Noise returns a finite tag; target queries return a branch bit. -/
abbrev ExampleAnswer : ExampleOp → Type
  | .noise => Fin 2
  | .target => Bool

abbrev ExampleQuery : PFunctor := ⟨ExampleOp, ExampleAnswer⟩

def noiseOne : Fin 2 := 1

/-- A root target whose answer is directly observable in the output. -/
def rootValue (answer : Bool) : Nat :=
  if answer = true then 11 else 7

def rootProgram : FreeM ExampleQuery Nat :=
  FreeM.liftBind ExampleOp.target fun answer => pure (rootValue answer)

def rootFalsePath : Path rootProgram := ⟨false, ⟨⟩⟩

def rootTruePath : Path rootProgram := ⟨true, ⟨⟩⟩

/-- The first target may terminate immediately or expose a second target.
Both the residual shape and final output depend on earlier answers. -/
def nestedProgram : FreeM ExampleQuery Nat :=
  FreeM.liftBind ExampleOp.noise fun tag =>
    FreeM.liftBind ExampleOp.target fun first =>
      match first with
      | false => pure (100 + tag.val)
      | true =>
          FreeM.liftBind ExampleOp.target fun second =>
            pure (200 + 10 * tag.val + if second = true then 1 else 0)

def nestedFalsePath : Path nestedProgram :=
  ⟨noiseOne, ⟨false, ⟨⟩⟩⟩

def nestedTrueTruePath : Path nestedProgram :=
  ⟨noiseOne, ⟨true, ⟨true, ⟨⟩⟩⟩⟩

/-- The cursor before the first call of `target`, after one answer to `noise`. -/
def nestedCursor : Cursor nestedProgram :=
  Cursor.down noiseOne (Cursor.root _)

/-- Two paths that part at the first call of `target`, with different answers and different
shapes of what is left. -/
def nestedFork : Path.Forked nestedProgram :=
  ⟨nestedCursor, ⟨false, ⟨⟩⟩, ⟨true, ⟨true, ⟨⟩⟩⟩⟩

/-! ## Cutting a path -/

example : (Path.cut nestedProgram (atCall ExampleOp.target 0) nestedFalsePath).1 = nestedCursor :=
  rfl

example : (Path.cut nestedProgram (atCall ExampleOp.target 0) nestedTrueTruePath).1 =
    nestedCursor :=
  rfl

example : nestedCursor.trace.toList = [(⟨ExampleOp.noise, noiseOne⟩ : ExampleQuery.Idx)] := rfl

example : head? nestedCursor.residual = some ExampleOp.target := rfl

example : (Path.cut nestedProgram (atCall ExampleOp.target 0) nestedFalsePath).toPath =
    nestedFalsePath :=
  Path.toPath_cut _ _ _

/-- The path that stops after one call of `target` has no second call, so the rule for the
second call runs it to its end. -/
example : (Path.cut nestedProgram (atCall ExampleOp.target 1) nestedFalsePath).1.residual =
    pure 101 :=
  rfl

/-- The path with two calls of `target` stops before the second. -/
example : head? (Path.cut nestedProgram (atCall ExampleOp.target 1) nestedTrueTruePath).1.residual =
    some ExampleOp.target :=
  rfl

/-- No path of the root program calls `noise`. -/
example : (Path.cut rootProgram (atCall ExampleOp.noise 0) rootTruePath).1.residual = pure 11 :=
  rfl

/-- The path with two calls of `target` holds more than one, counted on its trace. -/
example : 1 < TraceList.occurrences ExampleOp.target
    (Path.trace nestedProgram nestedTrueTruePath) :=
  (Path.head?_residual_cut_atCall_ne_none_iff ExampleOp.target 1 nestedProgram
    nestedTrueTruePath).1 (by decide)

/-! ## The two paths of a fork -/

example : nestedFork.fst = nestedFalsePath := rfl

example : nestedFork.snd = nestedTrueTruePath := rfl

example : output nestedProgram nestedFork.fst = 101 := rfl

example : output nestedProgram nestedFork.snd = 211 := rfl

example : nestedFork.Diverges := Bool.false_ne_true

/-- Two paths that take the same answer where they part do not diverge. -/
example : ¬ Path.Forked.Diverges
    (⟨Cursor.root rootProgram, rootFalsePath, rootFalsePath⟩ : Path.Forked rootProgram) :=
  fun h => h rfl

example :
    (withPath nestedProgram).bind
        (fun path => (Path.cut nestedProgram (atCall ExampleOp.target 0) path).rerun) =
      forkUntil nestedProgram (atCall ExampleOp.target 0) :=
  withPath_bind_rerun_cut _ _

/-! ## A rule chosen from the output -/

/-- The outputs of the two paths of a chosen fork. -/
def forkOutputs {ι : Type} {program : FreeM ExampleQuery Nat} :
    Option (ι × Path.Forked program) → Option (ι × Nat × Nat) :=
  Option.map fun result =>
    (result.1, output program result.2.fst, output program result.2.snd)

/-- With no rule chosen there is no second run. -/
example :
    forkBy rootProgram (fun _ => (none : Option Unit)) (fun _ => atCall ExampleOp.target 0) =
      FreeM.liftBind ExampleOp.target fun _ => pure none :=
  rfl

/-- A chosen rule that holds at the root runs the whole program twice. -/
example :
    FreeM.map forkOutputs
        (forkBy rootProgram (fun _ => some ()) fun _ => atCall ExampleOp.target 0) =
      FreeM.liftBind ExampleOp.target fun first =>
        FreeM.liftBind ExampleOp.target fun second =>
          pure (some ((), rootValue first, rootValue second)) :=
  rfl

/-- A chosen rule that never holds on the path asks nothing again and returns the path twice. -/
example :
    FreeM.map forkOutputs
        (forkBy rootProgram (fun _ => some ()) fun _ => atCall ExampleOp.target 1) =
      FreeM.liftBind ExampleOp.target fun first =>
        pure (some ((), rootValue first, rootValue first)) :=
  rfl

/-- A low output chooses the first call of `target` and a high output the second. -/
def chooseCall (result : Nat) : Option Bool :=
  if result < 200 then some false else some true

/-- The call that each label stands for. -/
def callOf : Bool → Nat
  | false => 0
  | true => 1

/-- Run the nested program, choose a call of `target` from the output, and run again from before
that call. -/
def outputDependentFork : FreeM ExampleQuery (Option (Bool × Nat × Nat)) :=
  FreeM.map forkOutputs
    (forkBy nestedProgram chooseCall fun label => atCall ExampleOp.target (callOf label))

/-- A low first output chooses the first call, and the second run takes the other branch. -/
def outputDependentLowPath : Path outputDependentFork :=
  ⟨noiseOne, ⟨false, ⟨true, ⟨false, ⟨⟩⟩⟩⟩⟩

example : output outputDependentFork outputDependentLowPath = some (false, 101, 210) := rfl

/-- A high first output chooses the second call, and the second run asks only that call again. -/
def outputDependentHighPath : Path outputDependentFork :=
  ⟨noiseOne, ⟨true, ⟨true, ⟨false, ⟨⟩⟩⟩⟩⟩

example : output outputDependentFork outputDependentHighPath = some (true, 211, 210) := rfl

end PFunctor.FreeM.Cursor
