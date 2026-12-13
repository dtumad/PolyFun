/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Display.Selected
public import PolyFunTest.PFunctor.FreeCursorStoppingNested

/-!
# Selected trees of lists of answers

A selected tree of `PFunctor.Display.sample` holds a finite list of answers at each node that is
reached and a subtree below each index of the list. The examples cover a node with an empty list,
an answer that occurs twice, a prefix that every leaf shares, and lists whose length and answer
type depend on earlier answers.
-/

@[expose] public section

namespace PFunctor.DisplaySelectedSampleTest

open PFunctor.Display PFunctor.FreeM PFunctor.FreeM.Cursor

/-! ## An empty list and a repeated answer -/

/-- A node may hold no answers, and then the tree has no leaf. -/
def emptyTree : Selected (sample ExampleQuery) (fun _ => PUnit.{1}) rootProgram :=
  ⟨⟨0, Fin.elim0⟩, fun _ i => i.1.elim0⟩

example (l : Selected.Leaf _ _ rootProgram emptyTree) : False :=
  l.2.1.1.elim0

/-- A leaf holds the output of its path. -/
abbrev Out (x : ℕ) : Type := {y : ℕ // y = x}

/-- One answer to `noise`, the answer `true` twice at the first call of `target`, and one answer
to the second call below each. -/
def repeated : Selected (sample ExampleQuery) Out nestedProgram :=
  ⟨⟨1, fun _ => noiseOne⟩, fun _ _ =>
    ⟨⟨2, fun _ => true⟩, fun first _ =>
      match first with
      | false => ⟨⟨_, rfl⟩⟩
      | true => ⟨⟨1, fun _ => false⟩, fun _ _ => ⟨⟨_, rfl⟩⟩⟩⟩⟩

/-- The leaf below the first occurrence of `true`. -/
def firstLeaf : Selected.Leaf _ _ nestedProgram repeated :=
  ⟨noiseOne, ⟨0, rfl⟩, true, ⟨0, rfl⟩, false, ⟨0, rfl⟩, ⟨⟩⟩

/-- The leaf below the second occurrence of `true`. -/
def secondLeaf : Selected.Leaf _ _ nestedProgram repeated :=
  ⟨noiseOne, ⟨0, rfl⟩, true, ⟨1, rfl⟩, false, ⟨0, rfl⟩, ⟨⟩⟩

/-- An answer that occurs twice has two subtrees, so the two leaves differ. -/
example : firstLeaf ≠ secondLeaf :=
  fun h => Nat.zero_ne_one (congrArg (fun l => l.2.2.2.1.1.val) h)

/-- The two leaves follow the same path. -/
example : Selected.Leaf.path _ _ nestedProgram repeated firstLeaf =
    Selected.Leaf.path _ _ nestedProgram repeated secondLeaf :=
  rfl

example : output nestedProgram (Selected.Leaf.path _ _ nestedProgram repeated firstLeaf) = 210 :=
  rfl

/-- Every leaf shares the answer to `noise`. -/
example : (Path.trace nestedProgram
    (Selected.Leaf.path _ _ nestedProgram repeated firstLeaf)).toList =
      [⟨ExampleOp.noise, noiseOne⟩, ⟨ExampleOp.target, true⟩, ⟨ExampleOp.target, false⟩] :=
  rfl

/-- The value at a leaf is the output of its path. -/
example : (Selected.Leaf.value _ _ nestedProgram repeated firstLeaf).1 = 210 := rfl

/-- Three answers at the root, the first two equal. -/
def rootSamples : Selected (sample ExampleQuery) (fun _ => PUnit.{1}) rootProgram :=
  ⟨⟨3, fun i => decide (i.val < 2)⟩, fun _ _ => ⟨⟨⟩⟩⟩

/-- The leaves below a list are indexed by the positions of the list. -/
example : (Selected.Leaf.sampleEquiv (P := ExampleQuery) (fun _ => PUnit.{1}) ExampleOp.target
    (fun answer => pure (rootValue answer)) 3 (fun i => decide (i.val < 2)) (fun _ _ => ⟨⟨⟩⟩)
    (⟨true, ⟨1, rfl⟩, ⟨⟩⟩ : Selected.Leaf _ _ rootProgram rootSamples)).1 = 1 :=
  rfl

end PFunctor.DisplaySelectedSampleTest

/-! ## Answer types and list lengths that depend on earlier answers

One answer to the setup is held fixed. The next answer selects a subtree with two or three
leaves, whose answers have another type.
-/

namespace PFunctor.DisplaySelectedSampleTest.Heterogeneous

open PFunctor.Display PFunctor.FreeM

/-- Three operations, asked in this order. -/
inductive Operation where
  | setup | first | second

/-- `setup` and `first` answer with a bit and `second` with one of three values. -/
def interface : PFunctor.{0, 0} := ⟨Operation, fun
  | .setup => Bool
  | .first => Bool
  | .second => Fin 3⟩

/-- Return the three answers. -/
def finish (setup first : Bool) (second : Fin 3) : FreeM interface (Bool × Bool × Fin 3) :=
  pure (setup, first, second)

/-- What is left after the first two answers. -/
def suffix (setup first : Bool) : FreeM interface (Bool × Bool × Fin 3) :=
  .liftBind .second (finish setup first)

/-- What is left after the answer to the setup. -/
def afterSetup (setup : Bool) : FreeM interface (Bool × Bool × Fin 3) :=
  .liftBind .first (suffix setup)

/-- Ask the three operations in order. -/
def program : FreeM interface (Bool × Bool × Fin 3) :=
  .liftBind .setup afterSetup

/-- The number of answers to `second` below an answer to `first`. -/
def childArity (first : Bool) : Nat := if first then 3 else 2

/-- The answers to `second` below an answer to `first`. -/
def secondAnswer (first : Bool) (i : Fin (childArity first)) : Fin 3 :=
  ⟨i.val, by cases first <;> simp_all [childArity] <;> omega⟩

/-- The two answers to `first`. -/
def firstAnswer (i : Fin 2) : Bool := i.val == 1

/-- The answers to `second` below the first two answers. -/
def childTree (setup first : Bool) :
    Selected (sample interface) (fun _ => PUnit.{1}) (suffix setup first) :=
  ⟨⟨childArity first, secondAnswer first⟩, fun _ _ => ⟨⟨⟩⟩⟩

/-- One answer to the setup, two answers to `first`, and two or three answers to `second`
below them. -/
def exampleTree (setup : Bool) : Selected (sample interface) (fun _ => PUnit.{1}) program :=
  ⟨⟨1, fun _ => setup⟩, fun s _ => ⟨⟨2, firstAnswer⟩, fun first _ => childTree s first⟩⟩

/-- The leaf at index `i` of the answers to `first` and index `j` of the answers to `second`. -/
def exampleLeaf (setup : Bool) (i : Fin 2) (j : Fin (childArity (firstAnswer i))) :
    Selected.Leaf _ _ program (exampleTree setup) :=
  ⟨setup, ⟨0, rfl⟩, firstAnswer i, ⟨i, rfl⟩, secondAnswer (firstAnswer i) j, ⟨j, rfl⟩, ⟨⟩⟩

theorem example_output (setup : Bool) (i : Fin 2) (j : Fin (childArity (firstAnswer i))) :
    output program (Selected.Leaf.path _ _ program (exampleTree setup) (exampleLeaf setup i j)) =
      (setup, firstAnswer i, secondAnswer (firstAnswer i) j) :=
  rfl

theorem example_trace (setup : Bool) (i : Fin 2) (j : Fin (childArity (firstAnswer i))) :
    (Path.trace program
        (Selected.Leaf.path _ _ program (exampleTree setup) (exampleLeaf setup i j))).toList =
      [⟨Operation.setup, setup⟩, ⟨Operation.first, firstAnswer i⟩,
       ⟨Operation.second, secondAnswer (firstAnswer i) j⟩] :=
  rfl

theorem different_branch_counts :
    childArity (firstAnswer 0) = 2 ∧ childArity (firstAnswer 1) = 3 := by
  decide

end PFunctor.DisplaySelectedSampleTest.Heterogeneous
