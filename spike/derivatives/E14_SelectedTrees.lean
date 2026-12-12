import PolyFun.PFunctor.Display.Free
import PolyFun.PFunctor.Free.Cursor
import PolyFun.PFunctor.Free.Path
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# Experiment 14 (spike): selected trees

Spike file, not library code. A display `S` over `P` gives, at each request, a type of
configurations and the answers each configuration marks. Evaluating it down a program `t` with
`Display.toDisplayedAlgebra` gives a tree of runs of `t`: at each request reached, a
configuration, and a subtree below each mark. This file calls it the selected tree and asks which
existing forms of position it covers.

* `Selected.Leaf` and `Selected.Leaf.path`: every leaf of a selected tree is a path of the
  program, and it carries a value over the output of that path.
* `pathSigmaEquiv`: one mark at every request is a path with a value at its end.
* `cursorEquiv`: at most one mark at every request is a cursor.
* `allEquiv`: every answer marked is a value for every path.
* `bindEquiv`: a selected tree of `t.bind g` is a selected tree of `t` whose leaves hold selected
  trees of the continuations. The leaf family is how two selection rules are put in sequence.
* `After G t` stops at a cursor and continues with `G` on the residual program. `forkEquiv`: the
  fork of experiment 4 is `After TwoHere`. A change of rule at a prefix that is not a `bind`
  needs the cursor's residual, which a display does not see.
* `leafSampleEquiv`: below a node with `n` sampled answers the leaves are indexed by `Fin n`,
  repeated answers included.
-/

universe uA uB uC uD uF uG v v' w

namespace Spike

open PFunctor

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-- The selected tree of the display `S` over the program `t`, with a value of `F x` at each leaf
that returns `x`. -/
abbrev Selected (S : Display.{uA, uB, uC, uD} P) (F : α → Type uF) (t : FreeM P α) :
    Type (max uC uB uD uF) :=
  FreeM.Displayed (S.toDisplayedAlgebra F) t

/-! ## Leaves and their paths -/

namespace Selected

variable (S : Display.{uA, uB, uC, uD} P) (F : α → Type uF)

/-- The addresses of the leaves of a selected tree: at each request, an answer and one of its
marks. -/
def Leaf : (t : FreeM P α) → Selected S F t → Type (max uB uD)
  | .pure _, _ => PUnit
  | .liftBind a rest, ⟨c, k⟩ => Σ b : P.B a, Σ d : S.direction a c b, Leaf (rest b) (k b d)

/-- The path of the program that a leaf follows. -/
def Leaf.path : (t : FreeM P α) → (s : Selected S F t) → Leaf S F t s → FreeM.Path t
  | .pure _, _, _ => ⟨⟩
  | .liftBind _ rest, ⟨_, k⟩, ⟨b, d, l⟩ => ⟨b, Leaf.path (rest b) (k b d) l⟩

/-- The value at a leaf, over the output of its path. -/
def Leaf.value : (t : FreeM P α) → (s : Selected S F t) → (l : Leaf S F t s) →
    F (FreeM.output t (Leaf.path S F t s l))
  | .pure _, s, _ => ULift.down s
  | .liftBind _ rest, ⟨_, k⟩, ⟨b, d, l⟩ => Leaf.value (rest b) (k b d) l

end Selected

/-! ## Displays -/

namespace Disp

/-- One marked answer. -/
def one (P : PFunctor.{uA, uB}) : Display.{uA, uB, uB, 0} P :=
  ⟨P.B, fun _ c b => PLift (b = c)⟩

/-- At most one marked answer. -/
def atMostOne (P : PFunctor.{uA, uB}) : Display.{uA, uB, uB, 0} P :=
  ⟨fun a => Option (P.B a), fun _ c b => PLift (c = some b)⟩

/-- Every answer marked. -/
def all (P : PFunctor.{uA, uB}) : Display.{uA, uB, 0, 0} P :=
  ⟨fun _ => PUnit, fun _ _ _ => PUnit⟩

/-- A finite list of answers. Each index of the list is a mark, so an answer that occurs twice
is marked twice. -/
def sample (P : PFunctor.{uA, uB}) : Display.{uA, uB, uB, 0} P :=
  ⟨fun a => Σ n : ℕ, Fin n → P.B a, fun _ c b => {i : Fin c.1 // c.2 i = b}⟩

end Disp

/-! ## One mark at every request: a path -/

/-- A family over the answers equal to `c` is a value at `c`. -/
def piPLiftEqEquiv {β : Type uB} (c : β) (X : β → Type w) :
    ((b : β) → PLift (b = c) → X b) ≃ X c where
  toFun f := f c ⟨rfl⟩
  invFun x b h := h.down ▸ x
  left_inv f := by funext b ⟨h⟩; subst h; rfl
  right_inv _ := rfl

/-- A selected tree with one mark at every request is a path with a value at its end. -/
def pathSigmaEquiv (F : α → Type uF) : (t : FreeM P α) →
    Selected (Disp.one P) F t ≃ Σ p : FreeM.Path t, F (FreeM.output t p)
  | .pure x => Equiv.ulift.trans (Equiv.uniqueSigma fun _ : PUnit.{uB + 1} => F x).symm
  | .liftBind a rest =>
    show (Σ c : P.B a, (b : P.B a) → PLift (b = c) → Selected (Disp.one P) F (rest b)) ≃
        Σ p : (Σ b : P.B a, FreeM.Path (rest b)), F (FreeM.output (rest p.1) p.2) from
    (Equiv.sigmaCongrRight fun c =>
      (piPLiftEqEquiv c _).trans (pathSigmaEquiv F (rest c))).trans
      (Equiv.sigmaAssoc fun c (p : FreeM.Path (rest c)) => F (FreeM.output (rest c) p)).symm

/-- With no value at the leaves, it is a path. -/
def pathEquiv (t : FreeM P α) :
    Selected (Disp.one P) (fun _ : α => PUnit.{1}) t ≃ FreeM.Path t :=
  (pathSigmaEquiv _ t).trans (Equiv.sigmaUnique _ _)

/-! ## Stopping at a prefix -/

section After

variable (G : FreeM P α → Type w)

/-- Stop at a cursor and continue with `G` on the residual program. -/
def After (t : FreeM P α) : Type (max uA uB v w) :=
  Σ c : FreeM.Cursor t, G c.residual

/-- At a leaf there is nowhere to go. -/
def afterPureEquiv (x : α) : After G (FreeM.pure x : FreeM P α) ≃ G (FreeM.pure x) where
  toFun
    | ⟨⟨_, .root _⟩, g⟩ => g
  invFun g := ⟨.root _, g⟩
  left_inv := by rintro ⟨⟨r, s⟩, g⟩; cases s; rfl
  right_inv _ := rfl

/-- At a request, stop here or stop below one answer. -/
def afterNodeEquiv (a : P.A) (rest : P.B a → FreeM P α) :
    After G (FreeM.liftBind a rest) ≃ G (FreeM.liftBind a rest) ⊕ Σ b, After G (rest b) where
  toFun
    | ⟨⟨_, .root _⟩, g⟩ => .inl g
    | ⟨⟨r, .down b tail⟩, g⟩ => .inr ⟨b, ⟨r, tail⟩, g⟩
  invFun
    | .inl g => ⟨.root _, g⟩
    | .inr ⟨b, c, g⟩ => ⟨.down b c, g⟩
  left_inv := by rintro ⟨⟨r, s⟩, g⟩; cases s <;> rfl
  right_inv := by rintro (g | ⟨b, ⟨r, tail⟩, g⟩) <;> rfl

end After

/-- An optional answer with a family over the answers it selects: nothing, or a value. -/
def sigmaOptionArrowEquiv {β : Type uB} (X : β → Type w) :
    (Σ c : Option β, (b : β) → PLift (c = some b) → X b) ≃ PUnit.{1} ⊕ Σ b, X b where
  toFun
    | ⟨none, _⟩ => .inl ⟨⟩
    | ⟨some c, k⟩ => .inr ⟨c, k c ⟨rfl⟩⟩
  invFun
    | .inl _ => ⟨none, fun _ h => nomatch h.down⟩
    | .inr ⟨c, x⟩ => ⟨some c, fun _ h => Option.some.inj h.down ▸ x⟩
  left_inv := by
    rintro ⟨_ | c, k⟩
    · exact congrArg (Sigma.mk none) (funext fun b => funext fun h => nomatch h.down)
    · refine congrArg (Sigma.mk (some c)) (funext fun b => funext fun ⟨h⟩ => ?_)
      cases h; rfl
  right_inv := by rintro (_ | ⟨c, x⟩) <;> rfl

/-- A selected tree with at most one mark at every request is a place to stop. -/
def stopEquiv : (t : FreeM P α) →
    Selected (Disp.atMostOne P) (fun _ : α => PUnit.{1}) t ≃
      After (fun _ : FreeM P α => PUnit.{1}) t
  | .pure x =>
    Equiv.ulift.trans (afterPureEquiv (fun _ : FreeM P α => PUnit.{1}) x).symm
  | .liftBind a rest =>
    (show (Σ c : Option (P.B a), (b : P.B a) → PLift (c = some b) →
        Selected (Disp.atMostOne P) (fun _ : α => PUnit.{1}) (rest b)) ≃ _ from
      sigmaOptionArrowEquiv _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun b => stopEquiv (rest b))).trans
        (afterNodeEquiv (fun _ : FreeM P α => PUnit.{1}) a rest).symm)

/-- A selected tree with at most one mark at every request is a cursor. -/
def cursorEquiv (t : FreeM P α) :
    Selected (Disp.atMostOne P) (fun _ : α => PUnit.{1}) t ≃ FreeM.Cursor t :=
  (stopEquiv t).trans (Equiv.sigmaUnique _ _)

/-! ## Every answer marked: a value for every path -/

/-- A selected tree with every answer marked is a value for every path. -/
def allEquiv (F : α → Type uF) : (t : FreeM P α) →
    Selected (Disp.all P) F t ≃ ((p : FreeM.Path t) → F (FreeM.output t p))
  | .pure x => Equiv.ulift.trans (Equiv.punitArrowEquiv (F x)).symm
  | .liftBind a rest =>
    show (Σ _ : PUnit.{1}, (b : P.B a) → PUnit.{1} → Selected (Disp.all P) F (rest b)) ≃
        ((p : Σ b : P.B a, FreeM.Path (rest b)) → F (FreeM.output (rest p.1) p.2)) from
    (Equiv.uniqueSigma _).trans
      ((Equiv.piCongrRight fun b => (Equiv.punitArrowEquiv _).trans (allEquiv F (rest b))).trans
        (Equiv.piCurry fun b (p : FreeM.Path (rest b)) => F (FreeM.output (rest b) p)).symm)

/-! ## Sequencing: the leaf family -/

/-- A selected tree of `t.bind g` is a selected tree of `t` whose leaves hold selected trees of
the continuations. -/
def bindEquiv (S : Display.{uA, uB, uC, uD} P) {β : Type v'} (G : β → Type uG)
    (g : α → FreeM P β) : (t : FreeM P α) →
    Selected S G (t.bind g) ≃ Selected S (fun x => Selected S G (g x)) t
  | .pure _ => Equiv.ulift.symm
  | .liftBind a rest =>
    show (Σ c : S.position a, (b : P.B a) → S.direction a c b →
        Selected S G ((rest b).bind g)) ≃
      (Σ c : S.position a, (b : P.B a) → S.direction a c b →
        Selected S (fun x => Selected S G (g x)) (rest b)) from
    Equiv.sigmaCongrRight fun _ => Equiv.piCongrRight fun b => Equiv.piCongrRight fun _ =>
      bindEquiv S G g (rest b)

/-- One run of `pre`, then two runs of `res`: the tree behind the two-replay inequality of
experiment 8. The second rule sits in the leaf family of the first. -/
example {β : Type v'} (pre : FreeM P α) (res : α → FreeM P β) :
    Selected (Disp.one P) (fun x => FreeM.Path (res x) × FreeM.Path (res x)) pre ≃
      Σ p : FreeM.Path pre,
        FreeM.Path (res (FreeM.output pre p)) × FreeM.Path (res (FreeM.output pre p)) :=
  pathSigmaEquiv _ pre

/-! ## A fork is a rule change at a prefix -/

/-- Two different answers at the first request, and a path below each. -/
def TwoHere : FreeM P α → Type uB
  | .pure _ => PEmpty
  | .liftBind a rest =>
    Σ p : {p : P.B a × P.B a // p.1 ≠ p.2}, FreeM.Path (rest p.1.1) × FreeM.Path (rest p.1.2)

/-- The fork of experiment 4: two different answers at the first request with a path below each,
or a common answer and a fork below it. -/
def Fork : FreeM P α → Type uB
  | .pure _ => PEmpty
  | .liftBind a rest => TwoHere (FreeM.liftBind a rest) ⊕ Σ b, Fork (rest b)

/-- A fork is a cursor, then two different answers at the request it stops at, then a path below
each. -/
def forkEquiv : (t : FreeM P α) → Fork t ≃ After TwoHere t
  | .pure x => (afterPureEquiv TwoHere x).symm
  | .liftBind a rest =>
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun b => forkEquiv (rest b))).trans
      (afterNodeEquiv TwoHere a rest).symm

/-! ## Sampled answers -/

/-- Below a request with `n` sampled answers, the leaves are indexed by `Fin n` and a leaf of the
subtree at that index. An answer that was sampled twice has two subtrees. -/
def leafSampleEquiv (F : α → Type uF) (a : P.A) (rest : P.B a → FreeM P α) (n : ℕ)
    (f : Fin n → P.B a)
    (k : (b : P.B a) → {i : Fin n // f i = b} → Selected (Disp.sample P) F (rest b)) :
    Selected.Leaf (Disp.sample P) F (FreeM.liftBind a rest) ⟨⟨n, f⟩, k⟩ ≃
      Σ i : Fin n, Selected.Leaf (Disp.sample P) F (rest (f i)) (k (f i) ⟨i, rfl⟩) where
  toFun := fun ⟨_, ⟨i, h⟩, l⟩ => ⟨i, by subst h; exact l⟩
  invFun := fun ⟨i, l⟩ => ⟨f i, ⟨i, rfl⟩, l⟩
  left_inv := by rintro ⟨_, ⟨i, rfl⟩, l⟩; rfl
  right_inv _ := rfl

section Axioms

#print axioms Selected.Leaf.path
#print axioms Selected.Leaf.value
#print axioms pathSigmaEquiv
#print axioms cursorEquiv
#print axioms allEquiv
#print axioms bindEquiv
#print axioms forkEquiv
#print axioms leafSampleEquiv

end Axioms

end Spike
