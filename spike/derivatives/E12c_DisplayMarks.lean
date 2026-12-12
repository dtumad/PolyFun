import PolyFun.PFunctor.Derivative
import PolyFun.PFunctor.Display.Chart
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum

/-!
# Experiment 12, on displays (spike): marks without a structure of their own

Spike file, not library code. Experiment 12 used a structure `Marking` beside `PFunctor.Display`.
This file asks what it costs to state the same instances on `Display` itself, with one new
definition, the unmarked half.

* `unmarked S` is the polynomial of the answers a configuration does not mark, over the positions
  of `Display.total S`.
* `ofMarks` makes a display from a predicate, as `Display.ofPredicates` does. Two lemmas read its
  marked and unmarked answers as subtypes (`ofMarksTotalBEquiv`, `ofMarksUnmarkedBEquiv`); they
  are the only place where `PLift` shows.
* `derivativeEquiv`: the unmarked half of one mark is `derivative P`, with the identity on
  positions. With `Marking` this was `rfl`.
* `pointingEquiv`: the pointing, with no hypothesis.
* `andThenUnmarkedEquiv`: marking again among the unmarked answers, with no hypothesis, and for
  fibres that are types.
-/

universe uA uB uC uD uC' uD' u v

namespace Spike

open PFunctor

variable {P : PFunctor.{uA, uB}}

namespace DisplayMarks

/-- The answers a configuration does not mark, as a polynomial over the positions of
`Display.total`. -/
def unmarked (S : Display.{uA, uB, uC, uD} P) : PFunctor.{max uA uC, uB} :=
  ⟨Σ a, S.position a, fun x => {b : P.B x.1 // IsEmpty (S.direction x.1 x.2 b)}⟩

/-- A marked layer: a value of `U` at each mark and a value of `V` at each unmarked answer. -/
def Obj₂ (S : Display.{uA, uB, uC, uD} P) (U : Type u) (V : Type v) :=
  Σ x : (Σ a, S.position a), (S.total.B x → U) × ((unmarked S).B x → V)

/-- Marks given by a predicate. -/
def ofMarks (config : P.A → Type uC) (marked : (a : P.A) → config a → P.B a → Prop) :
    Display.{uA, uB, uC, 0} P :=
  ⟨config, fun a c b => PLift (marked a c b)⟩

/-- The marks of a predicate are the answers that satisfy it. -/
def ofMarksTotalBEquiv (config : P.A → Type uC)
    (marked : (a : P.A) → config a → P.B a → Prop) (x : Σ a, config a) :
    (ofMarks config marked).total.B x ≃ {b : P.B x.1 // marked x.1 x.2 b} :=
  Equiv.sigmaPLiftEquivSubtype _

/-- The unmarked answers of a predicate are the answers that do not satisfy it. -/
def ofMarksUnmarkedBEquiv (config : P.A → Type uC)
    (marked : (a : P.A) → config a → P.B a → Prop) (x : Σ a, config a) :
    (unmarked (ofMarks config marked)).B x ≃ {b : P.B x.1 // ¬ marked x.1 x.2 b} :=
  Equiv.subtypeEquivRight fun _ => isEmpty_plift.trans isEmpty_Prop

/-- One marked answer. -/
def one (P : PFunctor.{uA, uB}) : Display.{uA, uB, uB, 0} P :=
  ofMarks P.B fun _ c b => b = c

/-- The unmarked half of one mark is the derivative, with the same positions. -/
def derivativeEquiv (P : PFunctor.{uA, uB}) : unmarked (one P) ≃ₚ derivative P where
  equivA := Equiv.refl _
  equivB x := ofMarksUnmarkedBEquiv P.B (fun _ c b => b = c) x

/-- The pointing: one marked value and a one-hole context. No hypothesis. -/
def pointingEquiv (P : PFunctor.{uA, uB}) (U : Type u) (V : Type v) :
    Obj₂ (one P) U V ≃ U × (derivative P).Obj V :=
  (Equiv.sigmaCongrRight fun (x : Σ a, P.B a) =>
    Equiv.prodCongr
      ((Equiv.arrowCongr (ofMarksTotalBEquiv P.B (fun _ c b => b = c) x) (Equiv.refl U)).trans
        (Equiv.funUnique {b : P.B x.1 // b = x.2} U))
      (Equiv.arrowCongr (ofMarksUnmarkedBEquiv P.B (fun _ c b => b = c) x)
        (Equiv.refl V))).trans
    ⟨fun y => (y.2.1, ⟨y.1, y.2.2⟩), fun y => ⟨y.2.1, y.1, y.2.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- Mark with `S`, then mark the unmarked answers with `T`. A mark of the result is a mark of `S`
or a mark of `T`. -/
def andThen (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{max uA uC, uB, uC', uD'} (unmarked S)) :
    Display.{uA, uB, max uC uC', max uD uD'} P where
  position a := Σ c : S.position a, T.position ⟨a, c⟩
  direction a c b :=
    S.direction a c.1 b ⊕
      (Σ' h : IsEmpty (S.direction a c.1 b), T.direction ⟨a, c.1⟩ c.2 ⟨b, h⟩)

/-- After marking twice, the unmarked answers are those of the second marking. No hypothesis. -/
def andThenUnmarkedEquiv (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{max uA uC, uB, uC', uD'} (unmarked S)) :
    unmarked (andThen S T) ≃ₚ unmarked T where
  equivA := (Equiv.sigmaAssoc fun a c => T.position ⟨a, c⟩).symm
  equivB x :=
    (Equiv.subtypeEquivRight fun b =>
      (⟨fun hE => ⟨(isEmpty_sum.1 hE).1,
          ⟨fun d => (isEmpty_sum.1 hE).2.false ⟨(isEmpty_sum.1 hE).1, d⟩⟩⟩,
        fun ⟨hS, hT⟩ => isEmpty_sum.2 ⟨hS, ⟨fun d => hT.false d.2⟩⟩⟩ :
        IsEmpty ((andThen S T).direction x.1 x.2 b) ↔
          ∃ h : IsEmpty (S.direction x.1 x.2.1 b),
            IsEmpty (T.direction ⟨x.1, x.2.1⟩ x.2.2 ⟨b, h⟩))).trans
      (Equiv.subtypeSubtypeEquivSubtypeExists
        (fun b : P.B x.1 => IsEmpty (S.direction x.1 x.2.1 b))
        fun b' => IsEmpty (T.direction ⟨x.1, x.2.1⟩ x.2.2 b')).symm

/-- Two ordered marks: one mark, then one among the rest. -/
def two (P : PFunctor.{uA, uB}) : Display.{uA, uB, uB, 0} P :=
  andThen (one P) (one (unmarked (one P)))

/-- The unmarked half of two ordered marks is the derivative of the unmarked half of one. -/
def twoUnmarkedEquiv (P : PFunctor.{uA, uB}) :
    unmarked (two P) ≃ₚ derivative (unmarked (one P)) :=
  (andThenUnmarkedEquiv (one P) (one (unmarked (one P)))).trans
    (derivativeEquiv (unmarked (one P)))

end DisplayMarks

section Axioms

#print axioms DisplayMarks.derivativeEquiv
#print axioms DisplayMarks.pointingEquiv
#print axioms DisplayMarks.andThenUnmarkedEquiv
#print axioms DisplayMarks.twoUnmarkedEquiv

end Axioms

end Spike
