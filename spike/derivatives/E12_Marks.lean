import PolyFun.PFunctor.Derivative
import PolyFun.PFunctor.Display.Chart
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum

/-!
# Experiment 12 (spike): marks on one request

Spike file, not library code. Question: is one definition enough for the derivative, the
pointing, several holes and the split of `P.Obj (U ⊕ V)`?

A *marking* of `P` gives, at each position, a type of configurations, and for each configuration
a set of marked directions. Marked directions feed one variable and the others feed a second.

* `Marking`: the candidate, with marks as propositions.
* `Marking.one`: one mark. Its unmarked half is `PFunctor.derivative` by `rfl`.
* `Marking.andThen`: mark again among the unmarked directions. Iterating `one` gives the higher
  derivatives.
* `Marking.all`: every Boolean label. It splits `P.Obj (U ⊕ V)`.
* `Marking.toDisplay`: a marking is a `PFunctor.Display` whose direction fibres are propositions.

Each statement takes a decidability hypothesis only where its data needs one.
-/

universe u v w uA uB uC uD

namespace Spike

open PFunctor

/-! ## Type-level lemmas

Neither is in Mathlib under a name found by search. Both are candidates for staging. -/

/-- A function into a sum is a Boolean label on its domain with a function on each part. -/
def arrowSumEquiv (β : Type u) (U : Type v) (V : Type w) :
    (β → U ⊕ V) ≃
      Σ m : β → Bool, ({b : β // m b = true} → U) × ({b : β // ¬ m b = true} → V) where
  toFun f := ⟨fun b => (f b).isLeft, fun b => (f b.1).getLeft b.2,
    fun b => (f b.1).getRight (by simpa using b.2)⟩
  invFun x b := if h : x.1 b = true then .inl (x.2.1 ⟨b, h⟩) else .inr (x.2.2 ⟨b, h⟩)
  left_inv f := by
    funext b
    cases h : f b <;> simp [h]
  right_inv := by
    rintro ⟨m, f, g⟩
    have hm : (fun b => (if h : m b = true then (Sum.inl (f ⟨b, h⟩) : U ⊕ V)
        else .inr (g ⟨b, h⟩)).isLeft) = m := by
      funext b
      by_cases h : m b = true <;> simp [h]
    have key : ∀ (m' : β → Bool) (_ : m' = m) (f' : {b : β // m' b = true} → U)
        (g' : {b : β // ¬ m' b = true} → V),
        (∀ b (h : m' b = true) (h₀ : m b = true), f' ⟨b, h⟩ = f ⟨b, h₀⟩) →
        (∀ b (h : ¬ m' b = true) (h₀ : ¬ m b = true), g' ⟨b, h⟩ = g ⟨b, h₀⟩) →
        (⟨m', f', g'⟩ : Σ m : β → Bool, ({b : β // m b = true} → U) ×
          ({b : β // ¬ m b = true} → V)) = ⟨m, f, g⟩ := by
      rintro m' rfl f' g' hf hg
      have hf' : f' = f := funext fun b => hf b.1 b.2 b.2
      have hg' : g' = g := funext fun b => hg b.1 b.2 b.2
      rw [hf', hg']
    exact key _ hm _ _ (fun b _ h₀ => (Sum.getLeft_eq_iff _).2 (dite_eq_left h₀))
      (fun b _ h₀ => (Sum.getRight_eq_iff _).2 (dite_eq_right h₀))

/-- Choice: a family of dependent pairs is a choice of first components with a family of
second components over it. -/
def piSigmaEquiv {α : Type u} (β : α → Type v) (γ : (a : α) → β a → Type w) :
    ((a : α) → Σ b : β a, γ a b) ≃ Σ f : (a : α) → β a, (a : α) → γ a (f a) where
  toFun g := ⟨fun a => (g a).1, fun a => (g a).2⟩
  invFun x a := ⟨x.1 a, x.2 a⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## Markings -/

/-- A marking of `P`: at each position a type of configurations, and for each configuration
the directions it marks. -/
structure Marking (P : PFunctor.{uA, uB}) where
  /-- The configurations at a position. -/
  config : P.A → Type uC
  /-- The directions a configuration marks. -/
  marked : (a : P.A) → config a → P.B a → Prop

namespace Marking

variable {P : PFunctor.{uA, uB}}

/-- A position with a configuration. Both halves of a marking have these positions. -/
abbrev Pos (M : Marking.{uA, uB, uC} P) : Type (max uA uC) := Σ a, M.config a

/-- The marked half: the marked directions over each configuration. -/
def markedPart (M : Marking.{uA, uB, uC} P) : PFunctor.{max uA uC, uB} :=
  ⟨M.Pos, fun x => {b : P.B x.1 // M.marked x.1 x.2 b}⟩

/-- The unmarked half: the other directions over each configuration. -/
def unmarkedPart (M : Marking.{uA, uB, uC} P) : PFunctor.{max uA uC, uB} :=
  ⟨M.Pos, fun x => {b : P.B x.1 // ¬ M.marked x.1 x.2 b}⟩

/-- All directions over each configuration. -/
def whole (M : Marking.{uA, uB, uC} P) : PFunctor.{max uA uC, uB} :=
  ⟨M.Pos, fun x => P.B x.1⟩

/-- The marked polynomial in two variables: marked directions carry `U`, the others `V`. -/
def Obj₂ (M : Marking.{uA, uB, uC} P) (U : Type u) (V : Type v) : Type (max uA uB uC u v) :=
  Σ x : M.Pos, (M.markedPart.B x → U) × (M.unmarkedPart.B x → V)

/-- Forgetting the configuration is a cartesian lens: no hypothesis. -/
def forget (M : Marking.{uA, uB, uC} P) : Lens M.whole P where
  toFunA := Sigma.fst
  toFunB := fun _ b => b

instance (M : Marking.{uA, uB, uC} P) : M.forget.IsCartesian where
  bijective _ := Function.bijective_id

/-- A layer of `P` with a configuration at its position. -/
def wholeObjEquiv (M : Marking.{uA, uB, uC} P) (Y : Type v) :
    M.whole.Obj Y ≃ Σ x : P.Obj Y, M.config x.1 where
  toFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  invFun y := ⟨⟨y.1.1, y.2⟩, y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- With the same type in both variables, a marked layer is a layer with a configuration.
Gluing the two halves compares each direction with the marks, so it needs them decidable. -/
def glue (M : Marking.{uA, uB, uC} P) [∀ a c b, Decidable (M.marked a c b)] (Y : Type v) :
    M.Obj₂ Y Y ≃ M.whole.Obj Y :=
  Equiv.sigmaCongrRight fun x =>
    (Equiv.piEquivPiSubtypeProd (fun b => M.marked x.1 x.2 b) fun _ => Y).symm

/-! ### One mark: the derivative -/

/-- One marked direction at each position. -/
def one (P : PFunctor.{uA, uB}) : Marking.{uA, uB, uB} P :=
  ⟨P.B, fun _ c b => b = c⟩

instance [∀ a, DecidableEq (P.B a)] (a : P.A) (c : (one P).config a) (b : P.B a) :
    Decidable ((one P).marked a c b) :=
  inferInstanceAs (Decidable (b = (show P.B a from c)))

/-- The derivative is the unmarked half of one mark, by definition. -/
theorem one_unmarkedPart (P : PFunctor.{uA, uB}) : (one P).unmarkedPart = derivative P :=
  rfl

/-- The pointing: one marked value and a one-hole context. No hypothesis. -/
def oneObj₂Equiv (P : PFunctor.{uA, uB}) (U : Type u) (V : Type v) :
    (one P).Obj₂ U V ≃ U × (derivative P).Obj V :=
  (Equiv.sigmaCongrRight fun (x : (one P).Pos) =>
    Equiv.prodCongrLeft fun _ =>
      letI : Unique ((one P).markedPart.B x) := Unique.subtypeEq (x.2 : P.B x.1)
      Equiv.funUnique _ U).trans
    ⟨fun y => (y.2.1, ⟨y.1, y.2.2⟩), fun y => ⟨y.2.1, y.1, y.2.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- Gluing one mark is `PFunctor.Obj.plug`. -/
theorem glue_one_symm_apply [∀ a, DecidableEq (P.B a)] {Y : Type v}
    (d : (derivative P).Obj Y) (y : Y) :
    (one P).forget.mapObj ((one P).glue Y ((oneObj₂Equiv P Y Y).symm (y, d))) = d.plug y := by
  rfl

/-! ### Marking again: higher derivatives -/

/-- No marks. -/
def none (P : PFunctor.{uA, uB}) : Marking.{uA, uB, 0} P :=
  ⟨fun _ => PUnit, fun _ _ _ => False⟩

/-- Mark more directions among the unmarked ones. -/
def andThen (M : Marking.{uA, uB, uC} P) (N : Marking.{max uA uC, uB, uD} M.unmarkedPart) :
    Marking.{uA, uB, max uC uD} P where
  config a := Σ c : M.config a, N.config ⟨a, c⟩
  marked a c b := M.marked a c.1 b ∨ ∃ h : ¬ M.marked a c.1 b, N.marked ⟨a, c.1⟩ c.2 ⟨b, h⟩

/-- After marking twice, the unmarked half is the unmarked half of the second marking.
No hypothesis. -/
def andThenUnmarkedPartEquiv (M : Marking.{uA, uB, uC} P)
    (N : Marking.{max uA uC, uB, uD} M.unmarkedPart) :
    (M.andThen N).unmarkedPart ≃ₚ N.unmarkedPart where
  equivA := (Equiv.sigmaAssoc fun a c => N.config ⟨a, c⟩).symm
  equivB := fun x =>
    (Equiv.subtypeEquivRight fun b =>
      (⟨fun h => ⟨fun hm => h (Or.inl hm), fun hn => h (Or.inr ⟨_, hn⟩)⟩,
        fun h hmn => hmn.elim h.1 fun hn => h.2 hn.2⟩ :
        ¬ (M.andThen N).marked x.1 x.2 b ↔
          ∃ h : ¬ M.marked x.1 x.2.1 b, ¬ N.marked ⟨x.1, x.2.1⟩ x.2.2 ⟨b, h⟩)).trans
      (Equiv.subtypeSubtypeEquivSubtypeExists (fun b : P.B x.1 => ¬ M.marked x.1 x.2.1 b)
        fun b' => ¬ N.marked ⟨x.1, x.2.1⟩ x.2.2 b').symm

/-- Two ordered marks: one mark, then one among the rest. A configuration is an ordered pair of
distinct directions. -/
def two (P : PFunctor.{uA, uB}) : Marking.{uA, uB, uB} P :=
  (one P).andThen (one (derivative P))

example (P : PFunctor.{uA, uB}) (a : P.A) :
    (two P).config a = Σ c : P.B a, {b : P.B a // b ≠ c} :=
  rfl

/-- The second derivative is the unmarked half of two ordered marks. No hypothesis. -/
def twoUnmarkedPartEquiv (P : PFunctor.{uA, uB}) :
    (two P).unmarkedPart ≃ₚ derivative (derivative P) :=
  andThenUnmarkedPartEquiv (one P) (one (derivative P))

/-! ### All labels: functions into a sum -/

/-- Every Boolean label of the directions. -/
def all (P : PFunctor.{uA, uB}) : Marking.{uA, uB, uB} P :=
  ⟨fun a => P.B a → Bool, fun _ m b => m b = true⟩

/-- A layer with values in a sum is a marked layer for some label. No hypothesis. -/
def allObj₂Equiv (P : PFunctor.{uA, uB}) (U : Type u) (V : Type v) :
    P.Obj (U ⊕ V) ≃ (all P).Obj₂ U V :=
  (Equiv.sigmaCongrRight fun a => arrowSumEquiv (P.B a) U V).trans
    (Equiv.sigmaAssoc fun (a : P.A) (m : P.B a → Bool) =>
      ({b : P.B a // m b = true} → U) × ({b : P.B a // ¬ m b = true} → V)).symm

/-! ### Markings and displays -/

/-- A marking is a display whose fibres over directions are propositions. -/
def toDisplay (M : Marking.{uA, uB, uC} P) : Display.{uA, uB, uC, 0} P :=
  ⟨M.config, fun a c b => PLift (M.marked a c b)⟩

/-- A display marks the directions that have a displayed direction above them. -/
def ofDisplay (S : Display.{uA, uB, uC, uD} P) : Marking.{uA, uB, uC} P :=
  ⟨S.position, fun a c b => Nonempty (S.direction a c b)⟩

/-- The total polynomial of the display is the marked half. -/
def toDisplayTotalEquiv (M : Marking.{uA, uB, uC} P) : M.toDisplay.total ≃ₚ M.markedPart where
  equivA := Equiv.refl _
  equivB := fun _ => ⟨fun d => ⟨d.1, d.2.down⟩, fun b => ⟨b.1, ⟨b.2⟩⟩, fun _ => rfl, fun _ => rfl⟩

/-- The display's node operator at a constant family is the marked half at one position. -/
def toDisplayObjEquiv (M : Marking.{uA, uB, uC} P) {E : Type w} (U : Type u) (x : P.Obj E) :
    M.toDisplay.Obj (fun _ => U) x ≃
      Σ c : M.config x.1, ({b : P.B x.1 // M.marked x.1 c b} → U) :=
  Equiv.sigmaCongrRight fun _ =>
    ⟨fun f b => f b.1 ⟨b.2⟩, fun f b d => f ⟨b, d.down⟩, fun _ => rfl, fun _ => rfl⟩

theorem ofDisplay_toDisplay_marked (M : Marking.{uA, uB, uC} P) (a : P.A) (c : M.config a)
    (b : P.B a) : (ofDisplay M.toDisplay).marked a c b ↔ M.marked a c b :=
  ⟨fun ⟨h⟩ => h.down, fun h => ⟨⟨h⟩⟩⟩

/-! ## Experiment 13: substitution

`comp` marks a composite. `subst` substitutes one polynomial at the marked directions and another
at the unmarked ones. The unmarked half of a composite marking is such a substitution: a lens
with no hypothesis, cartesian, and an equivalence once the outer marks are decidable. The chain
rule is the case of one mark in each layer. -/

universe uA₁ uB₁ uA₂ uB₂ uC₁

/-- Mark a composite: a configuration of the outer layer and, at each marked outer direction, a
configuration of the inner layer there. A direction of the composite is marked when its outer
part is marked and its inner part is marked by the configuration there. -/
def comp {Q : PFunctor.{uA₁, uB₁}} (M : Marking.{uA, uB, uC} P) (N : Marking.{uA₁, uB₁, uC₁} Q) :
    Marking.{max uA uA₁ uB, max uB uB₁, max uB uC uC₁} (P ◃ Q) where
  config x := Σ c : M.config x.1, (b : P.B x.1) → M.marked x.1 c b → N.config (x.2 b)
  marked x c d := ∃ h : M.marked x.1 c.1 d.1, N.marked (x.2 d.1) (c.2 d.1 h) d.2

/-- Substitute `R` at the marked directions and `S` at the unmarked ones. -/
def subst (M : Marking.{uA, uB, uC} P) (R : PFunctor.{uA₁, uB₁}) (S : PFunctor.{uA₂, uB₂}) :
    PFunctor.{max uA uB uC uA₁ uA₂, max uB uB₁ uB₂} where
  A := Σ x : M.Pos, (M.markedPart.B x → R.A) × (M.unmarkedPart.B x → S.A)
  B y := (Σ b : M.markedPart.B y.1, R.B (y.2.1 b)) ⊕ (Σ b : M.unmarkedPart.B y.1, S.B (y.2.2 b))

/-- The unmarked half of a composite marking, as a substitution into the outer marking: the
inner unmarked half at marked outer directions, the whole inner polynomial at the others.
No hypothesis. -/
def compUnmarkedLens {Q : PFunctor.{uA₁, uB₁}} (M : Marking.{uA, uB, uC} P)
    (N : Marking.{uA₁, uB₁, uC₁} Q) :
    Lens (M.comp N).unmarkedPart (M.subst N.unmarkedPart Q) where
  toFunA x := ⟨⟨x.1.1, x.2.1⟩, fun b => ⟨x.1.2 b.1, x.2.2 b.1 b.2⟩, fun b => x.1.2 b.1⟩
  toFunB _
    | .inl d => ⟨⟨d.1.1, d.2.1⟩, fun hn => d.2.2 hn.2⟩
    | .inr d => ⟨⟨d.1.1, d.2⟩, fun hn => d.1.2 hn.1⟩

/-- The lens is a bijection on the directions of each position. A `Prop`, so the case split on
whether the outer direction is marked is classical. -/
instance compUnmarkedLens.instIsCartesian {Q : PFunctor.{uA₁, uB₁}}
    (M : Marking.{uA, uB, uC} P) (N : Marking.{uA₁, uB₁, uC₁} Q) :
    (compUnmarkedLens M N).IsCartesian where
  bijective x := by
    constructor
    · rintro (⟨⟨b, hb⟩, ⟨d, hd⟩⟩ | ⟨⟨b, hb⟩, d⟩) (⟨⟨b', hb'⟩, ⟨d', hd'⟩⟩ | ⟨⟨b', hb'⟩, d'⟩) h
      all_goals
        obtain ⟨rfl, hdd⟩ := Sigma.mk.inj_iff.mp (congrArg Subtype.val h)
        obtain rfl := eq_of_heq hdd
      · rfl
      · exact absurd hb hb'
      · exact absurd hb' hb
      · rfl
    · rintro ⟨⟨b, d⟩, hd⟩
      by_cases hm : M.marked x.1.1 x.2.1 b
      · exact ⟨.inl ⟨⟨b, hm⟩, ⟨d, fun hn => hd ⟨hm, hn⟩⟩⟩, rfl⟩
      · exact ⟨.inr ⟨⟨b, hm⟩, d⟩, rfl⟩

/-! ### The chain rule as the case of one mark in each layer -/

/-- One mark in each layer is one mark in the composite. No hypothesis. -/
def oneCompOneUnmarkedEquiv (P : PFunctor.{uA, uB}) (Q : PFunctor.{uA₁, uB₁}) :
    ((one P).comp (one Q)).unmarkedPart ≃ₚ derivative (P ◃ Q) where
  equivA := Equiv.sigmaCongrRight fun x => Equiv.sigmaCongrRight fun c =>
    ⟨fun g => g c rfl, fun y b h => h ▸ y,
      fun g => funext fun b => funext fun h => by subst h; rfl, fun _ => rfl⟩
  equivB := fun x => Equiv.subtypeEquivRight fun d => not_congr <| by
    obtain ⟨b, d'⟩ := d
    constructor
    · rintro ⟨h, h'⟩
      change b = x.2.1 at h
      subst h
      exact congrArg (Sigma.mk x.2.1) h'
    · intro h
      obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.mp h
      exact ⟨rfl, eq_of_heq hd⟩

/-- Substituting into one mark: `R` at the mark, `S` elsewhere. No hypothesis. -/
def oneSubstEquiv (P : PFunctor.{uA, uB}) (R : PFunctor.{uA₁, uB₁}) (S : PFunctor.{uA₂, uB₂}) :
    (one P).subst R S ≃ₚ
      ((derivative P ◃ S) * R : PFunctor.{max uA uB uA₁ uA₂, max uB uB₁ uB₂}) where
  equivA :=
    { toFun := fun y => (⟨y.1, y.2.2⟩, y.2.1 ⟨y.1.2, rfl⟩)
      invFun := fun z => ⟨z.1.1, fun _ => z.2, z.1.2⟩
      left_inv := fun ⟨i, g₁, g₂⟩ =>
        congrArg (fun g => (⟨i, g, g₂⟩ : ((one P).subst R S).A))
          (funext fun b => congrArg g₁ (Subtype.ext b.2.symm))
      right_inv := fun _ => rfl }
  equivB := fun y =>
    (Equiv.sumComm _ _).trans <| Equiv.sumCongr (Equiv.refl _) <|
      letI : Unique ((one P).markedPart.B y.1) := Unique.subtypeEq (y.1.2 : P.B y.1.1)
      Equiv.uniqueSigma fun b => R.B (y.2.1 b)

/-- The chain rule lens, derived: one mark in the composite is one mark in each layer, the
substitution lens, then the substitution into one mark. No hypothesis. -/
def derivativeCompOfMarks (P : PFunctor.{uA, uB}) (Q : PFunctor.{uA₁, uB₁}) :
    Lens (derivative (P ◃ Q))
      ((derivative P ◃ Q) * derivative Q : PFunctor.{max uA uA₁ uB uB₁, max uB uB₁}) :=
  let e₁ := oneCompOneUnmarkedEquiv P Q
  let e₂ := oneSubstEquiv P (derivative Q) Q
  (⟨e₂.equivA, fun a => (e₂.equivB a).symm⟩ : Lens _ _) ∘ₗ compUnmarkedLens (one P) (one Q) ∘ₗ
    (⟨e₁.symm.equivA, fun a => (e₁.symm.equivB a).symm⟩ : Lens _ _)

/-- The derived lens has the positions map of `PFunctor.Lens.derivativeComp`. -/
example (P : PFunctor.{uA, uB}) (Q : PFunctor.{uA₁, uB₁}) (x : (derivative (P ◃ Q)).A) :
    (derivativeCompOfMarks P Q).toFunA x = (Lens.derivativeComp P Q).toFunA x :=
  rfl

end Marking

end Spike

section Axioms
open Spike Spike.Marking
#print axioms Spike.arrowSumEquiv
#print axioms Spike.Marking.one_unmarkedPart
#print axioms Spike.Marking.oneObj₂Equiv
#print axioms Spike.Marking.glue_one_symm_apply
#print axioms Spike.Marking.andThenUnmarkedPartEquiv
#print axioms Spike.Marking.twoUnmarkedPartEquiv
#print axioms Spike.Marking.allObj₂Equiv
#print axioms Spike.Marking.toDisplayTotalEquiv
#print axioms Spike.Marking.compUnmarkedLens
#print axioms Spike.Marking.compUnmarkedLens.instIsCartesian
#print axioms Spike.Marking.oneCompOneUnmarkedEquiv
#print axioms Spike.Marking.oneSubstEquiv
#print axioms Spike.Marking.derivativeCompOfMarks
end Axioms
