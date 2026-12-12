import PolyFun.PFunctor.Basic
import PolyFun.PFunctor.Lens.Cartesian
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.Card

/-!
# Experiment 1 (spike): the one-layer calculus

Spike file, not library code. It compares ways to define the derivative of a polynomial functor:

* `S`: the canonical derivative, with the complement of a direction as a subtype.
* `H`: a presentation of the derivative chosen by instances, so that the rules compute.
* `K`: several holes at one position, as an embedding with one complement.

Each rule is stated at the weakest hypothesis found. A rule that is a `Prop` never takes a
decidability instance; a definition takes one only when its data needs it.
-/

universe u v w uA uB uA₁ uA₂ uB₁ uB₂

namespace Spike

open PFunctor

/-! ## Complements of a point -/

/-- The complement of a left point in a sum type. -/
def subtypeNeInl {α : Type u} {β : Type v} (a : α) :
    {d : α ⊕ β // d ≠ .inl a} ≃ {x : α // x ≠ a} ⊕ β where
  toFun d := match d with
    | ⟨.inl x, h⟩ => .inl ⟨x, fun e => h (congrArg Sum.inl e)⟩
    | ⟨.inr y, _⟩ => .inr y
  invFun s := match s with
    | .inl x => ⟨.inl x.1, fun e => x.2 (Sum.inl.inj e)⟩
    | .inr y => ⟨.inr y, Sum.inr_ne_inl⟩
  left_inv := by rintro ⟨x | y, h⟩ <;> rfl
  right_inv := by rintro (⟨x, h⟩ | y) <;> rfl

/-- The complement of a right point in a sum type. -/
def subtypeNeInr {α : Type u} {β : Type v} (b : β) :
    {d : α ⊕ β // d ≠ .inr b} ≃ α ⊕ {y : β // y ≠ b} where
  toFun d := match d with
    | ⟨.inl x, _⟩ => .inl x
    | ⟨.inr y, h⟩ => .inr ⟨y, fun e => h (congrArg Sum.inr e)⟩
  invFun s := match s with
    | .inl x => ⟨.inl x, Sum.inl_ne_inr⟩
    | .inr y => ⟨.inr y.1, fun e => y.2 (Sum.inr.inj e)⟩
  left_inv := by rintro ⟨x | y, h⟩ <;> rfl
  right_inv := by rintro (x | ⟨y, h⟩) <;> rfl

/-- The two ways to differ from `⟨u, c⟩` in a sigma type: differ in the first component, or
agree there and differ in the second. This map needs no hypothesis. -/
def sigmaNeMap {α : Type u} {β : α → Type v} (u : α) (c : β u) :
    (Σ b : {b : α // b ≠ u}, β b.1) ⊕ {c' : β u // c' ≠ c} → {d : Σ a, β a // d ≠ ⟨u, c⟩}
  | .inl d => ⟨⟨d.1.1, d.2⟩, fun e => d.1.2 (congrArg Sigma.fst e)⟩
  | .inr c' => ⟨⟨u, c'.1⟩, fun e => c'.2 (sigma_mk_injective e)⟩

/-- `sigmaNeMap` is a bijection. A `Prop`, so no decidability instance. -/
theorem sigmaNeMap_bijective {α : Type u} {β : α → Type v} (u : α) (c : β u) :
    Function.Bijective (sigmaNeMap u c) := by
  constructor
  · rintro (⟨⟨b, hb⟩, c₁⟩ | ⟨c₁, h₁⟩) (⟨⟨b', hb'⟩, c₂⟩ | ⟨c₂, h₂⟩) h
    all_goals have h' := congrArg Subtype.val h
    all_goals simp only [sigmaNeMap] at h'
    · obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.mp h'
      obtain rfl := eq_of_heq h''
      rfl
    · exact absurd (Sigma.mk.inj_iff.mp h').1 hb
    · exact absurd (Sigma.mk.inj_iff.mp h').1.symm hb'
    · obtain rfl := sigma_mk_injective h'
      rfl
  · rintro ⟨⟨u', c'⟩, h⟩
    by_cases hu : u' = u
    · subst hu
      exact ⟨.inr ⟨c', fun e => h (by rw [e])⟩, rfl⟩
    · exact ⟨.inl ⟨⟨u', hu⟩, c'⟩, rfl⟩

/-- The complement of a point in a sigma type, as an equivalence. Its forward map compares
first components, so it takes a decidability instance on the base. -/
noncomputable def subtypeNeSigma {α : Type u} {β : α → Type v} (u : α) (c : β u) :
    {d : Σ a, β a // d ≠ ⟨u, c⟩} ≃ (Σ b : {b : α // b ≠ u}, β b.1) ⊕ {c' : β u // c' ≠ c} :=
  (Equiv.ofBijective _ (sigmaNeMap_bijective u c)).symm

/-! ## Style S: the canonical derivative -/

namespace S

/-- Pointing: a position with one direction singled out. All directions stay. -/
@[implicit_reducible] def point (P : PFunctor.{uA, uB}) : PFunctor.{max uA uB, uB} :=
  ⟨P.Idx, fun i => P.B i.1⟩

/-- The derivative: a position with one direction taken out. -/
@[implicit_reducible] def deriv (P : PFunctor.{uA, uB}) : PFunctor.{max uA uB, uB} :=
  ⟨P.Idx, fun i => {b : P.B i.1 // b ≠ i.2}⟩

/-! ### Rules that need no hypothesis -/

/-- Sum rule. The direction side is `Equiv.refl`. -/
def derivAdd (P : PFunctor.{uA₁, uB}) (Q : PFunctor.{uA₂, uB}) :
    deriv (P + Q : PFunctor.{max uA₁ uA₂, uB}) ≃ₚ
      (deriv P + deriv Q : PFunctor.{max uA₁ uA₂ uB, uB}) where
  equivA := Equiv.sumSigmaDistrib _
  equivB := fun ⟨x, _⟩ => match x with
    | .inl _ => Equiv.refl _
    | .inr _ => Equiv.refl _

/-- Leibniz rule. -/
def derivMul (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂}) :
    deriv (P * Q : PFunctor.{max uA₁ uA₂, max uB₁ uB₂}) ≃ₚ
      (deriv P * Q + P * deriv Q : PFunctor.{max uA₁ uA₂ uB₁ uB₂, max uB₁ uB₂}) where
  equivA :=
    { toFun := fun x => match x with
        | ⟨(a, a'), .inl b⟩ => .inl (⟨a, b⟩, a')
        | ⟨(a, a'), .inr b'⟩ => .inr (a, ⟨a', b'⟩)
      invFun := fun s => match s with
        | .inl (⟨a, b⟩, a') => ⟨(a, a'), .inl b⟩
        | .inr (a, ⟨a', b'⟩) => ⟨(a, a'), .inr b'⟩
      left_inv := by rintro ⟨⟨a, a'⟩, b | b'⟩ <;> rfl
      right_inv := by rintro (⟨⟨a, b⟩, a'⟩ | ⟨a, ⟨a', b'⟩⟩) <;> rfl }
  equivB := fun x => match x with
    | ⟨(_, _), .inl b⟩ => subtypeNeInl b
    | ⟨(_, _), .inr b'⟩ => subtypeNeInr b'

/-- The derivative of a constant has no positions. -/
def derivC (A : Type uA) : deriv (C.{uA, uB} A) ≃ₚ (0 : PFunctor.{v, uB}) where
  equivA := ⟨fun i => i.2.elim, fun e => e.elim, fun i => i.2.elim, fun e => e.elim⟩
  equivB := fun i => i.2.elim

/-- The derivative of the variable is `1`. -/
def derivY : deriv y.{uA, uB} ≃ₚ (1 : PFunctor.{v, uB}) where
  equivA := ⟨fun _ => PUnit.unit, fun _ => ⟨PUnit.unit, PUnit.unit⟩, fun _ => rfl, fun _ => rfl⟩
  equivB := fun _ => ⟨fun b => (b.2 rfl).elim, fun e => e.elim, fun b => (b.2 rfl).elim,
    fun e => e.elim⟩

/-- Power rule at a finite arity: `(A y^(n+1))′ ≅ (A × (n+1)) y^n`. -/
def derivMonomialFin (A : Type uA) (n : ℕ) :
    deriv (monomial A (Fin (n + 1))) ≃ₚ monomial (A × Fin (n + 1)) (Fin n) where
  equivA := ⟨fun i => (i.1, i.2), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  equivB := fun i => (finSuccAboveEquiv i.2).symm

/-- Chain rule, the map that always exists: a hole in a composite is a hole in the outer layer
at `u` together with a hole in the inner layer plugged there. -/
def derivCompLens (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂}) :
    Lens (deriv (P ◃ Q))
      (deriv P ◃ Q * deriv Q : PFunctor.{max uA₁ uA₂ uB₁ uB₂, max uB₁ uB₂}) where
  toFunA := fun x => (⟨⟨x.1.1, x.2.1⟩, fun b => x.1.2 b.1⟩, ⟨x.1.2 x.2.1, x.2.2⟩)
  toFunB := fun x => sigmaNeMap (β := fun u => Q.B (x.1.2 u)) x.2.1 x.2.2

/-- The chain map is cartesian. This is a `Prop`, so it needs no decidability instance. -/
theorem derivCompLens_toFunB_bijective (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂})
    (x : (deriv (P ◃ Q)).A) : Function.Bijective ((derivCompLens P Q).toFunB x) := by
  obtain ⟨⟨a, f⟩, ⟨u, c⟩⟩ := x
  exact sigmaNeMap_bijective (β := fun u => Q.B (f u)) u c

/-- The chain map is a bijection on positions: a position of `P ◃ Q` with a hole at `(u, c)`
is an outer hole at `u`, the inner positions elsewhere, and an inner hole. -/
theorem derivCompLens_toFunA_bijective (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂}) :
    Function.Bijective (derivCompLens P Q).toFunA := by
  classical
  constructor
  · rintro ⟨⟨a, f⟩, ⟨u, c⟩⟩ ⟨⟨a', f'⟩, ⟨u', c'⟩⟩ h
    dsimp only [derivCompLens] at h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨h₁₁, h₁₂⟩ := Sigma.mk.inj_iff.mp h₁
    obtain ⟨rfl, hu⟩ := Sigma.mk.inj_iff.mp h₁₁
    obtain rfl := eq_of_heq hu
    have hrest : ∀ b : {b // b ≠ u}, f b.1 = f' b.1 := fun b => congrFun (eq_of_heq h₁₂) b
    obtain ⟨hfu, hc⟩ := Sigma.mk.inj_iff.mp h₂
    have hf : f = f' := by
      funext b
      by_cases hb : b = u
      · subst hb; exact hfu
      · exact hrest ⟨b, hb⟩
    subst hf
    obtain rfl := eq_of_heq hc
    rfl
  · rintro ⟨⟨⟨a, u⟩, g⟩, ⟨a', c⟩⟩
    have hfu : (if h : u = u then a' else g ⟨u, h⟩) = a' := by simp
    refine ⟨⟨⟨a, fun b => if h : b = u then a' else g ⟨b, h⟩⟩, ⟨u, cast (congrArg Q.B hfu.symm) c⟩⟩, ?_⟩
    dsimp only [derivCompLens]
    refine Prod.ext (Sigma.ext rfl (heq_of_eq ?_)) (Sigma.ext hfu (cast_heq _ _))
    funext b
    simp [b.2]

/-- Chain rule as an equivalence. A computable inverse compares outer directions with the
hole; this spike takes the inverse from bijectivity. -/
noncomputable def derivComp (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂}) :
    deriv (P ◃ Q) ≃ₚ
      (deriv P ◃ Q * deriv Q : PFunctor.{max uA₁ uA₂ uB₁ uB₂, max uB₁ uB₂}) where
  equivA := Equiv.ofBijective _ (derivCompLens_toFunA_bijective P Q)
  equivB := fun x => (Equiv.ofBijective _ (derivCompLens_toFunB_bijective P Q x)).symm

/-! ### Pointing against the derivative -/

/-- Unplugging: from a pointed position, forget which direction was singled out among the
others. The backward map puts the hole back. No hypothesis. -/
def pointLens (P : PFunctor.{uA, uB}) : Lens (point P) (deriv P * y.{0, uB}) where
  toFunA := fun i => (i, PUnit.unit)
  toFunB := fun i d => match d with
    | .inl b => b.1
    | .inr _ => i.2

/-- Pointing is `y · P′`: computing this equivalence compares directions with the hole. -/
def pointEquiv (P : PFunctor.{uA, uB}) [∀ a, DecidableEq (P.B a)] :
    point P ≃ₚ deriv P * y.{0, uB} where
  equivA := ⟨fun i => (i, PUnit.unit), fun p => p.1, fun _ => rfl, fun _ => rfl⟩
  equivB := fun i =>
    { toFun := fun (b : P.B i.1) => if h : b = i.2 then .inr PUnit.unit else .inl ⟨b, h⟩
      invFun := (pointLens P).toFunB i
      left_inv := fun (b : P.B i.1) => by
        by_cases h : b = i.2 <;> simp [h, pointLens]
      right_inv := by
        rintro (⟨b, hb⟩ | _)
        · simp only [pointLens]
          exact dif_neg hb
        · simp [pointLens] }

/-- A pointed layer is a layer with a chosen direction. No hypothesis. -/
def pointObjEquiv (P : PFunctor.{uA, uB}) (X : Type w) :
    (point P).Obj X ≃ Σ x : P.Obj X, P.B x.1 where
  toFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  invFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unplugging a layer at a direction: the context and the element that was there. -/
def unplug (P : PFunctor.{uA, uB}) {X : Type w} (x : P.Obj X) (b : P.B x.1) :
    (deriv P).Obj X × X :=
  (⟨⟨x.1, b⟩, fun b' => x.2 b'.1⟩, x.2 b)

/-- Plugging an element into a context. Building the function compares directions. -/
def plug (P : PFunctor.{uA, uB}) [∀ a, DecidableEq (P.B a)] {X : Type w}
    (c : (deriv P).Obj X) (x : X) : P.Obj X :=
  ⟨c.1.1, fun b => if h : b = c.1.2 then x else c.2 ⟨b, h⟩⟩

theorem plug_unplug (P : PFunctor.{uA, uB}) [∀ a, DecidableEq (P.B a)] {X : Type w}
    (x : P.Obj X) (b : P.B x.1) : plug P (unplug P x b).1 (unplug P x b).2 = x := by
  obtain ⟨a, f⟩ := x
  simp only [plug, unplug]
  congr 1
  funext b'
  by_cases h : b' = b
  · simp [h]
  · simp [h]

theorem unplug_plug (P : PFunctor.{uA, uB}) [∀ a, DecidableEq (P.B a)] {X : Type w}
    (c : (deriv P).Obj X) (x : X) : unplug P (plug P c x) c.1.2 = (c, x) := by
  obtain ⟨⟨a, b⟩, f⟩ := c
  simp only [plug, unplug, dite_true, Prod.mk.injEq, and_true]
  congr 1
  funext b'
  simp [b'.2]

end S

/-! ## Style K: several holes at one position -/

namespace K

/-- `k` ordered distinct holes at one position, with one complement. -/
@[implicit_reducible] def derivN (P : PFunctor.{uA, uB}) (k : ℕ) : PFunctor.{max uA uB, uB} :=
  ⟨Σ a, Fin k ↪ P.B a, fun i => {b : P.B i.1 // ∀ j, b ≠ i.2 j}⟩

/-- `k` ordered distinct directions singled out; all directions stay. -/
@[implicit_reducible] def pointN (P : PFunctor.{uA, uB}) (k : ℕ) : PFunctor.{max uA uB, uB} :=
  ⟨Σ a, Fin k ↪ P.B a, fun i => P.B i.1⟩

/-- Two ordered distinct holes, spelled with a pair. -/
@[implicit_reducible] def deriv2 (P : PFunctor.{uA, uB}) : PFunctor.{max uA uB, uB} :=
  ⟨Σ a, {p : P.B a × P.B a // p.1 ≠ p.2}, fun i => {b : P.B i.1 // b ≠ i.2.1.1 ∧ b ≠ i.2.1.2}⟩

/-- The derivative of the derivative is two distinct holes. No hypothesis. -/
def derivDeriv (P : PFunctor.{uA, uB}) : S.deriv (S.deriv P) ≃ₚ deriv2 P where
  equivA :=
    { toFun := fun i => ⟨i.1.1, ⟨(i.1.2, i.2.1), fun e => i.2.2 e.symm⟩⟩
      invFun := fun i => ⟨⟨i.1, i.2.1.1⟩, ⟨i.2.1.2, fun e => i.2.2 e.symm⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  equivB := fun i =>
    { toFun := fun b => ⟨b.1.1, b.1.2, fun e => b.2 (Subtype.ext e)⟩
      invFun := fun b => ⟨⟨b.1, b.2.1⟩, fun e => b.2.2 (congrArg Subtype.val e)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Swapping the two holes. -/
def deriv2Swap (P : PFunctor.{uA, uB}) : deriv2 P ≃ₚ deriv2 P where
  equivA :=
    { toFun := fun i => ⟨i.1, ⟨(i.2.1.2, i.2.1.1), fun e => i.2.2 e.symm⟩⟩
      invFun := fun i => ⟨i.1, ⟨(i.2.1.2, i.2.1.1), fun e => i.2.2 e.symm⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  equivB := fun _ =>
    { toFun := fun b => ⟨b.1, b.2.2, b.2.1⟩
      invFun := fun b => ⟨b.1, b.2.2, b.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Two directions singled out, which may coincide: the positions of `point (point P)` are the
diagonal, a copy of the positions of `point P`, and the off-diagonal pairs. Deciding which
compares the two directions. -/
def point2Split (P : PFunctor.{uA, uB}) [∀ a, DecidableEq (P.B a)] :
    (S.point (S.point P)).A ≃ (S.point P).A ⊕ (Σ a, {p : P.B a × P.B a // p.1 ≠ p.2}) where
  toFun := fun x => match x with
    | ⟨⟨a, b⟩, b'⟩ => if h : b = (b' : P.B a) then .inl ⟨a, b⟩ else .inr ⟨a, ⟨(b, b'), h⟩⟩
  invFun := fun s => match s with
    | .inl i => ⟨i, i.2⟩
    | .inr i => ⟨⟨i.1, i.2.1.1⟩, i.2.1.2⟩
  left_inv := by
    rintro ⟨⟨a, b⟩, b'⟩
    by_cases h : b = (b' : P.B a)
    · subst h
      simp
      rfl
    · simp [h]
      rfl
  right_inv := by
    rintro (⟨a, b⟩ | ⟨a, ⟨⟨b, b'⟩, h⟩⟩)
    · simp
    · have h' : ¬ b = b' := h
      simp [h']

end K

/-! ## Style H: a presentation chosen by instances -/

namespace H

/-- A presentation of the derivative of `P`: a polynomial `D` with an equivalence to the
canonical derivative. Instances follow the rules, so `D` is in the shape the rules give. -/
class HasDeriv (P : PFunctor.{uA, uB}) where
  /-- The presented derivative. -/
  D : PFunctor.{max uA uB, uB}
  /-- It is the canonical derivative. -/
  equiv : D ≃ₚ S.deriv P

/-- The fallback presentation: the canonical derivative itself. Not an instance. -/
@[reducible] def HasDeriv.canonical (P : PFunctor.{uA, uB}) : HasDeriv P := ⟨S.deriv P, .refl _⟩

/- The two instances below are stated at one universe. At independent universes the statements
elaborate (see `S.derivAdd`, `S.derivMul`) but need a universe ascription on every operand. -/
instance instAdd (P Q : PFunctor.{u, u}) [HasDeriv P] [HasDeriv Q] : HasDeriv (P + Q) where
  D := HasDeriv.D P + HasDeriv.D Q
  equiv := (PFunctor.Equiv.sumCongr (HasDeriv.equiv (P := P)) (HasDeriv.equiv (P := Q))).trans
    (S.derivAdd P Q).symm

instance instMul (P Q : PFunctor.{u, u}) [HasDeriv P] [HasDeriv Q] : HasDeriv (P * Q) where
  D := HasDeriv.D P * Q + P * HasDeriv.D Q
  equiv := (PFunctor.Equiv.sumCongr
      (PFunctor.Equiv.prodCongr (HasDeriv.equiv (P := P)) (.refl Q))
      (PFunctor.Equiv.prodCongr (.refl P) (HasDeriv.equiv (P := Q)))).trans (S.derivMul P Q).symm

instance instMonomialFin (A : Type uA) (n : ℕ) : HasDeriv (monomial A (Fin (n + 1))) where
  D := monomial (A × Fin (n + 1)) (Fin n)
  equiv := (S.derivMonomialFin A n).symm

instance instC (A : Type uA) : HasDeriv (C.{uA, uB} A) where
  D := 0
  equiv := (S.derivC A).symm

end H

/-! ## Style C: complements that compute -/

namespace C

/-- A type in which removing a point gives a chosen type of the remaining points. -/
class Punctured (β : Type v) where
  /-- The remaining points. -/
  Compl : β → Type v
  /-- Every point is the removed one or a remaining one. -/
  split : ∀ b, β ≃ Option (Compl b)
  /-- The removed point is sent to `none`. -/
  split_self : ∀ b, split b b = none

/-- A punctured type has decidable equality: compare by asking whether the split is `none`. -/
def Punctured.decEq (β : Type v) [Punctured β] : DecidableEq β := fun b b' =>
  decidable_of_iff ((Punctured.split b b').isNone = true)
    ⟨fun h => ((Punctured.split b).injective
        ((Option.isNone_iff_eq_none.mp h).trans (Punctured.split_self b).symm)).symm,
      fun h => by subst h; simp [Punctured.split_self]⟩

/-- The chosen remaining points are the subtype complement. So a `Punctured` instance is
decidable equality together with a choice of carrier for each complement. -/
def Punctured.complEquiv (β : Type v) [Punctured β] (b : β) :
    Punctured.Compl b ≃ {b' : β // b' ≠ b} :=
  letI := Punctured.decEq β
  Equiv.optionSubtype b ⟨(Punctured.split b).symm,
    (Equiv.symm_apply_eq _).mpr (Punctured.split_self b).symm⟩

instance (n : ℕ) : Punctured (Fin (n + 1)) where
  Compl _ := Fin n
  split i := finSuccEquiv' i
  split_self i := finSuccEquiv'_at i

end C

/-! ## Checks -/

section Checks

open S K

/-- Directions of a derivative are finite when the original directions are. Instance search
does not unfold `deriv`, so the instance is forwarded by hand. -/
instance (P : PFunctor.{uA, uB}) (i : (deriv P).A) [Fintype (P.B i.1)] [DecidableEq (P.B i.1)] :
    Fintype ((deriv P).B i) :=
  inferInstanceAs (Fintype {b : P.B i.1 // b ≠ i.2})

instance (P : PFunctor.{uA, uB}) (i : (deriv2 P).A) [Fintype (P.B i.1)] [DecidableEq (P.B i.1)] :
    Fintype ((deriv2 P).B i) :=
  inferInstanceAs (Fintype {b : P.B i.1 // b ≠ i.2.1.1 ∧ b ≠ i.2.1.2})

variable (P Q : PFunctor.{u, u})

/- The direction side of the sum rule is definitional, the position side is not. -/
example (a : P.A) (b : P.B a) : (deriv (P + Q)).B ⟨.inl a, b⟩ = (deriv P).B ⟨a, b⟩ := rfl
example : True := by
  fail_if_success (have : (deriv (P + Q)).A = (deriv P + deriv Q).A := rfl)
  trivial

/- Concrete arities: the complement of a point is a subtype, and counting it is decidable.
Instance search does not find `Fintype` through `(deriv P).B ⟨a, b⟩` at a literal position, so
the count is stated at the unfolded type. -/
example : (deriv (purePower (Fin 3))).B ⟨PUnit.unit, 0⟩ = {b : Fin 3 // b ≠ 0} := rfl
example : Fintype.card {b : Fin 3 // b ≠ 0} = 2 := by decide
example (h : (0 : Fin 4) ≠ 1) :
    (deriv2 (purePower (Fin 4))).B ⟨PUnit.unit, ⟨(0, 1), h⟩⟩ = {b : Fin 4 // b ≠ 0 ∧ b ≠ 1} := rfl
example : Fintype.card {b : Fin 4 // b ≠ 0 ∧ b ≠ 1} = 2 := by decide

/- Style H: the rules hold by `rfl`, and concrete arities come out in normal form. -/
section
open H
variable [HasDeriv P] [HasDeriv Q]

example : HasDeriv.D (P + Q) = HasDeriv.D P + HasDeriv.D Q := rfl
example : HasDeriv.D (P * Q) = HasDeriv.D P * Q + P * HasDeriv.D Q := rfl
example : HasDeriv.D (P + Q * P) = HasDeriv.D P + (HasDeriv.D Q * P + Q * HasDeriv.D P) := rfl
example : HasDeriv.D (monomial Bool (Fin 3)) = monomial (Bool × Fin 3) (Fin 2) := rfl
example : HasDeriv.D (monomial Bool (Fin 3) + monomial Unit (Fin 2)) =
    monomial (Bool × Fin 3) (Fin 2) + monomial (Unit × Fin 2) (Fin 1) := rfl

end

/- Style C: the complement of a point of `Fin (n + 1)` is `Fin n` by `rfl`. -/
example (n : ℕ) (i : Fin (n + 1)) : C.Punctured.Compl i = Fin n := rfl

end Checks

end Spike
