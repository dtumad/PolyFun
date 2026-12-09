/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import PolyFun.Realizability.Substitute

/-!
# Polynomial runs as classes of arrows

A program family `X → FreeM p Y` between two represented types is an arrow of a category. The
category `StepClass.KleisliRep C p` has as objects the types with a representation in the step
class `C`. Its arrows are those of `KleisliCat (FreeM p)` between the carriers: identities return
the input and composition binds. `inducedFunctor` forgets the representations, and it is full and
faithful.

Fix the interface representations and the contract. Each realizability predicate on every input is
then a `MorphismProperty` of this category: `KleisliRep.polyRun` holds the programs with a
polynomial run, and `KleisliRep.polyRunSilent` those with a polynomial run with silent calls. Both
are multiplicative: an admissible identity map has a run with no rounds, and sequential composition
of runs (`PolyRun.seqComp`) composes them. A bridge between two predicates is then an inclusion of
classes. A polynomial run gives one with silent calls along an admissible `Lens.inl`
(`KleisliRep.polyRun_le_polyRunSilent`). Fewer allowed answers ask for less
(`KleisliRep.antitone_polyRun`, `KleisliRep.antitone_polyRunSilent`). `KleisliRep.substitute impl`
is `Handler.substFunctor impl` on represented types. When `impl` has a polynomial run, it maps the
programs with a run with silent calls under the answers of `impl` into those with one under the
contract of `impl` (`KleisliRep.polyRunSilent_le_inverseImage`).

## Main definitions

* `PFunctor.StepClass.Represented`: a type with a representation in a step class.
* `PFunctor.StepClass.KleisliRep`: the Kleisli category of `FreeM p` on represented types.
* `PFunctor.StepClass.KleisliRep.substitute`: substitution of a free handler, on represented
  types.
* `PFunctor.StepClass.KleisliRep.polyRun`, `PFunctor.StepClass.KleisliRep.polyRunSilent`: the
  programs with a polynomial run, without and with silent calls, on every input.

## Main statements

* `PFunctor.StepClass.KleisliRep.polyRun_le_polyRunSilent`,
  `PFunctor.StepClass.KleisliRep.antitone_polyRun`,
  `PFunctor.StepClass.KleisliRep.antitone_polyRunSilent`,
  `PFunctor.StepClass.KleisliRep.polyRunSilent_le_inverseImage`: the bridges between the classes.

## Implementation notes

A `MorphismProperty` lives in one category, so the classes fix the interface, its representations
and the contract, and ask for the bounds at every input. The closure rules in
`PolyFun/Realizability/PolyRunClosure.lean` and `PolyFun/Realizability/Silent.lean` remain the
general form: they take a domain, change the interface, and bind with a continuation that reads the
input and is needed only at reachable values. A hypothesis of a bridge that reads the result
representation, such as the admissibility of a lens, is asked for at every pair of objects.
-/

@[expose] public section

universe u v

open CategoryTheory

namespace PFunctor

namespace StepClass

/-- A type with a representation in the step class `C`. -/
structure Represented (C : StepClass.{u, v}) : Type (max (u + 1) v) where
  /-- The represented type. -/
  carrier : Type u
  /-- Its representation. -/
  rep : C.Str carrier

/-- The carrier of a represented type, as an object of `KleisliCat (FreeM p)`. -/
abbrev Represented.kleisli {C : StepClass.{u, v}} (p : PFunctor.{u, u}) (X : C.Represented) :
    KleisliCat (FreeM p) :=
  KleisliCat.mk (FreeM p) X.carrier

/-- The Kleisli category of `FreeM p` on the represented types of `C`. An arrow from `X` to `Y` is
an arrow from `X.carrier` to `Y.carrier` of `KleisliCat (FreeM p)`, a program family
`X.carrier → FreeM p Y.carrier`. `inducedFunctor` forgets the representations. -/
abbrev KleisliRep (C : StepClass.{u, v}) (p : PFunctor.{u, u}) : Type (max (u + 1) v) :=
  InducedCategory (KleisliCat (FreeM p)) (Represented.kleisli (C := C) p)

namespace KleisliRep

variable {C : StepClass.{u, v}} {p q : PFunctor.{u, u}}

/-- Substitution of the free handler `impl` on represented types: the identity on objects, and
`Handler.substFunctor impl` on arrows. -/
def substitute (impl : Handler (FreeM q) p) : KleisliRep C p ⥤ KleisliRep C q where
  obj X := X
  map f := InducedCategory.homMk (F := Represented.kleisli (C := C) q)
    ((Handler.substFunctor impl).map f.hom)
  map_id _ := InducedCategory.hom_ext (F := Represented.kleisli (C := C) q)
    ((Handler.substFunctor impl).map_id _)
  map_comp _ _ := InducedCategory.hom_ext (F := Represented.kleisli (C := C) q)
    ((Handler.substFunctor impl).map_comp _ _)

open DynSystem.DynComputation

variable [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize] [DecidableEq p.A]

/-- The programs with a polynomial run on every input, under the answers that `allows` admits, at
the representations `pos` and `idx` of the positions and answer indices of `p`. -/
def polyRun (pos : C.Str p.A) (idx : C.Str p.Idx) (allows : ∀ position, p.B position → Prop) :
    MorphismProperty (KleisliRep C p) := fun X Y f =>
  IsPolyRealizableOn C ⟨X.rep, Y.rep, pos, idx⟩ allows Set.univ f.hom

/-- The programs with a polynomial run with silent calls on every input, under the answers that
`allows` admits, at the representations `pos` and `idx` of the positions and answer indices of
`p + y`. -/
def polyRunSilent (pos : C.Str (p + y.{u, u}).A) (idx : C.Str (p + y.{u, u}).Idx)
    (allows : ∀ position, p.B position → Prop) : MorphismProperty (KleisliRep C p) := fun X Y f =>
  IsPolyRealizableWithSilentOn C ⟨X.rep, Y.rep, pos, idx⟩ allows Set.univ f.hom

/-! ## Closure under composition -/

section Multiplicative

variable [C.IsDistributive] [C.IsPolySize]

/-- A bind of two programs with polynomial runs on every input has one, `PolyRun.seqComp`. -/
private theorem isPolyRealizableOn_bind {r : PFunctor.{u, u}} [DecidableEq r.A] {α β γ : Type u}
    {a : C.Str α} {b : C.Str β} {c : C.Str γ} {pos : C.Str r.A} {idx : C.Str r.Idx}
    {allows : ∀ position, r.B position → Prop} {f : α → FreeM r β} {g : β → FreeM r γ}
    (hf : IsPolyRealizableOn C ⟨a, b, pos, idx⟩ allows Set.univ f)
    (hg : IsPolyRealizableOn C ⟨b, c, pos, idx⟩ allows Set.univ g) :
    IsPolyRealizableOn C ⟨a, c, pos, idx⟩ allows Set.univ fun x => f x >>= g :=
  let ⟨R₁, hR₁⟩ := hf
  let ⟨R₂, hR₂⟩ := hg
  ⟨R₁.seqComp (outRep := c) R₂ fun _ _ _ _ _ _ => trivial, R₁.implements_seqComp R₂ _ hR₁ hR₂⟩

/-- Identities and composites of programs with polynomial runs have polynomial runs. -/
instance instIsMultiplicativePolyRun (pos : C.Str p.A) (idx : C.Str p.Idx)
    (allows : ∀ position, p.B position → Prop) : (polyRun pos idx allows).IsMultiplicative where
  id_mem X := isPolyRealizableOn_ofFn (C.id_mem X.rep)
  comp_mem _ _ hf hg := isPolyRealizableOn_bind hf hg

/-- Identities and composites of programs with polynomial runs with silent calls have such runs.
The composite of the programs over `p + y` erases to the composite. -/
instance instIsMultiplicativePolyRunSilent (pos : C.Str (p + y.{u, u}).A)
    (idx : C.Str (p + y.{u, u}).Idx) (allows : ∀ position, p.B position → Prop) :
    (polyRunSilent pos idx allows).IsMultiplicative where
  id_mem X := isPolyRealizableWithSilentOn_ofFn (C.id_mem X.rep)
  comp_mem _ _ hf hg :=
    let ⟨ticked₁, hticked₁, herase₁⟩ := hf
    let ⟨ticked₂, hticked₂, herase₂⟩ := hg
    ⟨fun x => ticked₁ x >>= ticked₂, isPolyRealizableOn_bind hticked₁ hticked₂, fun x => by
      simp only [FreeM.liftM_bind, herase₁, herase₂]
      exact (KleisliCat.comp_def _ _ _ _ _ x).symm⟩

end Multiplicative

/-! ## Bridges as inclusions -/

/-- A polynomial run gives one with silent calls,
`IsPolyRealizableWithSilentOn.of_isPolyRealizableOn`. `Lens.inl` is admissible at every result
representation. -/
theorem polyRun_le_polyRunSilent {pos : C.Str p.A} {idx : C.Str p.Idx}
    {posS : C.Str (p + y.{u, u}).A} {idxS : C.Str (p + y.{u, u}).Idx}
    {allows : ∀ position, p.B position → Prop}
    (hlens : ∀ X Y : C.Represented, (Lens.inl (P := p) (Q := y.{u, u})).IsAdmissible C
      (⟨X.rep, Y.rep, pos, idx⟩ : Boundary C p X.carrier Y.carrier) posS idxS) :
    polyRun pos idx allows ≤ polyRunSilent posS idxS allows :=
  fun X Y _ h => IsPolyRealizableWithSilentOn.of_isPolyRealizableOn h (hlens X Y)

/-- Fewer allowed answers ask for less, `IsPolyRealizableOn.mono_allows`. -/
theorem antitone_polyRun (pos : C.Str p.A) (idx : C.Str p.Idx) :
    Antitone (polyRun (C := C) pos idx) :=
  fun _ _ hle _ _ _ h => h.mono_allows hle

/-- Fewer allowed answers ask for less, `IsPolyRealizableWithSilentOn.mono_allows`. -/
theorem antitone_polyRunSilent (pos : C.Str (p + y.{u, u}).A) (idx : C.Str (p + y.{u, u}).Idx) :
    Antitone (polyRunSilent (C := C) pos idx) :=
  fun _ _ hle _ _ _ h => h.mono_allows hle

/-- Substituting a free handler with a polynomial run maps the programs with a polynomial run with
silent calls under the answers the handler can return into those with one under its contract,
`IsPolyRealizableWithSilentOn.substFunctor_map`. Every request has a run of the implementation, and
the tag test of `q + y` is admissible at every pair of objects. -/
theorem polyRunSilent_le_inverseImage [C.IsDistributive] [C.IsPolySize] [C.HasOptionGetD]
    [DecidableEq q.A]
    {pos : C.Str p.A} {idx : C.Str p.Idx} {posP : C.Str (p + y.{u, u}).A}
    {idxP : C.Str (p + y.{u, u}).Idx} {silentRep : C.Str y.{u, u}.A} {posQ : C.Str q.A}
    {idxQ : C.Str q.Idx} {posRep : C.Str (q + y.{u, u}).A} {idxRep : C.Str (q + y.{u, u}).Idx}
    {allows : ∀ position, q.B position → Prop} {impl : Handler (FreeM q) p}
    (himpl : IsPolyRealizableOn C ⟨pos, idx, posQ, idxQ⟩ allows Set.univ fun position =>
      (fun direction => (⟨position, direction⟩ : p.Idx)) <$> impl position)
    (hpos : C.Hom posP (HasSum.sum pos silentRep) fun position => position)
    (hidx : C.Hom idx idxP fun index => (⟨.inl index.1, index.2⟩ : (p + y.{u, u}).Idx))
    (hsilent : C.Hom silentRep idxP
      fun position => (⟨.inr position, PUnit.unit⟩ : (p + y.{u, u}).Idx))
    (hlens : (Lens.inl (P := q) (Q := y.{u, u})).IsAdmissible C
      (⟨pos, idx, posQ, idxQ⟩ : Boundary C q p.A p.Idx) posRep idxRep)
    (htick : ∀ {T : Type u} (stateRep : C.Str T),
      C.Hom stateRep posRep fun _ => (.inr PUnit.unit : (q + y.{u, u}).A))
    (htag : ∀ X Y : C.Represented, (Lens.id (q + y.{u, u})).IsAdmissible C
      (⟨X.rep, Y.rep, posRep, idxRep⟩ : Boundary C (q + y.{u, u}) X.carrier Y.carrier) posRep
        idxRep) :
    polyRunSilent posP idxP (impl.answersUnder allows) ≤
      (polyRunSilent posRep idxRep allows).inverseImage (substitute impl) :=
  fun X Y _ h => h.substFunctor_map (bd := ⟨X.rep, Y.rep, pos, idx⟩) himpl
    (fun _ _ => FreeM.callsIn_univ _) hpos hidx hsilent hlens htick (htag X Y)

end KleisliRep

end StepClass

end PFunctor
