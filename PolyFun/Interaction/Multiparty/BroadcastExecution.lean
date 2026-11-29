/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Basic.Interaction
public import PolyFun.Interaction.Basic.Sampler
public import PolyFun.Interaction.Multiparty.Broadcast
-- import all: unfolds `localSyntax`
import all PolyFun.Interaction.Multiparty.Core
-- import all: unfolds `StrategyOver`
import all PolyFun.Interaction.Basic.StrategyOver

/-!
# Running every party of a broadcast protocol

In the broadcast model each node has one acting party, and every other party observes the
chosen move. This file runs all parties together. `syntaxOver` gives each party its
broadcast endpoint: it picks at the nodes it owns and observes elsewhere. `deterministic`
is the one-step law in which the owner's pick is the move and every other party follows it.

A deterministic `TypeTree.Sampler` chooses a move at every node. `project` gives each party
its share of such a sampler: the sampler's moves at the party's own nodes, and its
continuations everywhere. `run_project` shows that running every party's share reproduces
`TypeTree.samplePath`. A global choice of moves therefore splits into one local endpoint per
party, and the endpoints jointly play the same path, as in endpoint projection for
choreographies.

The law uses `Id`. In this model a party may also run effects when it observes a move, and
running the effects of every party in a general monad would require an order on the
parties.

`view` decides ownership by equality, so it applies to every party type with decidable
equality. For a concrete party type, a resolver written by pattern matching (as in
`Broadcast.Strategy`'s examples) keeps endpoint types definitionally transparent.
-/

public section

universe u v

namespace Interaction
namespace Multiparty
namespace Broadcast

open PFunctor

variable {Party : Type v} [DecidableEq Party]

/-- The broadcast view of `me` at a node owned by `owner`: the owner picks the move, and
every other party observes it. -/
@[expose] def view (owner me : Party) {X : Type u} : ViewMode X :=
  if me = owner then .pick else .observe

theorem view_of_eq {owner me : Party} (h : me = owner) {X : Type u} :
    view owner me (X := X) = .pick :=
  ite_eq_left_iff.2 fun h' => absurd h h'

theorem view_of_ne {owner me : Party} (h : me ≠ owner) {X : Type u} :
    view owner me (X := X) = .observe :=
  ite_eq_right_iff.2 fun h' => absurd h' h

/-- Each party's local node is its broadcast action at the node's owner. -/
@[expose] def syntaxOver (m : Type u → Type u) :
    SyntaxOver (Lens.id TypeTree.basePFunctor) Party (fun _ => Party) where
  Node me X owner Cont := (view owner me (X := X)).Action m Cont

/-- A party's endpoint under `syntaxOver` is its `Broadcast.Strategy` endpoint for the
resolver `view · me`. -/
theorem strategyOver_eq (m : Type u → Type u) (me : Party) :
    (spec : TypeTree.{u}) → (owners : PartyDecoration Party spec) →
    (Out : PFunctor.FreeM.Path spec → Type u) →
    StrategyOver (syntaxOver m) me spec owners Out =
      Broadcast.Strategy m spec owners (fun owner => view owner me) Out
  | .done, _, _ => rfl
  | .node X rest, ⟨owner, owners⟩, Out => by
    change ViewMode.Action (view owner me) m _ = ViewMode.Action (view owner me) m _
    congr 1
    funext x
    exact strategyOver_eq m me (rest x) (owners x) _

/-- The owner's node object is a pick. -/
def pickOf {m : Type u → Type u} {X : Type u} {owner : Party} {Cont : X → Type u}
    (node : (syntaxOver (Party := Party) m).Node owner X owner Cont) : m ((x : X) × Cont x) :=
  cast (congrArg (fun view => ViewMode.Action view m Cont) (view_of_eq rfl)) node

/-- Another party's node object observes the move. -/
def observeOf {m : Type u → Type u} {X : Type u} {owner me : Party} (h : me ≠ owner)
    {Cont : X → Type u} (node : (syntaxOver (Party := Party) m).Node me X owner Cont) :
    (x : X) → m (Cont x) :=
  cast (congrArg (fun view => ViewMode.Action view m Cont) (view_of_ne h)) node

/-- The deterministic broadcast law: the owner's pick is the move, and every other party
follows it. -/
def deterministic : InteractionOver (Lens.id TypeTree.basePFunctor) Party (fun _ => Party)
    (syntaxOver Id) Id where
  interact {_} {owner} {Cont} {_} profile k :=
    match pickOf (profile owner) with
    | ⟨x, next⟩ =>
      k x fun p =>
        if h : p = owner then cast (congrArg (fun q => Cont q x) h.symm) next
        else observeOf h (profile p) x

/-- A party's share of a deterministic sampler: the sampler's move at each node the party
owns, and the sampler's continuation after every move elsewhere. -/
def project (me : Party) : (spec : TypeTree.{u}) → (owners : PartyDecoration Party spec) →
    TypeTree.Sampler Id spec → StrategyOver (syntaxOver Id) me spec owners fun _ => PUnit
  | .done, _, _ => ⟨⟩
  | .node X rest, ⟨owner, owners⟩, ⟨x, sampler⟩ =>
      if h : me = owner then
        cast (congrArg (fun view => ViewMode.Action view Id
            fun y => StrategyOver (syntaxOver Id) me (rest y) (owners y) fun _ => PUnit)
            (view_of_eq h)).symm
          (⟨x, project me (rest x) (owners x) (sampler x)⟩ :
            (y : X) × StrategyOver (syntaxOver Id) me (rest y) (owners y) fun _ => PUnit)
      else
        cast (congrArg (fun view => ViewMode.Action view Id
            fun y => StrategyOver (syntaxOver Id) me (rest y) (owners y) fun _ => PUnit)
            (view_of_ne h)).symm
          (fun y => project me (rest y) (owners y) (sampler y))

theorem pickOf_project (owner : Party) {X : Type u} (rest : X → TypeTree.{u})
    (owners : ∀ x, PartyDecoration Party (rest x)) (x : X)
    (sampler : ∀ x, TypeTree.Sampler Id (rest x)) :
    pickOf (project owner (.node X rest) ⟨owner, owners⟩ ⟨x, sampler⟩) =
      ⟨x, project owner (rest x) (owners x) (sampler x)⟩ := by
  rw [project, dite_eq_left_of_eq_true (eq_self owner), pickOf]
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

theorem observeOf_project {owner me : Party} (h : me ≠ owner) {X : Type u}
    (rest : X → TypeTree.{u}) (owners : ∀ x, PartyDecoration Party (rest x)) (x : X)
    (sampler : ∀ x, TypeTree.Sampler Id (rest x)) :
    observeOf h (project me (.node X rest) ⟨owner, owners⟩ ⟨x, sampler⟩) =
      fun y => project me (rest y) (owners y) (sampler y) := by
  rw [project, dite_eq_right_of_eq_false (eq_false h), observeOf]
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

/-- Running every party's share of a deterministic sampler reproduces the sampler's path. -/
theorem run_project (spec : TypeTree.{u}) (owners : PartyDecoration Party spec)
    (sampler : TypeTree.Sampler Id spec) :
    (Id.run (InteractionOver.run owners (fun p => project p spec owners sampler)
      (fun _ _ => PUnit.unit) deterministic)).1 = Id.run (TypeTree.samplePath spec sampler) := by
  induction spec with
  | done => rfl
  | node X rest ih =>
    obtain ⟨owner, owners⟩ := owners
    obtain ⟨x, sampler⟩ := sampler
    rw [TypeTree.samplePath_node]
    rw [InteractionOver.run_liftBind]
    simp only [deterministic]
    rw [pickOf_project]
    have hnext : (fun p => if h : p = owner then
          cast (congrArg (fun q => StrategyOver (syntaxOver Id) q (rest x) (owners x)
            fun _ => PUnit) h.symm) (project owner (rest x) (owners x) (sampler x))
        else observeOf h (project p (.node X rest) ⟨owner, owners⟩ ⟨x, sampler⟩) x) =
        fun p => project p (rest x) (owners x) (sampler x) := by
      funext p
      by_cases h : p = owner
      · subst h
        rw [dite_eq_left_of_eq_true (eq_self p), cast_eq]
      · rw [dite_eq_right_of_eq_false (eq_false h), observeOf_project h]
    simp only [hnext]
    exact congrArg (Sigma.mk x) (ih x (owners x) (sampler x))

end Broadcast
end Multiparty
end Interaction
