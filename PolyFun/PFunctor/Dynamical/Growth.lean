/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.Combinators
public import PolyFun.PFunctor.Dynamical.Responder
public import PolyFun.PFunctor.Dynamical.Run

/-!
# Additive growth of dynamical systems

Let a system carry a measure on its states, such as the length of an encoded state. The measure
*grows additively* when each step from a state of an invariant reaches a state of the invariant
whose measure is at most the measure before plus a growth. The growth depends only on the
flattened direction index `⟨expose state, direction⟩` of the step. Along a finite orbit the measure
then grows by at most the summed growth of the directions taken
(`DynSystem.GrowsAdditively.prefix_last`). A bound on the measure in terms of the measure one step
before does not give this. A system that doubles its measure at each step meets a linear bound per
step, and it reaches measure `2 ^ n` after `n` steps.

Additive growth is closed under wrapping, if the outer growth of each step is at least the growth of
the direction that it pulls back to (`DynSystem.GrowsAdditively.wrap`). It is also closed under
asynchronous choice and the parallel product, with the sum of the two measures
(`DynSystem.GrowsAdditively.choiceProd`, `DynSystem.GrowsAdditively.tensor`). A wiring diagram
`DynSystem.wire₂` is a tensor followed by a wrap. The hypothesis of `wrap` is needed, because the
outer index can carry less than the pulled-back direction. A system that exposes its state `n` and
adds the direction to it grows by the direction. Closed with the section that answers `n` at `n`,
it doubles its state at each step, and every step of the closed system has the same index.

A responder grows additively with a growth that reads only the query exactly when each of its next
states is at most the growth of the query larger (`Responder.growsAdditively_iff`). This is the
condition `Handler.Stateful.GrowsAdditively` asks of a stateful handler, at a handler that makes no
call (`Handler.Stateful.growsAdditively_toFreeM_iff`, in
`PolyFun/Realizability/Substitute/Stateful.lean`). `PolyFun/Realizability/DynSystemBounded.lean`
asks for additive growth, with a polynomial growth, of a realization in a step class.

## Main definitions

* `PFunctor.DynSystem.GrowsAdditively`: from a state of an invariant, each step reaches a state of
  the invariant whose measure is at most the growth of the step's index larger.

## Main statements

* `PFunctor.DynSystem.GrowsAdditively.prefix_last`,
  `PFunctor.DynSystem.GrowsAdditively.reachableIn`: the last state of a finite orbit has measure
  at most the first measure plus the summed growth of the directions taken, or plus `n * G` for
  `n` steps of growth at most `G`.
* `PFunctor.DynSystem.GrowsAdditively.wrap`, `PFunctor.DynSystem.GrowsAdditively.choiceProd`,
  `PFunctor.DynSystem.GrowsAdditively.tensor`: closure under wrapping, asynchronous choice and the
  parallel product.
* `PFunctor.Responder.growsAdditively_iff`: additive growth of a responder, query by query.
-/

@[expose] public section

universe u v uA uB uA₂ uB₂

namespace PFunctor

namespace DynSystem

variable {S : Type u} {T : Type v} {p : PFunctor.{uA, uB}} {q : PFunctor.{uA₂, uB₂}}

/-- `system.GrowsAdditively inv measure growth`: from a state of `inv`, every direction leads to a
state of `inv` whose measure is at most the measure of the state plus the growth of the step's
flattened direction index. -/
def GrowsAdditively (system : DynSystem S p) (inv : S → Prop) (measure : S → ℕ)
    (growth : p.Idx → ℕ) : Prop :=
  ∀ state, inv state → ∀ direction : p.B (system.expose state),
    inv (system.update state direction) ∧
      measure (system.update state direction) ≤
        measure state + growth ⟨system.expose state, direction⟩

variable {s : DynSystem S p} {inv : S → Prop} {measure : S → ℕ} {growth : p.Idx → ℕ}

/-- **The trajectory bound.** If `s` grows additively, the last state of a finite orbit from a state
of `inv` satisfies `inv`, and its measure is at most the first measure plus the summed growth of the
directions that the orbit takes. -/
theorem GrowsAdditively.prefix_last (h : s.GrowsAdditively inv measure growth) {state : S} {n : ℕ}
    (orbit : Prefix s state n) (hstate : inv state) :
    inv orbit.last ∧ measure orbit.last ≤
      measure state + (orbit.events fun state d => growth ⟨s.expose state, d⟩).sum := by
  induction orbit with
  | nil => exact ⟨hstate, Nat.le_add_right _ _⟩
  | step d tail ih =>
      obtain ⟨hinv, hle⟩ := h _ hstate d
      obtain ⟨hlast, hlast_le⟩ := ih hinv
      refine ⟨hlast, ?_⟩
      rw [Prefix.last_step, Prefix.events_step, List.sum_cons]
      omega

/-- A state reachable in `n` steps from a state of `inv`, along steps of growth at most `G`,
satisfies `inv`, and its measure is at most the first measure plus `n * G`. -/
theorem GrowsAdditively.reachableIn (h : s.GrowsAdditively inv measure growth) {G : ℕ}
    (hG : ∀ index, growth index ≤ G) {n : ℕ} {state state' : S}
    (hreach : s.ReachableIn n state state') (hstate : inv state) :
    inv state' ∧ measure state' ≤ measure state + n * G := by
  obtain ⟨orbit, rfl⟩ := hreach
  obtain ⟨hlast, hle⟩ := h.prefix_last orbit hstate
  refine ⟨hlast, hle.trans (Nat.add_le_add_left ?_ _)⟩
  clear hlast hle hstate
  induction orbit with
  | nil => exact Nat.le_of_eq (Nat.zero_mul G).symm
  | step d tail ih =>
      rw [Prefix.events_step, List.sum_cons, Nat.succ_mul, Nat.add_comm _ G]
      exact Nat.add_le_add (hG _) ih

/-- Wrapping along a lens keeps additive growth, if at each exposed position of a state of `inv`
the outer growth of a direction is at least the growth of the direction that it pulls back to. -/
theorem GrowsAdditively.wrap (h : s.GrowsAdditively inv measure growth) (lens : Lens p q)
    {growth' : q.Idx → ℕ}
    (hgrowth : ∀ state, inv state → ∀ d : q.B (lens.toFunA (s.expose state)),
      growth ⟨s.expose state, lens.toFunB (s.expose state) d⟩ ≤
        growth' ⟨lens.toFunA (s.expose state), d⟩) :
    (s.wrap lens).GrowsAdditively inv measure growth' := fun state hstate d =>
  let ⟨hinv, hle⟩ := h state hstate (lens.toFunB (s.expose state) d)
  ⟨hinv, hle.trans (Nat.add_le_add_left (hgrowth state hstate d) _)⟩

variable {t : DynSystem T q} {inv' : T → Prop} {measure' : T → ℕ} {growth' : q.Idx → ℕ}

/-- Asynchronous choice keeps additive growth, with the sum of the two measures: a step grows by the
growth of the side that it advances. -/
theorem GrowsAdditively.choiceProd (h : s.GrowsAdditively inv measure growth)
    (h' : t.GrowsAdditively inv' measure' growth') :
    (s.choiceProd t).GrowsAdditively (fun state => inv state.1 ∧ inv' state.2)
      (fun state => measure state.1 + measure' state.2)
      fun index => Sum.elim (fun d => growth ⟨index.1.1, d⟩) (fun d => growth' ⟨index.1.2, d⟩)
        index.2 := by
  rintro ⟨state, state'⟩ ⟨hstate, hstate'⟩ (d | d)
  · obtain ⟨hinv, hle⟩ := h state hstate d
    refine ⟨⟨hinv, hstate'⟩, ?_⟩
    change measure (s.update state d) + measure' state' ≤
      measure state + measure' state' + growth ⟨s.expose state, d⟩
    omega
  · obtain ⟨hinv, hle⟩ := h' state' hstate' d
    refine ⟨⟨hstate, hinv⟩, ?_⟩
    change measure state + measure' (t.update state' d) ≤
      measure state + measure' state' + growth' ⟨t.expose state', d⟩
    omega

/-- The parallel product keeps additive growth, with the sum of the two measures: a step grows by
the sum of the growths of its two components. -/
theorem GrowsAdditively.tensor (h : s.GrowsAdditively inv measure growth)
    (h' : t.GrowsAdditively inv' measure' growth') :
    (s.tensor t).GrowsAdditively (fun state => inv state.1 ∧ inv' state.2)
      (fun state => measure state.1 + measure' state.2)
      fun index => growth ⟨index.1.1, index.2.1⟩ + growth' ⟨index.1.2, index.2.2⟩ := by
  rintro ⟨state, state'⟩ ⟨hstate, hstate'⟩ ⟨d, d'⟩
  obtain ⟨hinv, hle⟩ := h state hstate d
  obtain ⟨hinv', hle'⟩ := h' state' hstate' d'
  refine ⟨⟨hinv, hinv'⟩, ?_⟩
  change measure (s.update state d) + measure' (t.update state' d') ≤
    measure state + measure' state' + (growth ⟨s.expose state, d⟩ + growth' ⟨t.expose state', d'⟩)
  omega

end DynSystem

/-- A responder grows additively, with a growth that reads only the query, exactly when from a
state of `inv` each next state satisfies `inv` and is at most the growth of the query larger. -/
theorem Responder.growsAdditively_iff {S : Type u} {q : PFunctor.{uA, uB}} (R : Responder S q)
    (inv : S → Prop) (measure : S → ℕ) (growth : q.A → ℕ) :
    R.GrowsAdditively inv measure (fun index => growth index.2.1) ↔
      ∀ state, inv state → ∀ query,
        inv (R.next state query) ∧ measure (R.next state query) ≤ measure state + growth query :=
  ⟨fun h state hstate query => h state hstate ⟨query, PUnit.unit⟩,
    fun h state hstate direction => h state hstate direction.1⟩

end PFunctor
