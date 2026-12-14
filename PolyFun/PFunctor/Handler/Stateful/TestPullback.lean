/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler.Stateful.Link
public import PolyFun.PFunctor.Lens.TestPullback

/-!
# Tests of linked stateful handlers

A client observes the returned answer. The outer package runs from its given initial
state when translating the client. The resulting program can run against any inner
handler and initial state.
-/

@[expose] public section

namespace PFunctor.Handler.Stateful

universe u v w
variable {m : Type u → Type v} {S T α : Type u}
variable {E : PFunctor.{w, u}} {M : PFunctor.{u, u}}

/-- Link a fixed outer package and translate a client by running that package alone. -/
def linkPullback [Monad m] (outer : Stateful (FreeM M) S E) (s : S) :
    TestPullback (Stateful m T M × T) (FreeM M α)
      (Stateful m (S × T) E × (S × T)) (FreeM E α) where
  map h := (outer.link h.1, s, h.2)
  pull x := Prod.fst <$> outer.run x s

/-- Running the translated client gives the same answer computation after hiding final states. -/
theorem linkPullback_preserves [Monad m] [LawfulMonad m] (outer : Stateful (FreeM M) S E)
    (s : S) :
    (linkPullback (m := m) (T := T) (α := α) outer s).Preserves
      (fun h x => Prod.fst <$> h.1.run x h.2) (fun h x => Prod.fst <$> h.1.run x h.2) := by
  rintro ⟨h, t⟩ x
  simp only [linkPullback, run_link, run_map, Functor.map_map]

end PFunctor.Handler.Stateful
