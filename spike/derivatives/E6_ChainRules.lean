import PolyFun.PFunctor.Free.Cursor

/-!
# Experiment 6 (spike): chain rules for contexts

Spike file, not library code. A context is a list of frames, so it has the structure of a list:
contexts compose by `++`, and a map of programs acts on a context frame by frame. The file tests
three statements.

* Composition of cursors is `++` on their contexts (`toContext_comp`, `plug_append`).
* `bind` acts on the frames of a context, so a hole in `t.bind f` is a hole in `t` with `f`
  bound into the siblings, or the context of a leaf of `t` followed by a context in `f` of that
  leaf's result (`bind_plug`, `plug_bind_leaf`).
* A handler expands each frame of a context into a list of frames: the context of a leaf of the
  handler's program for that query, whose result is the answer taken. Interpreting a plugged
  program is plugging the interpreted subtree into the expanded context (`interp_plug`), and the
  queries and answers along the expanded context do not depend on the subtree
  (`trace_expand`).
-/

universe uA uB uA₂ uB₂ v w

namespace Spike

open PFunctor PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {α : Type v} {β : Type w}

/-! ## Contexts (as in experiment 4) -/

/-- The derivative: a position with one direction taken out. -/
@[implicit_reducible] def deriv (P : PFunctor.{uA, uB}) : PFunctor.{max uA uB, uB} :=
  ⟨P.Idx, fun i => {b : P.B i.1 // b ≠ i.2}⟩

/-- One frame of context: a query, the answer taken, and the subtrees at the other answers. -/
abbrev Frame (P : PFunctor.{uA, uB}) (α : Type v) : Type (max uA uB v) :=
  (deriv P).Obj (FreeM P α)

/-- A context: the frames from the root down to the hole. -/
abbrev Context (P : PFunctor.{uA, uB}) (α : Type v) : Type (max uA uB v) :=
  List (Frame P α)

/-- The context of a cursor. -/
def toContext : {t r : FreeM P α} → Cursor.Spine t r → Context P α
  | _, _, .root _ => []
  | _, _, .down (a := a) (next := next) b tail =>
    (⟨⟨a, b⟩, fun b' => next b'.1⟩ : Frame P α) :: toContext tail

/-- Plug a subtree into a frame. -/
def plugFrame [∀ a, DecidableEq (P.B a)] (fr : Frame P α) (x : FreeM P α) : FreeM P α :=
  FreeM.liftBind fr.1.1 fun b => if h : b = fr.1.2 then x else fr.2 ⟨b, h⟩

/-- Plug a subtree into a context. -/
def plug [∀ a, DecidableEq (P.B a)] : Context P α → FreeM P α → FreeM P α
  | [], r => r
  | fr :: ctx, r => plugFrame fr (plug ctx r)

/-! ## Contexts compose by `++` -/

/-- Composing cursors appends their contexts. -/
theorem toContext_comp {t m r : FreeM P α} (s₁ : Cursor.Spine t m) (s₂ : Cursor.Spine m r) :
    toContext (s₁.comp s₂) = toContext s₁ ++ toContext s₂ := by
  induction s₁ with
  | root _ => rfl
  | down b tail ih => exact congrArg (List.cons _) (ih s₂)

/-- Plugging into an appended context plugs into the inner context first. -/
theorem plug_append [∀ a, DecidableEq (P.B a)] (ctx₁ ctx₂ : Context P α) (r : FreeM P α) :
    plug (ctx₁ ++ ctx₂) r = plug ctx₁ (plug ctx₂ r) := by
  induction ctx₁ with
  | nil => rfl
  | cons fr ctx₁ ih => exact congrArg (plugFrame fr) ih

/-! ## A map of programs acts on the frames -/

/-- A map of programs that commutes with queries commutes with plugging, acting on the siblings
of each frame. The action on a frame is the functor map of the derivative. -/
theorem map_plug [∀ a, DecidableEq (P.B a)] (g : FreeM P α → FreeM P β)
    (hg : ∀ a k, g (FreeM.liftBind a k) = FreeM.liftBind a fun b => g (k b))
    (ctx : Context P α) (r : FreeM P α) :
    g (plug ctx r) = plug (ctx.map ((deriv P).map g)) (g r) := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih =>
    change g (FreeM.liftBind fr.1.1 fun b => if h : b = fr.1.2 then plug ctx r else fr.2 ⟨b, h⟩) =
      FreeM.liftBind fr.1.1 fun b =>
        if h : b = fr.1.2 then plug (ctx.map ((deriv P).map g)) (g r) else g (fr.2 ⟨b, h⟩)
    rw [hg]
    refine congrArg (FreeM.liftBind fr.1.1) (funext fun b => ?_)
    split
    · exact ih
    · rfl

/-- **`bind` acts on the frames of a context.** A hole in `t` is a hole in `t.bind f`, with `f`
bound into the siblings and into the subtree. -/
theorem bind_plug [∀ a, DecidableEq (P.B a)] (f : α → FreeM P β) (ctx : Context P α)
    (r : FreeM P α) :
    (plug ctx r).bind f = plug (ctx.map ((deriv P).map (·.bind f))) (r.bind f) :=
  map_plug (·.bind f) (fun _ _ => rfl) ctx r

/-! ## The context of a leaf, and a hole below a leaf of `t.bind f` -/

/-- The context of the leaf at the end of a path. -/
def leafContext : (t : FreeM P α) → Path t → Context P α
  | .pure _, _ => []
  | .liftBind a next, ⟨b, p⟩ =>
    (⟨⟨a, b⟩, fun b' => next b'.1⟩ : Frame P α) :: leafContext (next b) p

/-- Plugging the leaf back gives the program. -/
theorem plug_leafContext [∀ a, DecidableEq (P.B a)] :
    (t : FreeM P α) → (p : Path t) → plug (leafContext t p) (FreeM.pure (output t p)) = t
  | .pure _, _ => rfl
  | .liftBind a next, ⟨b, p⟩ => by
    change FreeM.liftBind a (fun b' => if h : b' = b
      then plug (leafContext (next b) p) (FreeM.pure (output (next b) p)) else next b') = _
    refine congrArg (FreeM.liftBind a) (funext fun b' => ?_)
    split
    · next h =>
      subst h
      exact plug_leafContext (next b') p
    · rfl

/-- **A hole below a leaf of `t.bind f`.** Its context is the context of the leaf of `t`, with
`f` bound into the siblings, followed by a context in `f` of the leaf's result. -/
theorem plug_bind_leaf [∀ a, DecidableEq (P.B a)] (t : FreeM P α) (f : α → FreeM P β)
    (p : Path t) (ctx : Context P β) (r : FreeM P β) (h : plug ctx r = f (output t p)) :
    plug ((leafContext t p).map ((deriv P).map (·.bind f)) ++ ctx) r = t.bind f := by
  rw [plug_append, h]
  change plug _ ((FreeM.pure (output t p)).bind f) = _
  rw [← bind_plug, plug_leafContext]

/-! ## A handler expands each frame into a list of frames -/

section Handler

variable {Q : PFunctor.{uA₂, uB₂}}

/-- Interpret a program over `P` by a handler into programs over `Q`. Over one universe this is
`FreeM.liftM`. -/
def interp (impl : (a : P.A) → FreeM Q (P.B a)) : FreeM P α → FreeM Q α
  | .pure y => FreeM.pure y
  | .liftBind a next => (impl a).bind fun b => interp impl (next b)

/-- One frame over `P`, expanded: the context of a leaf of the handler's program for the query,
with the rest of the caller bound into the siblings. The subtree `x` appears in those siblings
wherever the handler returns the same answer at another leaf. -/
def expandFrame [∀ a, DecidableEq (P.B a)] (impl : (a : P.A) → FreeM Q (P.B a))
    (fr : Frame P α) (x : FreeM P α) (p : Path (impl fr.1.1)) : Context Q α :=
  (leafContext (impl fr.1.1) p).map ((deriv Q).map
    (·.bind fun b => interp impl (if h : b = fr.1.2 then x else fr.2 ⟨b, h⟩)))

/-- Interpreting a plugged frame plugs the interpreted subtree into the expanded frame. -/
theorem interp_plugFrame [∀ a, DecidableEq (P.B a)] [∀ a, DecidableEq (Q.B a)]
    (impl : (a : P.A) → FreeM Q (P.B a)) (fr : Frame P α) (x : FreeM P α)
    (p : Path (impl fr.1.1)) (hp : output (impl fr.1.1) p = fr.1.2) :
    interp impl (plugFrame fr x) = plug (expandFrame impl fr x p) (interp impl x) := by
  change (impl fr.1.1).bind
    (fun b => interp impl (if h : b = fr.1.2 then x else fr.2 ⟨b, h⟩)) = _
  conv_lhs => rw [← plug_leafContext (impl fr.1.1) p, bind_plug]
  change plug (expandFrame impl fr x p)
    (interp impl (if h : output (impl fr.1.1) p = fr.1.2 then x else fr.2 ⟨_, h⟩)) = _
  split
  · rfl
  · next h => exact absurd hp h

/-- For each frame of a context, a path through the handler's program for its query whose result
is the answer the frame took. -/
def Lifting (impl : (a : P.A) → FreeM Q (P.B a)) : Context P α → Type uB₂
  | [] => PUnit
  | fr :: ctx => {p : Path (impl fr.1.1) // output (impl fr.1.1) p = fr.1.2} × Lifting impl ctx

/-- A context over `P`, expanded along a lifting into a context over `Q`. -/
def expand [∀ a, DecidableEq (P.B a)] (impl : (a : P.A) → FreeM Q (P.B a)) :
    (ctx : Context P α) → Lifting impl ctx → FreeM P α → Context Q α
  | [], _, _ => []
  | fr :: ctx, ps, x => expandFrame impl fr (plug ctx x) ps.1.1 ++ expand impl ctx ps.2 x

/-- **The chain rule through a handler.** Interpreting a plugged program plugs the interpreted
subtree into the expanded context. -/
theorem interp_plug [∀ a, DecidableEq (P.B a)] [∀ a, DecidableEq (Q.B a)]
    (impl : (a : P.A) → FreeM Q (P.B a)) :
    (ctx : Context P α) → (ps : Lifting impl ctx) → (r : FreeM P α) →
      interp impl (plug ctx r) = plug (expand impl ctx ps r) (interp impl r)
  | [], _, _ => rfl
  | fr :: ctx, ps, r => by
    change interp impl (plugFrame fr (plug ctx r)) =
      plug (expandFrame impl fr (plug ctx r) ps.1.1 ++ expand impl ctx ps.2 r) (interp impl r)
    rw [interp_plugFrame impl fr (plug ctx r) ps.1.1 ps.1.2, interp_plug impl ctx ps.2 r,
      plug_append]

/-- The queries and answers along a context. -/
def trace (ctx : Context P α) : List P.Idx :=
  ctx.map fun fr => fr.1

/-- The queries and answers along a lifted context. It is defined without the subtree. -/
def liftTrace (impl : (a : P.A) → FreeM Q (P.B a)) :
    (ctx : Context P α) → Lifting impl ctx → List Q.Idx
  | [], _ => []
  | fr :: ctx, ps => trace (leafContext (impl fr.1.1) ps.1.1) ++ liftTrace impl ctx ps.2

/-- **A common prefix through a handler.** The queries and answers along the expanded context
do not depend on the subtree plugged in, so two programs that share a context share the lifted
queries and answers up to the hole. -/
theorem trace_expand [∀ a, DecidableEq (P.B a)] (impl : (a : P.A) → FreeM Q (P.B a)) :
    (ctx : Context P α) → (ps : Lifting impl ctx) → (r : FreeM P α) →
      trace (expand impl ctx ps r) = liftTrace impl ctx ps
  | [], _, _ => rfl
  | fr :: ctx, ps, r => by
    change trace (expandFrame impl fr (plug ctx r) ps.1.1 ++ expand impl ctx ps.2 r) =
      trace (leafContext (impl fr.1.1) ps.1.1) ++ liftTrace impl ctx ps.2
    rw [← trace_expand impl ctx ps.2 r]
    simp only [trace, expandFrame, List.map_append, List.map_map]
    rfl

/-- Over one universe, `interp` is the library's handler interpretation `FreeM.liftM`. -/
theorem interp_eq_liftM {P : PFunctor.{uA, uB}} {α : Type uB}
    (impl : (a : P.A) → FreeM Q (P.B a)) : (t : FreeM P α) → interp impl t = t.liftM impl
  | .pure _ => rfl
  | .liftBind a next =>
    congrArg (FreeM.bind (impl a)) (funext fun b => interp_eq_liftM impl (next b))

end Handler

/-! ## Axiom checks -/

#print axioms bind_plug
#print axioms interp_plug
#print axioms trace_expand

end Spike
