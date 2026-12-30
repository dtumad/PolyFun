/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler.Instrumentation
public import PolyFun.PFunctor.Handler.Free
public import PolyFun.Control.Monad.Hom.Writer

/-!
# Erasing and folding traces of free programs

This file shows that forgetting the writer log of an instrumented handler recovers the
uninstrumented run of a free program through `FreeM.liftM`. The writer handlers, such as
`PFunctor.Handler.withTraceAppend`, are defined in `PolyFun/PFunctor/Handler/Instrumentation.lean`.

The writer erasure map `WriterT.eraseHom`, in `PolyFun/Control/Monad/Hom/Writer.lean`, commutes
with pure and bind for the chosen log operations. Naturality of the universal fold therefore
lifts the one-operation erasure law to every free program.

## Main statements

* `PFunctor.Handler.fst_map_run_liftM_withTraceAppend`: erasing the trace of `withTraceAppend`
  recovers the uninstrumented fold.
* `PFunctor.Handler.run_liftM_postInsert_eq_foldl`: updating state after each response agrees with
  a left fold over the list of emitted events.
* `PFunctor.Handler.fst_map_run_liftM_writerT`: erasing the log of any handler into a writer runs
  the handler with its logs forgotten.
-/

public section

universe u v uA

namespace PFunctor.Handler

variable {p : PFunctor.{uA, u}} {m : Type u → Type v} [Monad m] [LawfulMonad m]
  {ω α : Type u} [EmptyCollection ω] [Append ω]

/-- Erasing response-dependent trace output recovers the uninstrumented fold. -/
theorem fst_map_run_liftM_withTraceAppend (handler : Handler m p)
    (trace : (a : p.A) → p.B a → ω) (program : FreeM p α) :
    Prod.fst <$> (FreeM.liftM (handler.withTraceAppend trace) program).run =
      FreeM.liftM handler program := by
  change WriterT.eraseHom (∅ : ω) (· ++ ·)
    (FreeM.liftM (handler.withTraceAppend trace) program) = _
  rw [FreeM.liftM_natural]
  congr 1
  funext operation
  simp [withTraceAppend_apply]

/-- Forgetting the log of any handler into a writer recovers the run of the handler with its logs
forgotten. -/
theorem fst_map_run_liftM_writerT {w : Type u} [Monoid w] (h : Handler (WriterT w m) p)
    (x : FreeM p α) :
    Prod.fst <$> (x.liftM h).run = x.liftM fun a => Prod.fst <$> (h a).run :=
  FreeM.liftM_natural h (WriterT.eraseHom (1 : w) (· * ·)) x

/-- Updating the state after each response gives the same effect, result and final state as
building the list of events and folding it from left to right. An event may depend on both
the operation and its response. -/
theorem run_liftM_postInsert_eq_foldl {σ ε : Type u} (h : Handler m p)
    (event : (a : p.A) → p.B a → ε) (step : σ → ε → σ) (init : σ) (x : FreeM p α) :
    ((x.liftM (h.postInsert fun a b => modify (fun s => step s (event a b))) :
      StateT σ m α).run init) =
      (fun y => (y.1, y.2.foldl step init)) <$>
        (x.liftM (h.withTraceAppend fun a b => [event a b])).run := by
  let φ : WriterT (List ε) m →ᵐ StateT σ m :=
    WriterT.actionHom [] (· ++ ·) (fun s l => l.foldl step s)
      (fun _ => List.foldl_nil) (fun _ _ _ => List.foldl_append)
  change _ = (φ (x.liftM (h.withTraceAppend fun a b => [event a b]))).run init
  rw [FreeM.liftM_natural]
  congr 2
  funext a
  ext s
  unfold φ
  erw [WriterT.run_actionHom]
  simp [Functor.map_map]

end PFunctor.Handler
