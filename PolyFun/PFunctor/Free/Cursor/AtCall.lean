/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cursor.Fork
public import PolyFun.PFunctor.Free.Cursor.Stopping

/-!
# Cutting a path at a numbered call

An occurrence is a cursor at which the numbered call is next. Cutting a completed occurrence
recovers that cursor with its answer and suffix. Running the residual there samples the same
two paths as completing the occurrence again.
-/

public section

open scoped PFunctor

universe uA uB v

namespace PFunctor.FreeM.Cursor

variable {P : PFunctor.{uA, uB}} {α : Type v} {target : P.A} {program : FreeM P α} {n : ℕ}

namespace Occurrence

/-- A typed occurrence stops the corresponding numbered rule. -/
@[simp]
theorem atCall_toCursor [DecidableEq P.A] (occ : Occurrence target program n) :
    atCall target n occ.toCursor = true :=
  decide_eq_true ⟨rfl, occ.occurrences_before⟩

/-- Cutting a completed occurrence retains the answer and the entire suffix. -/
theorem cut_plug [DecidableEq P.A] (occ : Occurrence target program n) (b : P.B target)
    (p : Path (occ.resume b)) :
    Path.cut program (atCall target n) (occ.plug b p) =
      ⟨occ.toCursor, (⟨b, p⟩ : Path (FreeM.liftBind target occ.resume))⟩ := by
  induction occ with
  | here next => exact Path.cut_of_stop (atCall_root_self target next) ⟨b, p⟩
  | stepSame a tail ih =>
    change Path (tail.resume b) at p
    rw [plug_stepSame, Path.cut_of_not_stop (atCall_root_self_succ _ _ _)]
    simp only [atCall_down_self, ih]
    rfl
  | stepOther h a tail ih =>
    change Path (tail.resume b) at p
    rw [plug_stepOther, Path.cut_of_not_stop (atCall_root_of_ne h _ _)]
    simp only [atCall_down_of_ne h, ih]
    rfl

end Occurrence

/-- Forget the call number while retaining both paths and the shared cursor. -/
@[expose]
def ForkView.toForked (view : ForkView target program n) : Path.Forked program :=
  ⟨view.occurrence.toCursor,
    (⟨view.first.answer, view.first.suffix⟩ : Path (FreeM.liftBind target view.occurrence.resume)),
    (⟨view.second.answer, view.second.suffix⟩ :
      Path (FreeM.liftBind target view.occurrence.resume))⟩

@[simp, grind =]
theorem ForkView.fst_toForked (v : ForkView target program n) :
    v.toForked.fst = v.firstPath := rfl

@[simp, grind =]
theorem ForkView.snd_toForked (v : ForkView target program n) :
    v.toForked.snd = v.secondPath := rfl

@[simp, grind =]
theorem ForkView.diverges_toForked (v : ForkView target program n) :
    v.toForked.Diverges ↔ v.firstAnswer ≠ v.secondAnswer := Iff.rfl

/-- Rerunning at a located call agrees as a program with completing the occurrence again. -/
theorem Located.rerun_cut [DecidableEq P.A] {path : Path program}
    (loc : Located target program path n) :
    (Path.cut program (atCall target n) path).rerun =
      FreeM.map ForkView.toForked loc.fork := by
  conv => lhs; rw [← loc.path_eq, Occurrence.Completion.path, Occurrence.cut_plug]
  unfold Path.Pointed.rerun Located.fork
  simp only [Occurrence.residual_toCursor, withPath_liftBind, map_liftBind, ← FreeM.comp_map]
  rfl

/-- If the path misses the numbered call, its cut is terminal. -/
@[grind →]
theorem head?_cut_eq_none_of_locateAt?_eq_none [DecidableEq P.A] {path : Path program}
    (h : locateAt? target program path n = none) :
    head? (Path.cut program (atCall target n) path).1.residual = none := by
  grind [locateAt?_isSome_iff_lt_occurrences, Path.head?_residual_cut_atCall_ne_none_iff]

/-- Observe a rerun at a numbered call. On paths that miss the call the two paths
coincide, so only the value of the observation there matters. -/
theorem map_rerun_cut_atCall [DecidableEq P.A] {β : Type*} (i : P.A) (t : FreeM P α)
    (k : ℕ) (path : Path t) (f : Path.Forked t → β) (b : β)
    (miss : locateAt? i t path k = none →
      ∀ r : Path.Forked t, r.fst = path → ¬ r.Diverges → f r = b) :
    FreeM.map f (Path.cut t (atCall i k) path).rerun =
      match locateAt? i t path k with
      | none => pure b
      | some loc => FreeM.map (fun v => f v.toForked) loc.fork := by
  cases hl : locateAt? i t path k with
  | some loc => simp only [loc.rerun_cut, ← FreeM.comp_map]; rfl
  | none =>
    have hend := head?_cut_eq_none_of_locateAt?_eq_none hl
    have hpath := Path.toPath_cut t (atCall i k) path
    generalize Path.cut t (atCall i k) path = p at *
    rcases p with ⟨⟨r, spine⟩, suffix⟩
    cases r using FreeM.rec with
    | pure x =>
      exact congrArg FreeM.pure (miss hl ⟨⟨.pure x, spine⟩, suffix, suffix⟩ hpath id)
    | liftBind => contradiction

/-- A fixed fork can be observed through the stopping rule whenever a missing call
gives the default result. -/
theorem map_locateAndForkAt_eq_forkUntil [DecidableEq P.A] {β : Type*}
    (i : P.A) (t : FreeM P α) (k : ℕ) (f : Path.Forked t → β) (b : β)
    (miss : ∀ path, locateAt? i t path k = none →
      ∀ r : Path.Forked t, r.fst = path → ¬ r.Diverges → f r = b) :
    FreeM.map (fun v => v.elim b fun w => f w.toForked) (locateAndForkAt i t k) =
      FreeM.map f (forkUntil t (atCall i k)) := by
  rw [map_locateAndForkAt, ← withPath_bind_rerun_cut, FreeM.map_bind]
  apply congrArg (FreeM.bind (withPath t))
  funext path
  rw [map_rerun_cut_atCall i t k path f b (miss path)]
  cases locateAt? i t path k <;> rfl

end PFunctor.FreeM.Cursor
