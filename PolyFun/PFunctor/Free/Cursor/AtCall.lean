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

/-- The stopping cursor determines the occurrence, even if the next call has no answers. -/
theorem toCursor_injective :
    Function.Injective (toCursor (target := target) (program := program) (n := n)) := by
  intro x y h
  induction x with
  | here next =>
    cases y with
    | here => rfl
    | stepOther hne _ _ => exact (hne rfl).elim
  | @stepSame next _ b tail ih =>
    cases y with
    | stepSame c other =>
      replace h := congrArg (liftBindEquiv _ _) h
      change some (⟨b, tail.toCursor⟩ : Σ i, Cursor (next i)) = some ⟨c, other.toCursor⟩ at h
      injection h with h
      cases Sigma.mk.inj h with
      | intro he ht =>
        subst c
        rw [ih (eq_of_heq ht)]
    | stepOther hne _ _ => exact (hne rfl).elim
  | @stepOther a next _ hne b tail ih =>
    cases y with
    | here => exact (hne rfl).elim
    | stepSame => exact (hne rfl).elim
    | stepOther _ c other =>
      replace h := congrArg (liftBindEquiv _ _) h
      change some (⟨b, tail.toCursor⟩ : Σ i, Cursor (next i)) = some ⟨c, other.toCursor⟩ at h
      injection h with h
      cases Sigma.mk.inj h with
      | intro he ht =>
        subst c
        rw [ih (eq_of_heq ht)]

/-- Every cursor satisfying the stopping rule represents an occurrence. -/
theorem exists_toCursor_of_atCall [DecidableEq P.A] (target : P.A) (n : ℕ) :
    ∀ c : Cursor program, atCall target n c = true →
      ∃ occ : Occurrence target program n, occ.toCursor = c := by
  induction program using FreeM.rec generalizing n with
  | pure x => exact forall_pure_iff.mpr (by simp)
  | liftBind a next ih =>
    refine forall_liftBind_iff.mpr ⟨?_, ?_⟩
    · intro h
      obtain rfl := Option.some.inj (head?_residual_of_atCall h)
      obtain rfl := occurrences_trace_of_atCall h
      exact ⟨.here next, rfl⟩
    · intro b c h
      by_cases he : a = target
      · subst a
        cases n with
        | zero =>
          have hc := occurrences_trace_of_atCall h
          rw [trace_down, TraceList.occurrences_cons_self] at hc
          contradiction
        | succ n =>
          rw [atCall_down_self] at h
          obtain ⟨tail, rfl⟩ := ih b n c h
          exact ⟨.stepSame b tail, rfl⟩
      · rw [atCall_down_of_ne he] at h
        obtain ⟨tail, rfl⟩ := ih b n c h
        exact ⟨.stepOther he b tail, rfl⟩

/-- Occurrences of a numbered call are exactly the cursors satisfying its stopping rule. -/
noncomputable def equivAtCall [DecidableEq P.A] (target : P.A) (program : FreeM P α) (n : ℕ) :
    Occurrence target program n ≃ {c : Cursor program // atCall target n c = true} :=
  Equiv.ofBijective (fun occ => ⟨occ.toCursor, occ.atCall_toCursor⟩)
    ⟨fun _ _ h => toCursor_injective (congrArg Subtype.val h), by
      rintro ⟨c, hc⟩
      obtain ⟨occ, rfl⟩ := exists_toCursor_of_atCall target n c hc
      exact ⟨occ, rfl⟩⟩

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

/-- Rerunning at a located call agrees as a program with completing the occurrence again. -/
theorem Located.rerun_cut [DecidableEq P.A] {path : Path program}
    (loc : Located target program path n) :
    (Path.cut program (atCall target n) path).rerun =
      FreeM.map ForkView.toForked loc.fork := by
  conv => lhs; rw [← loc.path_eq, Occurrence.Completion.path, Occurrence.cut_plug]
  unfold Path.Pointed.rerun Located.fork
  simp only [Occurrence.residual_toCursor, withPath_liftBind, map_liftBind, ← FreeM.comp_map]
  rfl

end PFunctor.FreeM.Cursor

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {α : Type v} {program : FreeM P α}

/-- Once the path ends, a test requiring different answers always rejects the rerun. -/
theorem Path.Pointed.map_rerun_of_terminal {β : Type*} (p : Path.Pointed program)
    (h : head? p.1.residual = none) (f : Path.Forked program → β) (b : β)
    (hf : ∀ r, ¬ r.Diverges → f r = b) :
    FreeM.map f p.rerun = FreeM.pure b := by
  rcases p with ⟨⟨r, spine⟩, path⟩
  cases r using FreeM.rec with
  | pure x =>
    exact congrArg FreeM.pure (hf ⟨⟨.pure x, spine⟩, path, path⟩ id)
  | liftBind a next => contradiction

/-- Relabelling outputs leaves every cursor's trace and next request unchanged. Both
completions of a fork pull back to the same cursor in the original program. -/
theorem Path.Forked.exists_of_map {β : Type*} (f : α → β) (x : FreeM P α)
    (r : Path.Forked (x.map f)) :
    ∃ s : Path.Forked x, s.1.trace = r.1.trace ∧ head? s.1.residual = head? r.1.residual ∧
      f (output x s.fst) = output (x.map f) r.fst ∧
      f (output x s.snd) = output (x.map f) r.snd := by
  have ho : ∀ (t : FreeM P α) (p : Path (t.map f)),
      f (output t (Path.pullMap f t p)) = output (t.map f) p := by
    intro t
    induction t using FreeM.rec with
    | pure => exact fun _ => rfl
    | liftBind a next ih => exact fun ⟨b, p⟩ => ih b p
  induction x using FreeM.rec with
  | pure a => exact ⟨⟨Cursor.root _, PUnit.unit, PUnit.unit⟩, by
      rcases r with ⟨c, p, q⟩
      revert c p q
      refine Cursor.forall_pure_iff.mpr ?_
      exact fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  | liftBind a next ih =>
    rcases r with ⟨c, p, q⟩
    revert c p q
    refine Cursor.forall_liftBind_iff.mpr ⟨?_, ?_⟩
    · intro p q
      exact ⟨⟨Cursor.root _, Path.pullMap f _ p, Path.pullMap f _ q⟩, rfl, rfl,
        ho (.liftBind a next) p, ho (.liftBind a next) q⟩
    · intro b d p q
      obtain ⟨⟨c, i, j⟩, ht, hh, hi, hj⟩ := ih b ⟨d, p, q⟩
      exact ⟨⟨Cursor.down b c, i, j⟩, congrArg (FreeMonoid.of (α := P.Idx) ⟨a, b⟩ * ·) ht,
        hh, hi, hj⟩

end PFunctor.FreeM
