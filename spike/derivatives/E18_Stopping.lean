import PolyFun.PFunctor.Free.Cursor.Fork
import ToCslib.Data.PFunctor.Free.Basic

/-!
# Experiment 18 (spike): stopping rules

Spike file, not library code. The library's fork layer (`Cursor.Occurrence`, `Completion`,
`Split`, `Located`, `ForkView`, `splitAt`, `locateAt?`, `forkAt`) is written for one way to choose
where a run stops: before call `n` of a fixed request. This file states the same facts for any
rule, on cursors and paths only.

* A rule is a function `Cursor t → Bool`. `runUntil t stop` runs `t` to the first cursor at which
  the rule holds, or to the end. `cut t stop p` is where a complete path `p` stops under the rule,
  with the rest of `p`.
* `runUntil_bind_residual`: the prefix followed by what is left is the program.
* `withPath_bind_cut`: running to the end and cutting the path is running to the stopping point
  and then running what is left. The completion law and the equation for rerunning are its
  instances at two continuations.
* `atCall target n` is the library's rule. `map_splitCursor_splitAtValid` says that the library's
  `splitAtValid` is `runUntil` at that rule, `cut_of_located` that a located path is the path cut
  at that rule, and `map_ofForkView_fork` that forking a located path is rerunning what is left.
-/

universe uA uB v w

namespace Spike

open PFunctor PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {α : Type v}

namespace Stopping

/-! ## Pointed and forked paths -/

/-- A path with a point on it: a cursor and a path of what is left. -/
abbrev Pointed (t : FreeM P α) : Type (max uA uB v) :=
  Σ c : Cursor t, Path c.residual

/-- The path a pointed path stands for. -/
def Pointed.path {t : FreeM P α} (x : Pointed t) : Path t :=
  x.1.plug x.2

/-- A pointed path below one answer. -/
def Pointed.down {a : P.A} {rest : P.B a → FreeM P α} (b : P.B a) (x : Pointed (rest b)) :
    Pointed (FreeM.liftBind a rest) :=
  ⟨Cursor.down b x.1, x.2⟩

/-- Two paths that share a prefix: a cursor and two paths of what is left. -/
abbrev Forked (t : FreeM P α) : Type (max uA uB v) :=
  Σ c : Cursor t, Path c.residual × Path c.residual

/-! ## Running to a rule -/

/-- Run a program to the first cursor at which `stop` holds, or to its end. -/
def runUntil : (t : FreeM P α) → (Cursor t → Bool) → FreeM P (Cursor t)
  | .pure x, _ => FreeM.pure (Cursor.root (FreeM.pure x))
  | .liftBind a rest, stop =>
    if stop (Cursor.root (FreeM.liftBind a rest)) then
      FreeM.pure (Cursor.root (FreeM.liftBind a rest))
    else
      FreeM.liftBind a fun b =>
        FreeM.map (Cursor.down b) (runUntil (rest b) fun c => stop (Cursor.down b c))

/-- Where a complete path stops under `stop`, with the rest of the path. -/
def cut : (t : FreeM P α) → (Cursor t → Bool) → Path t → Pointed t
  | .pure x, _, _ => ⟨Cursor.root (FreeM.pure x), (PUnit.unit : Path (FreeM.pure x : FreeM P α))⟩
  | .liftBind a rest, stop, ⟨b, p⟩ =>
    if stop (Cursor.root (FreeM.liftBind a rest)) then
      ⟨Cursor.root (FreeM.liftBind a rest), (⟨b, p⟩ : Path (FreeM.liftBind a rest))⟩
    else (cut (rest b) (fun c => stop (Cursor.down b c)) p).down b

/-- Cutting a path loses nothing. -/
theorem path_cut : (t : FreeM P α) → (stop : Cursor t → Bool) → (p : Path t) →
    (cut t stop p).path = p
  | .pure _, _, _ => rfl
  | .liftBind a rest, stop, ⟨b, p⟩ => by
    by_cases h : stop (Cursor.root (FreeM.liftBind a rest))
    · rw [cut, ite_eq_left h]; rfl
    · rw [cut, ite_eq_right h]
      exact congrArg (fun q => (⟨b, q⟩ : Path (FreeM.liftBind a rest)))
        (path_cut (rest b) _ p)

/-- A path stops at the root when the rule holds there. -/
theorem cut_of_stop {a : P.A} {rest : P.B a → FreeM P α}
    (stop : Cursor (FreeM.liftBind a rest) → Bool)
    (h : stop (Cursor.root (FreeM.liftBind a rest)) = true) :
    (p : Path (FreeM.liftBind a rest)) →
      cut (FreeM.liftBind a rest) stop p = ⟨Cursor.root (FreeM.liftBind a rest), p⟩
  | ⟨b, p⟩ => by rw [cut, ite_eq_left h]

/-- A path goes on below its first answer when the rule does not hold at the root. -/
theorem cut_of_not_stop {a : P.A} {rest : P.B a → FreeM P α}
    (stop : Cursor (FreeM.liftBind a rest) → Bool)
    (h : stop (Cursor.root (FreeM.liftBind a rest)) = false) (b : P.B a) (p : Path (rest b)) :
    cut (FreeM.liftBind a rest) stop (⟨b, p⟩ : Path (FreeM.liftBind a rest)) =
      (cut (rest b) (fun c => stop (Cursor.down b c)) p).down b := by
  rw [cut, ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-- The prefix up to the stopping point, followed by what is left, is the program. -/
theorem runUntil_bind_residual : (t : FreeM P α) → (stop : Cursor t → Bool) →
    (runUntil t stop).bind (fun c => c.residual) = t
  | .pure _, _ => rfl
  | .liftBind a rest, stop => by
    by_cases h : stop (Cursor.root (FreeM.liftBind a rest))
    · rw [runUntil, ite_eq_left h]; rfl
    · rw [runUntil, ite_eq_right h]
      refine congrArg (FreeM.liftBind a) (funext fun b => ?_)
      rw [FreeM.bind_map]
      exact runUntil_bind_residual (rest b) _

/-- Running to the end and then cutting the path is running to the stopping point and then
running what is left. -/
theorem withPath_bind_cut {β : Type w} : (t : FreeM P α) → (stop : Cursor t → Bool) →
    (k : Pointed t → FreeM P β) →
    (withPath t).bind (fun p => k (cut t stop p)) =
      (runUntil t stop).bind fun c => (withPath c.residual).bind fun q => k ⟨c, q⟩
  | .pure _, _, _ => rfl
  | .liftBind a rest, stop, k => by
    rw [withPath_liftBind_bind]
    by_cases h : stop (Cursor.root (FreeM.liftBind a rest))
    · rw [runUntil, ite_eq_left h]
      change _ = (withPath (FreeM.liftBind a rest)).bind
        fun q => k ⟨Cursor.root (FreeM.liftBind a rest), q⟩
      rw [withPath_liftBind_bind]
      refine congrArg (FreeM.liftBind a) (funext fun b => congrArg (FreeM.bind _) (funext fun p => ?_))
      rw [cut, ite_eq_left h]
    · rw [runUntil, ite_eq_right h]
      refine congrArg (FreeM.liftBind a) (funext fun b => ?_)
      rw [FreeM.bind_map]
      refine Eq.trans ?_ (withPath_bind_cut (rest b) (fun c => stop (Cursor.down b c))
        fun x => k (x.down b))
      refine congrArg (FreeM.bind _) (funext fun p => ?_)
      rw [cut, ite_eq_right h]

theorem bind_pure_map {β : Type*} {γ : Type*} (f : β → γ) (x : FreeM P β) :
    (x.bind fun y => FreeM.pure (f y)) = FreeM.map f x := by
  induction x with
  | pure _ => rfl
  | lift_bind a rest ih => exact congrArg (FreeM.liftBind a) (funext ih)

/-- The completion law: a complete run is a run to the stopping point, a run of what is left,
and the plug. -/
theorem withPath_eq_runUntil_bind (t : FreeM P α) (stop : Cursor t → Bool) :
    withPath t = (runUntil t stop).bind fun c => FreeM.map c.plug (withPath c.residual) :=
  calc withPath t = FreeM.map id (withPath t) := (FreeM.id_map _).symm
    _ = (withPath t).bind fun p => FreeM.pure (cut t stop p).path := by
      rw [← bind_pure_map]
      exact congrArg (FreeM.bind _) (funext fun p => congrArg FreeM.pure (path_cut t stop p).symm)
    _ = _ := (withPath_bind_cut t stop fun x => FreeM.pure x.path).trans
      (congrArg (FreeM.bind _) (funext fun c => bind_pure_map _ _))

/-- Run what is left after a pointed path once more. -/
def Pointed.rerun {t : FreeM P α} (x : Pointed t) : FreeM P (Forked t) :=
  FreeM.map (fun q => (⟨x.1, x.2, q⟩ : Forked t)) (withPath x.1.residual)

/-- Run, cut the path, run the rest again: the prefix is run once and what is left twice. -/
theorem withPath_bind_rerun_cut (t : FreeM P α) (stop : Cursor t → Bool) :
    (withPath t).bind (fun p => (cut t stop p).rerun) =
      (runUntil t stop).bind fun c => (withPath c.residual).bind fun q =>
        FreeM.map (fun q' => (⟨c, q, q'⟩ : Forked t)) (withPath c.residual) :=
  withPath_bind_cut t stop Pointed.rerun

/-! ## The rule of the library: before call `n` of one request -/

/-- The first request of a program, if it has one. -/
def head? : FreeM P α → Option P.A
  | .pure _ => none
  | .liftBind a _ => some a

/-- The cursor at which a split stopped. -/
def splitCursor {target : P.A} {t : FreeM P α} {n : ℕ} : Cursor.Split target t n → Cursor t
  | .missing path => Cursor.ofPath t path
  | .found occ => occ.toCursor

theorem splitCursor_prependSame {target : P.A} {rest : P.B target → FreeM P α} {n : ℕ}
    (b : P.B target) (s : Cursor.Split target (rest b) n) :
    splitCursor (Cursor.Split.prependSame b s) = Cursor.down b (splitCursor s) := by
  cases s <;> rfl

theorem splitCursor_prependOther {a target : P.A} (h : a ≠ target) {rest : P.B a → FreeM P α}
    {n : ℕ} (b : P.B a) (s : Cursor.Split target (rest b) n) :
    splitCursor (Cursor.Split.prependOther h b s) = Cursor.down b (splitCursor s) := by
  cases s <;> rfl

section Calls

variable [DecidableEq P.A]

/-- The rule that stops before call `n` of `target`. -/
def atCall (target : P.A) (n : ℕ) {t : FreeM P α} (c : Cursor t) : Bool :=
  decide (head? c.residual = some target ∧ TraceList.occurrences target c.trace = n)

theorem atCall_root_pure (target : P.A) (n : ℕ) (x : α) :
    atCall target n (Cursor.root (FreeM.pure x : FreeM P α)) = false :=
  decide_eq_false fun h => Option.some_ne_none target h.1.symm

theorem atCall_root_self (target : P.A) (rest : P.B target → FreeM P α) :
    atCall target 0 (Cursor.root (FreeM.liftBind target rest)) = true :=
  decide_eq_true ⟨rfl, rfl⟩

theorem atCall_root_self_succ (target : P.A) (rest : P.B target → FreeM P α) (n : ℕ) :
    atCall target (n + 1) (Cursor.root (FreeM.liftBind target rest)) = false :=
  decide_eq_false fun h => Nat.succ_ne_zero n h.2.symm

theorem atCall_root_of_ne {a target : P.A} (h : a ≠ target) (rest : P.B a → FreeM P α) (n : ℕ) :
    atCall target n (Cursor.root (FreeM.liftBind a rest)) = false :=
  decide_eq_false fun hh => h (Option.some.inj hh.1)

theorem atCall_down_self (target : P.A) {rest : P.B target → FreeM P α} (n : ℕ)
    (b : P.B target) (c : Cursor (rest b)) :
    atCall target (n + 1) (Cursor.down b c) = atCall target n c := by
  show decide (head? c.residual = some target ∧
      TraceList.occurrences target (FreeMonoid.of (α := P.Idx) ⟨target, b⟩ * c.trace) = n + 1) =
    decide (head? c.residual = some target ∧ TraceList.occurrences target c.trace = n)
  rw [TraceList.occurrences_cons_self]
  exact decide_eq_decide.2 (and_congr_right fun _ => Nat.succ_inj)

theorem atCall_down_of_ne {a target : P.A} (h : a ≠ target) {rest : P.B a → FreeM P α} (n : ℕ)
    (b : P.B a) (c : Cursor (rest b)) :
    atCall target n (Cursor.down b c) = atCall target n c := by
  show decide (head? c.residual = some target ∧
      TraceList.occurrences target (FreeMonoid.of (α := P.Idx) ⟨a, b⟩ * c.trace) = n) =
    decide (head? c.residual = some target ∧ TraceList.occurrences target c.trace = n)
  rw [TraceList.occurrences_cons_of_ne h]

/-- An occurrence satisfies the rule of its own index. -/
theorem atCall_toCursor {target : P.A} {t : FreeM P α} {n : ℕ}
    (occ : Cursor.Occurrence target t n) : atCall target n occ.toCursor = true :=
  decide_eq_true ⟨rfl, occ.occurrences_before⟩

/-- The library's split is `runUntil` at the rule `atCall`. -/
theorem map_splitCursor_splitAtValid (target : P.A) : (t : FreeM P α) → (n : ℕ) →
    FreeM.map (fun r => splitCursor r.1) (Cursor.splitAtValid target t n) =
      runUntil t (atCall target n) := by
  intro t
  induction t using FreeM.rec with
  | pure x => intro n; rfl
  | liftBind a rest ih =>
    intro n
    by_cases h : a = target
    · subst h
      cases n with
      | zero =>
        rw [Cursor.splitAtValid_liftBind_same_zero, runUntil, ite_eq_left (atCall_root_self a rest)]
        rfl
      | succ n =>
        rw [Cursor.splitAtValid_liftBind_same_succ, runUntil,
          ite_eq_right (by rw [atCall_root_self_succ]; exact Bool.false_ne_true)]
        refine congrArg (FreeM.liftBind a) (funext fun b => ?_)
        rw [show (fun c : Cursor (rest b) => atCall a (n + 1) (Cursor.down b c)) = atCall a n from
          funext fun c => atCall_down_self a n b c, ← ih b n, FreeM.map_map, FreeM.map_map]
        exact congrArg (fun f => FreeM.map f (Cursor.splitAtValid a (rest b) n))
          (funext fun r => splitCursor_prependSame b r.1)
    · rw [Cursor.splitAtValid_liftBind_other h, runUntil,
        ite_eq_right (by rw [atCall_root_of_ne h]; exact Bool.false_ne_true)]
      refine congrArg (FreeM.liftBind a) (funext fun b => ?_)
      rw [show (fun c : Cursor (rest b) => atCall target n (Cursor.down b c)) = atCall target n from
        funext fun c => atCall_down_of_ne h n b c, ← ih b n, FreeM.map_map, FreeM.map_map]
      exact congrArg (fun f => FreeM.map f (Cursor.splitAtValid target (rest b) n))
        (funext fun r => splitCursor_prependOther h b r.1)

end Calls

/-! ## The library's types as pointed and forked paths -/

/-- A completion of an occurrence is a path of what is left at its cursor. -/
def ofCompletion {target : P.A} {t : FreeM P α} {n : ℕ} {occ : Cursor.Occurrence target t n}
    (c : occ.Completion) : Pointed t :=
  ⟨occ.toCursor, (⟨c.answer, c.suffix⟩ : Path (FreeM.liftBind target occ.resume))⟩

theorem path_ofCompletion {target : P.A} {t : FreeM P α} {n : ℕ}
    {occ : Cursor.Occurrence target t n} (c : occ.Completion) :
    (ofCompletion c).path = c.path :=
  rfl

/-- The path of a completion, cut at the rule of its occurrence, is the completion. -/
theorem cut_path_completion [DecidableEq P.A] {target : P.A} {t : FreeM P α} {n : ℕ}
    (occ : Cursor.Occurrence target t n) (c : occ.Completion) :
    cut t (atCall target n) c.path = ofCompletion c := by
  induction occ with
  | here rest =>
    exact cut_of_stop (atCall target 0) (atCall_root_self target rest) _
  | @stepSame next n b tail ih =>
    obtain ⟨answer, suffix⟩ := c
    refine (cut_of_not_stop (atCall target (n + 1)) (atCall_root_self_succ target next n) b
      (tail.plug answer suffix)).trans ?_
    rw [show (fun c : Cursor (next b) => atCall target (n + 1) (Cursor.down b c)) =
      atCall target n from funext fun c => atCall_down_self target n b c]
    exact congrArg (Pointed.down b) (ih ⟨answer, suffix⟩)
  | @stepOther a next n hne b tail ih =>
    obtain ⟨answer, suffix⟩ := c
    refine (cut_of_not_stop (atCall target n) (atCall_root_of_ne hne next n) b
      (tail.plug answer suffix)).trans ?_
    rw [show (fun c : Cursor (next b) => atCall target n (Cursor.down b c)) =
      atCall target n from funext fun c => atCall_down_of_ne hne n b c]
    exact congrArg (Pointed.down b) (ih ⟨answer, suffix⟩)

/-- A located path is the path cut at the rule of its index. -/
theorem cut_of_located [DecidableEq P.A] {target : P.A} {t : FreeM P α} {path : Path t} {n : ℕ}
    (located : Cursor.Located target t path n) :
    cut t (atCall target n) path = ofCompletion located.completion := by
  obtain ⟨occ, completion, rfl⟩ := located
  exact cut_path_completion occ completion

/-- A fork view is two paths that share a prefix. -/
def ofForkView {target : P.A} {t : FreeM P α} {n : ℕ} (view : Cursor.ForkView target t n) :
    Forked t :=
  ⟨view.occurrence.toCursor,
    (⟨view.first.answer, view.first.suffix⟩ : Path (FreeM.liftBind target view.occurrence.resume)),
    (⟨view.second.answer, view.second.suffix⟩ :
      Path (FreeM.liftBind target view.occurrence.resume))⟩

theorem plug_ofForkView_fst {target : P.A} {t : FreeM P α} {n : ℕ}
    (view : Cursor.ForkView target t n) :
    (ofForkView view).1.plug (ofForkView view).2.1 = view.firstPath :=
  rfl

theorem plug_ofForkView_snd {target : P.A} {t : FreeM P α} {n : ℕ}
    (view : Cursor.ForkView target t n) :
    (ofForkView view).1.plug (ofForkView view).2.2 = view.secondPath :=
  rfl

/-- Forking a located path is rerunning the pointed path it stands for. -/
theorem map_ofForkView_fork {target : P.A} {t : FreeM P α} {path : Path t} {n : ℕ}
    (located : Cursor.Located target t path n) :
    FreeM.map ofForkView located.fork = (ofCompletion located.completion).rerun := by
  rw [Cursor.Located.fork_eq_map_complete, FreeM.map_map]
  unfold Pointed.rerun Cursor.Occurrence.complete
  rw [FreeM.map_liftBind]
  change _ = FreeM.map _ (withPath (FreeM.liftBind target located.occurrence.resume))
  refine congrArg (FreeM.liftBind target) (funext fun answer => ?_)
  refine (FreeM.map_map _ _ _).trans (Eq.trans ?_ (FreeM.map_map _ _ _).symm)
  rfl

end Stopping

section Axioms

#print axioms Stopping.path_cut
#print axioms Stopping.runUntil_bind_residual
#print axioms Stopping.withPath_bind_cut
#print axioms Stopping.withPath_eq_runUntil_bind
#print axioms Stopping.map_splitCursor_splitAtValid
#print axioms Stopping.cut_of_located
#print axioms Stopping.map_ofForkView_fork

end Axioms

end Spike
