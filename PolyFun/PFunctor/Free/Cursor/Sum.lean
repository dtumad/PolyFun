/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cursor.Stopping
public import PolyFun.PFunctor.Free.WP.Stopping
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs

/-!
# Sums over the cursors of a run

A cursor of a program is a position that a run may pass. This file reads a *charge* on cursors,
a value `c cursor` for every cursor, by a specification `Φ`: `PFunctor.FreeM.cursorSum Φ x c` adds
the charge at the root to the reading by `Φ` of the sums below each answer. When `Φ` integrates
against answer measures, it is the expected sum of the charges at the cursors that the run
passes.

Three readings of a program are sums over cursors:

* its value `wpFold Φ x post` is the sum of the charge that is `post` at the cursors whose
  residual is a leaf (`cursorSum_leafCharge`);
* a charge for each request is the charge that depends on the first request of the residual
  (`PFunctor.FreeM.headCharge`);
* a charge may also depend on the whole prefix, such as its length.

## Main statements

* `PFunctor.FreeM.cursorSum_add`, `PFunctor.FreeM.cursorSum_mono`: the sum is additive and
  monotone in the charge, for an additive and a monotone specification.
* `PFunctor.FreeM.cursorSum_eq_add_cursorSum_ahead`: the sum of a charge is its value at the
  root plus the sum of the charge that each cursor expects one step ahead.
* `PFunctor.FreeM.wpFold_takeUntil_le_cursorSum`: the charge at the cursor where a run stops is
  at most the sum of the charges along the run.
* `PFunctor.FreeM.wpFold_add_cursorSum_stepThen`: two specifications differ by a sum over
  cursors. At each cursor the run so far is read by the first specification and the rest by the
  second, and the two sides differ in which of them reads the request at the cursor.
* `PFunctor.FreeM.wpFold_le_wpFold_add_cursorSum`: if the two readings of the request at each
  cursor differ by at most `ε cursor`, the values differ by at most the sum of `ε`.
-/

public section

universe uA uB v w

namespace PFunctor

variable {P : PFunctor.{uA, uB}} {α : Type v} {l : Type w}

/-- A specification is additive when each operation is additive in its continuation. -/
@[expose] def OpSpec.Additive [Add l] (Φ : OpSpec P l) : Prop :=
  ∀ (a : P.A) (k₁ k₂ : P.B a → l), Φ a (fun b => k₁ b + k₂ b) = Φ a k₁ + Φ a k₂

namespace FreeM

/-! ## The sum of a charge over cursors -/

/-- The sum of a charge over the cursors of a program, read by the specification `Φ`: the charge
at the root, plus the reading by `Φ` of the sums below each answer. -/
@[expose] def cursorSum [Add l] (Φ : OpSpec P l) :
    (program : FreeM P α) → (Cursor program → l) → l
  | .pure x, c => c (Cursor.root (FreeM.pure x))
  | .liftBind a next, c =>
    c (Cursor.root (FreeM.liftBind a next)) +
      Φ a fun b => cursorSum Φ (next b) fun cursor => c (Cursor.down b cursor)

@[simp]
theorem cursorSum_pure [Add l] (Φ : OpSpec P l) (x : α)
    (c : Cursor (pure x : FreeM P α) → l) :
    cursorSum Φ (pure x) c = c (Cursor.root (pure x)) :=
  rfl

theorem cursorSum_liftBind [Add l] (Φ : OpSpec P l) (a : P.A) (next : P.B a → FreeM P α)
    (c : Cursor (FreeM.liftBind a next) → l) :
    cursorSum Φ (FreeM.liftBind a next) c =
      c (Cursor.root (FreeM.liftBind a next)) +
        Φ a fun b => cursorSum Φ (next b) fun cursor => c (Cursor.down b cursor) :=
  rfl

/-- The sum over cursors is additive in the charge. -/
theorem cursorSum_add [AddCommSemigroup l] {Φ : OpSpec P l} (hΦ : Φ.Additive) :
    (x : FreeM P α) → (c₁ c₂ : Cursor x → l) →
    cursorSum Φ x (fun cursor => c₁ cursor + c₂ cursor) = cursorSum Φ x c₁ + cursorSum Φ x c₂
  | .pure _, _, _ => rfl
  | .liftBind a next, c₁, c₂ => by
    simp only [cursorSum_liftBind]
    rw [funext fun b => cursorSum_add hΦ (next b) _ _, hΦ a, add_add_add_comm]

/-- The sum over cursors is monotone in the charge. -/
theorem cursorSum_mono [Add l] [Preorder l] [AddLeftMono l] [AddRightMono l] {Φ : OpSpec P l}
    (hΦ : Φ.Monotone) :
    (x : FreeM P α) → {c₁ c₂ : Cursor x → l} → (∀ cursor, c₁ cursor ≤ c₂ cursor) →
    cursorSum Φ x c₁ ≤ cursorSum Φ x c₂
  | .pure _, _, _, h => h _
  | .liftBind a next, _, _, h =>
    add_le_add (h _) (hΦ a fun b => cursorSum_mono hΦ (next b) fun _ => h _)

/-! ## Charges that depend on the residual -/

/-- The charge of a leaf: `post` at a leaf and zero at a request. -/
@[expose] def leafCharge [Zero l] (post : α → l) : FreeM P α → l
  | .pure x => post x
  | .liftBind _ _ => 0

/-- The charge of a request: `c a` at a request `a` and zero at a leaf. -/
@[expose] def headCharge [Zero l] (c : P.A → l) : FreeM P α → l
  | .pure _ => 0
  | .liftBind a _ => c a

/-- The value of a program is the sum over its cursors of the postcondition at the leaves. -/
theorem cursorSum_leafCharge [AddZeroClass l] (Φ : OpSpec P l) (post : α → l) :
    (x : FreeM P α) → cursorSum Φ x (fun cursor => leafCharge post cursor.residual) =
      wpFold Φ x post
  | .pure _ => rfl
  | .liftBind a next => by
    rw [cursorSum_liftBind, wpFold_liftBind]
    exact (zero_add _).trans
      (congrArg (Φ a) (funext fun b => cursorSum_leafCharge Φ post (next b)))

/-! ## One step ahead -/

/-- Extend a cursor at a request by one answer. -/
@[expose] def Cursor.Spine.snoc {program : FreeM P α} {a : P.A} {next : P.B a → FreeM P α}
    (spine : Cursor.Spine program (FreeM.liftBind a next)) (b : P.B a) : Cursor program :=
  ⟨next b, spine.comp (.down b (.root (next b)))⟩

@[simp]
theorem Cursor.Spine.residual_snoc {program : FreeM P α} {a : P.A} {next : P.B a → FreeM P α}
    (spine : Cursor.Spine program (FreeM.liftBind a next)) (b : P.B a) :
    (spine.snoc b).residual = next b :=
  rfl

@[simp]
theorem Cursor.Spine.length_snoc {program : FreeM P α} {a : P.A} {next : P.B a → FreeM P α}
    (spine : Cursor.Spine program (FreeM.liftBind a next)) (b : P.B a) :
    (spine.snoc b).length = spine.length + 1 := by
  rw [Cursor.Spine.snoc, Cursor.length, Cursor.Spine.length_comp]
  rfl

theorem Cursor.Spine.trace_snoc {program : FreeM P α} {a : P.A} {next : P.B a → FreeM P α}
    (spine : Cursor.Spine program (FreeM.liftBind a next)) (b : P.B a) :
    (spine.snoc b).trace = spine.trace * FreeMonoid.of (α := P.Idx) ⟨a, b⟩ := by
  rw [Cursor.Spine.snoc, Cursor.trace, Cursor.Spine.trace_comp]
  simp [Cursor.Spine.trace]

/-- The charge that a cursor expects one step ahead: at a request, the reading by `Φ` of the
charges at the cursors below each answer, and zero at a leaf. -/
@[expose] def Cursor.Spine.ahead [Zero l] (Φ : OpSpec P l) {program : FreeM P α}
    (c : Cursor program → l) : (residual : FreeM P α) → Cursor.Spine program residual → l
  | .pure _, _ => 0
  | .liftBind a next, spine =>
    Φ a fun b => c ⟨next b, spine.comp (.down b (.root (next b)))⟩

/-- The charge that a cursor expects one step ahead. -/
@[expose] def Cursor.ahead [Zero l] (Φ : OpSpec P l) {program : FreeM P α}
    (c : Cursor program → l) (cursor : Cursor program) : l :=
  Cursor.Spine.ahead Φ c cursor.residual cursor.spine

theorem Cursor.ahead_down [Zero l] (Φ : OpSpec P l) {a : P.A} {next : P.B a → FreeM P α}
    (c : Cursor (FreeM.liftBind a next) → l) (b : P.B a) (cursor : Cursor (next b)) :
    Cursor.ahead Φ c (Cursor.down b cursor) =
      Cursor.ahead Φ (fun cursor => c (Cursor.down b cursor)) cursor := by
  obtain ⟨residual, spine⟩ := cursor
  cases residual <;> rfl

/-- The sum of a charge is its value at the root plus the sum of the charge that each cursor
expects one step ahead. -/
theorem cursorSum_eq_add_cursorSum_ahead [AddCommMonoid l] {Φ : OpSpec P l} (hΦ : Φ.Additive) :
    (x : FreeM P α) → (c : Cursor x → l) →
    cursorSum Φ x c = c (Cursor.root x) + cursorSum Φ x (Cursor.ahead Φ c)
  | .pure _, _ => (add_zero _).symm
  | .liftBind a next, c => by
    rw [cursorSum_liftBind, cursorSum_liftBind]
    have ih := fun b =>
      cursorSum_eq_add_cursorSum_ahead hΦ (next b) fun cursor => c (Cursor.down b cursor)
    rw [funext ih, hΦ a]
    simp only [Cursor.ahead_down]
    rfl

/-! ## The charge where a run stops -/

/-- The charge at the cursor where a run stops is at most the sum of the charges along the
run. -/
theorem wpFold_takeUntil_le_cursorSum [AddCommMonoid l] [PartialOrder l]
    [CanonicallyOrderedAdd l] {Φ : OpSpec P l} (hΦ : Φ.Monotone) :
    (x : FreeM P α) → (stop : Cursor x → Bool) → (c : Cursor x → l) →
    wpFold Φ (takeUntil x stop) c ≤ cursorSum Φ x c
  | .pure _, _, _ => le_rfl
  | .liftBind a next, stop, c => by
    rw [cursorSum_liftBind]
    cases h : stop (Cursor.root (FreeM.liftBind a next))
    · rw [takeUntil_liftBind_of_not_stop h, wpFold_liftBind]
      refine le_add_left (hΦ a fun b => ?_)
      rw [wpFold_map']
      exact wpFold_takeUntil_le_cursorSum hΦ (next b) _ _
    · rw [takeUntil_liftBind_of_stop h]
      exact le_self_add

/-- A run stops at once when the rule holds at the root. -/
theorem takeUntil_of_stop_root :
    (x : FreeM P α) → {stop : Cursor x → Bool} → stop (Cursor.root x) = true →
    takeUntil x stop = FreeM.pure (Cursor.root x)
  | .pure _, _, _ => rfl
  | .liftBind _ _, _, h => takeUntil_liftBind_of_stop h

/-- If the rule holds at the end of a path, it holds where the path is cut: the path is cut
earlier at a cursor where the rule holds, or it is cut at its end. -/
theorem Path.stop_cut_of_stop_ofPath :
    (x : FreeM P α) → (stop : Cursor x → Bool) → (path : Path x) →
    stop (Cursor.ofPath x path) = true → stop (Path.cut x stop path).1 = true
  | .pure _, _, _, h => h
  | .liftBind a next, stop, ⟨answer, path⟩, h => by
    cases hroot : stop (Cursor.root (FreeM.liftBind a next))
    · rw [Path.cut_of_not_stop hroot]
      exact Path.stop_cut_of_stop_ofPath (next answer) (fun c => stop (Cursor.down answer c))
        path h
    · rw [Path.cut_of_stop hroot]
      exact hroot

/-! ## Two specifications -/

/-- The first request read by `Ψ` and the rest of the program by `Φ`. A leaf reads zero. -/
@[expose] def stepThen [Zero l] (Ψ Φ : OpSpec P l) (post : α → l) : FreeM P α → l
  | .pure _ => 0
  | .liftBind a next => Ψ a fun b => wpFold Φ (next b) post

@[simp]
theorem stepThen_pure [Zero l] (Ψ Φ : OpSpec P l) (post : α → l) (x : α) :
    stepThen Ψ Φ post (pure x : FreeM P α) = 0 :=
  rfl

theorem stepThen_liftBind [Zero l] (Ψ Φ : OpSpec P l) (post : α → l) (a : P.A)
    (next : P.B a → FreeM P α) :
    stepThen Ψ Φ post (FreeM.liftBind a next) = Ψ a fun b => wpFold Φ (next b) post :=
  rfl

/-- Two specifications differ by a sum over cursors. At each cursor the run so far is read by
`Φ₀` and the rest by `Φ₁`; on the left the request at the cursor is read by `Φ₀`, and on the
right by `Φ₁`. -/
theorem wpFold_add_cursorSum_stepThen [AddCommMonoid l] {Φ₀ : OpSpec P l} (hΦ₀ : Φ₀.Additive)
    (Φ₁ : OpSpec P l) (post : α → l) :
    (x : FreeM P α) →
    wpFold Φ₁ x post + cursorSum Φ₀ x (fun cursor => stepThen Φ₀ Φ₁ post cursor.residual) =
      wpFold Φ₀ x post + cursorSum Φ₀ x (fun cursor => stepThen Φ₁ Φ₁ post cursor.residual)
  | .pure _ => rfl
  | .liftBind a next => by
    have ih := fun b => wpFold_add_cursorSum_stepThen hΦ₀ Φ₁ post (next b)
    simp only [cursorSum_liftBind, wpFold_liftBind, Cursor.residual_root, Cursor.residual_down,
      stepThen_liftBind]
    calc Φ₁ a (fun b => wpFold Φ₁ (next b) post) +
          (Φ₀ a (fun b => wpFold Φ₁ (next b) post) +
            Φ₀ a fun b => cursorSum Φ₀ (next b) fun cursor =>
              stepThen Φ₀ Φ₁ post cursor.residual)
        = Φ₁ a (fun b => wpFold Φ₁ (next b) post) +
            Φ₀ a (fun b => wpFold Φ₁ (next b) post +
              cursorSum Φ₀ (next b) fun cursor => stepThen Φ₀ Φ₁ post cursor.residual) := by
          rw [hΦ₀ a]
      _ = Φ₁ a (fun b => wpFold Φ₁ (next b) post) +
            Φ₀ a (fun b => wpFold Φ₀ (next b) post +
              cursorSum Φ₀ (next b) fun cursor => stepThen Φ₁ Φ₁ post cursor.residual) := by
          rw [funext ih]
      _ = Φ₀ a (fun b => wpFold Φ₀ (next b) post) +
          (Φ₁ a (fun b => wpFold Φ₁ (next b) post) +
            Φ₀ a fun b => cursorSum Φ₀ (next b) fun cursor =>
              stepThen Φ₁ Φ₁ post cursor.residual) := by
          rw [hΦ₀ a, add_left_comm]

/-- If the two readings of the request at each cursor differ by at most `ε cursor`, the values of
the program differ by at most the sum of `ε` over cursors, read by the first specification. -/
theorem wpFold_le_wpFold_add_cursorSum [AddCommMonoid l] [PartialOrder l] [IsOrderedAddMonoid l]
    [CanonicallyOrderedAdd l] {Φ₀ : OpSpec P l} (hmono : Φ₀.Monotone) (hadd : Φ₀.Additive)
    (Φ₁ : OpSpec P l) (post : α → l) :
    (x : FreeM P α) → (ε : Cursor x → l) →
    (∀ cursor : Cursor x, stepThen Φ₁ Φ₁ post cursor.residual ≤
      stepThen Φ₀ Φ₁ post cursor.residual + ε cursor) →
    wpFold Φ₁ x post ≤ wpFold Φ₀ x post + cursorSum Φ₀ x ε
  | .pure _, _, _ => le_self_add
  | .liftBind a next, ε, h => by
    have ih : ∀ b, wpFold Φ₁ (next b) post ≤
        wpFold Φ₀ (next b) post + cursorSum Φ₀ (next b) fun cursor => ε (Cursor.down b cursor) :=
      fun b => wpFold_le_wpFold_add_cursorSum hmono hadd Φ₁ post (next b) _
        fun cursor => h (Cursor.down b cursor)
    rw [cursorSum_liftBind, wpFold_liftBind, wpFold_liftBind]
    calc Φ₁ a (fun b => wpFold Φ₁ (next b) post)
        ≤ Φ₀ a (fun b => wpFold Φ₁ (next b) post) + ε (Cursor.root _) :=
          h (Cursor.root _)
      _ ≤ Φ₀ a (fun b => wpFold Φ₀ (next b) post +
            cursorSum Φ₀ (next b) fun cursor => ε (Cursor.down b cursor)) +
            ε (Cursor.root _) :=
          add_le_add_left (hmono a ih) _
      _ = Φ₀ a (fun b => wpFold Φ₀ (next b) post) + (ε (Cursor.root _) +
            Φ₀ a fun b => cursorSum Φ₀ (next b) fun cursor => ε (Cursor.down b cursor)) := by
          rw [hadd a, add_assoc, add_comm (ε _)]

/-! ## A run read by two stateful specifications, up to a stopping rule

A specification with carrier `S → l` reads a request in a state. The statements below compare two
such specifications on one program. A rule `stop` on cursors and states marks where the comparison
ends: before it the two readings of each request differ by at most `ε`, and at it the second
reading is worth at most `v`. -/

section Stateful

variable {S : Type*}

/-- The reading of a run that ends at the first cursor and state where `stop` holds, where it is
worth `v`. A run that reaches a leaf without stopping is worth zero. -/
@[expose] def stopFold [Zero l] (Φ : OpSpec P (S → l)) :
    (x : FreeM P α) → (Cursor x → S → Bool) → (Cursor x → S → l) → S → l
  | .pure r, stop, v, s =>
    if stop (Cursor.root (FreeM.pure r)) s then v (Cursor.root (FreeM.pure r)) s else 0
  | .liftBind a next, stop, v, s =>
    if stop (Cursor.root (FreeM.liftBind a next)) s then v (Cursor.root (FreeM.liftBind a next)) s
    else Φ a (fun b => stopFold Φ (next b) (fun c => stop (Cursor.down b c))
      fun c => v (Cursor.down b c)) s

theorem stopFold_liftBind_of_stop [Zero l] (Φ : OpSpec P (S → l)) {a : P.A}
    {next : P.B a → FreeM P α} {stop : Cursor (FreeM.liftBind a next) → S → Bool}
    (v : Cursor (FreeM.liftBind a next) → S → l) {s : S}
    (h : stop (Cursor.root (FreeM.liftBind a next)) s = true) :
    stopFold Φ (FreeM.liftBind a next) stop v s = v (Cursor.root (FreeM.liftBind a next)) s := by
  rw [stopFold, ite_eq_left h]

theorem stopFold_liftBind_of_not_stop [Zero l] (Φ : OpSpec P (S → l)) {a : P.A}
    {next : P.B a → FreeM P α} {stop : Cursor (FreeM.liftBind a next) → S → Bool}
    (v : Cursor (FreeM.liftBind a next) → S → l) {s : S}
    (h : stop (Cursor.root (FreeM.liftBind a next)) s = false) :
    stopFold Φ (FreeM.liftBind a next) stop v s =
      Φ a (fun b => stopFold Φ (next b) (fun c => stop (Cursor.down b c))
        fun c => v (Cursor.down b c)) s := by
  rw [stopFold, ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-- **Two specifications, up to a stopping rule.** Suppose that where `stop` holds the second
reading of what is left is at most `v`, and that elsewhere the two readings of the request at the
cursor differ by at most `ε`. Then the second value of the program is at most the first value,
plus the sum of `ε` over cursors, plus the reading of the run that ends where `stop` first holds
with worth `v`, both read by the first specification. -/
theorem wpFold_le_wpFold_add_cursorSum_add_stopFold [AddCommMonoid l] [PartialOrder l]
    [IsOrderedAddMonoid l] [CanonicallyOrderedAdd l] {Φ₀ : OpSpec P (S → l)}
    (hmono : Φ₀.Monotone) (hadd : Φ₀.Additive) (Φ₁ : OpSpec P (S → l)) (post : α → S → l) :
    (x : FreeM P α) → (stop : Cursor x → S → Bool) → (ε v : Cursor x → S → l) →
    (∀ cursor s, stop cursor s = true → wpFold Φ₁ cursor.residual post s ≤ v cursor s) →
    (∀ cursor s, stop cursor s = false → stepThen Φ₁ Φ₁ post cursor.residual s ≤
      stepThen Φ₀ Φ₁ post cursor.residual s + ε cursor s) →
    ∀ s, wpFold Φ₁ x post s ≤
      wpFold Φ₀ x post s + cursorSum Φ₀ x ε s + stopFold Φ₀ x stop v s
  | .pure _, _, _, _, _, _, _ => le_add_right le_self_add
  | .liftBind a next, stop, ε, v, hstop, hstep, s => by
    cases h : stop (Cursor.root (FreeM.liftBind a next)) s
    · have ih : ∀ b, wpFold Φ₁ (next b) post ≤
          wpFold Φ₀ (next b) post +
            (cursorSum Φ₀ (next b) fun c => ε (Cursor.down b c)) +
            stopFold Φ₀ (next b) (fun c => stop (Cursor.down b c)) fun c => v (Cursor.down b c) :=
        fun b => wpFold_le_wpFold_add_cursorSum_add_stopFold hmono hadd Φ₁ post (next b) _ _ _
          (fun c => hstop (Cursor.down b c)) fun c => hstep (Cursor.down b c)
      rw [stopFold_liftBind_of_not_stop Φ₀ v h, cursorSum_liftBind, wpFold_liftBind,
        wpFold_liftBind]
      calc Φ₁ a (fun b => wpFold Φ₁ (next b) post) s
          ≤ Φ₀ a (fun b => wpFold Φ₁ (next b) post) s + ε (Cursor.root _) s :=
            hstep (Cursor.root _) s h
        _ ≤ Φ₀ a (fun b => wpFold Φ₀ (next b) post +
              (cursorSum Φ₀ (next b) fun c => ε (Cursor.down b c)) +
              stopFold Φ₀ (next b) (fun c => stop (Cursor.down b c))
                fun c => v (Cursor.down b c)) s + ε (Cursor.root _) s :=
            add_le_add_left (hmono a ih s) _
        _ = _ := by
            rw [hadd a, hadd a]
            simp only [Pi.add_apply]
            rw [add_right_comm, add_right_comm (Φ₀ a _ s), add_assoc (Φ₀ a _ s)]
    · rw [stopFold_liftBind_of_stop Φ₀ v h]
      exact (hstop _ s h).trans le_add_self

/-- If the two readings agree on every request away from `stop`, the second value is at most the
first value plus the reading of the run that ends where `stop` first holds. -/
theorem wpFold_le_wpFold_add_stopFold [AddCommMonoid l] [PartialOrder l]
    [IsOrderedAddMonoid l] [CanonicallyOrderedAdd l] {Φ₀ : OpSpec P (S → l)}
    (hmono : Φ₀.Monotone) (hadd : Φ₀.Additive) (hzero : ∀ a, Φ₀ a 0 = 0) (Φ₁ : OpSpec P (S → l))
    (post : α → S → l) (x : FreeM P α) (stop : Cursor x → S → Bool) (v : Cursor x → S → l)
    (hstop : ∀ cursor s, stop cursor s = true → wpFold Φ₁ cursor.residual post s ≤ v cursor s)
    (hstep : ∀ cursor s, stop cursor s = false → stepThen Φ₁ Φ₁ post cursor.residual s ≤
      stepThen Φ₀ Φ₁ post cursor.residual s) (s : S) :
    wpFold Φ₁ x post s ≤ wpFold Φ₀ x post s + stopFold Φ₀ x stop v s := by
  have h := wpFold_le_wpFold_add_cursorSum_add_stopFold hmono hadd Φ₁ post x stop 0 v hstop
    (fun cursor s hs => (hstep cursor s hs).trans le_self_add) s
  have hsum : ∀ (y : FreeM P α), cursorSum Φ₀ y (0 : Cursor y → S → l) = 0 := by
    intro y
    induction y using FreeM.rec with
    | pure r => rfl
    | liftBind a next ih =>
      rw [cursorSum_liftBind]
      change (0 : S → l) + Φ₀ a (fun b => cursorSum Φ₀ (next b) 0) = 0
      rw [funext ih, zero_add]
      exact hzero a
  rwa [hsum, Pi.zero_apply, add_zero] at h

end Stateful

end FreeM

end PFunctor
