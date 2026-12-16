/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Display.Selected
public import PolyFun.PFunctor.Free.Measure.Fork
public import PolyFunTest.PFunctor.FreeCursorStoppingExamples

/-!
# Forks at a stopping rule on a closed program

The first fixture is the program of `PolyFunTest/PFunctor/FreeCursorStoppingExamples.lean`: it asks
`target`, then `noise`, then `target` again, and returns the two bits.

The first examples run its forks on a list of bits, one bit for each request. The number of bits
read shows which requests a fork repeats: a fork before call `1` of `target` reads four bits, a
fork before call `0` reads six, and a fork at a rule that never holds reads three. The outputs
show that the second run keeps the answers before the stopping point, and the last component
says whether the two runs take different answers there.

The first integral bound concerns the fork before call `1` of `target`. Every
run makes that call, so the bound holds for every postcondition with values at most one.

At any stopped request, two ordered marks and a selected path on each side describe
exactly the diverging completions. A biased Boolean example checks that the probability
bound counts different answers even if the program ignores them. Stopping after one or
two flips according to the first bit gives the same divergence mass, `4 / 9`.
-/

@[expose] public section

open PFunctor PFunctor.FreeM MeasureTheory
open scoped ENNReal

namespace PolyFunTest.FreeForkStopping

open PolyFunTest.FreeCursorStopping

/-- Run a program on a list of bits, one for each request. A `noise` request reads its bit as a
tag. The result is `none` when the bits run out. -/
def runBits {β : Type} : List Bool → FreeM Query β → Option β
  | _, .pure x => some x
  | [], .liftBind _ _ => none
  | b :: bits, .liftBind Op.noise next => runBits bits (next (if b then 1 else 0))
  | b :: bits, .liftBind Op.target next => runBits bits (next b)

instance : ∀ a, DecidableEq (Query.B a)
  | .noise => inferInstanceAs (DecidableEq (Fin 2))
  | .target => inferInstanceAs (DecidableEq Bool)

/-- The two outputs of a fork, and whether its runs take different answers where they part. -/
def view (forked : Path.Forked twoTargets) : (Bool × Bool) × (Bool × Bool) × Bool :=
  (output twoTargets forked.fst, output twoTargets forked.snd, decide forked.Diverges)

/-! ## A fork at a fixed rule -/

/-- Before call `1` of `target`: the first bit and the tag are read once, and the second bit is
read twice. -/
example :
    (runBits [true, true, false, true]
        (forkUntil twoTargets (Cursor.atCall Op.target 1))).map view =
      some ((true, false), (true, true), true) := by
  decide +kernel

/-- The same fork with the same answer in both runs does not diverge. -/
example :
    (runBits [true, true, false, false]
        (forkUntil twoTargets (Cursor.atCall Op.target 1))).map view =
      some ((true, false), (true, false), false) := by
  decide +kernel

/-- Three bits are not enough: the second run asks a request of its own. -/
example :
    (runBits [true, true, false]
        (forkUntil twoTargets (Cursor.atCall Op.target 1))).map view = none := by
  decide +kernel

/-- Before call `0` of `target` the whole program is run twice. -/
example :
    (runBits [true, true, false, false, true, true]
        (forkUntil twoTargets (Cursor.atCall Op.target 0))).map view =
      some ((true, false), (false, true), true) := by
  decide +kernel

/-- There is no call `2` of `target`. The run ends before the rule holds, nothing is left to run
twice, and the fork returns the output of the run twice. -/
example :
    (runBits [true, true, false]
        (forkUntil twoTargets (Cursor.atCall Op.target 2))).map view =
      some ((true, false), (true, false), false) := by
  decide +kernel

/-! ## A fork at a rule chosen from the output -/

/-- An output with second bit `true` chooses the call of `target` numbered by its first bit. -/
def choose (x : Bool × Bool) : Option (Fin 2) :=
  if x.2 then some (if x.1 then 1 else 0) else none

/-- The rules to choose from: before call `i` of `target`. -/
def stop (i : Fin 2) (cursor : Cursor twoTargets) : Bool :=
  Cursor.atCall Op.target i cursor

/-- The first run returns `(true, true)` and chooses call `1`. The second run keeps the first bit
and reads one more bit. -/
example :
    (runBits [true, true, true, false] (forkBy twoTargets choose stop)).map
        (Option.map fun r => (r.1, view r.2)) =
      some (some (1, (true, true), (true, false), true)) := by
  decide +kernel

/-- The first run returns `(false, true)` and chooses call `0`. The second run reads three more
bits. -/
example :
    (runBits [false, true, true, true, false, true] (forkBy twoTargets choose stop)).map
        (Option.map fun r => (r.1, view r.2)) =
      some (some (0, (false, true), (true, true), true)) := by
  decide +kernel

/-- The first run returns `(true, false)` and chooses no rule. There is no second run. -/
example :
    (runBits [true, true, false] (forkBy twoTargets choose stop)).map
        (Option.map fun r => (r.1, view r.2)) = some none := by
  decide +kernel

/-- The fork with first run `true`, `1`, `true` and any second answer to call `1` of `target` is a
possible output of the fork at the chosen rule: its first output chooses call `1`, and its first
path is cut before that call. -/
example (second : Bool) :
    some ((1 : Fin 2), (⟨beforeSecond, (⟨true, ⟨⟩⟩ : Path (secondTarget true)),
        (⟨second, ⟨⟩⟩ : Path (secondTarget true))⟩ : Path.Forked twoTargets)) ∈
      MonadAttach.support (forkBy twoTargets choose stop) :=
  (some_mem_support_forkBy_iff twoTargets choose stop 1 _).2
    ⟨by cases second <;> decide +kernel, rfl⟩

/-- A fork whose first output chooses no rule is not a possible output. -/
example (second : Bool) :
    some ((1 : Fin 2), (⟨beforeSecond, (⟨false, ⟨⟩⟩ : Path (secondTarget true)),
        (⟨second, ⟨⟩⟩ : Path (secondTarget true))⟩ : Path.Forked twoTargets)) ∉
      MonadAttach.support (forkBy twoTargets choose stop) :=
  fun h => absurd ((some_mem_support_forkBy_iff twoTargets choose stop 1 _).1 h).1
    (by cases second <;> decide +kernel)

/-! ## The bound on the integral -/

/-- Every path of the fixture stops before call `1` of `target`, so it holds two calls of it. -/
example (p : Path twoTargets) :
    1 < TraceList.occurrences Op.target (Path.trace twoTargets p) :=
  (Path.head?_residual_cut_atCall_ne_none_iff Op.target 1 twoTargets p).1 (by
    obtain ⟨b₁, t, b₂, ⟨⟩⟩ := p
    revert b₁ t b₂
    exact fun (b₁ : Bool) (t : Fin 2) (b₂ : Bool) => by
      revert b₁ t b₂
      decide +kernel)

/-- Every run of the fixture makes call `1` of `target`, and the rule stops only at `target`. So
the bound holds for every postcondition with values at most one, with `c` a bound on the mass of
one answer to `target`. -/
example [∀ a, MeasurableSpace (Query.B a)] [∀ a, DiscreteMeasurableSpace (Query.B a)]
    (ν : (a : Query.A) → Measure (Query.B a)) [∀ a, IsSubprobabilityMeasure (ν a)]
    {S : Bool × Bool → ℝ≥0∞} (hS : ∀ x, S x ≤ 1) {c : ℝ≥0∞} (hc : ∀ b, ν Op.target {b} ≤ c) :
    wpFold (OpSpec.lintegral ν) twoTargets S ^ 2 ≤
      wpFold (OpSpec.lintegral ν) (forkUntil twoTargets (Cursor.atCall Op.target 1))
          (Set.indicator {forked | forked.Diverges} fun forked =>
            S (output twoTargets forked.fst) * S (output twoTargets forked.snd)) +
        c * wpFold (OpSpec.lintegral ν) twoTargets S :=
  sq_wpFold_lintegral_le_forkUntil_diverges_add ν twoTargets _ hS
    (fun cursor hstop a ha b => by
      rw [Cursor.head?_residual_of_atCall hstop] at ha
      cases ha
      exact hc b)
    (by
      rintro ⟨b₁, t, b₂, ⟨⟩⟩ -
      revert b₁ t b₂
      exact fun (b₁ : Bool) (t : Fin 2) (b₂ : Bool) => by
        revert b₁ t b₂
        decide +kernel)

/-! ## The two marked answers of a fork -/

section Marks

open PFunctor.Display

universe uA uB v

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-- At a stopped request, diverging completions select two ordered answers and then
one path on each side. The choices below the request use the single-mark display. -/
def markedPairEquiv (a : P.A) (next : P.B a → FreeM P α) :
    (Σ m : (twoOrdered P).position a,
      Selected (single P) (fun _ => PUnit.{1}) (next m.1) ×
        Selected (single P) (fun _ => PUnit.{1}) (next m.2.1)) ≃
    {p : Path (FreeM.liftBind a next) × Path (FreeM.liftBind a next) //
      Path.HeadNe _ p.1 p.2} where
  toFun
    | ⟨⟨b, ⟨d, h⟩⟩, l, r⟩ =>
      ⟨(⟨b, Selected.pathEquiv _ l⟩, ⟨d, Selected.pathEquiv _ r⟩), fun e => h.false ⟨e.symm⟩⟩
  invFun
    | ⟨(⟨b, l⟩, ⟨d, r⟩), h⟩ =>
      ⟨⟨b, ⟨d, ⟨fun e => h e.down.symm⟩⟩⟩, (Selected.pathEquiv _).symm l,
        (Selected.pathEquiv _).symm r⟩
  left_inv := by
    rintro ⟨⟨b, ⟨d, h⟩⟩, l, r⟩
    simp
  right_inv := by
    rintro ⟨⟨⟨b, l⟩, ⟨d, r⟩⟩, h⟩
    simp

/-- The selected paths recover both outputs in order, even when the outputs coincide.
Only the request at the cursor carries two marks. -/
theorem exists_marks_of_diverges {t : FreeM P α} (f : Path.Forked t) (h : f.Diverges) :
    ∃ (a : P.A) (next : P.B a → FreeM P α) (m : (twoOrdered P).position a)
      (l : Selected (single P) (fun _ => PUnit.{1}) (next m.1))
      (r : Selected (single P) (fun _ => PUnit.{1}) (next m.2.1)),
      f.1.residual = FreeM.liftBind a next ∧
      output t f.fst = output (next m.1) (Selected.pathEquiv _ l) ∧
      output t f.snd = output (next m.2.1) (Selected.pathEquiv _ r) := by
  obtain ⟨⟨residual, spine⟩, p, q⟩ := f
  match residual, spine, p, q, h with
  | .pure _, _, _, _, h => exact h.elim
  | .liftBind a next, spine, p, q, h =>
    obtain ⟨⟨m, l, r⟩, he⟩ := (markedPairEquiv a next).surjective ⟨(p, q), h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val he)
    exact ⟨a, next, m, l, r, rfl, spine.output_plug _, spine.output_plug _⟩

end Marks

/-! ## A biased challenge -/

/-- One request with two possible answers. -/
abbrev Coin : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩

noncomputable def biased : (a : Coin.A) → Measure (Coin.B a) :=
  fun _ => (2 / 3 : ℝ≥0∞) • Measure.dirac true + (1 / 3 : ℝ≥0∞) • Measure.dirac false

theorem biased_univ : (2 / 3 : ℝ≥0∞) + 1 / 3 = 1 := by
  rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num, ENNReal.div_self (by norm_num)
    (by norm_num)]

instance (a : Coin.A) : IsProbabilityMeasure (biased a) :=
  ⟨by simpa [biased] using biased_univ⟩

def toss : FreeM Coin Unit := FreeM.liftBind () fun _ => pure ()

def always (_ : Unit) : Option Unit := some ()

def beforeToss (_ : Unit) (_ : Cursor toss) := true

noncomputable def success (o : Option (Unit × Path.Forked toss)) : ℝ≥0∞ :=
  o.elim 0 fun r => Set.indicator {f : Path.Forked toss | f.Diverges} 1 r.2

/-- Both runs return the same value. Divergence tests their answers. -/
theorem divergence_mass :
    wpFold (OpSpec.lintegral biased) (forkBy toss always beforeToss) success = 4 / 9 := by
  let pair (b d : Bool) : Path.Forked toss :=
    ⟨Cursor.root toss, ⟨b, ⟨⟩⟩, ⟨d, ⟨⟩⟩⟩
  have hd (b d : Bool) :
      success (some ((), pair b d)) = if b = d then 0 else 1 := by
    have h : (pair b d).Diverges ↔ b ≠ d := Iff.rfl
    simp only [success, Option.elim_some, Set.indicator, Set.mem_ofPred_eq, h,
      Pi.one_apply, ite_not]
  change wpFold (OpSpec.lintegral biased)
    (FreeM.liftBind () fun b => FreeM.liftBind () fun d =>
      pure (some ((), pair b d))) success = _
  simp only [wpFold_liftBind, wpFold_pure, OpSpec.lintegral_apply, biased,
    lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, hd, ↓reduceIte,
    smul_eq_mul, mul_zero, Bool.true_eq_false, mul_one, zero_add, Bool.false_eq_true, add_zero,
    div_eq_mul_inv]
  rw [show (9 : ℝ≥0∞) = 3 * 3 by norm_num,
    ENNReal.mul_inv (by norm_num) (by norm_num)]
  ring

/-- Flip once to decide whether to consume an extra bit before the challenge. -/
def prefixBits : FreeM Coin Unit :=
  FreeM.liftBind () fun b => if b then pure () else toss

def adaptive : FreeM Coin Unit := prefixBits >>= fun _ => toss

/-- Stop after a first true bit, or after two bits. -/
def ready (_ : Unit) (c : Cursor adaptive) : Bool :=
  match c.trace.toList with
  | [] => false
  | [e] => e.2
  | _ :: _ :: _ => true

def diverged {t : FreeM Coin Unit} (o : Option (Unit × Path.Forked t)) : Bool :=
  o.elim false fun r => decide r.2.Diverges

/-- The prefix runs once. Only the challenge is sampled twice. The two possible stopping
depths use different numbers of bits. -/
theorem adaptive_eq :
    FreeM.map diverged (forkBy adaptive always ready) =
      prefixBits >>= fun _ => FreeM.map diverged (forkBy toss always beforeToss) := by
  apply congrArg (FreeM.liftBind (P := Coin) ())
  funext b
  cases b
  · apply congrArg (FreeM.liftBind (P := Coin) ())
    funext d
    cases d <;> rfl
  · rfl

theorem adaptive_divergence_mass :
    wpFold (OpSpec.lintegral biased) (forkBy adaptive always ready)
      (fun o => if diverged o then 1 else 0) = 4 / 9 := by
  have h := congrArg (fun t => wpFold (OpSpec.lintegral biased) t
    (fun b : Bool => if b then 1 else 0)) adaptive_eq
  simp only [wpFold_bind, wpFold_map', wpFold_lintegral_const] at h
  refine h.trans (Eq.trans ?_ divergence_mass)
  apply congrArg (wpFold (OpSpec.lintegral biased) (forkBy toss always beforeToss))
  funext o
  cases o <;> simp [success, diverged, Set.indicator]

/-- The general bound gives a positive guarantee even though the replies are biased. -/
theorem biased_fork_bound :
    1 ≤ wpFold (OpSpec.lintegral biased) (forkBy adaptive always ready)
      (fun o => if diverged o then 1 else 0) + 2 / 3 := by
  have hc (a : Coin.A) (b : Coin.B a) : biased a {b} ≤ 2 / 3 := by
    change Bool at b
    cases b
    · simpa [biased] using (ENNReal.div_le_div_right (by norm_num : (1 : ℝ≥0∞) ≤ 2) 3)
    · simp [biased]
  have h := forking_bound biased adaptive always ready (c := 2 / 3)
    (fun _ _ _ a _ b => hc a b) (by
      rintro _ ⟨b, rest⟩ _
      cases b with
      | true => exact Option.some_ne_none ()
      | false =>
          obtain ⟨d, _⟩ := rest
          exact Option.some_ne_none ())
  have hs (o : Option (Unit × Path.Forked adaptive)) :
      (if diverged o then (1 : ℝ≥0∞) else 0) =
        o.elim 0 (fun r => Set.indicator {f | f.Diverges} 1 r.2) := by
    cases o <;> simp [diverged, Set.indicator]
  simpa [always, wpFold_lintegral_const, hs] using h

end PolyFunTest.FreeForkStopping
