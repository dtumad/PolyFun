/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunTactic
public import PolyFun.PFunctor.Free.Do
public import PolyFun.ITree.Resumption
public import PolyFun.ITree.WP.Upstream

/-!
# One tactic across interpretations

These examples use only the public tactic import. The support proof needs no instance in scope.
Triples use the interpretation supplied by the caller, including ones transported along a lift.
-/

public section

open PFunctor MonadAttach

set_option experimental.vcgen true

variable {P : PFunctor.{0, 0}}

-- The caller need not open the core assertion instances to share continuations.
example (c : Nat → Bool) (x : Nat) :
    ∀ y ∈ support (do
      let mut s := x
      if c 0 then s := s + 1
      if c 1 then s := s + 2
      return s : FreeM P Nat), x ≤ y := by
  pvcgen
  grind

open Std.WP

example (x : FreeM P Nat) (h : ∀ a ∈ support x, a < 8) :
    ∀ b ∈ support (do let a ← x; pure (a + 1) : FreeM P Nat), b ≤ 8 := by
  pvcgen
  grind

example (x : FreeM P Nat) (h : ∀ a ∈ support x, a < 8) :
    AllOutputs (fun a => a ≤ 8) x := by
  pvcgen support
  grind

example (x : FreeM P Nat) (h : ∀ a ∈ support x, a < 8) :
    ∀ a, CanReturn x a → a ≤ 8 := by
  pvcgen
  grind

example (x : FreeM P Nat) (h : ∀ a ∈ support x, a < 8) :
    support x ⊆ {a | a ≤ 8} := by
  pvcgen
  grind

open scoped PFunctor.FreeM.DemonicWP in
/-- A reducible spelling of a support triple. -/
abbrev Returns (x : FreeM P Nat) (p : Nat → Prop) :=
  Std.WP.Triple x True p ()

example (n : Nat) : Returns (pure n : FreeM P Nat) (· = n) := by
  pvcgen

section
open scoped PFunctor.FreeM.DemonicWP

example (x : FreeM P Nat) (h : ⦃ True ⦄ x ⦃ fun a => a ≤ 3 ⦄) :
    ⦃ True ⦄ (do let a ← x; pure (a + 1) : FreeM P Nat) ⦃ fun r => r ≤ 5 ⦄ := by
  pvcgen -jp [h] with finish

example (x : FreeM P Nat) (h : ⦃ True ⦄ x ⦃ fun a => a ≤ 3 ⦄) :
    ⦃ True ⦄ (x >>= fun a => pure (a + 1)) ⦃ fun r => r ≤ 5 ⦄ := by
  pvcgen [h] using (fun a => a ≤ 3)
  grind

example (xs : List Nat) :
    ⦃ True ⦄ (xs.foldlM (fun n x => pure (n + x)) 0 : FreeM P Nat)
      ⦃ fun r => r = xs.sum ⦄ := by
  pvcgen invariants · (fun pref _ n => n = pref.sum)
  all_goals grind

end

example (t : P.Resumption Nat) (p : Nat → Prop) :
    letI := ITree.wpMonadPartial (OpSpec.demonic P) OpSpec.demonic_mono
    letI : WPMonad (Resumption P) Prop EStack⟨⟩ := MonadHom.transportWPMonadOf
        (Cslib.IsMonadHom.monadLift (m := Resumption P) (n := ITree P))
    ⦃ wp (Resumption.toITree t) (fun r => p (r + 1)) () ⦄
      (do let x ← t; pure (x + 1) : Resumption P Nat) ⦃ p ⦄ := by
  pvcgen
  simp only [ExactWPMonad.wp_pure]
  assumption

example (t : P.Resumption Nat) (p : Nat → Prop) :
    letI := ITree.wpMonadTotal (OpSpec.demonic P) OpSpec.demonic_mono
    letI : WPMonad (Resumption P) Prop EStack⟨⟩ := MonadHom.transportWPMonadOf
        (Cslib.IsMonadHom.monadLift (m := Resumption P) (n := ITree P))
    ⦃ wp (Resumption.toITree t) (fun r => p (r + 1)) () ⦄
      (do let x ← t; pure (x + 1) : Resumption P Nat) ⦃ p ⦄ := by
  pvcgen
  simp only [ExactWPMonad.wp_pure]
  assumption

/-- A run with no return values satisfies partial correctness even for an impossible result. -/
example :
    letI := ITree.wpMonadPartial (OpSpec.demonic P) OpSpec.demonic_mono
    ⦃ True ⦄ (ITree.diverge : ITree P Nat) ⦃ fun _ => False ⦄ := by
  pvcgen
  rw [ITree.wpMonadPartial_wp]
  simp

example :
    letI := ITree.wpMonadTotal (OpSpec.demonic P) OpSpec.demonic_mono
    ¬ ⦃ True ⦄ (ITree.diverge : ITree P Nat) ⦃ fun _ => True ⦄ := by
  let _ := ITree.wpMonadTotal (OpSpec.demonic P) OpSpec.demonic_mono
  rw [Triple.iff, ITree.wpMonadTotal_wp]
  simp

/-- info: Try this:
  [apply] (
    rw [MonadAttach.forall_support_iff_wp]
    open scoped Std.WP MonadAttach.DemonicSpec MonadAttach.DemonicWP in vcgen +jp -errorOnMissingSpec) -/
#guard_msgs in
example (p : FreeM P Nat) (h : ∀ n ∈ support p, n ≤ 8) :
    ∀ n ∈ support (do let a ← p; pure (a + 1) : FreeM P Nat), n ≤ 9 := by
  pvcgen?
  rename_i ha
  exact Nat.succ_le_succ (h a ha)

-- The suggestion above must also elaborate when pasted into a proof.
example (p : FreeM P Nat) (h : ∀ n ∈ support p, n ≤ 8) :
    ∀ n ∈ support (do let a ← p; pure (a + 1) : FreeM P Nat), n ≤ 9 := by
  rw [MonadAttach.forall_support_iff_wp]
  open scoped Std.WP MonadAttach.DemonicSpec MonadAttach.DemonicWP in
    vcgen +jp -errorOnMissingSpec
  grind

example {α β : Type}
    (ob : OptionT (FreeM P) β) (oc : β → OptionT (FreeM P) α)
    (q : β → Prop) (p : α → Prop)
    (hb : ∀ o ∈ support ob.run, ∃ b, o = some b ∧ q b)
    (hc : ∀ b, q b → ∀ o ∈ support (oc b).run, ∃ a, o = some a ∧ p a) :
    ∀ o ∈ support (ob >>= oc).run, ∃ a, o = some a ∧ p a := by
  pvcgen
  all_goals grind

/-! ## Core configuration and stop conditions -/

section
open scoped PFunctor.FreeM.DemonicWP

private def successor (n : Nat) : FreeM P Nat := pure (n + 1)

example (n : Nat) :
    ⦃ True ⦄ (do let x ← successor n; pure (x + 1) : FreeM P Nat) ⦃ fun r => r = n + 2 ⦄ := by
  pvcgen [successor] until successor _
  unfold successor
  vcgen

example (n : Nat) :
    ⦃ True ⦄ (successor n : FreeM P Nat) ⦃ fun r => r + 0 = n + 1 ⦄ := by
  pvcgen [successor] simp [Nat.add_zero] with finish

end

/-! ## A reducible family of signatures -/

private abbrev signature {ι : Type} (B : ι → Type) : PFunctor := ⟨ι, B⟩

example {ι α β : Type} {B : ι → Type} (x : OptionT (FreeM (signature B)) α)
    (f : α → OptionT (FreeM (signature B)) β) (p : α → Prop) (q : β → Prop)
    (hx : ∀ o ∈ support x.run, ∃ a, o = some a ∧ p a)
    (hf : ∀ a, p a → ∀ o ∈ support (f a).run, ∃ b, o = some b ∧ q b) :
    ∀ o ∈ support (x >>= f).run, ∃ b, o = some b ∧ q b := by
  pvcgen +errorOnMissingSpec
  all_goals grind
