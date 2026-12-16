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

open Std.WP PFunctor MonadAttach

set_option experimental.vcgen true

variable {P : PFunctor.{0, 0}}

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
  pvcgen [h]
  grind

example (x : FreeM P Nat) (h : ⦃ True ⦄ x ⦃ fun a => a ≤ 3 ⦄) :
    ⦃ True ⦄ (x >>= fun a => pure (a + 1)) ⦃ fun r => r ≤ 5 ⦄ := by
  pvcgen [h] using (fun a => a ≤ 3)
  grind

example (xs : List Nat) :
    ⦃ True ⦄ (xs.foldlM (fun n x => pure (n + x)) 0 : FreeM P Nat)
      ⦃ fun r => r = xs.sum ⦄ := by
  pvcgen inv (fun pref _ n => n = pref.sum)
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
