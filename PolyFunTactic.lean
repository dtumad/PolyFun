/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Do.Normalization
public import PolyFun.Control.Do.Run
public import PolyFun.Control.Do.Support
public meta import Lean.Elab.Tactic.VCGen.Frontend
public meta import Lean.Meta.Tactic.TryThis

/-!
# Verification conditions for programs and their outputs

Import `PolyFunTactic` and acknowledge the experimental core tactic at the use site.
`pvcgen` preserves the interpretation of an existing triple or weakest precondition.
For a universal support statement it selects the demonic interpretation and enables
`MonadAttach.DemonicSpec` for the duration of the call. Core handles control flow,
specifications and loop invariants. The caller can finish the remaining conditions directly.
-/

public section

universe u v

/-- Proving the demonic weakest precondition suffices to cover every possible return.
The conclusion exposes the program and predicate for elaboration of a support goal. -/
theorem MonadAttach.forall_support_of_wp {m : Type u → Type v} [Monad m] [LawfulMonad m]
    [MonadAttach m] [LawfulMonadAttach m] {α : Type u} (x : m α) (post : α → Prop)
    (h : ((MonadAttach.toWPMonadDemonic (m := m)).toWP α).wp x post Lean.Order.bot) :
    ∀ a ∈ MonadAttach.support x, post a :=
  (MonadAttach.toWPMonadDemonic_wp x post _).mp h

namespace MonadAttach.DemonicWP

-- Core instantiates the base interpretation again when it applies a transformer bind.
attribute [scoped instance] MonadAttach.toWPMonadDemonic

end MonadAttach.DemonicWP

end

public meta section

open Lean Elab Tactic

/-- Downstream libraries can add routes for their own judgments. -/
declare_syntax_cat pvcgenRoute (behavior := both)
/-- Use the demonic interpretation of all possible outputs. -/
syntax &"support" : pvcgenRoute
/-- Use the interpretation of the given weakest precondition or triple. -/
syntax &"triple" : pvcgenRoute

/-- Spec and simplification arguments in core syntax. -/
syntax pvcgenArgs := " [" withoutPosition((Lean.Parser.Tactic.simpStar <|>
  Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),*,?) "]"

/-- Generate verification conditions for a triple, a weakest precondition or all possible
outputs. Use `pvcgen [h]` for a local specification, `pvcgen inv I` for a loop invariant,
and `pvcgen using mid` for a bind with intermediate assertion `mid`. The optional route
`triple` or `support` selects the input judgment. `pvcgen?` suggests that route. -/
syntax (name := pvcgen) "pvcgen" (ppSpace pvcgenRoute)? (pvcgenArgs)?
  (ppSpace &"inv" ppSpace term)? : tactic
@[inherit_doc pvcgen, tactic_alt pvcgen]
syntax (name := pvcgenUsing) "pvcgen" (pvcgenArgs)? " using " term : tactic
@[inherit_doc pvcgen, tactic_alt pvcgen]
syntax (name := pvcgenQuestion) "pvcgen?" (pvcgenArgs)? : tactic

namespace PolyFun.Pvcgen

/-- The lemmas, erasures and local hypotheses written in an optional argument list. -/
def arguments (stx : Syntax) : Array Syntax :=
  if stx.isNone then #[] else stx[0][1].getSepArgs

/-- Build a core call without re-elaborating its specification arguments. -/
def core (args : Array Syntax) (inv? : Option Term) (share : Bool) : TacticM (TSyntax `tactic) := do
  let specs : Syntax.TSepArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
    ``Lean.Parser.Tactic.simpLemma] "," := .ofElems (args.map (⟨·⟩))
  let jp := if share then mkIdent `true else mkIdent `false
  match inv? with
  | none => `(tactic| vcgen (jp := $jp) -errorOnMissingSpec [$specs,*])
  | some t => `(tactic| vcgen (jp := $jp) -errorOnMissingSpec [$specs,*] invariants · $t)

/-- Continue a demonic weakest precondition after a domain-specific support bridge. -/
def supportVCs (args : Array Syntax) (inv? : Option Term) : TacticM Unit := do
  let vc ← core args inv? true
  evalTactic (← `(tactic| open scoped Std.WP MonadAttach.DemonicSpec
    MonadAttach.DemonicWP in $vc:tactic))

/-- Generate conditions for a universal support statement, preserving shared continuations. -/
def support (args : Array Syntax) (inv? : Option Term) : TacticM Unit := do
  evalTactic (← `(tactic| (
    try rw [Set.subset_def]
    first
      | refine MonadAttach.forall_support_of_wp _ _ ?_
      | rw [← MonadAttach.allOutputs_iff_forall_canReturn]
        refine (MonadAttach.toWPMonadDemonic_wp _ _ Lean.Order.bot).mp ?_
      | refine (MonadAttach.toWPMonadDemonic_wp _ _ Lean.Order.bot).mp ?_)))
  supportVCs args inv?

/-- Check the same goal shapes as the core frontend. -/
def applies : TacticM Bool := withMainContext do
  let target ← Meta.Sym.unfoldReducible (← instantiateMVars (← getMainTarget))
  return (← VCGen.inferProgType? target).isSome

/-- Generate and normalize the remaining core conditions. -/
def generate (args : Array Syntax) (inv? : Option Term) (isTriple : Bool) :
    TacticM Unit := do
  if isTriple then
    evalTactic (← core args inv? false)
  else
    -- Leave other judgments to downstream elaborators of this syntax.
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    unless t.isForall || t.isAppOf ``MonadAttach.AllOutputs ||
        t.containsConst (· == ``MonadAttach.support) do
      throwUnsupportedSyntax
    support args inv?
  evalTactic (← `(tactic| all_goals simp -failIfUnchanged only [wp_norm]))

/-- Apply a judgment bridge when necessary. -/
@[tactic pvcgen] def evalPvcgen : Tactic := fun stx => do
  let triple ← match stx[1].getOptional? with
    | none => applies
    | some r => match r with
      | `(pvcgenRoute| triple) => pure true
      | `(pvcgenRoute| support) => pure false
      | _ => throwUnsupportedSyntax
  let inv? := if stx[3].isNone then none else some ⟨stx[3][1]⟩
  focus <| generate (arguments stx[2]) inv? triple

/-- Supply an intermediate postcondition for a bind. -/
@[tactic pvcgenUsing] def evalUsing : Tactic := fun stx => do
  let mid : Term := ⟨stx[3]⟩
  let args : Option (TSyntax `pvcgenArgs) := stx[1].getOptional?.map (⟨·⟩)
  evalTactic (← `(tactic| refine Std.WP.Triple.bind _ _ $mid ?_ ?_ <;> pvcgen $[$args:pvcgenArgs]?))

/-- Show the route selected by the input judgment. -/
@[tactic pvcgenQuestion] def evalQuestion : Tactic := fun stx => do
  let triple ← applies
  focus <| generate (arguments stx[1]) none triple
  let route ← if triple then `(pvcgenRoute| triple) else `(pvcgenRoute| support)
  let args : Option (TSyntax `pvcgenArgs) := stx[1].getOptional?.map (⟨·⟩)
  let replay ← `(tactic| pvcgen $route:pvcgenRoute $[$args:pvcgenArgs]?)
  Meta.Tactic.TryThis.addSuggestion stx replay

end PolyFun.Pvcgen
