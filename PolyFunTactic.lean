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

public meta section

open Lean Elab Tactic

/-- Choose between generating conditions and showing the script used to generate them. -/
syntax pvcgenHead := "pvcgen" <|> "pvcgen?"

/-- Select the judgment explicitly when its head is hidden. -/
syntax pvcgenRoute := &"support" <|> &"triple" <|> &"lower"

open Lean.Parser.Tactic in
/-- Generate conditions for a triple, weakest precondition, output predicate
or event bound. Arguments after the route have the meaning they have in core. Use
`pvcgen?` to show the ordinary tactic script, including any change of judgment. -/
syntax (name := pvcgen) pvcgenHead (ppSpace pvcgenRoute)? optConfig
  (" [" withoutPosition((simpStar <|> simpErase <|> simpLemma),*,?) "] ")?
  (&" until " term)?
  (&" frames " withPosition((colGe frameAlt)+))?
  (invariantAlts)?
  (colGt &" simp" " [" withoutPosition((simpStar <|> simpErase <|> simpLemma),*,?) "]")?
  (&" with " vcgenDischarge)? : tactic

open Lean.Parser.Tactic in
@[inherit_doc «pvcgen», tactic_alt «pvcgen»]
syntax (name := pvcgenInv) "pvcgen" (ppSpace pvcgenRoute)?
  (" [" withoutPosition((simpStar <|> simpErase <|> simpLemma),*,?) "] ")?
  (ppSpace &"inv" ppSpace term) : tactic

open Lean.Parser.Tactic in
@[inherit_doc «pvcgen», tactic_alt «pvcgen»]
syntax (name := pvcgenUsing) "pvcgen"
  (" [" withoutPosition((simpStar <|> simpErase <|> simpLemma),*,?) "] ")?
  " using " term : tactic

macro_rules
  | `(tactic| pvcgen $[$r:pvcgenRoute]? $[[$hs,*]]? inv $i) =>
    `(tactic| pvcgen $[$r:pvcgenRoute]? $[[$hs,*]]? invariants · $i)
  | `(tactic| pvcgen $[[$hs,*]]? using $mid) =>
    `(tactic| refine Std.WP.Triple.bind _ _ $mid ?_ ?_ <;> pvcgen $[[$hs,*]]?)

namespace PolyFun.Pvcgen

/-- Use the interpretation in the target whenever core can already read it. -/
def applies : TacticM Bool := withMainContext do
  let target ← Meta.Sym.unfoldReducible (← instantiateMVars (← getMainTarget))
  return (← VCGen.inferProgType? target).isSome

private inductive Route where
  | triple | support | lower
  deriving BEq

private def select (route : Option (TSyntax ``pvcgenRoute)) : TacticM Route := do
  if let some r := route then
    match r with
    | `(pvcgenRoute| triple) => return .triple
    | `(pvcgenRoute| support) => return .support
    | `(pvcgenRoute| lower) => return .lower
    | _ => throwUnsupportedSyntax
  else
    if ← applies then return .triple
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    if t.isForall || t.isAppOf ``MonadAttach.AllOutputs ||
        t.containsConst (· == ``MonadAttach.support) then return .support
    return .lower

private def outputs (vc : TSyntax `tactic) : TacticM (TSyntax `tactic) := do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let call ← `(tactic| open scoped Std.WP MonadAttach.DemonicSpec
    MonadAttach.DemonicWP in $vc:tactic)
  if t.isAppOf ``MonadAttach.AllOutputs then
    return ← `(tactic| (refine (MonadAttach.toWPMonadDemonic_wp _ _ Lean.Order.bot).mp ?_
                        $call:tactic))
  if !t.isForall then
    return ← `(tactic| (rw [Set.subset_def]
                        refine MonadAttach.forall_support_of_wp _ _ ?_
                        $call:tactic))
  if t.containsConst (· == ``MonadAttach.support) then
    return ← `(tactic| (refine MonadAttach.forall_support_of_wp _ _ ?_
                        $call:tactic))
  `(tactic| (refine (MonadAttach.toWPMonadDemonic_wp _ _ Lean.Order.bot).mp ?_
             $call:tactic))

open Lean.Parser.Tactic in
/-- Expand the call once. The suggested script is the same syntax that executes. -/
def expand (stx : Syntax) : TacticM (TSyntax `tactic) := do
  let `(tactic| $_:pvcgenHead $[$r:pvcgenRoute]? $cfg:optConfig $[[$hs,*]]?
      $[until $u:term]? $[frames $fas*]? $(invs)? $[simp [$ss,*]]?
      $[with $w:vcgenDischarge]?) := stx | throwUnsupportedSyntax
  let route ← select r
  let defaults ← if route == .support then `(optConfig| +jp -errorOnMissingSpec)
    else `(optConfig| -errorOnMissingSpec)
  let cfg := appendConfig defaults cfg
  let vc ← `(tactic| vcgen $cfg:optConfig $[[$hs,*]]? $[until $u:term]? $[frames $fas*]?
      $(invs)? $[simp [$ss,*]]? $[with $w:vcgenDischarge]?)
  let call ← match route with
    | .triple => pure vc
    | .support => outputs vc
    | .lower => `(tactic| (simp only [wp_goal]; $vc:tactic))
  return call

/-- Run core once on the selected judgment and leave its residual goals to the caller. -/
@[tactic «pvcgen»] def evalPvcgen : Tactic := fun stx => focus do
  let code ← expand stx
  evalTactic code
  if let `(pvcgenHead| pvcgen?) := stx[0] then
    let replay : TSyntax `tactic := ⟨code.raw.eraseQuoteMacroScopes⟩
    Meta.Tactic.TryThis.addSuggestion stx replay

end PolyFun.Pvcgen

/-- Try verification first. If generation fails, evaluate both sides of the goal instead.
This choice applies only to a bare call. A successful generator keeps its conditions. -/
macro "pvcgen_or_eval" : tactic =>
  `(tactic| first | pvcgen | simp only [wp_eval])
