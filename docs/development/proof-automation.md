# Designing for short proofs

Start from the expression a caller writes after an ordinary import. Try it with an
abstract interface and with a concrete one. A proof that unfolds the implementation
on each use usually points to a missing equation about an observable result.

## Choose the normal form first

A node has one constructor and two common normal forms. CSLib's `liftBind_eq` rewrites
`FreeM.liftBind a k` to `(FreeM.lift a).bind k`. When the response and result universes
agree, `bind_eq_bind` continues to `FreeM.lift a >>= k`. The same issue occurs with
`FreeM.map` and `<$>`. A test with every type in `Type` misses the first form.

* Run `simp?` on the caller. If `simp only [head?_liftBind]` works and
  `simp [head?_liftBind]` leaves a bind, the child simplified before the parent.
  `simp [↓head?_liftBind]` visits the parent first. A caller who started with
  `>>=` still needs an equation for the bind.
* Check implicit parameters with `set_option pp.explicit true in`. For example,
  `(assembleWith S sel a rest found).isSome` contains a `liftBind` in the type
  of the selected node. A success rule can miss even when the printed goal looks
  unchanged. Test `@[simp↓]` on the observation before adding a second lemma.
  Here the caller only writes one form of `assembleWith`.
* For a structural induction use `rw` or `simp only [freeM_unfold]`. For ordinary
  clients, look for compositional laws first. At the same universe, support uses
  `MonadAttach.support_bind` and `support_lift`. At separate universes it uses
  `support_lift_bind`. Turning off `liftBind_eq` loses those routes from the constructor.
* If composition leaves a gap, prove the observation once and derive the two
  matching equations. Compare CSLib's `foldFreeM_lift_bind` and
  `foldFreeM_lift_bind'` with [the head equations](../../PolyFun/PFunctor/Free/Cursor/Stopping.lean).
  Both shapes should close in one invocation of `simp`. When a concrete response
  type reduces before lookup, use `no_index` on the implicit response type.
  [Concrete examples](../../PolyFunTest/PFunctor/ConcreteSimp.lean) exercise this distinction.

## Decide what should run automatically

* Use `simp` for a shrinking observation. For instance, forgetting the number of a
  call preserves both paths, and divergence becomes inequality of the focused answers.
  Rewriting an entire program into its interpreter can duplicate a continuation or
  change the representation a later theorem needs. Keep that conversion explicit.
* Use `grind` for facts following from evidence already present. A supported
  `forkBy` result gives the selected label. Only with divergence can we infer
  that the rule fired, since a path can end first. See the
  [ordinary-import tests](../../PolyFunTest/ModuleAPI/FreeFork.lean).
  Try `grind [lemma]` first. Check what `grind?` uses. Inspect
  instantiations with `set_option trace.grind.ematch.instance true in`. A forward rule should consume a
  distinctive hypothesis and avoid producing larger copies of its trigger.
* Prefer a projection or a Boolean observation usable under arbitrary postconditions
  to a separate lemma for each particular indicator. Prove an equality of programs
  when justified. For observers that forget information, state exactly what survives.
* Combine consecutive rewrites on the same goal. If several proofs need the same
  case split or the same `change`, look for the equation that removes it. Count the
  helper and its uses together. State the invariant of a real induction explicitly.

## Check what happens when a premise is missing

A useful default leaves a predictable residual goal when it cannot finish.
Start with explicit `rw [lemma]`, `simp [lemma]` or `grind [lemma]`. Test a
successful use, a nearby case missing one premise, and an unrelated goal in a
context containing the same operators. For example, a supported fork gives a
label but may end at a leaf. Check that evidence of divergence is needed to
deduce a stop.

* For `simp`, compare the expression that remains with the next lemma the caller
  wants. Replacing a whole computation by a map can force a traversal under a
  binder. Prefer a rule for the observation, or leave the map equation explicit.
  Check concrete indices too. A conditional rewrite may spend most of its time
  trying to establish its premise.
* For `grind`, check whether **every** match warrants the new fact. A failed
  lookup can occur in a proof that never mentions a cut. Keep the implication
  from a missing call to the head of the cut explicit, as in the
  [cursor tests](../../PolyFunTest/ModuleAPI/FreeFork.lean). Similarly, adding a
  success to a table increases its cardinality only at an untried position.
  Use `grind [card_foundSet_update]` where that fact matters. Repeated append
  projections can expose a whole tree of list equalities to the solver.
* Run `#grind_lint inspect (min := 0) (detailed := 0)` followed by a theorem
  name, for example `PFunctor.FreeM.choose_eq_of_mem_support_forkBy`.
  It counts instantiations on synthetic goals. A single instance can still
  introduce an expensive term. For a real goal, compare `#count_heartbeats` in
  the same environment with and without the attribute. In a scratch section,
  use `attribute [-grind] lemma` or `simp [-lemma]` to isolate one rule.
  Check several input sizes for recursive structures. Keep the simple test that
  protects the behavior in the library and the timing experiment outside it.

## Try the tactic that already understands the goal

| Goal | First attempt | What to check |
| --- | --- | --- |
| A constructor or projection under a map | `simp?`, then `simp` | Compare the normal form with the first argument that failed to match. |
| Equalities, disjoint constructors, forward implications | `grind?`, `grind` | Keep large existential witnesses and recursive unfolding explicit. |
| Natural-number quotas or counters | `omega` or `grind` | Expose lengths and cardinalities first. |
| A nonzero denominator or positive cast | `positivity` | For example, `0 < ((n + 1 : ℕ) : ℝ≥0∞)`. A strict bound on a difference needs hypotheses. |
| An extended-real expression below infinity | `finiteness` | It handles `< ⊤` and `≠ ⊤`. [Event probabilities](../../PolyFun/Control/Monad/Measure/Event.lean) already supply a rule. For finite types use `infer_instance`, for finite sets use facts such as `Set.finite_univ`. |
| A pointwise comparison under a monotone operator | `gcongr` | Check for a support premise or monotonicity hypothesis. Give a general law the attribute only when its arguments determine the side goals. |
| Arithmetic bounds or transitive inequalities | `bound`, `order` | Prefer the existing order relation. Check that the needed tactic is imported. |
| Measurability of projections and compositions | `fun_prop`, `measurability` | Supply the measurable structures at the interpretation boundary. |
| Reindexing a finite sum | `Equiv.sum_comp`, `Finset.sum_equiv` | Look for the underlying equivalence, such as `List.Nodup.getEquiv`, before reproving bijectivity. |

## Check a rule at the boundary

Keep the law on the lowest abstraction that states it. For an abbreviation over
`FreeM`, try the generic rule through the abbreviation before adding a specialized
rule. If only a wrapper blocks it, normalize the wrapper at the observation.
Measure a real consumer, including the case where the rule should do nothing.

Check that omitting the rule breaks the intended test. Use abstract inputs to avoid
a proof closing by reduction alone. Check the missing, empty and exhausted cases.
Compare the cost of the proof with its callers using `#count_heartbeats` on the same
toolchain. A shorter proof can still be expensive if it runs unrestricted search.
When adding another example here, give the failing expression, the chosen normal
form and the ordinary-import test that distinguishes them.

## Further reading

* The Lean reference explains [normal forms and import boundaries](https://lean-lang.org/doc/reference/latest/The-Simplifier/Simp-Normal-Forms/)
  and [selecting patterns for `grind`](https://lean-lang.org/doc/reference/latest/The--grind--tactic/Annotating-Libraries-for--grind/).
  The latter gives examples of multi-patterns and constraints.
* The [Mathlib guide to `simp`](https://leanprover-community.github.io/extras/simp.html)
  discusses rewrite direction and dependencies between proof steps.
  [Yaël Dillies and Paul Lezeau](https://leanprover-community.github.io/blog/posts/simp-made-simple/)
  explain when the simplifier visits a parent and its children.
* The [Lean 4.26 release notes](https://lean-lang.org/doc/reference/latest/releases/v4.26.0/)
  introduce `#grind_lint`. Its [command documentation](https://github.com/leanprover/lean4/blob/v4.37.0/src/lean/Init/Grind/Lint.lean)
  describes the artificial goals and reporting thresholds in Lean 4.37.

Sources checked 2026-12-23.
