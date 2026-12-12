import PolyFun.PFunctor.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Prod

/-!
# Experiment 2 (spike): counting into Mathlib's polynomials

Spike file, not library code. A polynomial functor with finitely many positions, each of finite
arity, has a counting polynomial in `ℕ[X]`: one monomial `X ^ n` for each position of arity `n`.
This file tests how far Mathlib's own `Polynomial.derivative`, `Polynomial.eval`, iterated
derivatives and `MvPolynomial.pderiv` describe the derivative of polynomial functors through
that map.

Finiteness is carried by the `Prop`-valued class `Finite` and arities by `Nat.card`, so no
statement depends on a choice of `Fintype` or `DecidableEq` instance.
-/

universe u v uA uB

namespace Spike

open PFunctor Polynomial

/-- The derivative: a position with one direction taken out (as in experiment 1). -/
@[implicit_reducible] def deriv (P : PFunctor.{uA, uB}) : PFunctor.{max uA uB, uB} :=
  ⟨P.Idx, fun i => {b : P.B i.1 // b ≠ i.2}⟩

/-- `k` ordered distinct holes at one position (as in experiment 1). -/
@[implicit_reducible] def derivN (P : PFunctor.{uA, uB}) (k : ℕ) : PFunctor.{max uA uB, uB} :=
  ⟨Σ a, Fin k ↪ P.B a, fun i => {b : P.B i.1 // ∀ j, b ≠ i.2 j}⟩

/-! ## The counting polynomial -/

/-- The counting polynomial: `∑ a, X ^ (number of directions at a)`. -/
noncomputable def count (P : PFunctor.{uA, uB}) [Finite P.A] : ℕ[X] :=
  letI := Fintype.ofFinite P.A
  ∑ a, X ^ Nat.card (P.B a)

/-- The counting polynomial as a sum over any `Fintype` structure on the positions. -/
theorem count_eq_sum (P : PFunctor.{uA, uB}) [Finite P.A] [inst : Fintype P.A] :
    count P = ∑ a, X ^ Nat.card (P.B a) := by
  unfold count
  rw [Subsingleton.elim (Fintype.ofFinite P.A) inst]

section Instances

variable (P Q : PFunctor.{u, u})

instance [Finite P.A] [Finite Q.A] : Finite (P + Q).A := inferInstanceAs (Finite (P.A ⊕ Q.A))

instance [Finite P.A] [Finite Q.A] : Finite (P * Q).A := inferInstanceAs (Finite (P.A × Q.A))

instance (R : PFunctor.{uA, uB}) [Finite R.A] [∀ a, Finite (R.B a)] : Finite (deriv R).A :=
  inferInstanceAs (Finite (Σ a, R.B a))

instance (R : PFunctor.{uA, uB}) [∀ a, Finite (R.B a)] (i : (deriv R).A) :
    Finite ((deriv R).B i) :=
  inferInstanceAs (Finite {b : R.B i.1 // b ≠ i.2})

instance (R : PFunctor.{uA, uB}) [Finite R.A] [∀ a, Finite (R.B a)] (k : ℕ) :
    Finite (derivN R k).A :=
  inferInstanceAs (Finite (Σ a, Fin k ↪ R.B a))

end Instances

/-! ## The semiring structure -/

/-- Counting sends the sum of polynomial functors to the sum of polynomials. -/
theorem count_add (P Q : PFunctor.{u, u}) [Finite P.A] [Finite Q.A] :
    count (P + Q) = count P + count Q := by
  let := Fintype.ofFinite P.A
  let := Fintype.ofFinite Q.A
  let : Fintype (P + Q).A := inferInstanceAs (Fintype (P.A ⊕ Q.A))
  rw [count_eq_sum, count_eq_sum, count_eq_sum]
  exact Fintype.sum_sum_type _

/-- Counting sends the product of polynomial functors to the product of polynomials. -/
theorem count_mul (P Q : PFunctor.{u, u}) [Finite P.A] [Finite Q.A] [∀ a, Finite (P.B a)]
    [∀ a, Finite (Q.B a)] : count (P * Q) = count P * count Q := by
  let := Fintype.ofFinite P.A
  let := Fintype.ofFinite Q.A
  let : Fintype (P * Q).A := inferInstanceAs (Fintype (P.A × Q.A))
  rw [count_eq_sum, count_eq_sum, count_eq_sum, Finset.sum_mul_sum]
  show ∑ x : P.A × Q.A, X ^ Nat.card (P.B x.1 ⊕ Q.B x.2) = _
  rw [Fintype.sum_prod_type]
  simp only [Nat.card_sum, pow_add]

/-- Evaluating the counting polynomial counts the elements of the functor's value. -/
theorem card_obj (P : PFunctor.{uA, uB}) [Finite P.A] [∀ a, Finite (P.B a)] (α : Type v)
    [Finite α] : Nat.card (P.Obj α) = (count P).eval (Nat.card α) := by
  let := Fintype.ofFinite P.A
  rw [count_eq_sum, eval_finsetSum]
  show Nat.card (Σ a, P.B a → α) = _
  rw [Nat.card_sigma]
  simp only [Nat.card_fun, eval_pow, eval_X]

/-! ## The derivative -/

/-- The complement of a point has one element fewer. -/
theorem card_ne {β : Type v} [Finite β] (b : β) : Nat.card {b' : β // b' ≠ b} = Nat.card β - 1 := by
  classical
  let := Fintype.ofFinite β
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

/-- **Counting commutes with the derivative.** The derivative of polynomial functors is sent to
Mathlib's `Polynomial.derivative`. -/
theorem count_deriv (P : PFunctor.{uA, uB}) [Finite P.A] [∀ a, Finite (P.B a)] :
    count (deriv P) = derivative (count P) := by
  classical
  let := Fintype.ofFinite P.A
  let : ∀ a, Fintype (P.B a) := fun a => Fintype.ofFinite _
  let : Fintype (deriv P).A := inferInstanceAs (Fintype (Σ a, P.B a))
  rw [count_eq_sum, count_eq_sum, derivative_sum]
  show ∑ i : (Σ a, P.B a), X ^ Nat.card {b : P.B i.1 // b ≠ i.2} = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [card_ne, Finset.sum_const, Finset.card_univ, derivative_X_pow,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, Polynomial.C_eq_natCast]

/-- Two holes in either order: Mathlib's `pderiv_comm` has no one-variable analogue to prove,
since `derivative` is one map; the statement that matters is the count of ordered pairs. -/
theorem count_deriv_deriv (P : PFunctor.{uA, uB}) [Finite P.A] [∀ a, Finite (P.B a)] :
    count (deriv (deriv P)) = derivative (derivative (count P)) := by
  rw [count_deriv, count_deriv]

/-! ## Several holes -/

/-- The complement of `k` distinct points has `k` elements fewer. -/
theorem card_ne_range {β : Type v} [Finite β] {k : ℕ} (e : Fin k ↪ β) :
    Nat.card {b : β // ∀ j, b ≠ e j} = Nat.card β - k := by
  classical
  let := Fintype.ofFinite β
  have H : ∀ x, x ∈ (Finset.univ.map e)ᶜ ↔ ∀ j, x ≠ e j := fun x => by
    simp only [Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    exact forall_congr' fun j => ne_comm
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_of_subtype _ H,
    Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The number of ways to choose `k` ordered distinct points. -/
theorem card_embedding {β : Type v} [Finite β] (k : ℕ) :
    Nat.card (Fin k ↪ β) = (Nat.card β).descFactorial k := by
  classical
  let := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
    Nat.card_eq_fintype_card]

/-- `k` ordered holes at one position are sent to the `k`-fold iterate of
`Polynomial.derivative`. -/
theorem count_derivN (P : PFunctor.{uA, uB}) [Finite P.A] [∀ a, Finite (P.B a)] (k : ℕ) :
    count (derivN P k) = derivative^[k] (count P) := by
  classical
  let := Fintype.ofFinite P.A
  let : ∀ a, Fintype (P.B a) := fun a => Fintype.ofFinite _
  let : Fintype (derivN P k).A := (inferInstance : Fintype (Σ a, Fin k ↪ P.B a))
  rw [count_eq_sum, count_eq_sum, iterate_derivative_sum]
  show ∑ i : (Σ a, Fin k ↪ P.B a), X ^ Nat.card {b : P.B i.1 // ∀ j, b ≠ i.2 j} = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [card_ne_range, Finset.sum_const, Finset.card_univ, iterate_derivative_X_pow_eq_smul,
    ← Nat.card_eq_fintype_card, card_embedding, Nat.cast_id, Polynomial.smul_eq_C_mul]

/-! ## Two variables: partial derivatives -/

/-- A polynomial functor in two variables: each position has directions of two kinds. Mathlib's
`MvPFunctor` is the general carrier; this spike uses two explicit families. -/
structure PFunctor₂ where
  /-- The positions. -/
  A : Type u
  /-- The directions of the first kind. -/
  B₁ : A → Type u
  /-- The directions of the second kind. -/
  B₂ : A → Type u

namespace PFunctor₂

/-- A hole among the directions of the first kind. -/
def deriv₁ (P : PFunctor₂.{u}) : PFunctor₂.{u} :=
  ⟨Σ a, P.B₁ a, fun i => {b : P.B₁ i.1 // b ≠ i.2}, fun i => P.B₂ i.1⟩

/-- A hole among the directions of the second kind. -/
def deriv₂ (P : PFunctor₂.{u}) : PFunctor₂.{u} :=
  ⟨Σ a, P.B₂ a, fun i => P.B₁ i.1, fun i => {b : P.B₂ i.1 // b ≠ i.2}⟩

/-- The counting polynomial in two variables. -/
noncomputable def count (P : PFunctor₂.{u}) [Finite P.A] : MvPolynomial (Fin 2) ℕ :=
  letI := Fintype.ofFinite P.A
  ∑ a, MvPolynomial.X 0 ^ Nat.card (P.B₁ a) * MvPolynomial.X 1 ^ Nat.card (P.B₂ a)

theorem count_eq_sum (P : PFunctor₂.{u}) [Finite P.A] [inst : Fintype P.A] :
    count P = ∑ a, MvPolynomial.X 0 ^ Nat.card (P.B₁ a) * MvPolynomial.X 1 ^ Nat.card (P.B₂ a) := by
  unfold count
  rw [Subsingleton.elim (Fintype.ofFinite P.A) inst]

instance (P : PFunctor₂.{u}) [Finite P.A] [∀ a, Finite (P.B₁ a)] : Finite P.deriv₁.A :=
  inferInstanceAs (Finite (Σ a, P.B₁ a))

instance (P : PFunctor₂.{u}) [Finite P.A] [∀ a, Finite (P.B₂ a)] : Finite P.deriv₂.A :=
  inferInstanceAs (Finite (Σ a, P.B₂ a))

instance (P : PFunctor₂.{u}) [∀ a, Finite (P.B₁ a)] (i : P.deriv₁.A) : Finite (P.deriv₁.B₁ i) :=
  inferInstanceAs (Finite {b : P.B₁ i.1 // b ≠ i.2})

instance (P : PFunctor₂.{u}) [∀ a, Finite (P.B₁ a)] (i : P.deriv₂.A) : Finite (P.deriv₂.B₁ i) :=
  inferInstanceAs (Finite (P.B₁ i.1))

instance (P : PFunctor₂.{u}) [∀ a, Finite (P.B₂ a)] (i : P.deriv₁.A) : Finite (P.deriv₁.B₂ i) :=
  inferInstanceAs (Finite (P.B₂ i.1))

instance (P : PFunctor₂.{u}) [∀ a, Finite (P.B₂ a)] (i : P.deriv₂.A) : Finite (P.deriv₂.B₂ i) :=
  inferInstanceAs (Finite {b : P.B₂ i.1 // b ≠ i.2})

/-- A hole of the first kind is sent to Mathlib's partial derivative in the first variable. -/
theorem count_deriv₁ (P : PFunctor₂.{u}) [Finite P.A] [∀ a, Finite (P.B₁ a)] :
    count P.deriv₁ = MvPolynomial.pderiv 0 (count P) := by
  classical
  let := Fintype.ofFinite P.A
  let : ∀ a, Fintype (P.B₁ a) := fun a => Fintype.ofFinite _
  let : Fintype P.deriv₁.A := inferInstanceAs (Fintype (Σ a, P.B₁ a))
  rw [count_eq_sum, count_eq_sum, map_sum]
  show ∑ i : (Σ a, P.B₁ a), MvPolynomial.X 0 ^ Nat.card {b : P.B₁ i.1 // b ≠ i.2} *
    MvPolynomial.X 1 ^ Nat.card (P.B₂ i.1) = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [card_ne, Derivation.leibniz, Derivation.leibniz_pow, ← Nat.card_eq_fintype_card]
  ring

/-- A hole of the second kind is sent to the partial derivative in the second variable. -/
theorem count_deriv₂ (P : PFunctor₂.{u}) [Finite P.A] [∀ a, Finite (P.B₂ a)] :
    count P.deriv₂ = MvPolynomial.pderiv 1 (count P) := by
  classical
  let := Fintype.ofFinite P.A
  let : ∀ a, Fintype (P.B₂ a) := fun a => Fintype.ofFinite _
  let : Fintype P.deriv₂.A := inferInstanceAs (Fintype (Σ a, P.B₂ a))
  rw [count_eq_sum, count_eq_sum, map_sum]
  show ∑ i : (Σ a, P.B₂ a), MvPolynomial.X 0 ^ Nat.card (P.B₁ i.1) *
    MvPolynomial.X 1 ^ Nat.card {b : P.B₂ i.1 // b ≠ i.2} = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [card_ne, Derivation.leibniz, Derivation.leibniz_pow, ← Nat.card_eq_fintype_card]
  ring

/-- Mixed holes count the same in either order: this is Mathlib's `pderiv_comm`. -/
theorem count_deriv₁_deriv₂ (P : PFunctor₂.{u}) [Finite P.A] [∀ a, Finite (P.B₁ a)]
    [∀ a, Finite (P.B₂ a)] : count P.deriv₁.deriv₂ = count P.deriv₂.deriv₁ := by
  rw [count_deriv₂, count_deriv₁, count_deriv₁, count_deriv₂, MvPolynomial.pderiv_comm]

end PFunctor₂

/-! ## Worked values -/

section Examples

/-- `y^3`, one position with three directions. -/
example : count (purePower (Fin 3)) = X ^ 3 := by
  let : Fintype (purePower (Fin 3)).A := inferInstanceAs (Fintype PUnit)
  rw [count_eq_sum]
  simp

/-- The derivative of `y^3` counts as `3 X^2`, through `Polynomial.derivative`. -/
example : count (deriv (purePower (Fin 3))) = 3 * X ^ 2 := by
  have h : count (purePower (Fin 3)) = X ^ 3 := by
    let : Fintype (purePower (Fin 3)).A := inferInstanceAs (Fintype PUnit)
    rw [count_eq_sum]
    simp
  rw [count_deriv, h]
  simp

end Examples

end Spike
