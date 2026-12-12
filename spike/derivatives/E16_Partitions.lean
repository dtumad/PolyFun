import Mathlib
import PolyFun.PFunctor.Equiv.Basic

/-!
# Experiment 16 (spike): answers with repeats are a partition and distinct answers

Spike file, not library code. A function `κ → β` is its kernel, a partition of `κ`, together with
an injection of the classes into `β` (`funEquivKerEmbedding`). No hypothesis is needed: the kernel
is a relation and nothing compares two values.

For a polynomial `P`, singling out `k` answers of one request with repeats allowed is
`pointingPow k P`, with positions `Σ a, Fin k → P.B a`. `pointingPowEquiv`: it is the sum over the
partitions of `Fin k` of the polynomial with one distinct answer singled out for each class. With
`j` classes this is `j` ordered distinct marks, so this is the reading of
`Θᵏ P ≅ Σ j, S(k, j) · yʲ · P⁽ʲ⁾`, where `S(k, j)` counts the partitions with `j` classes.

`pairEquiv`: for `k = 2` the two partitions give one answer taken twice, or two different
answers. Splitting by the partition is where decidable equality enters.

Mathlib has `Nat.stirlingSecond` with its recurrence and
`Nat.pow_eq_sum_stirlingSecond_mul_descFactorial`. It does not state that `stirlingSecond k j`
counts the partitions of a `k`-element type into `j` classes, so the count is not derived here.
-/

universe u v uA uB

namespace Spike

open PFunctor

/-- Two pairs of a partition and an injection of its classes are equal when the partitions are
equal and the injections agree on representatives. -/
theorem sigma_setoid_embedding_ext {κ : Type u} {β : Type v} {s₁ s₂ : Setoid κ} (h : s₁ = s₂)
    (e₁ : Quotient s₁ ↪ β) (e₂ : Quotient s₂ ↪ β)
    (he : ∀ a, e₁ (Quotient.mk s₁ a) = e₂ (Quotient.mk s₂ a)) :
    (⟨s₁, e₁⟩ : Σ s : Setoid κ, Quotient s ↪ β) = ⟨s₂, e₂⟩ := by
  subst h
  congr 1
  ext q
  induction q using Quotient.ind with
  | _ a => exact he a

/-- A function is its kernel together with an injection of the classes. -/
def funEquivKerEmbedding (κ : Type u) (β : Type v) :
    (κ → β) ≃ Σ s : Setoid κ, Quotient s ↪ β where
  toFun f := ⟨Setoid.ker f, ⟨Setoid.kerLift f, Setoid.kerLift_injective f⟩⟩
  invFun x := x.2 ∘ Quotient.mk x.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s, e⟩
    refine sigma_setoid_embedding_ext ?_ _ _ fun _ => rfl
    ext a b
    exact (Setoid.ker_def.trans e.injective.eq_iff).trans Quotient.eq

/-! ## The polynomial form -/

variable (k : ℕ) (P : PFunctor.{uA, uB})

/-- A request with `k` of its answers singled out, repeats allowed. -/
def pointingPow : PFunctor.{max uA uB, uB} :=
  ⟨Σ a, Fin k → P.B a, fun x => P.B x.1⟩

/-- A request with a partition of `Fin k` and a different answer for each class. -/
def partitionPointing : PFunctor.{max uA uB, uB} :=
  ⟨Σ a, Σ s : Setoid (Fin k), Quotient s ↪ P.B a, fun x => P.B x.1⟩

/-- Singling out `k` answers with repeats is choosing a partition of the `k` marks and distinct
answers for its classes. -/
def pointingPowEquiv : pointingPow k P ≃ₚ partitionPointing k P where
  equivA := Equiv.sigmaCongrRight fun a => funEquivKerEmbedding (Fin k) (P.B a)
  equivB _ := Equiv.refl _

/-! ## Two marks -/

/-- Two answers are one answer taken twice, or two different answers. -/
def pairEquiv (β : Type v) [DecidableEq β] : (Fin 2 → β) ≃ β ⊕ {p : β × β // p.1 ≠ p.2} where
  toFun f := if h : f 0 = f 1 then .inl (f 0) else .inr ⟨(f 0, f 1), h⟩
  invFun
    | .inl b => fun _ => b
    | .inr p => ![p.1.1, p.1.2]
  left_inv f := by
    by_cases h : f 0 = f 1
    · simp only [h, dite_true]
      funext i
      fin_cases i
      · exact h.symm
      · rfl
    · simp only [h, dite_false]
      funext i
      fin_cases i <;> rfl
  right_inv := by
    rintro (b | ⟨⟨b, b'⟩, h⟩)
    · simp
    · have h' : ¬ b = b' := h
      simp [h']

/-- The first summand is the functions whose kernel has one class. -/
example (β : Type v) (f : Fin 2 → β) :
    f 0 = f 1 ↔ Setoid.ker f = ⊤ := by
  constructor
  · intro h
    ext i j
    simp only [Setoid.ker_def, Setoid.top_def, Pi.top_apply, Prop.top_eq_true, iff_true]
    fin_cases i <;> fin_cases j <;> first | rfl | exact h | exact h.symm
  · intro h
    exact Setoid.ker_def.1 (h ▸ trivial)

section Axioms

#print axioms funEquivKerEmbedding
#print axioms pointingPowEquiv
#print axioms pairEquiv

end Axioms

end Spike
