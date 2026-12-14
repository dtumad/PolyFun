/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Lens.BangW
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Transporting tests through an interface

A context sends systems forward and tests backward. The same translated test runs against
every input system. An observation equation and a restriction on admissible tests can be
checked separately. For inequalities, a test can require several input tests with finite
weights and an additive residual. Composition weights the inner residuals too.

* `TestPullback.Preserves` expresses equality for a chosen observation.
* `WeightedPullback.bound_comp` evaluates a composite by successive substitution.
* `WeightedPullback.toLens_comp` identifies the weights with composition through `bangW`.
-/

@[expose] public section

noncomputable section

namespace PFunctor

variable {X Y Z A B C O : Type*}

/-- A context with a single translation of each test, independent of the input system. -/
structure TestPullback (X A Y B : Type*) where
  /-- Apply the context to the system. -/
  map : X → Y
  /-- Translate the test to the input interface. -/
  pull : B → A

namespace TestPullback

/-- Apply the two contexts in sequence, translating tests in reverse order. -/
def comp (g : TestPullback Y B Z C) (f : TestPullback X A Y B) : TestPullback X A Z C :=
  ⟨g.map ∘ f.map, f.pull ∘ g.pull⟩

/-- Testing the output gives the same observation as running the translated test. -/
def Preserves (f : TestPullback X A Y B) (p : X → A → O) (q : Y → B → O) : Prop :=
  ∀ x b, q (f.map x) b = p x (f.pull b)

/-- Exact observation equations compose. -/
theorem Preserves.comp {f : TestPullback X A Y B} {g : TestPullback Y B Z C}
    {p : X → A → O} {q : Y → B → O} {r : Z → C → O}
    (hg : g.Preserves q r) (hf : f.Preserves p q) : (g.comp f).Preserves p r :=
  fun x c => (hg (f.map x) c).trans (hf x (g.pull c))

/-- An admissible output test pulls back to an admissible input test. -/
def Admits (f : TestPullback X A Y B) (p : A → Prop) (q : B → Prop) : Prop :=
  ∀ b, q b → p (f.pull b)

/-- Admissibility is preserved through a sequence of contexts. -/
theorem Admits.comp {f : TestPullback X A Y B} {g : TestPullback Y B Z C}
    {p : A → Prop} {q : B → Prop} {r : C → Prop}
    (hg : g.Admits q r) (hf : f.Admits p q) : (g.comp f).Admits p r :=
  fun c h => hf _ (hg c h)

end TestPullback

/-- Each output test demands a finite weighted sum of input scores and a residual. -/
structure WeightedPullback (R A B : Type*) [Zero R] where
  /-- Repeated uses of one test contribute to the same coefficient. -/
  weights : B → A →₀ R
  /-- The part of the bound independent of the input scores. -/
  residual : B → R

namespace WeightedPullback

variable {R : Type*} [CommSemiring R]

/-- Evaluate a weighted demand on input scores. -/
def bound (f : WeightedPullback R A B) (p : A → R) (b : B) : R :=
  f.residual b + Finsupp.linearCombination R p (f.weights b)

/-- The linear part as a lens over the one-position interfaces of tests. -/
def toLens (f : WeightedPullback R A B) :
    Lens (bangW R (monomial Unit A)) (monomial Unit B) :=
  id ⇆ fun _ => f.weights

/-- Substitute the demands of the first translation into the second. -/
def comp (g : WeightedPullback R B C) (f : WeightedPullback R A B) :
    WeightedPullback R A C where
  weights c := Finsupp.linearCombination R f.weights (g.weights c)
  residual := g.bound f.residual

/-- Weights compose by the comultiplication of the weighted exponential. -/
theorem toLens_comp (g : WeightedPullback R B C) (f : WeightedPullback R A B) :
    (g.comp f).toLens =
      Lens.comp (Lens.comp g.toLens (Lens.bangWMap (S := R) f.toLens))
        (Lens.bangWComult R (monomial Unit A)) := by
  refine Lens.ext _ _ (fun _ => rfl) fun _ => funext fun c => ?_
  change Finsupp.linearCombination R f.weights (g.weights c) =
    Finsupp.linearCombination R id (Finsupp.mapDomain f.weights (g.weights c))
  rw [Finsupp.linearCombination_mapDomain]
  rfl

/-- Evaluating the composite accounts for each inner residual with its outer weight. -/
@[simp] theorem bound_comp (g : WeightedPullback R B C) (f : WeightedPullback R A B)
    (p : A → R) (c : C) : (g.comp f).bound p c = g.bound (f.bound p) c := by
  simp only [comp, bound, Finsupp.linearCombination_linearCombination, add_assoc]
  congr 1
  induction g.weights c using Finsupp.induction_linear with
  | zero => simp
  | single => simp [bound, Finsupp.linearCombination_single, mul_add]
  | add _ _ h k => rw [map_add, map_add, map_add, ← h, ← k, add_add_add_comm]

/-- A single translated test with unit weight and zero residual. -/
def single (pull : B → A) : WeightedPullback R A B :=
  ⟨fun b => Finsupp.single (pull b) 1, fun _ => 0⟩

/-- A single test recovers ordinary substitution. -/
@[simp] theorem bound_single (pull : B → A) (p : A → R) (b : B) :
    (single pull).bound p b = p (pull b) := by
  simp [bound, single, Finsupp.linearCombination_single]

/-- A hybrid argument can use two tests, including the same test twice. -/
def pair (l r : B → A) (e : B → R) : WeightedPullback R A B :=
  ⟨fun b => Finsupp.single (l b) 1 + Finsupp.single (r b) 1, e⟩

/-- Evaluate the two tests with their full multiplicities. -/
@[simp] theorem bound_pair (l r : B → A) (e : B → R) (p : A → R) (b : B) :
    (pair l r e).bound p b = e b + (p (l b) + p (r b)) := by
  simp [bound, pair, Finsupp.linearCombination_single]

variable [PartialOrder R] [IsBotZeroClass R] [AddLeftMono R] [PosMulMono R]

/-- Larger input bounds give larger output bounds. -/
theorem bound_mono (f : WeightedPullback R A B) {p q : A → R} (h : ∀ a, p a ≤ q a)
    (b : B) : f.bound p b ≤ f.bound q b := by
  unfold bound
  apply add_le_add_right
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) zero_le

/-- The output scores obey the proposed bound. -/
def Sound (f : WeightedPullback R A B) (p : A → R) (q : B → R) : Prop :=
  ∀ b, q b ≤ f.bound p b

/-- Eliminate an intermediate score from two certificates. -/
theorem Sound.comp {f : WeightedPullback R A B} {g : WeightedPullback R B C}
    {p : A → R} {q : B → R} {r : C → R} (hg : g.Sound q r) (hf : f.Sound p q) :
    (g.comp f).Sound p r := by
  intro c
  rw [bound_comp]
  exact (hg c).trans (g.bound_mono hf c)

end WeightedPullback

/-- An exact observation equation gives a unit-weight bound for any comparison of two runs. -/
theorem TestPullback.Preserves.sound {R : Type*} [CommSemiring R] [PartialOrder R]
    {f : TestPullback X A Y B} {p : X → A → O} {q : Y → B → O}
    (h : f.Preserves p q) (d : O → O → R) (x y : X) :
    (WeightedPullback.single f.pull).Sound (fun a => d (p x a) (p y a))
      (fun b => d (q (f.map x) b) (q (f.map y) b)) := by
  intro b
  simp only [WeightedPullback.bound_single, h x b, h y b, le_refl]

end PFunctor
