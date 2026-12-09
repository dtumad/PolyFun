/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.CoinTape
-- frontier: CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

public import PolyFunFrontier.IPFunctor.Scoped.CostD.Realization
public import PolyFunFrontier.ToCslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# The step class of polynomial arrows of D

`StepClass.costDPolyTime enc π hstep` is a step class whose represented types are the data of
first-order arities of the cost language D, and whose admissible maps are the functions computed
by a term of D with no calls at a polynomial grade. A represented type `A` carries a first-order
arity and an equivalence from `A` to its data (`DataRep`). A function between data is a polynomial
arrow (`IsPolyArrow enc π f`) when a term of the first-order fragment over the effect signature
with no operations realizes `fun x => pure (f x)` at a grade (`GradedRealizer`) whose time and
size are polynomially bounded. Data is sized by the length of its encoding `encData enc`
(`encSize`), and the step price `π.step` is finite (`hstep`), so that a `letE` has a grade.

## The structure of the class

The class has products, sums, distributivity, optional values and sizes, all at the structure of
D's data:

* products are product arities, realized by `fst`, `snd` and pairs of terms
  (`GradedRealizer.fst`, `GradedRealizer.snd`, `GradedRealizer.pair`);
* sums are sum arities, realized by injections and `case` (`GradedRealizer.inl`,
  `GradedRealizer.inr`, `GradedRealizer.elim`);
* `case` on the sum in the first component of a pair keeps the second
  (`GradedRealizer.distrib`), so the class is distributive;
* an optional value is a value of the sum arity `unit + a` (`DataRep.optionEquiv`), with `none`
  the left injection of the unit;
* the size of a value is the length of its encoding, and these sizes are polynomial
  (`StepClass.IsPolySize`): an admissible map has a polynomial grade, whose size bounds its
  results, and a pair is twice its first component plus one plus its second (`encSize_prod`).

The pair law is where the factor `2` of a framed pair enters: the size of a pair of two arrows at
`g₁` and `g₂` is `2 * g₁.size n + 1 + g₂.size n` (`SizeGrade.pair`). The grade is still
polynomial, but a law that added the sizes would fail for encoded lengths.

## Into polynomial-time machines

`costDPolyTime_hom_multiTapePolyTime` carries an admissible map of the class into
`StepClass.multiTapePolyTime`, between the binary encodings of the represented types
(`DataRep.encode`), when every primitive of the ground is computable in polynomial time and priced
at least at the length of its result, up to a constant. The proof makes the map strict PPT by
`GradedRealizer.isPPTOn` and reads the strict PPT program `fun x => pure (f x)`, which returns one
value, as a deterministic polynomial-time function
(`Cslib.Probability.IsPPTOn.computableInPolyTime_of_pure`). The translation preserves products
and sums (`DataRep.encode_prod`, `DataRep.encode_sum`).

It does not preserve optional values (`DataRep.encode_option_ne`), so it is not a
`StepClass.Refines`. `StepClass.multiTapePolyTime` encodes `none` by the empty word
(`encOption`), and the data of a sum or product arity never encodes as the empty word: `encSum`
writes a tag bit and `encPair` a separator. So no representation of an optional type at a sum or
product arity has `encOption`'s encoding (`DataRep.encode_ne_encOption`), whatever it chooses for
`some`.

## Limits

* The terms make no calls: the effect signature is `Effect.empty`. A class of handled terms would
  need a handler certificate for each operation, as in `GradedRealizer.isPPTOn`.
* An admissible map is a term at a polynomial grade, a bound that the term's evaluation meets.
  Polynomial-time computability of the primitives and the price hypothesis are hypotheses of the
  translation, not of the class.
* The translation into machines is not a `StepClass.Refines`, because of the encodings of optional
  values.
* The class has no exponentials: a term of D at a function type is not first-order.

## Main definitions

* `IPFunctor.CostD.DataRep`: a type represented as the data of a first-order arity.
* `IPFunctor.CostD.IsPolyArrow`: functions between data computed by a term of D with no calls at a
  polynomial grade.
* `PFunctor.StepClass.costDPolyTime`: the step class of polynomial arrows of D, with its products,
  sums, distributivity, optional values and sizes.
* `IPFunctor.CostD.DataRep.encode`: the binary encoding of a represented type.

## Main statements

* `IPFunctor.CostD.IsPolyArrow.comp`, `IPFunctor.CostD.IsPolyArrow.pair`,
  `IPFunctor.CostD.IsPolyArrow.elim`: polynomial arrows compose, pair and branch.
* `PFunctor.StepClass.costDPolyTime_hom_multiTapePolyTime`: admissible maps of the class are
  computable in polynomial time between the encodings of the represented types.
* `IPFunctor.CostD.DataRep.encode_prod`, `IPFunctor.CostD.DataRep.encode_sum`: the translation
  preserves products and sums.
* `IPFunctor.CostD.DataRep.encode_option_ne`, `IPFunctor.CostD.DataRep.encode_ne_encOption`: it does
  not preserve optional values, and no representation at a sum or product arity would.
-/

public section

namespace IPFunctor.CostD

open PFunctor PFunctor.StepClass Turing.MultiTapeTM
open Cslib.Probability (IsPPTOn)

variable {B : Ground.{0}}

/-! ## Represented types -/

/-- A type represented as the data of a first-order arity of D: the arity, and an equivalence from
the type to its data. -/
structure DataRep (B : Ground.{0}) (A : Type) where
  /-- The arity. -/
  ty : FOTy B.G
  /-- The values of the type as data of the arity. -/
  equiv : A ≃ ty.den B.den

/-- An optional value as data of the arity `unit + a`: `none` is the left injection of the unit. -/
@[expose] def DataRep.optionEquiv {A : Type} (r : DataRep B A) :
    Option A ≃ (FOTy.sum .unit r.ty).den B.den where
  toFun o := o.elim (Sum.inl PUnit.unit) fun x => Sum.inr (r.equiv x)
  invFun := Sum.elim (fun _ => none) fun x => some (r.equiv.symm x)
  left_inv o := by cases o <;> simp
  right_inv x := by rcases x with ⟨⟩ | x <;> simp

/-! ## Polynomial arrows -/

section PolyArrow

variable (enc : ∀ g, B.den g ↪ List Bool) (π : Price B ℕ∞)

/-- A function between the data of first-order arities is a polynomial arrow when a term of the
first-order fragment with no calls realizes it at a grade whose time and size are polynomially
bounded, for data sized by the length of its encoding. -/
@[expose] def IsPolyArrow {a b : FOTy B.G} (f : a.den B.den → b.den B.den) : Prop :=
  ∃ g : SizeGrade, Cslib.PolynomiallyBounded g.time ∧ Cslib.PolynomiallyBounded g.size ∧
    GradedTimeAdm (E := Effect.empty B) (encSize enc) π (fun _ => 0) (fun _ _ => True) g
      fun x => pure (f x)

variable {enc π} {a b c : FOTy B.G}

theorem IsPolyArrow.congr {f f' : a.den B.den → b.den B.den} (h : IsPolyArrow enc π f)
    (hf : ∀ x, f x = f' x) : IsPolyArrow enc π f' := by
  obtain ⟨g, ht, hs, ⟨r⟩⟩ := h
  exact ⟨g, ht, hs, ⟨r.congr fun x => by rw [hf]⟩⟩

variable (enc π) in
/-- The identity is a polynomial arrow, at the grade `0`. -/
theorem isPolyArrow_id (a : FOTy B.G) : IsPolyArrow enc π fun x : a.den B.den => x :=
  ⟨0, .const 0, .id, ⟨GradedRealizer.pure _ _ _ _ a⟩⟩

/-- Polynomial arrows compose, at the grade `g₁ + step k + g₂` of the law of sequencing, with `k`
the step price. -/
theorem IsPolyArrow.comp (hstep : π.step ≠ ⊤) {f : a.den B.den → b.den B.den}
    {f' : b.den B.den → c.den B.den} (hf : IsPolyArrow enc π f) (hf' : IsPolyArrow enc π f') :
    IsPolyArrow enc π (f' ∘ f) := by
  obtain ⟨g₁, ht₁, hs₁, ⟨r₁⟩⟩ := hf
  obtain ⟨g₂, ht₂, hs₂, ⟨r₂⟩⟩ := hf'
  have hk : π.step ≤ (π.step.toNat : ℕ∞) := (ENat.natCast_toNat hstep).ge
  refine ⟨g₁ + SizeGrade.step π.step.toNat + g₂, ?_, ?_,
    ⟨(r₁.bind r₂ hk).congr fun x => pure_bind _ _⟩⟩
  · exact SizeGrade.polynomiallyBounded_add_time
      (SizeGrade.polynomiallyBounded_add_time ht₁ hs₁ (.const _))
      (SizeGrade.polynomiallyBounded_add_size hs₁ .id) ht₂
  · exact SizeGrade.polynomiallyBounded_add_size
      (SizeGrade.polynomiallyBounded_add_size hs₁ .id) hs₂

variable (enc π) in
/-- The first projection is a polynomial arrow, at the grade `0`. -/
theorem isPolyArrow_fst (a b : FOTy B.G) :
    IsPolyArrow enc π fun x : (FOTy.prod a b).den B.den => x.1 :=
  ⟨0, .const 0, .id, ⟨GradedRealizer.fst _ _ _ _ (isProdSize_encSize enc) a b⟩⟩

variable (enc π) in
/-- The second projection is a polynomial arrow, at the grade `0`. -/
theorem isPolyArrow_snd (a b : FOTy B.G) :
    IsPolyArrow enc π fun x : (FOTy.prod a b).den B.den => x.2 :=
  ⟨0, .const 0, .id, ⟨GradedRealizer.snd _ _ _ _ (isProdSize_encSize enc) a b⟩⟩

/-- The pair of two polynomial arrows is a polynomial arrow, at the grade `SizeGrade.pair g₁ g₂`,
whose size `2 * g₁.size n + 1 + g₂.size n` carries the factor of a framed pair. -/
theorem IsPolyArrow.pair {f₁ : a.den B.den → b.den B.den} {f₂ : a.den B.den → c.den B.den}
    (h₁ : IsPolyArrow enc π f₁) (h₂ : IsPolyArrow enc π f₂) :
    IsPolyArrow enc π (b := .prod b c) fun x => (f₁ x, f₂ x) := by
  obtain ⟨g₁, ht₁, hs₁, ⟨r₁⟩⟩ := h₁
  obtain ⟨g₂, ht₂, hs₂, ⟨r₂⟩⟩ := h₂
  exact ⟨SizeGrade.pair g₁ g₂, ht₁.add ht₂, (((Cslib.PolynomiallyBounded.const 2).mul hs₁).add
    (.const 1)).add hs₂, ⟨(r₁.pair (isProdSize_encSize enc) r₂).congr fun x => by simp⟩⟩

variable (enc π) in
/-- The left injection is a polynomial arrow, at the grade `SizeGrade.tag`. -/
theorem isPolyArrow_inl (a b : FOTy B.G) :
    IsPolyArrow enc π (b := .sum a b) fun x : a.den B.den => Sum.inl x :=
  ⟨SizeGrade.tag, .const 0, Cslib.PolynomiallyBounded.id.add (.const 1),
    ⟨GradedRealizer.inl _ _ _ _ (isSumSize_encSize enc) a b⟩⟩

variable (enc π) in
/-- The right injection is a polynomial arrow, at the grade `SizeGrade.tag`. -/
theorem isPolyArrow_inr (a b : FOTy B.G) :
    IsPolyArrow enc π (b := .sum a b) fun x : b.den B.den => Sum.inr x :=
  ⟨SizeGrade.tag, .const 0, Cslib.PolynomiallyBounded.id.add (.const 1),
    ⟨GradedRealizer.inr _ _ _ _ (isSumSize_encSize enc) a b⟩⟩

/-- Case analysis on two polynomial arrows is a polynomial arrow, at the grade
`SizeGrade.case k g₁ g₂`, with `k` the step price. -/
theorem IsPolyArrow.elim (hstep : π.step ≠ ⊤) {f₁ : a.den B.den → c.den B.den}
    {f₂ : b.den B.den → c.den B.den} (h₁ : IsPolyArrow enc π f₁) (h₂ : IsPolyArrow enc π f₂) :
    IsPolyArrow enc π (a := .sum a b) (Sum.elim f₁ f₂) := by
  obtain ⟨g₁, ht₁, hs₁, ⟨r₁⟩⟩ := h₁
  obtain ⟨g₂, ht₂, hs₂, ⟨r₂⟩⟩ := h₂
  have hk : π.step ≤ (π.step.toNat : ℕ∞) := (ENat.natCast_toNat hstep).ge
  exact ⟨SizeGrade.case π.step.toNat g₁ g₂, (ht₁.max ht₂).add (.const _),
    (hs₁.max hs₂).add (.const 1), ⟨(r₁.elim (isSumSize_encSize enc) r₂ hk).congr fun x => by
      rcases x with x | x <;> rfl⟩⟩

variable (enc π) in
/-- The constant unit is a polynomial arrow, at no time and the size of the unit. -/
theorem isPolyArrow_unit (a : FOTy B.G) :
    IsPolyArrow enc π (b := .unit) fun _ : a.den B.den => PUnit.unit :=
  ⟨SizeGrade.const 0 (encSize enc .unit PUnit.unit), .const 0, .const _,
    ⟨GradedRealizer.unit _ _ _ _ a⟩⟩

variable (enc π) in
/-- Distributing a pair over the sum in its first component is a polynomial arrow, at the grade
`SizeGrade.distrib k`, with `k` the step price. -/
theorem isPolyArrow_distrib (hstep : π.step ≠ ⊤) (a b c : FOTy B.G) :
    IsPolyArrow enc π (a := .prod (.sum a b) c) (b := .sum (.prod a c) (.prod b c)) fun x =>
      Sum.elim (fun l => Sum.inl (l, x.2)) (fun r => Sum.inr (r, x.2)) x.1 :=
  ⟨SizeGrade.distrib π.step.toNat, .const _,
    ((Cslib.PolynomiallyBounded.const 3).mul .id).add (.const 2),
    ⟨GradedRealizer.distrib _ _ _ _ (isSumSize_encSize enc) (isProdSize_encSize enc) a b c
      (ENat.natCast_toNat hstep).ge⟩⟩

end PolyArrow

end IPFunctor.CostD

namespace PFunctor.StepClass

open IPFunctor IPFunctor.CostD Turing.MultiTapeTM

variable {B : Ground.{0}} (enc : ∀ g, B.den g ↪ List Bool) (π : Price B ℕ∞)
  (hstep : π.step ≠ ⊤)

/-! ## The step class -/

/-- The step class of polynomial arrows of D: a represented type is the data of a first-order
arity, and an admissible map is one whose action on data is a polynomial arrow. -/
@[expose] def costDPolyTime : StepClass.{0, 0} where
  Str := DataRep B
  Hom r s f := IsPolyArrow enc π fun x => s.equiv (f (r.equiv.symm x))
  id_mem r := (isPolyArrow_id enc π r.ty).congr fun x => by simp
  comp_mem hf hg := (IsPolyArrow.comp hstep hf hg).congr fun x => by simp

/-- Products are product arities. -/
instance costDPolyTime.instHasProd : (costDPolyTime enc π hstep).HasProd where
  prod r s := ⟨.prod r.ty s.ty, r.equiv.prodCongr s.equiv⟩
  fst_mem r s := (isPolyArrow_fst enc π r.ty s.ty).congr fun x => by simp
  snd_mem r s := (isPolyArrow_snd enc π r.ty s.ty).congr fun x => by simp
  pair_mem hf hg := (IsPolyArrow.pair hf hg).congr fun x => by simp

/-- Sums are sum arities. -/
instance costDPolyTime.instHasSum : (costDPolyTime enc π hstep).HasSum where
  sum r s := ⟨.sum r.ty s.ty, r.equiv.sumCongr s.equiv⟩
  inl_mem r s := (isPolyArrow_inl enc π r.ty s.ty).congr fun x => by simp
  inr_mem r s := (isPolyArrow_inr enc π r.ty s.ty).congr fun x => by simp
  elim_mem hf hg := (IsPolyArrow.elim hstep hf hg).congr fun x => by
    rcases x with x | x <;> simp

/-- Case analysis on the sum in the first component of a pair keeps the second. -/
instance costDPolyTime.instIsDistributive : (costDPolyTime enc π hstep).IsDistributive where
  distrib_mem a b i := (isPolyArrow_distrib enc π hstep a.ty b.ty i.ty).congr fun x => by
    rcases x with ⟨x | x, y⟩ <;> simp [HasProd.prod, HasSum.sum]

/-- An optional value is a value of the sum arity `unit + a`. -/
instance costDPolyTime.instHasOption : (costDPolyTime enc π hstep).HasOption where
  option r := ⟨.sum .unit r.ty, r.optionEquiv⟩
  omap_mem {_ _ a b _} hf := (IsPolyArrow.elim hstep (isPolyArrow_inl enc π .unit b.ty)
    (IsPolyArrow.comp hstep hf (isPolyArrow_inr enc π .unit b.ty))).congr fun x => by
      rcases x with ⟨⟩ | x <;> simp [DataRep.optionEquiv]
  none_mem a b := (IsPolyArrow.comp hstep (isPolyArrow_unit enc π a.ty)
    (isPolyArrow_inl enc π .unit b.ty)).congr fun x => by simp [DataRep.optionEquiv]
  obindCtx_mem {_ _ _ a b e _} hk := (IsPolyArrow.comp hstep
    (isPolyArrow_distrib enc π hstep .unit a.ty e.ty) (IsPolyArrow.elim hstep
      (IsPolyArrow.comp hstep (isPolyArrow_unit enc π (.prod .unit e.ty))
        (isPolyArrow_inl enc π .unit b.ty)) hk)).congr fun x => by
    rcases x with ⟨_ | x, y⟩ <;> simp [DataRep.optionEquiv, HasProd.prod]
  some_mem a := (isPolyArrow_inr enc π .unit a.ty).congr fun x => by
    simp [DataRep.optionEquiv]

/-- The size of a value is the length of the encoding of its data. -/
instance costDPolyTime.instHasSize : (costDPolyTime enc π hstep).HasSize where
  size r x := encSize enc r.ty (r.equiv x)

/-- Sizes are polynomial: the grade of an admissible map bounds the size of its results, a pair is
twice its first component plus one plus its second, and an injection adds one tag bit. -/
instance costDPolyTime.instIsPolySize : (costDPolyTime enc π hstep).IsPolySize where
  size_hom {_ _ a b f} hf := by
    obtain ⟨g, -, hs, ⟨r⟩⟩ := hf
    obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.1 hs
    refine ⟨c, d, fun x => (r.size_le (a.equiv x) (b.equiv (f x)) ?_).trans (hcd _)⟩
    rw [FreeM.reachableUnder_pure, Set.mem_singleton_iff]
    exact congrArg (fun y => b.equiv (f y)) (a.equiv.symm_apply_apply x).symm
  size_prod_le a b := ⟨2, 1, fun x y => by
    change encSize enc (.prod a.ty b.ty) (a.equiv x, b.equiv y) ≤
      2 * (encSize enc a.ty (a.equiv x) + encSize enc b.ty (b.equiv y) + 1) ^ 1
    rw [encSize_prod, pow_one]
    omega⟩
  size_sum_payload a b := ⟨1, 1, fun v => by
    rcases v with x | x
    · change encSize enc a.ty (a.equiv x) ≤
        1 * (encSize enc (.sum a.ty b.ty) (Sum.inl (a.equiv x)) + 1) ^ 1
      have := (isSumSize_encSize enc).le_inl a.ty b.ty (a.equiv x)
      rw [one_mul, pow_one]
      omega
    · change encSize enc b.ty (b.equiv x) ≤
        1 * (encSize enc (.sum a.ty b.ty) (Sum.inr (b.equiv x)) + 1) ^ 1
      have := (isSumSize_encSize enc).le_inr a.ty b.ty (b.equiv x)
      rw [one_mul, pow_one]
      omega⟩
  size_option_payload a := ⟨1, 1, fun v => by
    rcases v with _ | x
    · exact Nat.zero_le _
    · change encSize enc a.ty (a.equiv x) ≤
        1 * (encSize enc (.sum .unit a.ty) (Sum.inr (a.equiv x)) + 1) ^ 1
      have := (isSumSize_encSize enc).le_inr .unit a.ty (a.equiv x)
      rw [one_mul, pow_one]
      omega⟩

end PFunctor.StepClass

namespace IPFunctor.CostD

open PFunctor PFunctor.StepClass Turing.MultiTapeTM
open Cslib.Probability (IsPPTOn)

variable {B : Ground.{0}} (enc : ∀ g, B.den g ↪ List Bool) (π : Price B ℕ∞)
  (hstep : π.step ≠ ⊤)

/-! ## Into polynomial-time machines -/

/-- The binary encoding of a represented type: the encoding of its data by `encData enc`. -/
@[expose] def DataRep.encode {A : Type} (r : DataRep B A) : A ↪ List Bool :=
  r.equiv.toEmbedding.trans (encData enc r.ty)

/-- The translation preserves products: the encoding of a pair is `encPair` of the encodings of its
components. -/
theorem DataRep.encode_prod {A A' : Type} (r : DataRep B A) (s : DataRep B A') :
    (StepClass.HasProd.prod (C := costDPolyTime enc π hstep) r s).encode enc =
      StepClass.HasProd.prod (C := multiTapePolyTime) (r.encode enc) (s.encode enc) :=
  Function.Embedding.ext fun _ => rfl

/-- The translation preserves sums: the encoding of an injected value is `encSum` of the encodings
of the two sides. -/
theorem DataRep.encode_sum {A A' : Type} (r : DataRep B A) (s : DataRep B A') :
    (StepClass.HasSum.sum (C := costDPolyTime enc π hstep) r s).encode enc =
      StepClass.HasSum.sum (C := multiTapePolyTime) (r.encode enc) (s.encode enc) :=
  Function.Embedding.ext fun x => by rcases x with x | x <;> rfl

/-- The translation does not preserve optional values: `none` is the tagged unit, one bit long,
where `encOption` writes the empty word. -/
theorem DataRep.encode_option_ne {A : Type} (r : DataRep B A) :
    (StepClass.HasOption.option (C := costDPolyTime enc π hstep) r).encode enc ≠
      StepClass.HasOption.option (C := multiTapePolyTime) (r.encode enc) := by
  intro h
  have := congrArg List.length (DFunLike.congr_fun h none)
  simp [DataRep.encode, DataRep.optionEquiv, encData, encOption_none, HasOption.option] at this

/-- No representation of an optional type at a sum or product arity has `encOption`'s encoding,
whatever it encodes `some` by: `encOption` encodes `none` by the empty word, while `encSum` writes
a tag bit and `encPair` a separator. -/
theorem DataRep.encode_ne_encOption {A : Type} (r : DataRep B (Option A))
    (hr : (∃ a b, r.ty = .sum a b) ∨ ∃ a b, r.ty = .prod a b) (e : A ↪ List Bool) :
    r.encode enc ≠ encOption e := by
  intro h
  have hnil := congrArg List.length (DFunLike.congr_fun h none)
  obtain ⟨ty, equiv⟩ := r
  rcases hr with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · change (encSum (encData enc a) (encData enc b) (equiv none)).length = _ at hnil
    rw [length_encSum, encOption_none, List.length_nil] at hnil
    rcases equiv none with x | x <;> simp at hnil
  · change (encPair (encData enc a) (encData enc b) (equiv none)).length = _ at hnil
    rw [length_encPair, encOption_none, List.length_nil] at hnil
    omega

end IPFunctor.CostD

namespace PFunctor.StepClass

open IPFunctor IPFunctor.CostD Turing.MultiTapeTM

variable {B : Ground.{0}} {enc : ∀ g, B.den g ↪ List Bool} {π : Price B ℕ∞}
  {hstep : π.step ≠ ⊤}

/-- **Admissible maps of D are polynomial time.** An admissible map of `costDPolyTime` is
computable in deterministic polynomial time between the binary encodings of the represented types,
when every primitive of the ground is computable in polynomial time and priced at least at the
length of its result, up to a constant. The proof makes the map strict PPT by
`GradedRealizer.isPPTOn` and reads the strict PPT program, which returns one value, as a
deterministic polynomial-time function. -/
theorem costDPolyTime_hom_multiTapePolyTime
    (hprim : ∀ {a b : FOTy B.G} (p : B.Prim a b),
      ComputableInPolyTime (B.apply p) (encData enc a) (encData enc b))
    (hprimOut : ∀ {a b : FOTy B.G} (p : B.Prim a b),
      ∃ c : ℕ, ∀ x : a.den B.den, ((encData enc b (B.apply p x)).length : ℕ∞) ≤ π.prim p x + c)
    {A A' : Type} {r : DataRep B A} {s : DataRep B A'} {f : A → A'}
    (hf : (costDPolyTime enc π hstep).Hom r s f) :
    multiTapePolyTime.Hom (r.encode enc) (s.encode enc) f := by
  obtain ⟨g, ht, -, ⟨rf⟩⟩ := hf
  let H : Handler Cslib.ProbComp (Effect.empty B).toPFunctor := ⟨fun x => x.1.elim⟩
  have hppt := rf.isPPTOn enc H ht (fun _ _ _ => trivial) (fun e => e.elim)
    (fun p _ => hprim p) (fun p _ => hprimOut p) fun e => e.elim
  have hdata : ComputableInPolyTime (fun x => s.equiv (f (r.equiv.symm x)))
      (encData enc r.ty) (encData enc s.ty) :=
    (hppt.congr fun x => by rw [FreeM.liftM_pure]).computableInPolyTime_of_pure
  have hr : ComputableInPolyTime (fun x : A => r.equiv x) (r.encode enc) (encData enc r.ty) :=
    .of_eq fun _ => rfl
  exact (hdata.comp hr).of_enc_eq fun x => by simp [DataRep.encode]

end PFunctor.StepClass
