/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.PolyRunClosure

/-!
# Sized interfaces

An interface is sized at representations of its positions and answer indices when every allowed
answer index at a position has encoded size at most a polynomial in the encoded size of that
position (`InterfaceBoundary.IsSized`). The answer type of a polynomial functor depends on the
position, so a sized interface can have answers of every size. A random oracle whose call on
`(n, x)` replies with `n` bits is one sized interface for all widths `n`, once `n` is encoded in
unary.

A call rule needs a polynomial bound on the result of the call: the hypothesis `out_le` of
`PolyRun.call`, `isPolyRealizableOn_call` and `isPolyRealizableWithSilentOn_call`. Over a sized
interface that bound comes from the interface. The query is an admissible map of the input, so its
size is polynomial in the input, and the reply bound of the interface is polynomial in the query
(`InterfaceBoundary.IsSized.exists_size_idx_le`). The answer map is admissible, so the result is
polynomial in the input and the answer index (`InterfaceBoundary.IsSized.exists_size_answer_le`).
A derivation states the reply bound once, for the interface, and each call rule takes it as its
`out_le`, at every input. The bound then holds uniformly in every parameter that the input carries,
such as the width `n` above.

The property is closed under the following constructions:

* fewer allowed answers (`InterfaceBoundary.IsSized.mono_allows`);
* finitely many answer indices, with a constant bound (`InterfaceBoundary.isSized_of_finite`), as
  for the silent interface `y`;
* sums of interfaces (`InterfaceBoundary.IsSized.sum`), so the silent calls of `p + y` keep the
  bound of `p`;
* pullback along an admissible lens (`InterfaceBoundary.IsSized.of_isAdmissible`). If the target
  of a lens is sized, then its source is sized at the answers that the lens pulls back from allowed
  answers of the target. This is the direction of a lowering, such as a codec lens from a typed
  oracle into the word oracle.

Under the relation that admits every answer, the property depends only on the representations of
the positions and answer indices, so it is a property of an interface with its representations.
Pullback along an admissible lens keeps it only at the answers that the lens reaches.

## Main definitions

* `PFunctor.DynSystem.DynComputation.InterfaceBoundary.IsSized`: allowed answers are polynomially
  bounded by their query.

## Main statements

* `PFunctor.DynSystem.DynComputation.InterfaceBoundary.IsSized.exists_size_idx_le`,
  `PFunctor.DynSystem.DynComputation.InterfaceBoundary.IsSized.exists_size_answer_le`: over a sized
  interface, the answer indices of an admissible call and the results of an admissible answer map
  are polynomial in the input. The second is the hypothesis `out_le` of the call rules.
* `PFunctor.DynSystem.DynComputation.InterfaceBoundary.IsSized.mono_allows`,
  `PFunctor.DynSystem.DynComputation.InterfaceBoundary.isSized_of_finite`,
  `PFunctor.DynSystem.DynComputation.InterfaceBoundary.IsSized.sum`,
  `PFunctor.DynSystem.DynComputation.InterfaceBoundary.IsSized.of_isAdmissible`: closure under
  fewer allowed answers, finite interfaces, sums and pullback along admissible lenses.

## Limits

A reply bound in the size of the whole query does not bound a loop. If the next query is computed
from the last reply, each round can apply the polynomial again. The loop rules therefore keep their
invariants on the loop state, and a sized interface discharges only the bounds of the calls in the
loop body.

A sized interface makes a derivation uniform in the parameters that only change the size of the
answers, such as a digest width. Other families change their input type or their recursion with a
parameter, such as the builder of a Merkle tree of depth `d`. Such a family needs one input type
for all values of the parameter, and its recursion written as one of the polynomial loops. The
reply bound supplies neither.
-/

@[expose] public section

universe u v

namespace PFunctor.DynSystem.DynComputation

open StepClass

variable {p q : PFunctor.{u, u}} {C : StepClass.{u, v}}

/-- The interface is sized under `allows` at the representations of `ib`: some `bound`, polynomial
in the encoded size of a position, bounds the encoded size of every answer index at that position
that `allows` admits. -/
def InterfaceBoundary.IsSized [C.HasSize] (ib : InterfaceBoundary C p)
    (allows : ∀ position, p.B position → Prop) : Prop :=
  ∃ bound : p.A → ℕ, IsPolyBounded ib.pos bound ∧
    ∀ position direction, allows position direction →
      HasSize.size ib.idx ⟨position, direction⟩ ≤ bound position

namespace InterfaceBoundary

section Closure

variable [C.HasSize] {ib : InterfaceBoundary C p} {allows : ∀ position, p.B position → Prop}

/-- A sized interface is sized under fewer allowed answers. -/
theorem IsSized.mono_allows (h : ib.IsSized allows) {allows' : ∀ position, p.B position → Prop}
    (hallows : ∀ position direction, allows' position direction → allows position direction) :
    ib.IsSized allows' :=
  let ⟨bound, hpoly, hle⟩ := h
  ⟨bound, hpoly, fun position direction h' => hle position direction (hallows _ _ h')⟩

/-- An interface with finitely many answer indices is sized under every relation, with the largest
size of an answer index as a constant bound. -/
theorem isSized_of_finite [Finite p.Idx] (ib : InterfaceBoundary C p)
    (allows : ∀ position, p.B position → Prop) : ib.IsSized allows := by
  obtain ⟨M, hM⟩ := (Set.finite_range (HasSize.size ib.idx)).bddAbove
  exact ⟨fun _ => M, isPolyBounded_const ib.pos M, fun _ _ _ => hM ⟨_, rfl⟩⟩

variable [C.HasProd] [S : C.HasSum] [C.HasOption] [C.IsPolySize]

/-- A sum of sized interfaces is sized. The representation of the positions of `p + q` translates
admissibly into the tagged sum of the two position representations, and each summand's answer
indices inject admissibly into the answer indices of `p + q`. A relation on `p + q` is sized when
its restriction to each summand is. -/
theorem IsSized.sum {ibP : InterfaceBoundary C p} {ibQ : InterfaceBoundary C q}
    {ib : InterfaceBoundary C (p + q)} {allows : ∀ position, (p + q).B position → Prop}
    (hp : ibP.IsSized fun position => allows (.inl position))
    (hq : ibQ.IsSized fun position => allows (.inr position))
    (hpos : C.Hom ib.pos (S.sum ibP.pos ibQ.pos) id)
    (hinl : C.Hom ibP.idx ib.idx fun index => ⟨.inl index.1, index.2⟩)
    (hinr : C.Hom ibQ.idx ib.idx fun index => ⟨.inr index.1, index.2⟩) :
    ib.IsSized allows := by
  obtain ⟨boundP, hpolyP, hleP⟩ := hp
  obtain ⟨boundQ, hpolyQ, hleQ⟩ := hq
  obtain ⟨cP, dP, hP⟩ := hinl.isPolyBounded_size
  obtain ⟨cQ, dQ, hQ⟩ := hinr.isPolyBounded_size
  refine ⟨Sum.elim (fun position => cP * (boundP position + 1) ^ dP)
      (fun position => cQ * (boundQ position + 1) ^ dQ),
    ((hpolyP.mul_succ_pow cP dP).sumElim (hpolyQ.mul_succ_pow cQ dQ)).comp hpos, ?_⟩
  rintro (position | position) direction hallows
  · refine (hP ⟨position, direction⟩).trans ?_
    rw [Sum.elim_inl]
    gcongr
    exact hleP position direction hallows
  · refine (hQ ⟨position, direction⟩).trans ?_
    rw [Sum.elim_inr]
    gcongr
    exact hleQ position direction hallows

/-- Pullback of a sized interface along an admissible lens. If the target representations of the
lens are sized under `allowsQ`, the source boundary is sized under the answers that the lens pulls
back from answers that `allowsQ` admits. The pullback reads the readout and the target answer
index, so the size of the pulled-back index is polynomial in the size of the position and in the
size of the target index. -/
theorem IsSized.of_isAdmissible [DecidableEq q.A] {α β : Type u} {bd : Boundary C p α β}
    {posRep : C.Str q.A} {idxRep : C.Str q.Idx} {lens : Lens p q}
    {allowsQ : ∀ position, q.B position → Prop} (hlens : lens.IsAdmissible C bd posRep idxRep)
    (h : (⟨posRep, idxRep⟩ : InterfaceBoundary C q).IsSized allowsQ) :
    bd.interface.IsSized fun position direction =>
      ∃ reply, allowsQ (lens.toFunA position) reply ∧ lens.toFunB position reply = direction := by
  obtain ⟨boundQ, hpolyQ, hleQ⟩ := h
  obtain ⟨c₁, d₁, hsome⟩ := exists_size_le_size_some bd.idx
  obtain ⟨c₂, d₂, hpull⟩ := hlens.onPull.isPolyBounded_size
  obtain ⟨c₃, d₃, hpair⟩ := IsPolySize.size_prod_le bd.head idxRep
  refine ⟨fun position => c₁ * (c₂ * (c₃ * (HasSize.size bd.head (Sum.inr position) +
      boundQ (lens.toFunA position) + 1) ^ d₃ + 1) ^ d₂ + 1) ^ d₁,
    ((((isPolyBounded_size_inr bd.out bd.pos).add (hpolyQ.comp hlens.onPos)).mul_succ_pow c₃
      d₃).mul_succ_pow c₂ d₂).mul_succ_pow c₁ d₁, ?_⟩
  rintro position _ ⟨reply, hallows, rfl⟩
  refine (hsome _).trans ?_
  rw [← Lens.pullHeadIdx_inr_toFunA lens β position reply]
  dsimp only
  gcongr
  refine (hpull _).trans ?_
  gcongr
  refine (hpair _ _).trans ?_
  gcongr
  exact hleQ _ _ hallows

end Closure

/-! ## Calls over a sized interface -/

section Call

variable [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize] [C.IsPolySize] {α β : Type u}
  {bd : Boundary C p α β} {allows : ∀ position, p.B position → Prop} {query : α → p.A}

/-- Over a sized interface, a call computed by an admissible map of the input has allowed answer
indices of size polynomial in the input, on every domain. This is the hypothesis `idx_le` of
`PolyRun.exists_size_answer_le_of_size_idx_le`. -/
theorem IsSized.exists_size_idx_le (h : bd.interface.IsSized allows)
    (hquery : C.Hom bd.input bd.pos query) {s : Set α} :
    ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, ∀ direction, allows (query input) direction →
        HasSize.size bd.idx ⟨query input, direction⟩ ≤ bound input :=
  let ⟨bound, hpoly, hle⟩ := h
  ⟨fun input => bound (query input), hpoly.comp hquery, fun _ _ _ hallows => hle _ _ hallows⟩

/-- Over a sized interface, an admissible answer map of a call computed by an admissible map of the
input has results of size polynomial in the input, on every domain. This is the hypothesis
`out_le` of `PolyRun.call`, `isPolyRealizableOn_call` and, over `p + y`,
`isPolyRealizableWithSilentOn_call`. -/
theorem IsSized.exists_size_answer_le (h : bd.interface.IsSized allows)
    (hquery : C.Hom bd.input bd.pos query) {answer : α × p.Idx → β}
    (hanswer : C.Hom (HasProd.prod bd.input bd.idx) bd.out answer) {s : Set α} :
    ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, ∀ direction, allows (query input) direction →
        HasSize.size bd.out (answer (input, ⟨query input, direction⟩)) ≤ bound input :=
  PolyRun.exists_size_answer_le_of_size_idx_le hanswer (h.exists_size_idx_le hquery)

end Call

end InterfaceBoundary

end PFunctor.DynSystem.DynComputation
