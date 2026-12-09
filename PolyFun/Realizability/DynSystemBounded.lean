/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.Growth
public import PolyFun.Realizability.DynSystemClosure
public import PolyFun.Realizability.PolyRun

/-!
# Bounded realizations of dynamical systems

A `DynSystem.Realization` makes each step of a system admissible. It says nothing about how large
the private state grows over many steps. `DynSystem.BoundedRealization` adds three conditions on a
measure of the states. The measure grows additively from the states of an invariant
(`DynSystem.GrowsAdditively`), with a growth polynomial in the size of the step's direction index.
It is polynomial in the encoded size of a state, and on the invariant the encoded size is
polynomial in it. After a finite orbit from a state of the invariant, the encoded state then has
size polynomial in its first size plus the summed growth of the directions taken
(`DynSystem.BoundedRealization.exists_size_last_le`). The bound depends on the sizes of the
directions that the steps take, and not only on the number of steps.

The direction index contains the position that the system exposes. If that position carries the
state, a growth polynomial in the index can be polynomial in the state. A system that exposes `n`
and moves to `2 * n` grows additively by `n` in this sense, and its states are exponential in the
number of steps. The summed growth bounds the state by the interaction only along orbits whose
indices are bounded independently of the state.

The measure is not fixed to the encoded size. `StepClass.IsPolySize` bounds the encoded size of a
pair by a polynomial in the sizes of its components, not by their sum. Additive growth of each
component therefore does not give additive growth of the encoded pair, but it does give additive
growth of the sum of the two measures. A wrapped asynchronous choice of two bounded realizations
has that sum as its measure, and the encoded pair is polynomial in it
(`DynSystem.BoundedRealization.choiceProd`).

Wrapping along a lens needs an outer growth that is, at each step, at least the growth of the
direction that the step pulls back to (`DynSystem.BoundedRealization.wrap`). The admissible
pullback `Lens.IsDynAdmissible.onPull` does not give one, because it reads the source position as
well as the outer index. Its output is polynomial in the state, and growth polynomial in the state
compounds over steps. If the pulled-back index has size polynomial in the outer index alone,
`DynSystem.IsBoundedRealizableBy.wrap` and `DynSystem.IsBoundedRealizableBy.wrapChoiceProd` build
the outer growth.

## Main definitions

* `PFunctor.DynSystem.BoundedRealization`: a realization with an invariant and a measure that grows
  additively, polynomially in the direction index, and is polynomially equivalent to the encoded
  size on the invariant.
* `PFunctor.DynSystem.IsBoundedRealizableBy`: some bounded realization exists.
* `PFunctor.DynSystem.BoundedRealization.wrap`, `PFunctor.DynSystem.BoundedRealization.choiceProd`:
  the bounded realizations of a wrapped system and of a wrapped asynchronous choice, given the outer
  growth.

## Main statements

* `PFunctor.DynSystem.BoundedRealization.exists_size_last_le`: the trajectory bound.
* `PFunctor.DynSystem.IsBoundedRealizableBy.wrap`,
  `PFunctor.DynSystem.IsBoundedRealizableBy.wrapChoiceProd`: closure when the pulled-back index has
  size polynomial in the outer index.
-/

@[expose] public section

universe u v

namespace PFunctor

namespace DynSystem

open StepClass

variable {p q r : PFunctor.{u, u}} {State S T : Type u}

/-! ## Polynomial arithmetic -/

/-- A value polynomial in `b` plus `k` is polynomial in `b + k`. -/
private theorem add_succ_le_mul_pow {a b c d : ℕ} (h : a ≤ c * (b + 1) ^ d) (k : ℕ) :
    a + k + 1 ≤ (c + 1) * (b + k + 1) ^ (d + 1) := by
  have hpow : (b + 1) ^ d ≤ (b + k + 1) ^ (d + 1) :=
    (Nat.pow_le_pow_left (by omega) d).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hself : k + 1 ≤ (b + k + 1) ^ (d + 1) :=
    (show k + 1 ≤ b + k + 1 by omega).trans (Nat.le_self_pow (by omega) _)
  calc a + k + 1 ≤ c * (b + k + 1) ^ (d + 1) + (b + k + 1) ^ (d + 1) := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add (h.trans (Nat.mul_le_mul_left c hpow)) hself
    _ = (c + 1) * (b + k + 1) ^ (d + 1) := by rw [Nat.add_mul, Nat.one_mul]

/-- A value polynomial in each of two bounds is polynomial in their sum. -/
private theorem add_succ_le_mul_pow_add {a b m n c₁ d₁ c₂ d₂ : ℕ} (ha : a ≤ c₁ * (m + 1) ^ d₁)
    (hb : b ≤ c₂ * (n + 1) ^ d₂) :
    a + b + 1 ≤ (c₁ + c₂ + 1) * (m + n + 1) ^ max d₁ d₂ := by
  have hpow : ∀ {k d}, k ≤ m + n → d ≤ max d₁ d₂ → (k + 1) ^ d ≤ (m + n + 1) ^ max d₁ d₂ :=
    fun hk hd => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hd)
  have hone : 1 ≤ (m + n + 1) ^ max d₁ d₂ := Nat.one_le_pow _ _ (by omega)
  calc a + b + 1 ≤ c₁ * (m + n + 1) ^ max d₁ d₂ + c₂ * (m + n + 1) ^ max d₁ d₂ +
        (m + n + 1) ^ max d₁ d₂ :=
        Nat.add_le_add (Nat.add_le_add
          (ha.trans (Nat.mul_le_mul_left _ (hpow (by omega) (le_max_left _ _))))
          (hb.trans (Nat.mul_le_mul_left _ (hpow (by omega) (le_max_right _ _))))) hone
    _ = (c₁ + c₂ + 1) * (m + n + 1) ^ max d₁ d₂ := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]

/-! ## Bounded realizations -/

/-- A realization whose private state is bounded by the interaction. A measure of the states grows
additively from the states of `inv`, by a growth polynomial in the size of the direction index of
each step. The measure is polynomial in the encoded size of a state, and on `inv` the encoded size
is polynomial in the measure. -/
structure BoundedRealization (C : StepClass.{u, v}) [C.HasProd] [C.HasOption] [C.HasSize]
    (bd : Boundary C p) (system : DynSystem State p) extends Realization C bd system where
  /-- The states that the bound covers. -/
  inv : State → Prop
  /-- The measure of a state that grows additively. -/
  measure : State → ℕ
  /-- The growth of the measure at a step, by the step's flattened direction index. -/
  growth : p.Idx → ℕ
  /-- From a state of `inv`, each step reaches a state of `inv` at most its growth larger. -/
  growsAdditively : system.GrowsAdditively inv measure growth
  /-- The growth is polynomial in the size of the direction index. -/
  growth_poly : IsPolyBounded bd.idx growth
  /-- The measure is polynomial in the encoded size of the state. -/
  measure_poly : IsPolyBounded state measure
  /-- On `inv`, the encoded size of the state is polynomial in the measure. -/
  size_le : ∃ c d : ℕ, ∀ state', inv state' →
    HasSize.size state state' ≤ c * (measure state' + 1) ^ d

/-- A system is boundedly realizable at `bd` when some bounded realization exists. -/
abbrev IsBoundedRealizableBy (C : StepClass.{u, v}) [C.HasProd] [C.HasOption] [C.HasSize]
    (bd : Boundary C p) (system : DynSystem State p) : Prop :=
  Nonempty (BoundedRealization C bd system)

namespace BoundedRealization

variable {C : StepClass.{u, v}} [P : C.HasProd] [O : C.HasOption] [C.HasSize]

/-- **The trajectory bound.** After a finite orbit from a state of `inv`, the encoded state has size
polynomial in the encoded size of the first state plus the summed growth of the directions taken. -/
theorem exists_size_last_le {bd : Boundary C p} {system : DynSystem State p}
    (R : BoundedRealization C bd system) :
    ∃ c d : ℕ, ∀ {state : State} {n : ℕ} (orbit : Prefix system state n), R.inv state →
      HasSize.size R.state orbit.last ≤ c * (HasSize.size R.state state +
        (orbit.events fun state d => R.growth ⟨system.expose state, d⟩).sum + 1) ^ d := by
  obtain ⟨c₁, d₁, hmeasure⟩ := R.measure_poly
  obtain ⟨c₂, d₂, hsize⟩ := R.size_le
  refine ⟨c₂ * (c₁ + 1) ^ d₂, (d₁ + 1) * d₂, fun {state} {_} orbit hstate => ?_⟩
  obtain ⟨hlast, hle⟩ := R.growsAdditively.prefix_last orbit hstate
  set k := (orbit.events fun state d => R.growth ⟨system.expose state, d⟩).sum
  have hstart := add_succ_le_mul_pow (hmeasure state) k
  calc HasSize.size R.state orbit.last ≤ c₂ * (R.measure orbit.last + 1) ^ d₂ := hsize _ hlast
    _ ≤ c₂ * ((c₁ + 1) * (HasSize.size R.state state + k + 1) ^ (d₁ + 1)) ^ d₂ := by
        gcongr
        omega
    _ = c₂ * (c₁ + 1) ^ d₂ * (HasSize.size R.state state + k + 1) ^ ((d₁ + 1) * d₂) := by
        rw [mul_pow, ← pow_mul, Nat.mul_assoc]

/-- A bounded realization transported along an admissible lens. The outer growth is polynomial in
the size of the outer index, and at each exposed position of a state of `inv` it is at least the
growth of the direction that it pulls back to. -/
def wrap {source : Boundary C p} {target : Boundary C q} {system : DynSystem State p}
    {lens : Lens p q} (R : BoundedRealization C source system)
    (hlens : lens.IsDynAdmissible C source target) {growth : q.Idx → ℕ}
    (hpoly : IsPolyBounded target.idx growth)
    (hgrowth : ∀ state, R.inv state → ∀ d : q.B (lens.toFunA (system.expose state)),
      R.growth ⟨system.expose state, lens.toFunB (system.expose state) d⟩ ≤
        growth ⟨lens.toFunA (system.expose state), d⟩) :
    BoundedRealization C target (system.wrap lens) where
  toRealization := R.toRealization.wrap hlens
  inv := R.inv
  measure := R.measure
  growth := growth
  growsAdditively := R.growsAdditively.wrap lens hgrowth
  growth_poly := hpoly
  measure_poly := R.measure_poly
  size_le := R.size_le

variable [C.HasSum] [C.IsDistributive] [C.IsPolySize]

/-- The bounded realization of a wrapped asynchronous choice. Its invariant asks for both
invariants, and its measure is the sum of the two measures. The outer growth is polynomial in the
size of the outer index, and at the exposed positions of states of the two invariants it is at least
the growth of the direction that it routes to. -/
def choiceProd {left : Boundary C p} {right : Boundary C q} {target : Boundary C r}
    {s : DynSystem S p} {t : DynSystem T q} {lens : Lens (PFunctor.prod p q) r}
    (R₁ : BoundedRealization C left s) (R₂ : BoundedRealization C right t)
    (hlens : lens.IsChoiceAdmissible C left right target) {growth : r.Idx → ℕ}
    (hpoly : IsPolyBounded target.idx growth)
    (hgrowth : ∀ state₁ state₂, R₁.inv state₁ → R₂.inv state₂ →
      ∀ d : r.B (lens.toFunA (s.expose state₁, t.expose state₂)),
        Sum.elim (fun d₁ => R₁.growth ⟨s.expose state₁, d₁⟩)
            (fun d₂ => R₂.growth ⟨t.expose state₂, d₂⟩)
            (lens.toFunB (s.expose state₁, t.expose state₂) d) ≤
          growth ⟨lens.toFunA (s.expose state₁, t.expose state₂), d⟩) :
    BoundedRealization C target ((s.choiceProd t).wrap lens) where
  toRealization := R₁.toRealization.choiceProd R₂.toRealization hlens
  inv state := R₁.inv state.1 ∧ R₂.inv state.2
  measure state := R₁.measure state.1 + R₂.measure state.2
  growth := growth
  growsAdditively := (R₁.growsAdditively.choiceProd R₂.growsAdditively).wrap lens
    fun state hstate d => hgrowth state.1 state.2 hstate.1 hstate.2 d
  growth_poly := hpoly
  measure_poly := (R₁.measure_poly.comp (P.fst_mem _ _)).add (R₂.measure_poly.comp (P.snd_mem _ _))
  size_le := by
    obtain ⟨c₀, d₀, hpair⟩ := IsPolySize.size_prod_le R₁.state R₂.state
    obtain ⟨c₁, d₁, h₁⟩ := R₁.size_le
    obtain ⟨c₂, d₂, h₂⟩ := R₂.size_le
    refine ⟨c₀ * (c₁ + c₂ + 1) ^ d₀, max d₁ d₂ * d₀, fun state hstate => ?_⟩
    calc HasSize.size (P.prod R₁.state R₂.state) state
        ≤ c₀ * (HasSize.size R₁.state state.1 + HasSize.size R₂.state state.2 + 1) ^ d₀ :=
          hpair state.1 state.2
      _ ≤ c₀ * ((c₁ + c₂ + 1) *
            (R₁.measure state.1 + R₂.measure state.2 + 1) ^ max d₁ d₂) ^ d₀ := by
          gcongr
          exact add_succ_le_mul_pow_add (h₁ _ hstate.1) (h₂ _ hstate.2)
      _ = c₀ * (c₁ + c₂ + 1) ^ d₀ *
            (R₁.measure state.1 + R₂.measure state.2 + 1) ^ (max d₁ d₂ * d₀) := by
          rw [mul_pow, ← pow_mul, Nat.mul_assoc]

end BoundedRealization

/-! ## Closure when the pulled-back index is bounded by the outer index -/

namespace IsBoundedRealizableBy

variable {C : StepClass.{u, v}} [C.HasProd] [C.HasOption] [C.HasSize]

/-- Bounded realizability is closed under wrapping along an admissible lens whose pulled-back
direction index has size polynomial in the size of the outer index alone. -/
theorem wrap {source : Boundary C p} {target : Boundary C q} {system : DynSystem State p}
    {lens : Lens p q} (h : IsBoundedRealizableBy C source system)
    (hlens : lens.IsDynAdmissible C source target)
    (hsize : ∃ c d : ℕ, ∀ position (direction : q.B (lens.toFunA position)),
      HasSize.size source.idx ⟨position, lens.toFunB position direction⟩ ≤
        c * (HasSize.size target.idx ⟨lens.toFunA position, direction⟩ + 1) ^ d) :
    IsBoundedRealizableBy C target (system.wrap lens) := by
  obtain ⟨R⟩ := h
  obtain ⟨c₀, d₀, hgrowth⟩ := R.growth_poly
  obtain ⟨c, d, hsize⟩ := hsize
  exact ⟨R.wrap hlens (((isPolyBounded_size target.idx).mul_succ_pow c d).mul_succ_pow c₀ d₀)
    fun state _ direction => (hgrowth _).trans (by gcongr; exact hsize _ direction)⟩

/-- Bounded realizability is closed under a wrapped asynchronous choice whose routed direction
index has size polynomial in the size of the outer index alone. -/
theorem wrapChoiceProd [C.HasSum] [C.IsDistributive] [C.IsPolySize]
    {left : Boundary C p} {right : Boundary C q} {target : Boundary C r}
    {s : DynSystem S p} {t : DynSystem T q} {lens : Lens (PFunctor.prod p q) r}
    (h₁ : IsBoundedRealizableBy C left s) (h₂ : IsBoundedRealizableBy C right t)
    (hlens : lens.IsChoiceAdmissible C left right target)
    (hsize : ∃ c d : ℕ, ∀ position (direction : r.B (lens.toFunA position)),
      Sum.elim (fun d₁ => HasSize.size left.idx ⟨position.1, d₁⟩)
          (fun d₂ => HasSize.size right.idx ⟨position.2, d₂⟩)
          (lens.toFunB position direction) ≤
        c * (HasSize.size target.idx ⟨lens.toFunA position, direction⟩ + 1) ^ d) :
    IsBoundedRealizableBy C target ((s.choiceProd t).wrap lens) := by
  obtain ⟨R₁⟩ := h₁
  obtain ⟨R₂⟩ := h₂
  obtain ⟨c₁, d₁, hgrowth₁⟩ := R₁.growth_poly
  obtain ⟨c₂, d₂, hgrowth₂⟩ := R₂.growth_poly
  obtain ⟨c, d, hsize⟩ := hsize
  have hbound := (isPolyBounded_size target.idx).mul_succ_pow c d
  refine ⟨R₁.choiceProd R₂ hlens ((hbound.mul_succ_pow c₁ d₁).add (hbound.mul_succ_pow c₂ d₂))
    fun state₁ state₂ _ _ direction => ?_⟩
  have hroute := hsize (s.expose state₁, t.expose state₂) direction
  rcases hd : lens.toFunB (s.expose state₁, t.expose state₂) direction with d' | d' <;>
    rw [hd] at hroute
  · exact ((hgrowth₁ _).trans (by gcongr; exact hroute)).trans (Nat.le_add_right _ _)
  · exact ((hgrowth₂ _).trans (by gcongr; exact hroute)).trans (Nat.le_add_left _ _)

end IsBoundedRealizableBy

end DynSystem

end PFunctor
