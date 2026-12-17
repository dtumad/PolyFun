/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Tactic.RealizePPT

/-!
# Dependent functions in polynomial time

`DComputableInPolyTime f input output` says that one polynomial-time machine computes a dependent
function `f : ∀ x, β x`: on the word of `x` it writes the word of `f x` under the encoding
`output x`. With `x` a security parameter, or a tuple that starts with one, the result types may be
finite types whose size grows with the parameter.

The rules treat the encoded type `X` of inputs as a context. A value `b : β x` extends the context
to `Σ x, β x` under `encSigma input enc` (`DComputableInPolyTime.sigmaMk`), the last value is read
back by `DComputableInPolyTime.snd`, and a certificate moves to another context along a
polynomial-time map (`DComputableInPolyTime.comp`). So a function of several values, each with a
type that depends on the earlier ones, is certified one value at a time.

## Main definitions

* `Turing.MultiTapeTM.DComputableInPolyTime`: one polynomial-time machine computes a dependent
  function.

## Main statements

* `Turing.MultiTapeTM.DComputableInPolyTime.comp`, `sigmaMk`, `snd`, `app`: change of context,
  extension, the last value, and application to a value.
* `Turing.MultiTapeTM.DComputableInPolyTime.prod`, `fst'`, `snd'`, `pairMk`, `pairFst`, `pairSnd`,
  `inl`, `inr`, `some`, `snoc`: pairs, dependent pairs, sums, optional values and lists in each
  result type.
* `Turing.MultiTapeTM.DComputableInPolyTime.decide_eq`: equality of two values.
* `Turing.MultiTapeTM.DComputableInPolyTime.optionMk`, `optionView`, `sumView`: the case that a
  dependent optional value or sum takes, with its payload, as an extension of the context.
* `Turing.MultiTapeTM.DComputableInPolyTime.optionElim`, `sumElim`: case analysis.
* `Turing.MultiTapeTM.DComputableInPolyTime.listView`, `find`: a dependent list as a list of
  extended contexts, and search.

## Implementation notes

This module stages results for cslib-frontier, beside
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma`.
-/

public section

namespace Turing.MultiTapeTM

variable {X Y : Type} {α β γ : X → Type} {input : X ↪ List Bool} {jnput : Y ↪ List Bool}
  {encA : ∀ x, α x ↪ List Bool} {encB : ∀ x, β x ↪ List Bool} {encC : ∀ x, γ x ↪ List Bool}

/-- One polynomial-time machine computes the dependent function `f`: on the word of `x` it writes
the word of `f x` under the encoding `output x`. -/
@[expose] def DComputableInPolyTime (f : ∀ x, β x) (input : X ↪ List Bool)
    (output : ∀ x, β x ↪ List Bool) : Prop :=
  ComputableInPolyTime (fun x => output x (f x)) input encBits

/-- A function into one type is computable in polynomial time exactly when it is as a dependent
function with a constant family of result types. -/
theorem dcomputableInPolyTime_const_iff {δ : Type} {enc : δ ↪ List Bool} {f : X → δ} :
    DComputableInPolyTime f input (fun _ => enc) ↔ ComputableInPolyTime f input enc :=
  ⟨fun h => h.of_enc_eq fun _ => rfl, fun h => h.of_enc_eq fun _ => rfl⟩

alias ⟨DComputableInPolyTime.nondep, ComputableInPolyTime.dep⟩ := dcomputableInPolyTime_const_iff

/-- Reading the results in other types, or under other encodings, with the same words. -/
theorem DComputableInPolyTime.of_enc_eq {f : ∀ x, β x} {g : ∀ x, γ x}
    (hf : DComputableInPolyTime f input encB) (h : ∀ x, encB x (f x) = encC x (g x)) :
    DComputableInPolyTime g input encC :=
  ComputableInPolyTime.of_enc_eq hf fun x => (h x).symm

namespace DComputableInPolyTime

/-! ## Contexts -/

/-- Change of context along a polynomial-time map. -/
theorem comp {f : ∀ x, β x} (hf : DComputableInPolyTime f input encB) {φ : Y → X}
    (hφ : ComputableInPolyTime φ jnput input) :
    DComputableInPolyTime (fun y => f (φ y)) jnput fun y => encB (φ y) :=
  ComputableInPolyTime.comp hf hφ

/-- A polynomial-time map into a context, with a value over it, is a polynomial-time map into the
extended context. -/
theorem sigmaMk {φ : Y → X} {b : ∀ y, β (φ y)} (hφ : ComputableInPolyTime φ jnput input)
    (hb : DComputableInPolyTime b jnput fun y => encB (φ y)) :
    ComputableInPolyTime (fun y => (⟨φ y, b y⟩ : Σ x, β x)) jnput (encSigma input encB) :=
  (hφ.prod hb).of_enc_eq fun _ => by simp

/-- The last value of an extended context. -/
protected theorem snd : DComputableInPolyTime (fun y : Σ x, β x => y.2) (encSigma input encB)
    fun y => encB y.1 :=
  (ComputableInPolyTime.snd input encBits).comp
    (ComputableInPolyTime.sigmaView input encBits (fun x => encB x) fun _ _ => rfl)

/-- A function of the context and one more value, applied to a value. -/
theorem app {f : ∀ x, β x → γ x} {b : ∀ x, β x}
    (hf : DComputableInPolyTime (fun y : Σ x, β x => f y.1 y.2) (encSigma input encB)
      fun y => encC y.1)
    (hb : DComputableInPolyTime b input encB) :
    DComputableInPolyTime (fun x => f x (b x)) input encC :=
  hf.comp (φ := fun x => (⟨x, b x⟩ : Σ x, β x)) (sigmaMk (φ := fun x => x) .id' hb)

/-! ## Result types -/

/-- A value with the same word in every context. -/
theorem const {b : ∀ x, β x} (w : List Bool) (hb : ∀ x, encB x (b x) = w) :
    DComputableInPolyTime b input encB :=
  (ComputableInPolyTime.const w : ComputableInPolyTime _ input encBits).of_enc_eq
    fun x => by simp [hb x]

theorem prod {a : ∀ x, α x} {b : ∀ x, β x} (ha : DComputableInPolyTime a input encA)
    (hb : DComputableInPolyTime b input encB) :
    DComputableInPolyTime (fun x => (a x, b x)) input fun x => encProd (encA x) (encB x) :=
  (ComputableInPolyTime.prod ha hb).of_enc_eq fun _ => by simp

/-- The words of both components of a dependent pair value. -/
theorem wordPair {p : ∀ x, α x × β x}
    (hp : DComputableInPolyTime p input fun x => encProd (encA x) (encB x)) :
    ComputableInPolyTime (fun x => (encA x (p x).1, encB x (p x).2)) input
      (encProd encBits encBits) :=
  ComputableInPolyTime.of_enc_eq hp fun _ => by simp

theorem fst' {p : ∀ x, α x × β x}
    (hp : DComputableInPolyTime p input fun x => encProd (encA x) (encB x)) :
    DComputableInPolyTime (fun x => (p x).1) input encA :=
  (ComputableInPolyTime.fst _ _).comp hp.wordPair

theorem snd' {p : ∀ x, α x × β x}
    (hp : DComputableInPolyTime p input fun x => encProd (encA x) (encB x)) :
    DComputableInPolyTime (fun x => (p x).2) input encB :=
  (ComputableInPolyTime.snd _ _).comp hp.wordPair

section Pair

variable {δ : ∀ x, α x → Type} {encD : ∀ x a, δ x a ↪ List Bool}

/-- A dependent pair value. -/
theorem pairMk {a : ∀ x, α x} {d : ∀ x, δ x (a x)} (ha : DComputableInPolyTime a input encA)
    (hd : DComputableInPolyTime d input fun x => encD x (a x)) :
    DComputableInPolyTime (fun x => (⟨a x, d x⟩ : Σ a, δ x a)) input
      fun x => encSigma (encA x) (encD x) :=
  (ComputableInPolyTime.prod ha hd).of_enc_eq fun _ => by simp

/-- The first component of a dependent pair value. -/
theorem pairFst {p : ∀ x, Σ a, δ x a}
    (hp : DComputableInPolyTime p input fun x => encSigma (encA x) (encD x)) :
    DComputableInPolyTime (fun x => (p x).1) input encA :=
  (hp.of_enc_eq (g := fun x => ((p x).1, encD x _ (p x).2))
    (encC := fun x => encProd (encA x) encBits) fun _ => by simp).fst'

/-- The second component of a dependent pair value. -/
theorem pairSnd {p : ∀ x, Σ a, δ x a}
    (hp : DComputableInPolyTime p input fun x => encSigma (encA x) (encD x)) :
    DComputableInPolyTime (fun x => (p x).2) input fun x => encD x (p x).1 :=
  (hp.of_enc_eq (g := fun x => ((p x).1, encD x _ (p x).2))
    (encC := fun x => encProd (encA x) encBits) fun _ => by simp).snd'

end Pair

/-- Equality of two values. -/
theorem decide_eq [∀ x, DecidableEq (β x)] {a b : ∀ x, β x}
    (ha : DComputableInPolyTime a input encB) (hb : DComputableInPolyTime b input encB) :
    ComputableInPolyTime (fun x => decide (a x = b x)) input encBool :=
  (ComputableInPolyTime.decide_eq' ha hb).of_enc_eq fun x => by simp

theorem inl {b : ∀ x, β x} (hb : DComputableInPolyTime b input encB) :
    DComputableInPolyTime (fun x => (.inl (b x) : β x ⊕ γ x)) input
      fun x => encSum (encB x) (encC x) :=
  ((ComputableInPolyTime.const false).bitsCons hb).of_enc_eq fun _ => by simp

theorem inr {c : ∀ x, γ x} (hc : DComputableInPolyTime c input encC) :
    DComputableInPolyTime (fun x => (.inr (c x) : β x ⊕ γ x)) input
      fun x => encSum (encB x) (encC x) :=
  ((ComputableInPolyTime.const true).bitsCons hc).of_enc_eq fun _ => by simp

theorem some {b : ∀ x, β x} (hb : DComputableInPolyTime b input encB) :
    DComputableInPolyTime (fun x => Option.some (b x)) input fun x => encSilentOption (encB x) :=
  ((ComputableInPolyTime.const true).bitsCons hb).of_enc_eq fun _ => by simp

/-- Append one element to a list. -/
theorem snoc {l : ∀ x, List (β x)} {b : ∀ x, β x}
    (hl : DComputableInPolyTime l input fun x => encList (encB x))
    (hb : DComputableInPolyTime b input encB) :
    DComputableInPolyTime (fun x => l x ++ [b x]) input fun x => encList (encB x) := by
  have hd : ComputableInPolyTime (fun x => delimit (encB x (b x))) input encBits :=
    (ComputableInPolyTime.prod hb (.const []) :
      ComputableInPolyTime _ _ (encProd encBits encBits)).of_enc_eq fun _ => by simp
  exact (ComputableInPolyTime.bitsAppend hl hd).of_enc_eq fun _ => by simp

/-! ## Case analysis -/

/-- A dependent optional value over a context reached by a polynomial-time map, as that context
extended by the payload when there is one. -/
theorem optionMk {φ : Y → X} {o : ∀ y, Option (β (φ y))}
    (hφ : ComputableInPolyTime φ jnput input)
    (ho : DComputableInPolyTime o jnput fun y => encSilentOption (encB (φ y))) :
    ComputableInPolyTime (fun y => (o y).map fun b => (⟨φ y, b⟩ : Σ x, β x)) jnput
      (encSilentOption (encSigma input encB)) := by
  refine ((ComputableInPolyTime.bitsIsEmpty.comp ho).ite (.const none)
    ((ComputableInPolyTime.optionSome _).comp (hφ.prod
      (ComputableInPolyTime.bitsTail.comp ho)))).of_enc_eq fun y => ?_
  cases h : o y <;> simp [h]

/-- A dependent optional value, as the context extended by its payload when there is one. -/
theorem optionView {o : ∀ x, Option (β x)}
    (ho : DComputableInPolyTime o input fun x => encSilentOption (encB x)) :
    ComputableInPolyTime (fun x => (o x).map fun b => (⟨x, b⟩ : Σ x, β x)) input
      (encSilentOption (encSigma input encB)) :=
  optionMk (φ := fun x => x) .id' ho

/-- A dependent sum over a context reached by a polynomial-time map, as that context extended by the
payload of the side it takes. -/
theorem sumMk {φ : Y → X} {s : ∀ y, β (φ y) ⊕ γ (φ y)} (hφ : ComputableInPolyTime φ jnput input)
    (hs : DComputableInPolyTime s jnput fun y => encSum (encB (φ y)) (encC (φ y))) :
    ComputableInPolyTime (fun y => ((s y).elim (fun b => .inl ⟨φ y, b⟩) fun c => .inr ⟨φ y, c⟩ :
      (Σ x, β x) ⊕ Σ x, γ x)) jnput (encSum (encSigma input encB) (encSigma input encC)) := by
  have hh : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool := by
    realize_ppt
  have ht : ComputableInPolyTime (fun y => encProd input encBits
      (φ y, (encSum (encB (φ y)) (encC (φ y)) (s y)).tail)) jnput encBits :=
    (hφ.prod (ComputableInPolyTime.bitsTail.comp hs)).of_enc_eq fun _ => rfl
  refine ((hh.comp hs).bitsCons ht).of_enc_eq fun y => ?_
  cases h : s y <;> simp [h]

/-- A dependent sum, as the context extended by the payload of the side it takes. -/
theorem sumView {s : ∀ x, β x ⊕ γ x}
    (hs : DComputableInPolyTime s input fun x => encSum (encB x) (encC x)) :
    ComputableInPolyTime (fun x => ((s x).elim (fun b => .inl ⟨x, b⟩) fun c => .inr ⟨x, c⟩ :
      (Σ x, β x) ⊕ Σ x, γ x)) input (encSum (encSigma input encB) (encSigma input encC)) :=
  sumMk (φ := fun x => x) .id' hs

variable {δ : X → Type} {encD : ∀ x, δ x ↪ List Bool}

/-- Case analysis on a dependent optional value. -/
theorem optionElim {o : ∀ x, Option (β x)} {n : ∀ x, δ x} {s : ∀ x, β x → δ x}
    (ho : DComputableInPolyTime o input fun x => encSilentOption (encB x))
    (hn : DComputableInPolyTime n input encD)
    (hs : DComputableInPolyTime (fun y : Σ x, β x => s y.1 y.2) (encSigma input encB)
      fun y => encD y.1) :
    DComputableInPolyTime (fun x => (o x).elim (n x) (s x)) input encD := by
  refine (ComputableInPolyTime.optionElimWithInput (body := fun (_ : X) (y : Σ x, β x) =>
    encD y.1 (s y.1 y.2)) ho.optionView hn
      (ComputableInPolyTime.comp hs (.snd input _))).of_enc_eq fun x => ?_
  dsimp only
  cases o x <;> rfl

/-- Map the payload of a dependent optional value. -/
theorem optionMap {o : ∀ x, Option (β x)} {f : ∀ x, β x → γ x}
    (ho : DComputableInPolyTime o input fun x => encSilentOption (encB x))
    (hf : DComputableInPolyTime (fun y : Σ x, β x => f y.1 y.2) (encSigma input encB)
      fun y => encC y.1) :
    DComputableInPolyTime (fun x => (o x).map (f x)) input fun x => encSilentOption (encC x) :=
  (optionElim (s := fun x b => Option.some (f x b)) ho (const [] fun _ => rfl)
    hf.some).of_enc_eq fun x => by cases o x <;> rfl

/-- Case analysis on a dependent sum. -/
theorem sumElim {t : ∀ x, β x ⊕ γ x} {l : ∀ x, β x → δ x} {r : ∀ x, γ x → δ x}
    (ht : DComputableInPolyTime t input fun x => encSum (encB x) (encC x))
    (hl : DComputableInPolyTime (fun y : Σ x, β x => l y.1 y.2) (encSigma input encB)
      fun y => encD y.1)
    (hr : DComputableInPolyTime (fun y : Σ x, γ x => r y.1 y.2) (encSigma input encC)
      fun y => encD y.1) :
    DComputableInPolyTime (fun x => (t x).elim (l x) (r x)) input encD := by
  refine ((ComputableInPolyTime.sumElim hl hr).comp ht.sumView).of_enc_eq fun x => ?_
  dsimp only [Function.comp_apply]
  cases t x <;> rfl

/-! ## Lists -/

/-- A dependent list, as the list of the contexts extended by its elements. The rules for lists of
one element type apply to it. -/
theorem listView {l : ∀ x, List (β x)}
    (hl : DComputableInPolyTime l input fun x => encList (encB x)) :
    ComputableInPolyTime (fun x => (l x).map fun b => (⟨x, b⟩ : Σ x, β x)) input
      (encList (encSigma input encB)) := by
  have hwords : ComputableInPolyTime (fun x => (l x).map (encB x)) input (encList encBits) :=
    ComputableInPolyTime.of_enc_eq hl fun x => by
      induction l x with
      | nil => rfl
      | cons b l ih => simpa using ih
  refine (ComputableInPolyTime.mapWith (f := fun p : X × List Bool => p) (encB := encProd input
    encBits) .id' .id' hwords).of_enc_eq fun x => ?_
  induction l x with
  | nil => rfl
  | cons b l ih => simpa using ih

/-- The first element of a dependent list that passes a test, which may depend on the context. -/
theorem find {l : ∀ x, List (β x)} {t : ∀ x, β x → Bool}
    (hl : DComputableInPolyTime l input fun x => encList (encB x))
    (ht : ComputableInPolyTime (fun y : Σ x, β x => t y.1 y.2) (encSigma input encB) encBool) :
    DComputableInPolyTime (fun x => (l x).find? (t x)) input fun x => encSilentOption (encB x) := by
  have h := ComputableInPolyTime.findWithInput (test := fun (_ : X) (y : Σ x, β x) => t y.1 y.2)
    hl.listView (ht.comp (.snd input _))
  refine (DComputableInPolyTime.optionMap (β := fun _ => Σ x, β x) (γ := fun _ => List Bool)
    (encC := fun _ => encBits) (f := fun _ y => encB y.1 y.2) h.dep
    (DComputableInPolyTime.snd.comp
      (DComputableInPolyTime.snd (β := fun _ : X => Σ x, β x)).nondep)).of_enc_eq fun x => ?_
  simp only [List.find?_map, Function.comp_def, Option.map_map]
  cases (l x).find? (t x) <;> simp

end DComputableInPolyTime

end Turing.MultiTapeTM
