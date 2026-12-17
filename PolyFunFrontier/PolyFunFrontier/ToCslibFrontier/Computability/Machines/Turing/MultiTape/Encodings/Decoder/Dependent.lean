/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Foundations.Data.BitString.List
public import PolyFunFrontier.ToCslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Dependent
import CslibFrontier.Tactic.RealizePPT

/-!
# Decoders for types that depend on the input

cslib-frontier's `Turing.MultiTapeTM.Decoder enc` reads a value of one type from any word in
polynomial time. `Turing.MultiTapeTM.DDecoder input enc` does so for a family of types: one machine
reads a value of `β x` from the word of `x` and any word. A security game at parameter `n` sends
pairs, options and strings whose lengths depend on `n`, and the combinators below give a decoder for
each from decoders for its parts.

## Main definitions

* `Turing.MultiTapeTM.DDecoder`: a family of total decoders that run on one machine.
* `Turing.MultiTapeTM.DDecoder.ofDecoder`, `bitString`, `prod`, `option`: decoders for a constant
  type, for bit strings of a computed length, for pairs and for optional values.
-/

public section

open Cslib (BitString)

namespace Turing.MultiTapeTM

/-- Reading `w` bits of a word as a bit string, with `w` computed in unary from the input. -/
theorem dcomputableInPolyTime_ofList {X : Type} {input : X ↪ List Bool} {w : X → ℕ}
    {word : X → List Bool} (hw : ComputableInPolyTime w input encUnary)
    (hword : ComputableInPolyTime word input encBits) :
    DComputableInPolyTime (fun x => BitString.ofList (w x) (word x)) input
      fun x => encBitString (w x) :=
  ((hword.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp hw)).bitsTakeWithInput
    hw).of_enc_eq fun x => congrArg encBits (BitString.ofFn_ofList_eq_take (w x) (word x))

/-- A family of total decoders that one polynomial-time machine runs on every word. -/
structure DDecoder {X : Type} {β : X → Type} (input : X ↪ List Bool)
    (enc : ∀ x, β x ↪ List Bool) where
  /-- The value read from a word. -/
  decode : ∀ x, List Bool → β x
  /-- Decoding inverts the encoding. -/
  decode_enc (x : X) (b : β x) : decode x (enc x b) = b
  /-- One machine decodes for every input. -/
  computable : DComputableInPolyTime (fun z : X × List Bool => decode z.1 z.2)
    (encProd input encBits) fun z => enc z.1

namespace DDecoder

variable {X : Type} {β γ : X → Type} {input : X ↪ List Bool} {encB : ∀ x, β x ↪ List Bool}
  {encC : ∀ x, γ x ↪ List Bool}

/-- A decoder for one type, at every input. -/
@[expose] def ofDecoder {δ : Type} {enc : δ ↪ List Bool} (D : Decoder enc) :
    DDecoder input fun _ => enc where
  decode _ := D.decode
  decode_enc _ := D.decode_enc
  computable := (D.computableInPolyTime.comp (.snd _ _)).dep

/-- Bit strings of a length computed from the input in unary. A word is cut or padded with zeros to
that length. -/
@[expose] def bitString {n : X → ℕ} (hn : ComputableInPolyTime n input encUnary) :
    DDecoder input fun x => encBitString (n x) where
  decode x := BitString.ofList (n x)
  decode_enc _ := BitString.ofList_ofFn
  computable := dcomputableInPolyTime_ofList (hn.comp (.fst _ _)) (.snd _ _)

/-- Pairs, read from the two words that a word frames. -/
@[expose] def prod (D : DDecoder input encB) (D' : DDecoder input encC) :
    DDecoder input fun x => encProd (encB x) (encC x) where
  decode x w := ((Decoder.bits.pair .bits).decode w).map (D.decode x) (D'.decode x)
  decode_enc x b := by
    rw [show encProd (encB x) (encC x) b = encProd encBits encBits (encB x b.1, encC x b.2) from
      rfl, Decoder.decode_enc]
    exact Prod.ext (D.decode_enc x b.1) (D'.decode_enc x b.2)
  computable := by
    have hw : ComputableInPolyTime
        (fun z : X × List Bool => (Decoder.bits.pair .bits).decode z.2) (encProd input encBits)
        (encProd encBits encBits) := (Decoder.computableInPolyTime _).comp (.snd _ _)
    exact (D.computable.comp (φ := fun z : X × List Bool =>
      (z.1, ((Decoder.bits.pair .bits).decode z.2).1))
        ((ComputableInPolyTime.fst _ _).prod ((ComputableInPolyTime.fst _ _).comp hw))).prod
          (D'.computable.comp (φ := fun z : X × List Bool =>
            (z.1, ((Decoder.bits.pair .bits).decode z.2).2))
              ((ComputableInPolyTime.fst _ _).prod ((ComputableInPolyTime.snd _ _).comp hw)))

/-- Optional values: the empty word is `none`. -/
@[expose] def option (D : DDecoder input encB) :
    DDecoder input fun x => encSilentOption (encB x) where
  decode x w := (Decoder.bits.option.decode w).map (D.decode x)
  decode_enc x b := by
    rw [show encSilentOption (encB x) b = encSilentOption encBits (b.map (encB x)) by
      cases b <;> rfl, Decoder.decode_enc]
    cases b <;> simp [D.decode_enc]
  computable := by
    have hw : ComputableInPolyTime (fun z : X × List Bool => Decoder.bits.option.decode z.2)
        (encProd input encBits) (encSilentOption encBits) :=
      (Decoder.computableInPolyTime _).comp (.snd _ _)
    exact DComputableInPolyTime.optionMap (encB := fun _ => encBits)
      (f := fun (z : X × List Bool) w => D.decode z.1 w) hw.dep
        (D.computable.comp (φ := fun y : Σ _ : X × List Bool, List Bool => (y.1.1, y.2))
          (((ComputableInPolyTime.fst _ _).comp (.sigmaFst _ _)).prod
            (DComputableInPolyTime.snd (encB := fun _ => encBits)).nondep))

end DDecoder

end Turing.MultiTapeTM
