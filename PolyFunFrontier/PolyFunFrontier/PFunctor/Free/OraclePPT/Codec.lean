/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Oracle.Codec

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import PolyFunFrontier.PFunctor.Free.OraclePPT
public import PolyFunFrontier.ToCslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Dependent
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform codecs for strict oracle PPT

A typed program over the interface of draws and typed calls `probOracle spec` is written on words
by a cslib-frontier codec with a reply decoder that reads boundedly many bits (`BoundedCodec`). Its
lens is `PFunctor.Lens.ofCodec` (`BoundedCodec.wordLens`).

A strict PPT family of programs needs one machine that serves the codecs of all its members.
`BoundedCodec.IsUniform` says that one polynomial-time machine writes queries as requests, reads the
query of a request, computes how many bits of a reply to read, and decodes a reply. The rule for one
call is `IsOraclePPTAlong.call`.

The constructions below cover the interfaces that security games use. `BoundedCodec.ofWord` sends a
query as its own word. `BoundedCodec.ofDecoders` is the case where decoders read the queries and
replies (`Turing.MultiTapeTM.DDecoder`). Their types may depend on the input, as pairs and optional
values of bit strings do. `BoundedCodec.bitStrings n w` is the interface of `n`-bit queries
and `w`-bit replies, uniform when both lengths are computed in unary from the input.
`BoundedCodec.sum` puts two interfaces on disjoint channels, so a program may call several oracles,
each with its own type of reply.

## Main definitions

* `PFunctor.BoundedCodec`: a codec with a reply decoder that reads boundedly many bits.
* `PFunctor.BoundedCodec.IsUniform`: one machine serves a family of codecs.
* `PFunctor.BoundedCodec.ofWord`, `ofDecoders`, `bitStrings`, `sum`: codecs for word queries, from
  decoders, for bit strings, and for two interfaces at once.

## Main statements

* `PFunctor.IsOraclePPTAlong.call`: one typed call is strict oracle PPT.
* `PFunctor.BoundedCodec.IsUniform.comp`: uniformity moves along a polynomial-time map of inputs.
* `PFunctor.BoundedCodec.isUniform_ofWord`, `isUniform_ofDecoders`, `isUniform_bitStrings`,
  `IsUniform.sum`: the constructions are uniform.
-/

public section

open Cslib Cslib.Probability Turing.MultiTapeTM

namespace PFunctor

/-- A codec with a reply decoder that reads the first `cap q` bits of a reply to `q`, enough for
every encoded reply. -/
structure BoundedCodec (Op Q : Type) (spec : Q → Type) extends OracleCodec Op Q spec where
  /-- The number of bits read from a reply. -/
  cap : Q → ℕ
  /-- The reply that a word carries. -/
  decodeReply : (q : Q) → List Bool → spec q
  /-- Decoding inverts encoding. -/
  decodeReply_encodeReply (q : Q) (r : spec q) : decodeReply q (encodeReply q r) = r
  /-- Every encoded reply is read in full. -/
  length_encodeReply_le (q : Q) (r : spec q) : (encodeReply q r).length ≤ cap q

namespace BoundedCodec

/-- The interface of draws and typed calls, written on words by a codec: the lens is
`PFunctor.Lens.ofCodec`, and a draw is a draw. -/
@[expose] def wordLens {Op Q : Type} {spec : Q → Type} (c : BoundedCodec Op Q spec) :
    WordLens Op (probOracle spec) where
  toLens := Lens.ofCodec c.toOracleCodec c.cap c.decodeReply
  draw n := FreeM.lift (P := probOracle spec) (Sum.inl n)
  mapLens_draw _ := rfl

/-- The decoder reads back the part of an encoded reply that is kept. -/
@[simp] theorem decodeReply_take {Op Q : Type} {spec : Q → Type} (c : BoundedCodec Op Q spec)
    (q : Q) (r : spec q) : c.decodeReply q ((c.encodeReply q r).take (c.cap q)) = r := by
  rw [List.take_of_length_le (c.length_encodeReply_le q r), c.decodeReply_encodeReply]

variable {X Y Op : Type} {Q : X → Type} {R : ∀ x, Q x → Type} {input : X ↪ List Bool}
  {jnput : Y ↪ List Bool} {operation : Op ↪ List Bool} {encQ : ∀ x, Q x ↪ List Bool}

/-- One polynomial-time machine serves a family of codecs: it writes a query as its request, reads
the query of a request, computes the number of bits to read from a reply, and decodes a reply. -/
structure IsUniform (input : X ↪ List Bool) (operation : Op ↪ List Bool)
    (c : ∀ x, BoundedCodec Op (Q x) (R x)) (encQ : ∀ x, Q x ↪ List Bool) : Prop where
  /-- Writing a query as its request. -/
  encodeQuery : ComputableInPolyTime (fun y : Σ x, Q x => (c y.1).encodeQuery y.2)
    (encSigma input encQ) (encProd operation encBits)
  /-- Reading the query of a request, if it carries one. -/
  decodeQuery : DComputableInPolyTime
    (fun z : X × (Op × List Bool) => (c z.1).decodeQuery z.2)
    (encProd input (encProd operation encBits)) fun z => encSilentOption (encQ z.1)
  /-- The number of bits to read from a reply. -/
  cap : ComputableInPolyTime (fun y : Σ x, Q x => (c y.1).cap y.2) (encSigma input encQ) encUnary
  /-- Decoding a reply. -/
  decodeReply : DComputableInPolyTime
    (fun z : (Σ x, Q x) × List Bool => (c z.1.1).decodeReply z.1.2 z.2)
    (encProd (encSigma input encQ) encBits) fun z => (c z.1.1).encodeReply z.1.2

namespace IsUniform

variable {c : ∀ x, BoundedCodec Op (Q x) (R x)}

/-- Change of context along a polynomial-time map. -/
theorem comp (hc : IsUniform input operation c encQ) {φ : Y → X}
    (hφ : ComputableInPolyTime φ jnput input) :
    IsUniform jnput operation (fun y => c (φ y)) fun y => encQ (φ y) := by
  have hmap : ComputableInPolyTime (fun y : Σ y, Q (φ y) => (⟨φ y.1, y.2⟩ : Σ x, Q x))
      (encSigma jnput fun y => encQ (φ y)) (encSigma input encQ) :=
    DComputableInPolyTime.sigmaMk (hφ.comp (.sigmaFst _ _)) .snd
  exact {
    encodeQuery := hc.encodeQuery.comp hmap
    decodeQuery := hc.decodeQuery.comp
      (φ := fun z : Y × (Op × List Bool) => (φ z.1, z.2))
      ((hφ.comp (.fst _ _)).prod (.snd _ _))
    cap := hc.cap.comp hmap
    decodeReply := hc.decodeReply.comp
      (φ := fun z : (Σ y, Q (φ y)) × List Bool => ((⟨φ z.1.1, z.1.2⟩ : Σ x, Q x), z.2))
      ((hmap.comp (.fst _ _)).prod (.snd _ _)) }

end IsUniform

/-! ## Queries sent as words -/

/-- The codec of one channel on which the request of a query is the word of the query. -/
@[expose] def ofWord {Q : Type} {spec : Q → Type} (encQ : Q ↪ List Bool)
    (decodeQuery : List Bool → Option Q)
    (decodeQuery_eq_some_iff : ∀ w q, decodeQuery w = some q ↔ encQ q = w)
    (encodeReply : (q : Q) → spec q ↪ List Bool) (cap : Q → ℕ)
    (decodeReply : (q : Q) → List Bool → spec q)
    (decodeReply_encodeReply : ∀ q r, decodeReply q (encodeReply q r) = r)
    (length_encodeReply_le : ∀ q r, (encodeReply q r).length ≤ cap q) :
    BoundedCodec Unit Q spec where
  encodeQuery q := ((), encQ q)
  decodeQuery request := decodeQuery request.2
  decodeQuery_eq_some_iff request q := by
    rw [decodeQuery_eq_some_iff, Prod.ext_iff]
    simp
  encodeReply := encodeReply
  cap := cap
  decodeReply := decodeReply
  decodeReply_encodeReply := decodeReply_encodeReply
  length_encodeReply_le := length_encodeReply_le

/-- Codecs on one channel whose requests are the words of the queries are uniform when testing
that a word is the word of a query, the number of bits to read, and decoding a reply run in
polynomial time. -/
theorem isUniform_ofWord {c : ∀ x, BoundedCodec Unit (Q x) (R x)}
    (hencode : ∀ x q, (c x).encodeQuery q = ((), encQ x q))
    (hvalid : ComputableInPolyTime
      (fun z : X × List Bool => ((c z.1).decodeQuery ((), z.2)).isSome)
      (encProd input encBits) encBool)
    (hcap : ComputableInPolyTime (fun y : Σ x, Q x => (c y.1).cap y.2) (encSigma input encQ)
      encUnary)
    (hdecode : DComputableInPolyTime
      (fun z : (Σ x, Q x) × List Bool => (c z.1.1).decodeReply z.1.2 z.2)
      (encProd (encSigma input encQ) encBits) fun z => (c z.1.1).encodeReply z.1.2) :
    IsUniform input encUnit c encQ where
  encodeQuery := ((ComputableInPolyTime.const () : ComputableInPolyTime _ _ encUnit).prod
    (DComputableInPolyTime.snd (input := input) (encB := encQ))).of_enc_eq
      fun y => by simp [hencode]
  decodeQuery := by
    have hz : ComputableInPolyTime (fun z : X × (Unit × List Bool) => (z.1, z.2.2))
        (encProd input (encProd encUnit encBits)) (encProd input encBits) :=
      (ComputableInPolyTime.fst _ _).prod ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
    refine ((hvalid.comp hz).ite ((ComputableInPolyTime.optionSome encBits).comp
      ((ComputableInPolyTime.snd _ _).comp hz)) (.const none)).of_enc_eq fun z => ?_
    obtain ⟨x, ⟨⟨⟩, w⟩⟩ := z
    cases h : (c x).decodeQuery ((), w) with
    | none => simp [h]
    | some q =>
      have hw := (c x).decodeQuery_eq_some_iff _ _ |>.mp h
      rw [hencode, Prod.mk.injEq] at hw
      simp [h, hw.2]
  cap := hcap
  decodeReply := hdecode

/-! ## Codecs from decoders -/

/-- The codecs on one channel that write queries and replies in given encodings and read them by
given decoders. A request whose word is not the word of a query carries none. -/
@[expose] def ofDecoders {R : X → Type} {encR : ∀ x, R x ↪ List Bool} (D : DDecoder input encQ)
    (D' : DDecoder input encR) (cap : X → ℕ) (hcap : ∀ x r, (encR x r).length ≤ cap x) (x : X) :
    BoundedCodec Unit (Q x) fun _ => R x :=
  ofWord (encQ x) (fun w => if encQ x (D.decode x w) = w then some (D.decode x w) else none)
    (fun w q => by
      split_ifs with h
      · simp only [Option.some.injEq]
        exact ⟨fun hq => hq ▸ h, fun hq => hq ▸ D.decode_enc x q⟩
      · simp only [false_iff]
        rintro rfl
        exact h (by rw [D.decode_enc]))
    (fun _ => encR x) (fun _ => cap x) (fun _ => D'.decode x) (fun _ => D'.decode_enc x)
    fun _ => hcap x

/-- Codecs from decoders are uniform when the bound on the length of a reply is computed in unary
from the input in polynomial time. -/
theorem isUniform_ofDecoders {R : X → Type} {encR : ∀ x, R x ↪ List Bool}
    (D : DDecoder input encQ) (D' : DDecoder input encR) {cap : X → ℕ}
    (hcap : ∀ x r, (encR x r).length ≤ cap x) (hunary : ComputableInPolyTime cap input encUnary) :
    IsUniform input encUnit (ofDecoders D D' cap hcap) encQ := by
  refine isUniform_ofWord (fun _ _ => rfl) ?_ (hunary.comp (.sigmaFst _ _))
    (D'.computable.comp (φ := fun z : (Σ x, Q x) × List Bool => (z.1.1, z.2))
      (((ComputableInPolyTime.sigmaFst _ _).comp (.fst _ _)).prod (.snd _ _)))
  have hword : ComputableInPolyTime (fun z : X × List Bool => encQ z.1 (D.decode z.1 z.2))
    (encProd input encBits) encBits := D.computable
  refine (hword.decide_eq' (.snd _ _)).of_enc_eq fun z => congrArg encBool ?_
  by_cases h : encQ z.1 (D.decode z.1 z.2) = z.2 <;> simp [ofDecoders, ofWord, h]

/-! ## Bit strings -/

/-- `n`-bit queries with `w`-bit replies, on one channel. A reply word is read up to `w` bits, and
padded with zeros when it is shorter. -/
@[expose] def bitStrings (n w : ℕ) : BoundedCodec Unit (BitString n) fun _ => BitString w where
  toOracleCodec := OracleCodec.bitStrings n w
  cap _ := w
  decodeReply _ := BitString.ofList w
  decodeReply_encodeReply _ r := BitString.ofList_ofFn r
  length_encodeReply_le _ r := by simp [OracleCodec.bitStrings]

/-- The codecs of `n x`-bit queries and `w x`-bit replies are uniform when both lengths are computed
in unary from the input in polynomial time. -/
theorem isUniform_bitStrings {n w : X → ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary) :
    IsUniform input encUnit (fun x => bitStrings (n x) (w x)) fun x => encBitString (n x) := by
  refine isUniform_ofWord (fun _ _ => rfl) ?_ (hw.comp (.sigmaFst _ _))
    (dcomputableInPolyTime_ofList
      ((hw.comp (.sigmaFst _ _)).comp (.fst (encSigma input fun x => encBitString (n x)) encBits))
      (.snd _ _))
  have h : ComputableInPolyTime (fun z : ℕ × List Bool => decide (z.2.length = z.1))
      (encProd encUnary encBits) encBool := by realize_ppt
  refine (h.comp ((hn.comp (.fst input encBits)).prod (.snd _ _))).of_enc_eq fun z => ?_
  by_cases hz : z.2.length = n z.1 <;> simp [bitStrings, OracleCodec.bitStrings, hz]

/-! ## Two interfaces at once -/

/-- Two codecs on disjoint channels, for programs that call both interfaces. -/
@[expose] def sum {Op Op' Q Q' : Type} {spec : Q → Type} {spec' : Q' → Type}
    (c : BoundedCodec Op Q spec) (c' : BoundedCodec Op' Q' spec') :
    BoundedCodec (Op ⊕ Op') (Q ⊕ Q') (spec ⊕ₒ spec') where
  toOracleCodec := c.toOracleCodec.sum c'.toOracleCodec
  cap := Sum.elim c.cap c'.cap
  decodeReply
    | .inl q => c.decodeReply q
    | .inr q => c'.decodeReply q
  decodeReply_encodeReply
    | .inl q => c.decodeReply_encodeReply q
    | .inr q => c'.decodeReply_encodeReply q
  length_encodeReply_le
    | .inl q => c.length_encodeReply_le q
    | .inr q => c'.length_encodeReply_le q

/-- A query to one of two interfaces, as a query of the one it goes to. -/
private theorem sumSplit {Q' : X → Type} {encQ' : ∀ x, Q' x ↪ List Bool} :
    ComputableInPolyTime (fun y : Σ x, Q x ⊕ Q' x =>
        (y.2.elim (fun q => .inl ⟨y.1, q⟩) fun q => .inr ⟨y.1, q⟩ : (Σ x, Q x) ⊕ Σ x, Q' x))
      (encSigma input fun x => encSum (encQ x) (encQ' x))
      (encSum (encSigma input encQ) (encSigma input encQ')) :=
  DComputableInPolyTime.sumMk (.sigmaFst _ _) .snd

/-- The sum of two uniform families of codecs is uniform. -/
theorem IsUniform.sum {Op' : Type} {Q' : X → Type} {R' : ∀ x, Q' x → Type}
    {operation' : Op' ↪ List Bool} {encQ' : ∀ x, Q' x ↪ List Bool}
    {c : ∀ x, BoundedCodec Op (Q x) (R x)} {c' : ∀ x, BoundedCodec Op' (Q' x) (R' x)}
    (hc : IsUniform input operation c encQ) (hc' : IsUniform input operation' c' encQ') :
    IsUniform input (encSum operation operation') (fun x => (c x).sum (c' x))
      fun x => encSum (encQ x) (encQ' x) where
  encodeQuery := by
    refine ((ComputableInPolyTime.sumElim
      (((ComputableInPolyTime.sumInl operation operation').comp
        ((ComputableInPolyTime.fst _ _).comp hc.encodeQuery)).prod
          ((ComputableInPolyTime.snd _ _).comp hc.encodeQuery))
      (((ComputableInPolyTime.sumInr operation operation').comp
        ((ComputableInPolyTime.fst _ _).comp hc'.encodeQuery)).prod
          ((ComputableInPolyTime.snd _ _).comp hc'.encodeQuery))).comp sumSplit).of_enc_eq
            fun y => ?_
    obtain ⟨x, _ | _⟩ := y <;> rfl
  decodeQuery := by
    let Z := X × ((Op ⊕ Op') × List Bool)
    let encZ := encProd input (encProd (encSum operation operation') encBits)
    have hchannel : ComputableInPolyTime (fun z : Z => z.2.1) encZ (encSum operation operation') :=
      (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    have hword : ComputableInPolyTime (fun z : Z => z.2.2) encZ encBits :=
      (ComputableInPolyTime.snd _ _).comp (.snd _ _)
    have hleft : ComputableInPolyTime (fun p : Z × Op =>
        encSilentOption (encSum (encQ p.1.1) (encQ' p.1.1))
          (((c p.1.1).decodeQuery (p.2, p.1.2.2)).map fun q => Sum.inl q))
        (encProd encZ operation) encBits :=
      DComputableInPolyTime.optionMap (β := fun p : Z × Op => Q p.1.1)
        (γ := fun p => Q p.1.1 ⊕ Q' p.1.1) (encB := fun p => encQ p.1.1)
        (encC := fun p => encSum (encQ p.1.1) (encQ' p.1.1))
        (o := fun p => (c p.1.1).decodeQuery (p.2, p.1.2.2)) (f := fun _ q => Sum.inl q)
        (hc.decodeQuery.comp (φ := fun p : Z × Op => (p.1.1, (p.2, p.1.2.2)))
          (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod
            ((ComputableInPolyTime.snd _ _).prod (hword.comp (.fst _ _)))))
        (DComputableInPolyTime.snd.inl)
    have hright : ComputableInPolyTime (fun p : Z × Op' =>
        encSilentOption (encSum (encQ p.1.1) (encQ' p.1.1))
          (((c' p.1.1).decodeQuery (p.2, p.1.2.2)).map fun q => Sum.inr q))
        (encProd encZ operation') encBits :=
      DComputableInPolyTime.optionMap (β := fun p : Z × Op' => Q' p.1.1)
        (γ := fun p => Q p.1.1 ⊕ Q' p.1.1) (encB := fun p => encQ' p.1.1)
        (encC := fun p => encSum (encQ p.1.1) (encQ' p.1.1))
        (o := fun p => (c' p.1.1).decodeQuery (p.2, p.1.2.2)) (f := fun _ q => Sum.inr q)
        (hc'.decodeQuery.comp (φ := fun p : Z × Op' => (p.1.1, (p.2, p.1.2.2)))
          (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod
            ((ComputableInPolyTime.snd _ _).prod (hword.comp (.fst _ _)))))
        (DComputableInPolyTime.snd.inr)
    refine (ComputableInPolyTime.sumElimWithInput hchannel
      (left := fun z op => encSilentOption (encSum (encQ z.1) (encQ' z.1))
        (((c z.1).decodeQuery (op, z.2.2)).map fun q => Sum.inl q))
      (right := fun z op => encSilentOption (encSum (encQ z.1) (encQ' z.1))
        (((c' z.1).decodeQuery (op, z.2.2)).map fun q => Sum.inr q))
      hleft hright).of_enc_eq fun z => ?_
    obtain ⟨x, ⟨_ | _, w⟩⟩ := z <;> rfl
  cap := by
    refine ((ComputableInPolyTime.sumElim hc.cap hc'.cap).comp sumSplit).of_enc_eq fun y => ?_
    obtain ⟨x, _ | _⟩ := y <;> rfl
  decodeReply := by
    let Z := (Σ x, Q x ⊕ Q' x) × List Bool
    let encZ := encProd (encSigma input fun x => encSum (encQ x) (encQ' x)) encBits
    have hleft : ComputableInPolyTime (fun p : Z × (Σ x, Q x) => (c p.2.1).encodeReply p.2.2
        ((c p.2.1).decodeReply p.2.2 p.1.2)) (encProd encZ (encSigma input encQ)) encBits :=
      hc.decodeReply.comp (φ := fun p : Z × (Σ x, Q x) => (p.2, p.1.2))
        ((ComputableInPolyTime.snd _ _).prod ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))
    have hright : ComputableInPolyTime (fun p : Z × (Σ x, Q' x) => (c' p.2.1).encodeReply p.2.2
        ((c' p.2.1).decodeReply p.2.2 p.1.2)) (encProd encZ (encSigma input encQ')) encBits :=
      hc'.decodeReply.comp (φ := fun p : Z × (Σ x, Q' x) => (p.2, p.1.2))
        ((ComputableInPolyTime.snd _ _).prod ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))
    refine (ComputableInPolyTime.sumElimWithInput
      (left := fun z y => (c y.1).encodeReply y.2 ((c y.1).decodeReply y.2 z.2))
      (right := fun z y => (c' y.1).encodeReply y.2 ((c' y.1).decodeReply y.2 z.2))
      (sumSplit.comp (.fst _ encBits)) hleft hright).of_enc_eq fun z => ?_
    obtain ⟨⟨x, _ | _⟩, w⟩ := z <;> rfl

end BoundedCodec

/-- One typed call, with a query computed from the input in polynomial time. -/
theorem IsOraclePPTAlong.call {X Op : Type} [DecidableEq Op] [Finite Op] {Q : X → Type}
    {R : ∀ x, Q x → Type} {input : X ↪ List Bool} {operation : Op ↪ List Bool}
    {encQ : ∀ x, Q x ↪ List Bool} {c : ∀ x, BoundedCodec Op (Q x) (R x)}
    (hc : BoundedCodec.IsUniform input operation c encQ) {q : ∀ x, Q x}
    (hq : DComputableInPolyTime q input encQ) :
    IsOraclePPTAlong (fun x => (c x).wordLens) input (fun x => (c x).encodeReply (q x)) fun x =>
      FreeM.lift (P := probOracle (R x)) (Sum.inr (q x)) := by
  have hx : ComputableInPolyTime (fun x => (⟨x, q x⟩ : Σ x, Q x)) input (encSigma input encQ) :=
    DComputableInPolyTime.sigmaMk (φ := fun x => x) .id' hq
  have hrequest := hc.encodeQuery.comp hx
  have h := (IsOraclePPTOn.query_take_with (Operation := Op)
    ((ComputableInPolyTime.fst _ _).comp hrequest)
    ((ComputableInPolyTime.snd _ _).comp hrequest) (hc.cap.comp hx)).map_with
      (f := fun x w => (c x).encodeReply (q x) ((c x).decodeReply (q x) w)) (output := encBits)
      (hc.decodeReply.comp (φ := fun z : X × List Bool => ((⟨z.1, q z.1⟩ : Σ x, Q x), z.2))
        ((hx.comp (.fst _ _)).prod (.snd _ _)))
  exact h.congr fun _ _ _ _ => rfl

end PFunctor
