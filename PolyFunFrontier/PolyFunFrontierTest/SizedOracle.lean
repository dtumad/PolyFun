/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.Realizability.Adequacy.OracleCodec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# One machine for all digest widths

The uniform random oracle answers a call on `(n, x)` with `n` bits (`Digest`). The answer type
depends on the call, so the oracles of all widths are one typed interface, `Uniform`. A codec
presents it to cslib-frontier's word oracle, with the width in unary and the first `n` bits of a
word reply read as the digest. At its typed boundary the interface is sized under every answer
(`isSized`, from `typedBoundary.isSized`): a reply has `n` bits, and `n` is read from the call.

Each call rule then takes its bound on the result from the interface
(`InterfaceBoundary.IsSized.exists_size_answer_le`), at every width (`hash_isPolyRealizableOn`).
Two programs are derived that way and lowered along the codec, each as one `IsOraclePPTOn`
statement over all widths:

* `node`, a two-leaf Merkle node, hashes two words at width `n` and then hashes the two digests
  together (`node_isOraclePPTOn`). Its derivation is three calls and two binds, with no bound
  stated by hand.
* `chain` hashes a word `k` times at width `n`, with `k` and `n` read from the input in unary
  (`chain_isOraclePPTOn`). It is the counted loop rule over one call. The loop invariant bounds
  the length of the current word by the length of the start word plus `n`. The reply bound of the
  interface is in the size of the whole call, which contains the current word, so it does not
  bound the loop state by itself. The invariant holds because a reply at width `n` has `n` bits
  whatever the word.

These tests fail if the call rules stop taking the reply bound of a sized interface as their
`out_le`, or if `typedBoundary.isSized` stops applying to a codec whose replies fit a polynomial
cap. They also fail if the loop rule comes to need a bound that depends on `k` or `n`.

Two checks show what the reply bound excludes. No constant bounds the answer indices of `Uniform`
(`not_exists_size_idx_le_const`): a derivation at one width can bound each answer by a constant,
but that bound has no form uniform in the width. And an interface whose call on `n` replies with
`2 ^ n` bits is not sized (`not_isSized_wide`), since its replies outgrow every polynomial in the
unary call.
-/

public section

namespace PolyFunFrontierTest.SizedOracle

open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation Turing.MultiTapeTM StepClass
open Cslib Cslib.Probability

/-! ## The uniform interface -/

/-- A call of the uniform random oracle: a digest width and a message. -/
abbrev Query : Type := ℕ × List Bool

/-- The reply to a call on `(n, x)`: `n` bits. -/
abbrev Digest (q : Query) : Type := BitString q.1

/-- The uniform random-oracle interface: draws, and calls of every width. -/
abbrev Uniform : PFunctor := probOracle Digest

/-- A call is encoded with its width in unary. -/
abbrev queryEnc : Query ↪ List Bool := encPair encUnary encBits

/-- The codec of the uniform interface on the one word operation: a call is sent as its encoding,
and a digest as its bits. -/
noncomputable def codec : OracleCodec Unit Query Digest where
  encodeQuery q := ((), queryEnc q)
  decodeQuery request := Function.partialInv queryEnc request.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, word⟩ q
    simp only [Prod.mk.injEq, true_and]
    exact queryEnc.injective.isPartialInv q word
  encodeReply q := encBitString q.1

/-- A reply is read up to the width of its call. -/
def cap (q : Query) : ℕ := q.1

/-- A word reply decodes to the digest of its first `n` bits, padded with `false`. -/
def dec (q : Query) (word : List Bool) : Digest q := BitString.ofList q.1 word

/-- The uniform interface is sized at the typed boundary under every answer: a reply to `(n, x)`
has `n` bits, and the cap `n` is read in unary from the call. -/
theorem isSized {α β : Type} (input : α ↪ List Bool) (out : β ↪ List Bool) :
    (typedBoundary codec queryEnc input out).interface.IsSized fun _ _ => True :=
  typedBoundary.isSized codec (cap := cap) queryEnc input out (ComputableInPolyTime.fst _ _)
    (fun _ _ => List.length_ofFn.le) _

/-! ## A hash call at every width -/

/-- A hash of `x` at width `n`, returned as a word. -/
def hash (n : ℕ) (x : List Bool) : ProbOracleComp Digest (List Bool) := do
  let digest ← FreeM.lift (P := Uniform) (Sum.inr (n, x))
  return List.ofFn digest

/-- The word that an answer index carries: the encoded reply to a call, and the empty word at a
draw. -/
noncomputable def digestWord (index : Uniform.Idx) : List Bool :=
  (typedIndex codec index).elim (fun _ => []) fun reply => reply.2

theorem digestWord_computable :
    ComputableInPolyTime digestWord (typedIndexEncoding codec queryEnc) encBits := by
  have hflat : ComputableInPolyTime
      (fun index : (ℕ × ℕ) ⊕ (Query × List Bool) => index.elim (fun _ => []) fun reply => reply.2)
      (typedIndexWordEncoding queryEnc) encBits := by
    polytime
  exact hflat.comp (ComputableInPolyTime.of_eq (f := typedIndex codec) fun _ => rfl)

/-- A hash at a width and a message computed in polynomial time from the input, by the call rule
on every domain. Its bound on the result is the reply bound of the interface, at every width. -/
theorem hash_isPolyRealizableOn {γ : Type} {inputEnc : γ ↪ List Bool} {width : γ → ℕ}
    {msg : γ → List Bool} (hwidth : ComputableInPolyTime width inputEnc encUnary)
    (hmsg : ComputableInPolyTime msg inputEnc encBits) {s : Set γ} :
    IsPolyRealizableOn multiTapePolyTime (typedBoundary codec queryEnc inputEnc encBits)
      (fun _ _ => True) s fun input => hash (width input) (msg input) := by
  have hquery : ComputableInPolyTime (fun input => (Sum.inr (width input, msg input) : Uniform.A))
      inputEnc (encSum encUnary queryEnc) :=
    (ComputableInPolyTime.sumInr _ _).comp (hwidth.prod hmsg)
  have hanswer : ComputableInPolyTime (fun pair : γ × Uniform.Idx => digestWord pair.2)
      (encPair inputEnc (typedIndexEncoding codec queryEnc)) encBits :=
    digestWord_computable.comp (ComputableInPolyTime.snd _ _)
  exact (isPolyRealizableOn_call hquery hanswer
    (Lens.isAdmissible_id_multiTapePolyTime _ (typedBoundary.computableInPolyTime_fst _ _ _ _))
    ((isSized inputEnc encBits).exists_size_answer_le hquery hanswer)).congr fun _ => rfl

/-! ## A Merkle node at every width -/

/-- A two-leaf Merkle node at width `n`: hash both leaves, then hash the two digests together. -/
def node (input : ℕ × List Bool × List Bool) : ProbOracleComp Digest (List Bool) := do
  let left ← hash input.1 input.2.1
  let right ← hash input.1 input.2.2
  hash input.1 (left ++ right)

/-- The input of a node: the width in unary and the two leaves. -/
abbrev nodeEnc : ℕ × List Bool × List Bool ↪ List Bool := encPair encUnary (encPair encBits encBits)

/-- The node, derived by three calls and two binds. -/
theorem node_isPolyRealizableOn :
    IsPolyRealizableOn multiTapePolyTime (typedBoundary codec queryEnc nodeEnc encBits)
      (fun _ _ => True) Set.univ node :=
  ((hash_isPolyRealizableOn (inputEnc := nodeEnc) (width := fun input => input.1)
    (msg := fun input => input.2.1) (by polytime) (by polytime)).bindWith (outRep := encBits)
    (next := fun input left => hash input.1 input.2.2 >>= fun right => hash input.1 (left ++ right))
    ((hash_isPolyRealizableOn (inputEnc := encPair encBits nodeEnc)
      (width := fun pair => pair.2.1) (msg := fun pair => pair.2.2.2) (by polytime)
      (by polytime)).bindWith (outRep := encBits)
      (next := fun pair right => hash pair.2.1 (pair.1 ++ right))
      (hash_isPolyRealizableOn (inputEnc := encPair encBits (encPair encBits nodeEnc))
        (width := fun triple => triple.2.2.1) (msg := fun triple => triple.2.1 ++ triple.1)
        (by polytime) (by polytime)))).congr fun _ => rfl

/-- The node makes no draws. -/
theorem node_callsIn (input : ℕ × List Bool × List Bool) : (node input).CallsIn fairPositions :=
  (FreeM.callsIn_liftBind_iff _ _).mpr ⟨(fun _ h => nomatch h), fun _ =>
    (FreeM.callsIn_liftBind_iff _ _).mpr ⟨(fun _ h => nomatch h), fun _ =>
      (FreeM.callsIn_liftBind_iff _ _).mpr ⟨(fun _ h => nomatch h), fun _ => trivial⟩⟩⟩

/-- The request of a call is computed in polynomial time. -/
theorem encodeQuery_computable :
    ComputableInPolyTime codec.encodeQuery queryEnc (encPair encUnit encBits) :=
  (ComputableInPolyTime.const ()).prod (ComputableInPolyTime.of_eq fun _ => rfl)

/-- The re-encoded decoded reply is computed in polynomial time: the first `n` bits of the word,
padded with `false`. -/
theorem reencode_computable :
    ComputableInPolyTime (reencode codec cap dec) (encPair queryEnc encBits) encBits := by
  have hflat : ComputableInPolyTime
      (fun x : Query × List Bool => (x.2.take x.1.1 ++ List.replicate x.1.1 false).take x.1.1)
      (encPair queryEnc encBits) encBits := by
    polytime
  exact hflat.of_enc_eq fun x => BitString.ofFn_ofList_eq_take x.1.1 (x.2.take x.1.1)

/-- **One machine for every width.** The node, lowered along the codec, is strict oracle PPT on
the width in unary and the two leaves. -/
theorem node_isOraclePPTOn :
    IsOraclePPTOn nodeEnc encBits fun input => (node input).mapLens (Lens.ofCodec codec cap dec) :=
  (node_isPolyRealizableOn.withSilent (typedBoundary.computableInPolyTime_fst _ _ _ _)
    ).isOraclePPTOn_ofCodec (operation := encUnit) encodeQuery_computable
    (ComputableInPolyTime.fst _ _) reencode_computable (fun _ _ => trivial) node_callsIn

/-! ## A hash chain of every length and width -/

/-- `k` hashes at width `n` from the word `x`, for the input `(k, n, x)`. -/
def chain (input : ℕ × ℕ × List Bool) : ProbOracleComp Digest (List Bool) :=
  Nat.iterateM input.1 (hash input.2.1) input.2.2

/-- The input of a chain: the length and the width in unary, and the start word. -/
abbrev chainEnc : ℕ × ℕ × List Bool ↪ List Bool := encPair encUnary (encPair encUnary encBits)

/-- The chain, derived by the counted loop rule over one hash. The invariant bounds the length of
the current word by the length of the start word plus the width. -/
theorem chain_isPolyRealizableWithSilentOn :
    IsPolyRealizableWithSilentOn multiTapePolyTime
      (typedBoundary codec queryEnc chainEnc encBits).withSilent (fun _ _ => True) Set.univ
      chain := by
  refine IsPolyRealizableWithSilentOn.iterateM_multiTapePolyTime
    (typedBoundary.computableInPolyTime_fst codec queryEnc chainEnc encBits)
    (step := fun input word => hash input.2.1 word) (t := Set.univ)
    ((hash_isPolyRealizableOn (inputEnc := encPair chainEnc encBits) (width := fun x => x.1.2.1)
      (msg := fun x => x.2) (by polytime) (by polytime)).withSilent
        (typedBoundary.computableInPolyTime_fst _ _ _ _)) (ComputableInPolyTime.fst _ _)
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    (fun input word _ => word.length ≤ input.2.2.length + input.2.1)
    (fun _ _ => Nat.le_add_right _ _) (fun _ _ _ _ _ _ => Set.mem_univ _) ?_
    ⟨fun input => input.2.2.length + input.2.1,
      (isPolyBounded_size (C := multiTapePolyTime) chainEnc).mono fun input => ?_,
      fun _ _ _ _ _ hword => hword⟩
  · intro input _ word _ _ _
    simp only [hash, FreeM.wpFold_bind, FreeM.wpFold_lift, FreeM.wpFold_pure]
    exact fun digest _ => List.length_ofFn.trans_le (Nat.le_add_left _ _)
  · change input.2.2.length + input.2.1 ≤ (chainEnc input).length
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits]
    simp only [Function.Embedding.refl_apply]
    omega

/-- The chain makes no draws. -/
theorem chain_callsIn (input : ℕ × ℕ × List Bool) : (chain input).CallsIn fairPositions := by
  obtain ⟨count, width, word⟩ := input
  change (Nat.iterateM count (hash width) word).CallsIn fairPositions
  induction count generalizing word with
  | zero => trivial
  | succ count ih =>
      rw [Nat.iterateM_succ_bind]
      exact (FreeM.callsIn_liftBind_iff _ _).mpr ⟨(fun _ h => nomatch h), fun _ => ih _⟩

/-- **One machine for every length and width.** The chain, lowered along the codec, is strict
oracle PPT on the length and the width in unary and the start word. -/
theorem chain_isOraclePPTOn :
    IsOraclePPTOn chainEnc encBits fun input =>
      (chain input).mapLens (Lens.ofCodec codec cap dec) :=
  chain_isPolyRealizableWithSilentOn.isOraclePPTOn_ofCodec (operation := encUnit)
    encodeQuery_computable (ComputableInPolyTime.fst _ _) reencode_computable (fun _ _ => trivial)
    chain_callsIn

/-! ## What the reply bound excludes -/

/-- No constant bounds the answer indices of the uniform interface: the reply to a call at width
`M + 1` has `M + 1` bits. -/
theorem not_exists_size_idx_le_const {α β : Type} (input : α ↪ List Bool) (out : β ↪ List Bool) :
    ¬ ∃ M : ℕ, ∀ position direction,
      HasSize.size (typedBoundary codec queryEnc input out).idx ⟨position, direction⟩ ≤ M := by
  rintro ⟨M, hM⟩
  have h := hM (Sum.inr (M + 1, [])) fun _ => false
  change (encSum (encPair encUnary encUnary) (encPair queryEnc encBits)
    (Sum.inr ((M + 1, []), encBitString (M + 1) fun _ => false))).length ≤ M at h
  simp only [length_encSum, length_encPair, Sum.elim_inr, encBits, Function.Embedding.refl_apply,
    encBitString_apply, List.length_ofFn] at h
  omega

/-- A polynomial is eventually below a power of two. -/
private theorem exists_mul_pow_lt_two_pow (c d : ℕ) : ∃ n : ℕ, c * (n + 2) ^ d < 2 ^ n := by
  have hpos : (0 : ℝ) < 1 / (2 ^ d * (c + 1)) := by positivity
  obtain ⟨n, hlim, hn⟩ := ((tendsto_pow_const_div_const_pow_of_one_lt d one_lt_two).eventually
    (gt_mem_nhds hpos)).and (Filter.eventually_ge_atTop 2) |>.exists
  refine ⟨n, ?_⟩
  have hreal : (n : ℝ) ^ d * (2 ^ d * (c + 1)) < 2 ^ n := by
    rw [lt_div_iff₀ (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hlim
    linarith
  have hnat : n ^ d * (2 ^ d * (c + 1)) < 2 ^ n := by exact_mod_cast hreal
  calc c * (n + 2) ^ d ≤ (c + 1) * (2 * n) ^ d :=
        Nat.mul_le_mul (Nat.le_succ c) (Nat.pow_le_pow_left (by omega) d)
    _ = n ^ d * (2 ^ d * (c + 1)) := by ring
    _ < 2 ^ n := hnat

/-- Replies of `2 ^ n` bits to a call on `n`. -/
abbrev Wide (n : ℕ) : Type := BitString (2 ^ n)

/-- The codec of `Wide`, with the call in unary. -/
noncomputable def wideCodec : OracleCodec Unit ℕ Wide where
  encodeQuery n := ((), encUnary n)
  decodeQuery request := Function.partialInv encUnary request.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, word⟩ n
    simp only [Prod.mk.injEq, true_and]
    exact encUnary.injective.isPartialInv n word
  encodeReply n := encBitString (2 ^ n)

/-- An interface whose call on `n`, in unary, replies with `2 ^ n` bits is not sized: the reply
outgrows every polynomial in the call. -/
theorem not_isSized_wide {α β : Type} (input : α ↪ List Bool) (out : β ↪ List Bool) :
    ¬ (typedBoundary wideCodec encUnary input out).interface.IsSized fun _ _ => True := by
  rintro ⟨bound, ⟨c, d, hpoly⟩, hle⟩
  obtain ⟨n, hn⟩ := exists_mul_pow_lt_two_pow c d
  have hidx := hle (Sum.inr n) (fun _ => false) trivial
  have hbound := hpoly (Sum.inr n)
  change (encSum (encPair encUnary encUnary) (encPair encUnary encBits)
    (Sum.inr (n, encBitString (2 ^ n) fun _ => false))).length ≤ bound (Sum.inr n) at hidx
  change bound (Sum.inr n) ≤ c * ((encSum encUnary encUnary (Sum.inr n)).length + 1) ^ d at hbound
  simp only [length_encSum, length_encPair, Sum.elim_inr, encBits, Function.Embedding.refl_apply,
    encBitString_apply, List.length_ofFn, encUnary_apply, List.length_replicate] at hidx hbound
  have hle' := hidx.trans hbound
  rw [show n + 1 + 1 = n + 2 by omega] at hle'
  omega

end PolyFunFrontierTest.SizedOracle
