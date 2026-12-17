/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.PFunctor.Handler.Stateful.OraclePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict oracle PPT for a program and a package indexed by a parameter

At the parameter `n` the interface `Block n` has draws and one typed call from `n`-bit strings to
`n`-bit strings. `twice n` calls it on the zero string and then on the reply. The package
`logging n` answers each call by the same call of the imported interface, and appends the query to a
list.

`twice_isOraclePPT` certifies the family of programs with the rules for calls and sequencing.
`logged_isOraclePPT` runs it against the package, with `IsOraclePPTAlong.run_stateful`: every
hypothesis is met, with `n` written in unary, and the list grows at each call by the framed word of
the query. No hypothesis is left open, so the theorem is not vacuous for types that grow with the
parameter. `both_isUniform` puts two interfaces with replies of different lengths on one program,
and `challenge_isUniform` reads pairs and an optional pair of growing lengths.

The example fails if the rules come to need types that do not depend on the parameter, if the
closure theorem needs a bound on the replies of the imported interface, or if a package can no
longer keep a state whose encoding grows at every call.
-/

public section

namespace PolyFunFrontierTest.OraclePPT

open PFunctor PFunctor.IsOraclePPTAlong PFunctor.BoundedCodec Turing.MultiTapeTM
open Cslib Cslib.Probability

/-- Draws, and one call from `n`-bit strings to `n`-bit strings. -/
abbrev Block (n : ℕ) : PFunctor := probOracle fun _ : BitString n => BitString n

/-- The call of `Block n`. -/
abbrev call {n : ℕ} (q : BitString n) : FreeM (Block n) (BitString n) :=
  FreeM.lift (P := Block n) (Sum.inr q)

/-- Call the interface on the zero string, then on the reply. -/
@[expose] def twice (n : ℕ) : FreeM (Block n) (BitString n) :=
  call (BitString.ofList n []) >>= call

/-- Answer a call by the same call of the imported interface, and log the query. -/
@[expose] def logging (n : ℕ) (q : BitString n) :
    StateT (List (BitString n)) (FreeM (Block n)) (BitString n) := fun log =>
  (fun r => (r, log ++ [q])) <$> call q

/-- One machine serves the codecs of `Block n` for every `n`, written in unary. -/
theorem block_isUniform :
    IsUniform encUnary encUnit (fun n => bitStrings n n) encBitString :=
  isUniform_bitStrings .id' .id'

theorem twice_isOraclePPT :
    IsOraclePPTAlong (fun n => (bitStrings n n).wordLens) encUnary encBitString twice :=
  (IsOraclePPTAlong.call block_isUniform
    (dcomputableInPolyTime_ofList .id' (.const []))).bind
      (IsOraclePPTAlong.call (block_isUniform.comp (.sigmaFst _ _)) .snd)

theorem logged_isOraclePPT :
    IsOraclePPTAlong (fun n => (bitStrings n n).wordLens) encUnary
      (fun n => encProd (encBitString n) (encList (encBitString n))) fun n =>
        ((bitStrings n n).wordLens.forwardDraws (logging n)).run (twice n) [] := by
  refine run_stateful block_isUniform twice_isOraclePPT ?_ (.const [] fun _ => rfl)
    (growth := fun y => 2 * (encSigma encUnary encBitString y).length + 2) (by growth_poly) ?_
  · -- The context of one call is the parameter, the query and the log; the reply extends it.
    let encLog := fun y : Σ n, BitString n => encList (encBitString y.1)
    let encReply := fun z : Σ y : Σ n, BitString n, List (BitString y.1) => encBitString z.1.1
    have hfst := ComputableInPolyTime.sigmaFst (encSigma encUnary encBitString) encLog
    have hcall := (IsOraclePPTAlong.call (block_isUniform.comp (.sigmaFst _ _)) .snd).comp hfst
    have hfst' := ComputableInPolyTime.sigmaFst
      (encSigma (encSigma encUnary encBitString) encLog) encReply
    have hquery := ((DComputableInPolyTime.snd (encB := encBitString)).comp hfst).comp hfst'
    have hlog := (DComputableInPolyTime.snd (encB := encLog)).comp hfst'
    exact hcall.map (g := fun z r => (r, z.2 ++ [z.1.2]))
      (encC := fun z => encProd (encReply z) (encLog z.1))
      (DComputableInPolyTime.snd.prod (hlog.snoc hquery))
  · rintro n q log r hr
    obtain ⟨b, hb⟩ := FreeM.canReturn_liftBind_iff.mp hr
    obtain rfl := FreeM.canReturn_pure_iff.mp hb
    simp
    omega

/-- The same program with each query logged beside its reply, and a search of the log for the first
query that was answered by the result. -/
theorem searched_isOraclePPT :
    IsOraclePPTAlong (fun n => (bitStrings n n).wordLens) encUnary
      (fun n => encSilentOption (encSigma (encBitString n) fun _ => encBitString n)) fun n =>
        (fun z => z.2.find? fun e => decide (e.2 = z.1)) <$>
          ((bitStrings n n).wordLens.forwardDraws (logCalls call)).run (twice n) [] := by
  refine (run_logCalls block_isUniform twice_isOraclePPT
    (IsOraclePPTAlong.call (block_isUniform.comp (.sigmaFst _ _)) .snd)).map ?_
  -- The context is the parameter with the result and the log; the test extends it by an entry.
  let encEntry := fun n => encSigma (encBitString n) fun _ => encBitString n
  let encRun := fun n => encProd (encBitString n) (encList (encEntry n))
  have hrun := DComputableInPolyTime.snd (input := encUnary) (encB := encRun)
  have hentry := DComputableInPolyTime.snd (input := encSigma encUnary encRun)
    (encB := fun z => encEntry z.1)
  exact hrun.snd'.find (hentry.pairSnd.decide_eq (hrun.fst'.comp (.sigmaFst _ _)))

/-- One machine serves the codecs of an interface with two calls, whose replies have `n` bits and
one bit. -/
theorem both_isUniform :
    IsUniform encUnary (encSum encUnit encUnit)
      (fun n => (bitStrings n n).sum (bitStrings n 1))
      fun n => encSum (encBitString n) (encBitString n) :=
  block_isUniform.sum (isUniform_bitStrings .id' (.const 1))

theorem double_polyTime : ComputableInPolyTime (fun n => 2 * n) encUnary encUnary := by
  realize_ppt

/-- The codecs of a challenge oracle, which takes two `n`-bit messages and returns a ciphertext of
`2 * n` bits with an `n`-bit tag, or nothing. -/
@[expose] noncomputable def challenge (n : ℕ) : BoundedCodec Unit (BitString n × BitString n)
    fun _ => Option (BitString (2 * n) × BitString n) :=
  ofDecoders (input := encUnary) (.prod (.bitString .id') (.bitString .id'))
    (.option (.prod (.bitString double_polyTime) (.bitString .id')))
    (fun n => 5 * n + 2) (fun n r => by
      cases r
      · simp
      · simp
        omega) n

theorem challenge_isUniform :
    IsUniform encUnary encUnit challenge fun n => encProd (encBitString n) (encBitString n) :=
  isUniform_ofDecoders _ _ _ (by realize_ppt)

end PolyFunFrontierTest.OraclePPT
