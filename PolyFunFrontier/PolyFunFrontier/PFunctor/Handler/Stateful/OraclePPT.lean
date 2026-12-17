/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth

public import PolyFunFrontier.PFunctor.Free.OraclePPT.Codec
public import PolyFun.PFunctor.Free.Support
public import PolyFun.PFunctor.Handler.Stateful
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Running strict oracle PPT programs against strict oracle PPT packages

A stateful package answers the calls of a program over the interface it exports with programs over
the interface it imports (`PFunctor.Handler.Stateful`). This file proves that strict PPT is closed
under this: a strict PPT family of typed programs, run from a polynomial-time initial state against
a strict PPT family of typed packages, is strict PPT over the imported interface, and returns the
final state with the result (`PFunctor.IsOraclePPTAlong.run_stateful`). The interfaces, the replies,
the states and the results may all depend on the input, so one statement covers a program and a
package indexed by a security parameter.

The package is given by its answer to each call, `H x q`. Its draws are the draws of the imported
interface (`PFunctor.WordLens.forwardDraws`). The one hypothesis that is not a certificate bounds
the growth of the state: each call may lengthen the encoded state by a polynomial in the input and
the query. Without it a package could double its state at every call, and a polynomial number of
calls would exceed every polynomial.

## Main definitions

* `PFunctor.WordLens.forwardDraws`: the package that answers calls with `H` and forwards draws;
  `forwardDrawsFree` is the handler with no state.
* `PFunctor.logCalls`: answers a call and appends it, with its answer, to a log.

## Main statements

* `PFunctor.IsOraclePPTAlong.run_stateful`: strict PPT programs run against strict PPT packages are
  strict PPT.
* `PFunctor.IsOraclePPTAlong.liftM_forwardDraws`: the case of a handler with no state.
* `PFunctor.IsOraclePPTAlong.run_logCalls`: the case of a package that logs its calls, where the
  growth of the state needs no hypothesis.

## Implementation notes

The proof runs the program, written on words, against a word handler whose state is the pair of the
input and the typed state, so that the types of the query, the reply and the state agree by
construction. cslib-frontier's `IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth`
certifies that run, and `interpret_mapLens_wordLens` identifies it with the typed run.
-/

public section

open Cslib Cslib.Probability Turing.MultiTapeTM

namespace PFunctor

section Package

variable {Op : Type} {M : PFunctor.{0, 0}} {Q S : Type} {spec : Q → Type}

/-- The package over the interface of draws and typed calls that answers a call `q` with `H q`, and
a draw with the draw of the imported interface. -/
@[expose] def WordLens.forwardDraws (W : WordLens Op M)
    (H : (q : Q) → StateT S (FreeM M) (spec q)) :
    Handler.Stateful (FreeM M) S (probOracle spec) where
  toFun
    | .inl n => StateT.lift (W.draw n)
    | .inr q => H q

/-- The handler over the interface of draws and typed calls that answers a call `q` with `H q`, and
a draw with the draw of the imported interface. -/
@[expose] def WordLens.forwardDrawsFree (W : WordLens Op M) (H : (q : Q) → FreeM M (spec q)) :
    Handler (FreeM M) (probOracle spec) where
  toFun
    | .inl n => W.draw n
    | .inr q => H q

/-- Answer a call by `H`, and append the call with its answer to a log. -/
@[expose] def logCalls (H : (q : Q) → FreeM M (spec q)) (q : Q) :
    StateT (List (Σ q, spec q)) (FreeM M) (spec q) := fun log =>
  (fun r => (r, log ++ [⟨q, r⟩])) <$> H q

/-- Every result that the program written on words can return, the typed program can return. -/
private theorem canReturn_of_mem_support_mapLens {α : Type} (l : Lens M (wordOracle Op)) {r : α} :
    ∀ x : FreeM M α, r ∈ OracleComp.support (x.mapLens l : FunctionOracleComp Op α) →
      FreeM.CanReturn x r
  | .pure a, h => by
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure h
    exact .pure r
  | .liftBind a k, h => by
    obtain ⟨_, -, h⟩ := Set.mem_iUnion₂.mp h
    exact .liftBind _ (canReturn_of_mem_support_mapLens l (k _) h)

/-- A word handler that agrees with `H` on the requests of queries, from embedded states, runs the
program written on words as the typed program runs against `H`. -/
private theorem interpret_mapLens_wordLens {Ext State β : Type} {W : WordLens Ext M}
    (c : BoundedCodec Op Q spec) (H : (q : Q) → StateT S (FreeM M) (spec q)) (embed : S → State)
    (h : Op × List Bool → StateT State (FunctionOracleComp Ext) (List Bool))
    (hh : ∀ q s, (h (c.encodeQuery q)).run (embed s) =
      (fun r => (c.encodeReply q r.1, embed r.2)) <$> ((H q).run s).mapLens W.toLens) :
    ∀ (p : FreeM (probOracle spec) β) (s : S),
    (OracleComp.interpret (OracleComp.sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))) h)
      (p.mapLens c.wordLens.toLens : FunctionOracleComp Op β)).run (embed s) =
    (fun z => (z.1, embed z.2)) <$>
      (((W.forwardDraws H).run p s).mapLens W.toLens : FunctionOracleComp Ext (β × S))
  | .pure _, _ => rfl
  | .liftBind (.inl n) k, s => by
    have hrun : (W.forwardDraws H).run (FreeM.liftBind (Sum.inl n) k) s =
        W.draw n >>= fun u => (W.forwardDraws H).run (k u) s := by
      rw [Handler.Stateful.run_liftBind]
      exact (congrArg (· >>= _) (StateT.run_lift (W.draw n) s)).trans (by simp)
    rw [hrun, FreeM.mapLens_bind', map_bind]
    refine Eq.trans ?_ (congrArg (· >>= _) (W.mapLens_draw n)).symm
    exact congrArg (FreeM.liftBind (P := wordOracle Ext) (Sum.inl n))
      (funext fun u => interpret_mapLens_wordLens c H embed h hh (k u) s)
  | .liftBind (.inr q) k, s => by
    rw [Handler.Stateful.run_liftBind, FreeM.mapLens_bind', map_bind]
    have hcall : ∀ rest : List Bool → StateT State (FunctionOracleComp Ext) β,
        (h (c.encodeQuery q) >>= rest).run (embed s) =
          (((H q).run s).mapLens W.toLens : FunctionOracleComp Ext _) >>= fun r =>
            (rest (c.encodeReply q r.1)).run (embed r.2) := by
      intro rest
      rw [StateT.run_bind, hh, bind_map_left]
    refine (hcall _).trans (bind_congr fun r => ?_)
    refine Eq.trans ?_ (interpret_mapLens_wordLens c H embed h hh (k r.1) r.2)
    exact congrArg (fun u => (OracleComp.interpret (OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))) h)
        ((k u).mapLens c.wordLens.toLens : FunctionOracleComp Op β)).run (embed r.2))
      (c.decodeReply_take q r.1)

end Package

namespace IsOraclePPTAlong

variable {X Op Ext : Type} [DecidableEq Op] [DecidableEq Ext] {M : X → PFunctor.{0, 0}}
  {W : ∀ x, WordLens Ext (M x)} {Q S β : X → Type} {R : ∀ x, Q x → Type}
  {c : ∀ x, BoundedCodec Op (Q x) (R x)} {input : X ↪ List Bool} {operation : Op ↪ List Bool}
  {encQ : ∀ x, Q x ↪ List Bool} {encS : ∀ x, S x ↪ List Bool} {encB : ∀ x, β x ↪ List Bool}

/-- The word handler of a typed package. Its state is the input with the typed state. It answers a
request that carries a query as `H` does, and any other request with the empty word. -/
private def wordHandler (c : ∀ x, BoundedCodec Op (Q x) (R x)) (W : ∀ x, WordLens Ext (M x))
    (H : ∀ x, (q : Q x) → StateT (S x) (FreeM (M x)) (R x q)) (request : Op × List Bool) :
    StateT (Σ x, S x) (FunctionOracleComp Ext) (List Bool) := fun st =>
  ((c st.1).decodeQuery request).elim (Pure.pure ([], st)) fun q =>
    (fun r => ((c st.1).encodeReply q r.1, (⟨st.1, r.2⟩ : Σ x, S x))) <$>
      ((H st.1 q).run st.2).mapLens (W st.1).toLens

omit [DecidableEq Op] in
private theorem isOraclePPTOn_wordHandler (hc : BoundedCodec.IsUniform input operation c encQ)
    {H : ∀ x, (q : Q x) → StateT (S x) (FreeM (M x)) (R x q)}
    (hH : IsOraclePPTAlong (X := Σ y : Σ x, Q x, S y.1) (fun z => W z.1.1)
      (encSigma (encSigma input encQ) fun y => encS y.1)
      (fun z => encProd ((c z.1.1).encodeReply z.1.2) (encS z.1.1))
      fun z => (H z.1.1 z.1.2).run z.2) :
    IsOraclePPTOn (encHandlerCall input operation (encSigma input encS))
      (encProd encBits (encSigma input encS))
      fun z : X × (Op × List Bool) × Σ x, S x => wordHandler c W H z.2.1 z.2.2 := by
  let Z := X × (Op × List Bool) × Σ x, S x
  let encZ := encHandlerCall input operation (encSigma input encS)
  have hst : ComputableInPolyTime (fun z : Z => z.2.2) encZ (encSigma input encS) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hx : ComputableInPolyTime (fun z : Z => z.2.2.1) encZ input :=
    (ComputableInPolyTime.sigmaFst _ _).comp hst
  have hq : DComputableInPolyTime (fun z : Z => (c z.2.2.1).decodeQuery z.2.1) encZ
      fun z => encSilentOption (encQ z.2.2.1) :=
    hc.decodeQuery.comp (φ := fun z : Z => (z.2.2.1, z.2.1))
      (hx.prod ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
  -- The context of a request that carries a query: the query in front of the typed state.
  have hφ : ComputableInPolyTime
      (fun y : Σ z : Z, Q z.2.2.1 => (⟨⟨y.1.2.2.1, y.2⟩, y.1.2.2.2⟩ : Σ y : Σ x, Q x, S y.1))
      (encSigma encZ fun z => encQ z.2.2.1) (encSigma (encSigma input encQ) fun y => encS y.1) :=
    DComputableInPolyTime.sigmaMk
      (DComputableInPolyTime.sigmaMk (hx.comp (.sigmaFst _ _)) .snd)
      (DComputableInPolyTime.snd.comp (hst.comp (.sigmaFst _ _)))
  have hsome : IsOraclePPTOn (encSigma encZ fun z => encQ z.2.2.1)
      (encProd encBits (encSigma input encS)) fun y : Σ z : Z, Q z.2.2.1 =>
        ((fun r => ((c y.1.2.2.1).encodeReply y.2 r.1, (⟨y.1.2.2.1, r.2⟩ : Σ x, S x))) <$>
          ((H y.1.2.2.1 y.2).run y.1.2.2.2).mapLens (W y.1.2.2.1).toLens :
            FunctionOracleComp Ext _) := by
    have hwords := recode (β := fun y : Σ z : Z, Q z.2.2.1 => R y.1.2.2.1 y.2 × S y.1.2.2.1)
      (g := fun y => encProd ((c y.1.2.2.1).encodeReply y.2) (encS y.1.2.2.1))
      (e₂ := encProd encBits encBits)
      (h := fun y r => ((c y.1.2.2.1).encodeReply y.2 r.1, encS y.1.2.2.1 r.2))
      (hH.comp hφ) fun _ _ => by simp
    have h := hwords.map_with (output := encProd encBits (encProd input encBits))
      (f := fun y r => (r.1, (y.1.2.2.1, r.2)))
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
        ((hx.comp ((ComputableInPolyTime.sigmaFst _ _).comp (ComputableInPolyTime.fst _ _))).prod
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
    simp only [Functor.map_map] at h
    exact recode (β := fun y : Σ z : Z, Q z.2.2.1 => R y.1.2.2.1 y.2 × S y.1.2.2.1)
      (g := fun y r => ((c y.1.2.2.1).encodeReply y.2 r.1, (y.1.2.2.1, encS y.1.2.2.1 r.2)))
      (h := fun y r => ((c y.1.2.2.1).encodeReply y.2 r.1, (⟨y.1.2.2.1, r.2⟩ : Σ x, S x)))
      h fun _ _ => by simp
  have : Finite Ext := hsome.finite_operations
  refine (IsOraclePPTOn.optionElim hq.optionView (onNone := fun z => Pure.pure ([], z.2.2)) ?_
    (onSome := fun (_ : Z) (y : Σ z : Z, Q z.2.2.1) =>
      ((fun r => ((c y.1.2.2.1).encodeReply y.2 r.1, (⟨y.1.2.2.1, r.2⟩ : Σ x, S x))) <$>
        ((H y.1.2.2.1 y.2).run y.1.2.2.2).mapLens (W y.1.2.2.1).toLens :
          FunctionOracleComp Ext _))
    (hsome.preprocess (ComputableInPolyTime.snd encZ
      (encSigma encZ fun z => encQ z.2.2.1)))).congr fun z _ _ _ => ?_
  · exact ((ComputableInPolyTime.const []).prod hst).isPPTOn.isOraclePPTOn.congr
      fun _ _ _ _ => rfl
  · unfold wordHandler
    cases (c z.2.2.1).decodeQuery z.2.1 <;> rfl

/-- The growth of the state at the query of a request on channel `op`, if it carries one. -/
private def wordGrowth (c : ∀ x, BoundedCodec Op (Q x) (R x)) (growth : (Σ x, Q x) → ℕ) (op : Op)
    (z : X × List Bool) : ℕ :=
  ((c z.1).decodeQuery (op, z.2)).elim 0 fun q => growth ⟨z.1, q⟩

omit [DecidableEq Op] in
private theorem polyBounded_wordGrowth (hc : BoundedCodec.IsUniform input operation c encQ)
    {growth : (Σ x, Q x) → ℕ}
    (hgrowth : PolyBounded (fun y => (encSigma input encQ y).length) growth) (op : Op) :
    PolyBounded (fun z : X × List Bool => (encProd input encBits z).length)
      (wordGrowth c growth op) := by
  have hq : DComputableInPolyTime (fun z : X × List Bool => (c z.1).decodeQuery (op, z.2))
      (encProd input encBits) fun z => encSilentOption (encQ z.1) :=
    hc.decodeQuery.comp (φ := fun z : X × List Bool => (z.1, (op, z.2)))
      ((ComputableInPolyTime.fst _ _).prod ((ComputableInPolyTime.const op).prod (.snd _ _)))
  have hview := DComputableInPolyTime.optionMk (φ := fun z : X × List Bool => z.1) (.fst _ _) hq
  have hopt : PolyBounded (fun o => (encSilentOption (encSigma input encQ) o).length)
      fun o : Option (Σ x, Q x) => o.elim 0 growth := by
    obtain ⟨k, d, hle⟩ := hgrowth.exists_le
    refine .of_forall_le k d fun o => ?_
    cases o with
    | none => exact Nat.zero_le _
    | some y =>
      exact (hle y).trans (Nat.mul_le_mul_left k (Nat.pow_le_pow_left (by simp) d))
  refine (hopt.comp hview.polyBounded_length).mono fun z => ?_
  unfold wordGrowth
  cases (c z.1).decodeQuery (op, z.2) <;> simp

/-- **Strict PPT programs run against strict PPT packages are strict PPT.** The programs `p x` call
an interface written on words by uniform codecs. The package answers a call `q` with `H x q` and
forwards draws. If the programs, the answers to one call and the initial state are certified, and
each call lengthens the encoded state by a polynomial in the input and the query, then running
`p x` from `init x` is certified over the imported interface, with its final state. -/
theorem run_stateful (hc : BoundedCodec.IsUniform input operation c encQ)
    {p : ∀ x, FreeM (probOracle (R x)) (β x)}
    {H : ∀ x, (q : Q x) → StateT (S x) (FreeM (M x)) (R x q)} {init : ∀ x, S x}
    (hp : IsOraclePPTAlong (fun x => (c x).wordLens) input encB p)
    (hH : IsOraclePPTAlong (X := Σ y : Σ x, Q x, S y.1) (fun z => W z.1.1)
      (encSigma (encSigma input encQ) fun y => encS y.1)
      (fun z => encProd ((c z.1.1).encodeReply z.1.2) (encS z.1.1))
      fun z => (H z.1.1 z.1.2).run z.2)
    (hinit : DComputableInPolyTime init input encS) {growth : (Σ x, Q x) → ℕ}
    (hgrowth : PolyBounded (fun y => (encSigma input encQ y).length) growth)
    (hstep : ∀ x q s r, FreeM.CanReturn ((H x q).run s) r →
      (encS x r.2).length ≤ (encS x s).length + growth ⟨x, q⟩) :
    IsOraclePPTAlong W input (fun x => encProd (encB x) (encS x)) fun x =>
      ((W x).forwardDraws (H x)).run (p x) (init x) := by
  have : Finite Op := hp.finite_operations
  have := Fintype.ofFinite Op
  have h := IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (handler := fun _ request st => wordHandler c W H request st)
    (initial := fun x => (⟨x, init x⟩ : Σ x, S x))
    (growth := fun x w => ∑ op : Op, wordGrowth c growth op (x, w))
    hp .id' (isOraclePPTOn_wordHandler hc hH)
    (DComputableInPolyTime.sigmaMk (φ := fun x => x) .id' hinit)
    (fun x st => st.1 = x) (fun _ => rfl)
    (.sum Finset.univ fun op _ => polyBounded_wordGrowth hc hgrowth op) ?_
  · have hpost : ComputableInPolyTime
        (fun z : List Bool × Σ x, S x => encProd encBits encBits (z.1, encS z.2.1 z.2.2))
        (encProd encBits (encSigma input encS)) encBits :=
      ((ComputableInPolyTime.fst _ _).prod
        (DComputableInPolyTime.snd.comp (.snd _ _))).of_enc_eq fun _ => rfl
    refine (h.map hpost).congr fun x _ oracle ext => ?_
    refine congrArg (fun p => ProbOracleComp.runWith oracle p ext) ?_
    have hrun := interpret_mapLens_wordLens (W := W x) (c x) (H x)
      (fun s => (⟨x, s⟩ : Σ x, S x)) (wordHandler c W H)
      (fun q s => by simp [wordHandler, StateT.run]) (p x) (init x)
    dsimp only
    rw [OracleComp.interpret_map, StateT.run_map]
    refine (congrArg (fun z => _ <$> _ <$> z) hrun).trans ?_
    rw [Functor.map_map, Functor.map_map]
    exact congrArg (· <$> _) (funext fun z => by simp)
  · rintro _ ⟨op, w⟩ ⟨x, s⟩ rfl result hresult
    unfold wordHandler at hresult
    cases hd : (c x).decodeQuery (op, w) with
    | none =>
      simp only [hd, Option.elim_none] at hresult
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresult
      exact ⟨rfl, Nat.le_add_right _ _⟩
    | some q =>
      simp only [hd, Option.elim_some] at hresult
      obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
      refine ⟨rfl, ?_⟩
      have hs := hstep x q s r (canReturn_of_mem_support_mapLens _ _ hr)
      have hg : growth ⟨x, q⟩ ≤ ∑ op : Op, wordGrowth c growth op (x, w) :=
        le_of_eq_of_le (by simp [wordGrowth, hd])
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ op))
      simp only [length_encSigma]
      omega

omit [DecidableEq Op] [DecidableEq Ext] in
/-- Running against a package whose answers leave the state alone is interpretation by the handler
of the answers. -/
private theorem run_forwardDraws_lift {M : PFunctor.{0, 0}} {Q β S : Type} {spec : Q → Type}
    (W : WordLens Ext M) (H : (q : Q) → FreeM M (spec q)) (s : S) :
    ∀ p : FreeM (probOracle spec) β, (W.forwardDraws fun q => StateT.lift (H q)).run p s =
      (·, s) <$> p.liftM (W.forwardDrawsFree H)
  | .pure _ => rfl
  | .liftBind q k => by
    rw [Handler.Stateful.run_liftBind]
    change _ = (·, s) <$> (W.forwardDrawsFree H q >>= fun d => (k d).liftM (W.forwardDrawsFree H))
    have hq : (W.forwardDraws (S := S) (fun q => StateT.lift (H q)) q).run s =
        (W.forwardDrawsFree H q >>= fun d => Pure.pure (d, s)) := by
      rcases q with n | q
      · exact StateT.run_lift (W.draw n) s
      · exact StateT.run_lift (H q) s
    rw [hq, bind_assoc, map_bind]
    simp only [pure_bind]
    exact bind_congr fun d => run_forwardDraws_lift W H s (k d)

/-- **Substitution without state.** Strict PPT programs whose calls are answered by strict PPT
programs over another interface are strict PPT over that interface. -/
theorem liftM_forwardDraws (hc : BoundedCodec.IsUniform input operation c encQ)
    {p : ∀ x, FreeM (probOracle (R x)) (β x)} {H : ∀ x, (q : Q x) → FreeM (M x) (R x q)}
    (hp : IsOraclePPTAlong (fun x => (c x).wordLens) input encB p)
    (hH : IsOraclePPTAlong (X := Σ x, Q x) (fun y => W y.1) (encSigma input encQ)
      (fun y => (c y.1).encodeReply y.2) fun y => H y.1 y.2) :
    IsOraclePPTAlong W input encB fun x => (p x).liftM ((W x).forwardDrawsFree (H x)) := by
  have : Finite Ext := IsOraclePPTOn.finite_operations hH
  have h := run_stateful (W := W) (S := fun _ => Unit) (encS := fun _ => encUnit)
    (H := fun x q => StateT.lift (H x q)) (init := fun _ => ()) hc hp ?_
    (.const _ fun _ => rfl) (.const 0) ?_
  · refine (h.map (g := fun _ r => r.1) (encC := encB) (DComputableInPolyTime.fst'
      (encB := fun _ => encUnit) (DComputableInPolyTime.snd (β := fun x => β x × Unit)))).of_eq
        fun x => ?_
    rw [run_forwardDraws_lift, Functor.map_map]
    exact id_map _
  · refine ((hH.comp (.sigmaFst (encSigma input encQ) fun _ => encUnit)).map
      (g := fun _ r => (r, ()))
      (encC := fun z : Σ _ : Σ x, Q x, Unit => encProd ((c z.1.1).encodeReply z.1.2) encUnit)
      (DComputableInPolyTime.prod .snd (.const _ fun _ => rfl))).of_eq fun z => ?_
    exact (map_eq_pure_bind _ _).trans (StateT.run_lift (H z.1.1 z.1.2) z.2).symm
  · rintro _ _ ⟨⟩ ⟨_, ⟨⟩⟩ -
    exact Nat.le_add_right _ _

/-- **Logged calls.** Strict PPT programs, run against a package that answers each call by a strict
PPT program and logs it, are strict PPT together with the log. The codecs bound the length of each
entry, so no bound on the growth of the log is asked. -/
theorem run_logCalls (hc : BoundedCodec.IsUniform input operation c encQ)
    {p : ∀ x, FreeM (probOracle (R x)) (β x)} {H : ∀ x, (q : Q x) → FreeM (M x) (R x q)}
    (hp : IsOraclePPTAlong (fun x => (c x).wordLens) input encB p)
    (hH : IsOraclePPTAlong (X := Σ x, Q x) (fun y => W y.1) (encSigma input encQ)
      (fun y => (c y.1).encodeReply y.2) fun y => H y.1 y.2) :
    IsOraclePPTAlong W input
      (fun x => encProd (encB x) (encList (encSigma (encQ x) (c x).encodeReply))) fun x =>
        ((W x).forwardDraws (logCalls (H x))).run (p x) [] := by
  let encLog := fun x => encList (encSigma (encQ x) (c x).encodeReply)
  let encReply := fun z : Σ y : Σ x, Q x, List (Σ q, R y.1 q) => (c z.1.1).encodeReply z.1.2
  have hfst := ComputableInPolyTime.sigmaFst (encSigma input encQ) fun y => encLog y.1
  have hfst' := ComputableInPolyTime.sigmaFst
    (encSigma (encSigma input encQ) fun y => encLog y.1) encReply
  refine run_stateful hc hp ?_ (.const [] fun _ => rfl)
    (growth := fun y => 4 * (encSigma input encQ y).length + 2 * (c y.1).cap y.2 + 6) ?_ ?_
  · refine (hH.comp hfst).map (g := fun z r => (r, z.2 ++ [⟨z.1.2, r⟩]))
      (encC := fun z => encProd (encReply z) (encLog z.1.1)) (DComputableInPolyTime.snd.prod
        (((DComputableInPolyTime.snd (encB := fun y : Σ x, Q x => encLog y.1)).comp hfst').snoc ?_))
    exact ((DComputableInPolyTime.snd (encB := encQ)).comp hfst |>.comp hfst').pairMk .snd
  · have hcap : PolyBounded (fun y : Σ x, Q x => (encSigma input encQ y).length)
        fun y => (c y.1).cap y.2 := by
      simpa using hc.cap.polyBounded_length
    growth_poly
  · rintro x q log r hr
    obtain ⟨r, -, rfl⟩ := MonadAttach.canReturn_map_iff.mp (show MonadAttach.CanReturn
      ((fun r => (r, log ++ [(⟨q, r⟩ : Σ q, R x q)])) <$> H x q) r from hr)
    have := (c x).length_encodeReply_le q r
    simp
    omega

end IsOraclePPTAlong

end PFunctor
