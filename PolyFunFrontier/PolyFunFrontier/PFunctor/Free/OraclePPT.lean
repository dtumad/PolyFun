/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Oracle.Combinators

public import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
public import PolyFunFrontier.Realizability.Adequacy.OracleCodec
public import PolyFunFrontier.ToCslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Dependent

/-!
# Strict oracle PPT for typed programs

cslib-frontier's `IsOraclePPTOn` certifies programs over the word oracle `wordOracle Op`. A free
program over any other interface `M` is written on words along a lens from `M` into `wordOracle Op`,
and `IsOraclePPTAlong` is the certificate of the program so written. The programs `f x`, their
interfaces `M x` and their result types `β x` may all depend on the input `x`. With `x` a security
parameter, or a tuple that starts with one, this is strict PPT for a family of typed programs, run
by one machine.

The rules are those of `DComputableInPolyTime`: the input type is a context, and the continuation of
a program is certified in the context extended by its result (`IsOraclePPTAlong.bind`). No rule
mentions words. The certificate of a program follows its source one step at a time.

A lens alone does not say how a program over `M` draws a uniform value, which a program that runs
another one over `M` needs. `WordLens Op M` adds that program. The word lenses of the interfaces of
draws and typed calls `probOracle spec` are in `PolyFunFrontier.PFunctor.Free.OraclePPT.Codec`.

## Main definitions

* `PFunctor.WordLens`: a lens into the word oracle, with the program that draws uniformly.
* `PFunctor.IsOraclePPTAlong`: a family of typed programs is strict oracle PPT once written on
  words.

## Main statements

* `PFunctor.IsOraclePPTAlong.comp`, `map`, `bind`, `pure`, `sample`: rules for the
  constructors of free programs.
* `PFunctor.IsOraclePPTAlong.optionElim`, `sumElim`, `sum`: rules for case analysis.
* `PFunctor.isOraclePPTAlong_coins_iff`: for programs that only draw, the certificate is
  cslib-frontier's `IsPPTOn`.

## Implementation notes

The certificate reads results as words, so `β x` can depend on `x`. At a constant family of result
types it is `IsOraclePPTOn` of the relabelled programs (`isOraclePPTAlong_const_iff`).
-/

public section

open Cslib Cslib.Probability Turing.MultiTapeTM

namespace PFunctor

/-! ## Interfaces written on words -/

/-- A lens from an interface into the word oracle, with a program of the interface that the lens
sends to the uniform draw from `Fin (n + 1)`. -/
structure WordLens (Op : Type) (M : PFunctor.{0, 0}) extends Lens M (wordOracle Op) where
  /-- The program that draws from `Fin (n + 1)`. -/
  draw (n : ℕ) : FreeM M (Fin (n + 1))
  /-- The lens sends the program to the uniform draw. -/
  mapLens_draw (n : ℕ) : (draw n).mapLens toLens =
    (ProbOracleComp.sample (ProbComp.unifFin n) : FunctionOracleComp Op (Fin (n + 1)))

namespace WordLens

variable {Op : Type} {M : PFunctor.{0, 0}} {α : Type}

/-- A closed probabilistic program, with its draws made through the interface. -/
@[expose] def sample (W : WordLens Op M) (p : ProbComp α) : FreeM M α :=
  p.liftM W.draw

/-- The lens sends a closed program to the closed program over the word oracle. -/
@[simp] theorem mapLens_sample (W : WordLens Op M) (p : ProbComp α) :
    (W.sample p).mapLens W.toLens = (ProbOracleComp.sample p : FunctionOracleComp Op α) := by
  induction p with
  | pure _ => rfl
  | liftBind n k ih =>
    change (W.draw n >>= fun u => W.sample (k u)).mapLens W.toLens = _
    rw [FreeM.mapLens_bind']
    exact (congrArg (· >>= _) (W.mapLens_draw n)).trans
      (congrArg (FreeM.liftBind (P := wordOracle Op) (Sum.inl n)) (funext ih))

/-- The interface of draws alone, over the word oracle with no operations. -/
@[expose] def coins : WordLens Empty ⟨ℕ, unifSpec⟩ where
  toLens := Sum.inl ⇆ fun _ => id
  draw n := FreeM.lift (P := ⟨ℕ, unifSpec⟩) n
  mapLens_draw _ := rfl

end WordLens

/-! ## The certificate -/

variable {X Y Op : Type} [DecidableEq Op] {M : X → PFunctor.{0, 0}} {α β γ δ : X → Type}
  {W : ∀ x, WordLens Op (M x)} {input : X ↪ List Bool} {jnput : Y ↪ List Bool}
  {encA : ∀ x, α x ↪ List Bool} {encB : ∀ x, β x ↪ List Bool} {encC : ∀ x, γ x ↪ List Bool}

/-- The typed programs `f x` are strict oracle PPT once written on words along `W x`: one strict PPT
oracle machine runs them all, on the word of `x`, and writes the word of the result. -/
@[expose] def IsOraclePPTAlong (W : ∀ x, WordLens Op (M x)) (input : X ↪ List Bool)
    (output : ∀ x, β x ↪ List Bool) (f : ∀ x, FreeM (M x) (β x)) : Prop :=
  IsOraclePPTOn input encBits fun x =>
    (output x <$> (f x).mapLens (W x).toLens : FunctionOracleComp Op (List Bool))

/-- At a constant family of result types the certificate is cslib-frontier's, of the relabelled
programs. -/
theorem isOraclePPTAlong_const_iff {δ : Type} {enc : δ ↪ List Bool} {f : ∀ x, FreeM (M x) δ} :
    IsOraclePPTAlong W input (fun _ => enc) f ↔
      IsOraclePPTOn input enc fun x =>
        ((f x).mapLens (W x).toLens : FunctionOracleComp Op δ) :=
  IsOraclePPTOn.iff_encoded.symm

namespace IsOraclePPTAlong

/-- Reading the results of a strict oracle PPT program in other types, or under other encodings,
with the same words. -/
theorem recode {β : X → Type} {γ δ : Type} {e₁ : γ ↪ List Bool} {e₂ : δ ↪ List Bool}
    {p : ∀ x, FunctionOracleComp Op (β x)} {g : ∀ x, β x → γ} {h : ∀ x, β x → δ}
    (hp : IsOraclePPTOn input e₁ fun x => g x <$> p x) (he : ∀ x b, e₁ (g x b) = e₂ (h x b)) :
    IsOraclePPTOn input e₂ fun x => h x <$> p x := by
  rw [IsOraclePPTOn.iff_encoded] at hp ⊢
  simpa only [Functor.map_map, he] using hp

theorem of_eq {f g : ∀ x, FreeM (M x) (β x)} (hf : IsOraclePPTAlong W input encB f)
    (h : ∀ x, f x = g x) : IsOraclePPTAlong W input encB g :=
  funext h ▸ hf

/-- Only the programs written on words matter, so the interface may change. -/
theorem of_mapLens_eq {N : X → PFunctor.{0, 0}} {V : ∀ x, WordLens Op (N x)}
    {f : ∀ x, FreeM (M x) (β x)} {g : ∀ x, FreeM (N x) (β x)}
    (hf : IsOraclePPTAlong W input encB f)
    (h : ∀ x, ((f x).mapLens (W x).toLens : FunctionOracleComp Op (β x)) =
      (g x).mapLens (V x).toLens) :
    IsOraclePPTAlong V input encB g :=
  IsOraclePPTOn.of_eq hf fun x => congrArg (encB x <$> ·) (h x)

/-- Change of context along a polynomial-time map. -/
theorem comp {f : ∀ x, FreeM (M x) (β x)} (hf : IsOraclePPTAlong W input encB f) {φ : Y → X}
    (hφ : ComputableInPolyTime φ jnput input) :
    IsOraclePPTAlong (fun y => W (φ y)) jnput (fun y => encB (φ y)) fun y => f (φ y) :=
  IsOraclePPTOn.preprocess hf hφ

/-- Run a program and keep its input: the result extends the context. -/
theorem keep {f : ∀ x, FreeM (M x) (β x)} (hf : IsOraclePPTAlong W input encB f) :
    IsOraclePPTOn input (encSigma input encB) fun x =>
      (fun b => (⟨x, b⟩ : Σ x, β x)) <$>
        ((f x).mapLens (W x).toLens : FunctionOracleComp Op (β x)) := by
  have h := IsOraclePPTOn.map_with (output := encProd input encBits) (f := fun x w => (x, w))
    hf .id'
  simp only [Functor.map_map] at h
  exact recode h fun x b => by simp

/-- Apply a polynomial-time function of the input and the result. -/
theorem map {f : ∀ x, FreeM (M x) (β x)} {g : ∀ x, β x → γ x}
    (hf : IsOraclePPTAlong W input encB f)
    (hg : DComputableInPolyTime (fun y : Σ x, β x => g y.1 y.2) (encSigma input encB)
      fun y => encC y.1) :
    IsOraclePPTAlong W input encC fun x => g x <$> f x := by
  have h := hf.keep.map hg
  simp only [Functor.map_map] at h
  simpa only [IsOraclePPTAlong, FreeM.mapLens_map, Functor.map_map] using h

/-- Sequence two programs. The second is certified in the context extended by the result of the
first. -/
theorem bind {f : ∀ x, FreeM (M x) (β x)} {g : ∀ x, β x → FreeM (M x) (γ x)}
    (hf : IsOraclePPTAlong W input encB f)
    (hg : IsOraclePPTAlong (fun y : Σ x, β x => W y.1) (encSigma input encB) (fun y => encC y.1)
      fun y => g y.1 y.2) :
    IsOraclePPTAlong W input encC fun x => f x >>= g x := by
  have h := hf.keep.bind hg
  simp only [bind_map_left] at h
  simpa only [IsOraclePPTAlong, FreeM.mapLens_bind', map_bind] using h

/-- A polynomial-time function of the input, as a program that makes no calls. -/
theorem pure [Finite Op] {b : ∀ x, β x} (hb : DComputableInPolyTime b input encB) :
    IsOraclePPTAlong W input encB fun x => Pure.pure (b x) :=
  hb.isPPTOn.isOraclePPTOn.congr fun _ _ _ _ => rfl

/-- A strict PPT closed program, with its draws made through the interface. -/
theorem sample [Finite Op] {p : ∀ x, ProbComp (β x)}
    (hp : IsPPTOn input encBits fun x => encB x <$> p x) :
    IsOraclePPTAlong W input encB fun x => (W x).sample (p x) := by
  have h := hp.isOraclePPTOn (Operation := Op)
  simp only [ProbOracleComp.sample_map] at h
  simpa only [IsOraclePPTAlong, WordLens.mapLens_sample] using h

/-! ### Case analysis -/

/-- Case analysis on a dependent optional value computed from the input. -/
theorem optionElim {o : ∀ x, Option (γ x)} {n : ∀ x, FreeM (M x) (β x)}
    {s : ∀ x, γ x → FreeM (M x) (β x)}
    (ho : DComputableInPolyTime o input fun x => encSilentOption (encC x))
    (hn : IsOraclePPTAlong W input encB n)
    (hs : IsOraclePPTAlong (fun y : Σ x, γ x => W y.1) (encSigma input encC) (fun y => encB y.1)
      fun y => s y.1 y.2) :
    IsOraclePPTAlong W input encB fun x => (o x).elim (n x) (s x) := by
  refine (IsOraclePPTOn.optionElim ho.optionView hn (onSome := fun _ (y : Σ x, γ x) =>
    encB y.1 <$> (s y.1 y.2).mapLens (W y.1).toLens) (IsOraclePPTOn.preprocess hs
      (ComputableInPolyTime.snd input (encSigma input encC)))).of_eq fun x => ?_
  dsimp only
  cases o x <;> rfl

/-- Case analysis on a dependent sum computed from the input. -/
theorem sumElim {t : ∀ x, γ x ⊕ α x} {l : ∀ x, γ x → FreeM (M x) (β x)}
    {r : ∀ x, α x → FreeM (M x) (β x)}
    (ht : DComputableInPolyTime t input fun x => encSum (encC x) (encA x))
    (hl : IsOraclePPTAlong (fun y : Σ x, γ x => W y.1) (encSigma input encC) (fun y => encB y.1)
      fun y => l y.1 y.2)
    (hr : IsOraclePPTAlong (fun y : Σ x, α x => W y.1) (encSigma input encA) (fun y => encB y.1)
      fun y => r y.1 y.2) :
    IsOraclePPTAlong W input encB fun x => (t x).elim (l x) (r x) := by
  refine (IsOraclePPTOn.sumElim ht.sumView
    (onLeft := fun z : X × (Σ x, γ x) =>
      (encB z.2.1 <$> (l z.2.1 z.2.2).mapLens (W z.2.1).toLens : FunctionOracleComp Op _))
    (onRight := fun z : X × (Σ x, α x) =>
      (encB z.2.1 <$> (r z.2.1 z.2.2).mapLens (W z.2.1).toLens : FunctionOracleComp Op _))
    (IsOraclePPTOn.preprocess hl (ComputableInPolyTime.snd input _))
    (IsOraclePPTOn.preprocess hr (ComputableInPolyTime.snd input _))).of_eq fun x => ?_
  dsimp only
  cases t x <;> rfl

/-- Programs in a context that ends in a sum are certified on each side, and their result types may
depend on the side. At the queries of two interfaces, this certifies a handler for both from a
handler for each. -/
theorem sum {δ : (Σ x, γ x ⊕ α x) → Type} {encD : ∀ y, δ y ↪ List Bool}
    {f : ∀ y : Σ x, γ x ⊕ α x, FreeM (M y.1) (δ y)}
    (hl : IsOraclePPTAlong (fun y : Σ x, γ x => W y.1) (encSigma input encC)
      (fun y => encD ⟨y.1, .inl y.2⟩) fun y => f ⟨y.1, .inl y.2⟩)
    (hr : IsOraclePPTAlong (fun y : Σ x, α x => W y.1) (encSigma input encA)
      (fun y => encD ⟨y.1, .inr y.2⟩) fun y => f ⟨y.1, .inr y.2⟩) :
    IsOraclePPTAlong (fun y => W y.1) (encSigma input fun x => encSum (encC x) (encA x)) encD
      f := by
  refine (IsOraclePPTOn.sumElim
    (DComputableInPolyTime.sumMk (.sigmaFst input fun x => encSum (encC x) (encA x)) .snd)
    (IsOraclePPTOn.preprocess hl (ComputableInPolyTime.snd _ _))
    (IsOraclePPTOn.preprocess hr (ComputableInPolyTime.snd _ _))).of_eq fun y => ?_
  obtain ⟨x, _ | _⟩ := y <;> rfl

end IsOraclePPTAlong

/-- For programs that only draw, the certificate is cslib-frontier's `IsPPTOn`. -/
theorem isOraclePPTAlong_coins_iff {p : ∀ x, ProbComp (β x)} :
    IsOraclePPTAlong (fun _ => WordLens.coins) input encB (fun x => p x) ↔
      IsPPTOn input encBits fun x => encB x <$> p x := by
  have hs {β : Type} (p : ProbComp β) : WordLens.coins.sample p = p := FreeM.liftM_lift_eq_self p
  refine ⟨fun h => IsOraclePPTOn.isPPTOn (h.congr fun x _ oracle ext =>
    congrArg (fun p => ProbOracleComp.runWith oracle p ext) ?_),
    fun h => (IsOraclePPTAlong.sample (W := fun _ => WordLens.coins) h).of_eq fun x => hs _⟩
  rw [ProbOracleComp.sample_map, ← WordLens.coins.mapLens_sample, hs]

end PFunctor
