/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.IPFunctor.Scoped.CostD.StepClass
public import PolyFunFrontierTest.CostDGradedTimeAdm
import PolyFun.IPFunctor.Scoped.CostD.CompileBridge
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Doubling a word in the step class of D

Words with doubling as the one primitive, from `PolyFunFrontierTest/CostDGradedTimeAdm.lean`, form
the step class `costDPolyTime` of polynomial arrows of D, with a word represented as the data of
the ground code (`wordRep`). Doubling is a map of the class: `dupRealizer` realizes it at
`dupGrade`, whose time and size are polynomially bounded (`dup_hom`). Through
`costDPolyTime_hom_multiTapePolyTime` it is a map of `StepClass.multiTapePolyTime` between the
encodings of the represented types (`dup_multiTape`), which on words are `encBits`
(`dup_computableInPolyTime`).

Two checks fail under tempting wrong statements:

* Encoded lengths fail the pair law without the factor `2` (`not_encSize_prod_le`): the pair of
  `[true]` and `[]` is three bits long, while its components and a separator are two.
* Take words with a primitive that writes `2 ^ n` bits from a word of `n` bits (`blowup`), priced
  at the length of its result. The term that applies it is a realizer at the grade `expGrade`,
  time and size `2 ^ n` (`blowupRealizer`). The arrow is still not a map of the class
  (`not_blowup_hom`), since an admissible map has results of size polynomial in its input. The
  check fails if the class admits arrows at every grade, or at grades whose size is not
  polynomial.
-/

public section

namespace PolyFunFrontierTest.CostDStepClass

open IPFunctor IPFunctor.CostD PFunctor PFunctor.StepClass Turing.MultiTapeTM
  PolyFunFrontierTest.CostDLoop PolyFunFrontierTest.CostDGradedTimeAdm

/-! ## Doubling -/

theorem price_step_ne_top : price.step ≠ ⊤ :=
  ENat.one_ne_top

/-- The step class of polynomial arrows over words, sized by length. -/
abbrev wordClass : StepClass :=
  costDPolyTime (fun _ => encBits) price price_step_ne_top

/-- A word, as the data of the ground code. -/
@[expose] def wordRep : DataRep words (List Bool) :=
  ⟨.base (), Equiv.refl _⟩

/-- Doubling is a map of the step class of D, realized by `dupRealizer` at `dupGrade`. -/
theorem dup_hom : wordClass.Hom wordRep wordRep dup :=
  ⟨dupGrade, polynomiallyBounded_dupGrade_time, polynomiallyBounded_dupGrade_size, ⟨dupRealizer⟩⟩

/-- The one primitive of `words` is polynomial-time. -/
theorem words_prim_polyTime {a b : FOTy words.G} (p : words.Prim a b) :
    ComputableInPolyTime (words.apply p) (encData (fun _ => encBits) a)
      (encData (fun _ => encBits) b) :=
  Ground.BasePrim.elim (fun _ _ _ => dup_polyTime) p

/-- The price of the one primitive of `words` is the length of its result. -/
theorem words_prim_length_le {a b : FOTy words.G} (p : words.Prim a b) :
    ∃ c : ℕ, ∀ x : a.den words.den,
      ((encData (fun _ => encBits) b (words.apply p x)).length : ℕ∞) ≤ price.prim p x + c :=
  Ground.BasePrim.elim (fun _ _ _ => ⟨0, length_dup_le⟩) p

/-- Doubling is a map of `StepClass.multiTapePolyTime` between the encodings of the represented
types. -/
theorem dup_multiTape :
    multiTapePolyTime.Hom (wordRep.encode fun _ => encBits) (wordRep.encode fun _ => encBits) dup :=
  costDPolyTime_hom_multiTapePolyTime words_prim_polyTime words_prim_length_le dup_hom

/-- The encoding of a represented word is `encBits`, so the map of machines is doubling on
`encBits`. -/
theorem dup_computableInPolyTime : ComputableInPolyTime dup encBits encBits :=
  dup_multiTape

/-! ## The pair law needs its factor -/

/-- Encoded lengths fail the pair law without the factor `2`. -/
theorem not_encSize_prod_le : ¬ ∀ (a b : FOTy words.G) (x : a.den words.den)
    (y : b.den words.den), encSize (fun _ => encBits) (.prod a b) (x, y) ≤
      encSize (fun _ => encBits) a x + 1 + encSize (fun _ => encBits) b y := by
  intro h
  have := h (.base ()) (.base ()) [true] []
  rw [encSize_prod] at this
  change 2 * 1 + 1 + 0 ≤ 1 + 1 + 0 at this
  omega

/-! ## An arrow at an exponential grade -/

/-- A word of `2 ^ n` bits, from a word of `n` bits. -/
@[expose] def blowup (x : List Bool) : List Bool :=
  List.replicate (2 ^ x.length) true

/-- Words, with `blowup` as the one primitive. -/
abbrev blowWords : Ground.{0} :=
  Ground.ofBase Unit (fun _ => List Bool) (fun _ _ => Unit) fun _ x => blowup x

/-- A step at one unit, and `blowup` at the length of its result. -/
@[expose] def blowPrice : Price blowWords ℕ∞ :=
  Price.ofBase 1 fun _ x => ((2 ^ x.length : ℕ) : ℕ∞)

theorem blowPrice_step_ne_top : blowPrice.step ≠ ⊤ :=
  ENat.one_ne_top

/-- Time and size `2 ^ n`. -/
@[expose] def expGrade : TimeGrade :=
  ⟨⟨fun n => 2 ^ n, fun _ _ h => Nat.pow_le_pow_right two_pos h⟩,
    ⟨fun n => 2 ^ n, fun _ _ h => Nat.pow_le_pow_right two_pos h⟩⟩

/-- The term `blowup x` realizes `blowup` at the grade `expGrade`. -/
@[expose] def blowupRealizer :
    GradedRealizer (E := noCalls blowWords) (encSize fun _ => encBits) blowPrice (fun _ => 0)
      (fun _ _ => True) (a := .base ()) (b := .base ()) expGrade fun x => pure (blowup x) where
  body := Tm.prim (E := noCalls blowWords) (a := .base ()) (b := .base ()) () (Tm.var .zero)
  firstOrder := .prim _ (.var _)
  cost_le x := by
    rw [Tm.eval_prim, Tm.eval_var, pure_bind, costUnder_tick_bind, FreeM.costUnder_pure,
      add_zero]
    rfl
  den_eq _ := rfl
  size_le x y hy := by
    rw [FreeM.reachableUnder_pure, Set.mem_singleton_iff] at hy
    subst hy
    change (List.replicate (2 ^ x.length) true).length ≤ 2 ^ x.length
    rw [List.length_replicate]

/-- The step class of polynomial arrows over words with `blowup`. -/
abbrev blowClass : StepClass :=
  costDPolyTime (fun _ => encBits) blowPrice blowPrice_step_ne_top

/-- A word, as the data of the ground code of `blowWords`. -/
@[expose] def blowRep : DataRep blowWords (List Bool) :=
  ⟨.base (), Equiv.refl _⟩

/-- `blowup` is not a map of the class, although a term realizes it at `expGrade`: its results are
not of size polynomial in its input. -/
theorem not_blowup_hom : ¬ blowClass.Hom blowRep blowRep blowup := by
  intro h
  obtain ⟨c, d, hcd⟩ := IsPolySize.size_hom h
  have hpoly : Cslib.PolynomiallyBounded fun n => 2 ^ n :=
    Cslib.PolynomiallyBounded.of_forall_le c d fun n => by
      have := hcd (List.replicate n true)
      change (List.replicate (2 ^ (List.replicate n true).length) true).length ≤
        c * ((List.replicate n true).length + 1) ^ d at this
      simpa only [List.length_replicate] using this
  obtain ⟨n, hn⟩ := hpoly.eventually_lt_two_pow.exists
  exact lt_irrefl _ hn

end PolyFunFrontierTest.CostDStepClass
