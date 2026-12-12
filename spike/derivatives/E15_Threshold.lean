import Mathlib
import PolyFun.PFunctor.Display.Free
import PolyFun.PFunctor.Free.WP

/-!
# Experiment 15 (spike): one threshold for every family of marks

Spike file, not library code. Three per-operation specifications are folded over one program
with `FreeM.wpFold`.

* `gameSpec S`, on `Prop`: some configuration of the display `S` all of whose marked answers
  continue. `wpFold_gameSpec_iff`: its fold says that a selected tree exists whose leaves all
  satisfy the postcondition. The specifications `OpSpec.angelic` and `OpSpec.demonic` are the
  displays with one mark and with every answer marked.
* `weightSpec w`, on `ℝ`: the expectation for answer weights `w`.
* `slackSpec obs`, on `ℝ`: one request keeps the factor `1 - obs a` of the least slack below it.

`obs a` bounds the weight of every set of answers that contains no marked set. The threshold
`threshold`: a program with no accepting selected tree accepts with weight at most one minus its
slack. The proof is one induction with one inequality per request, and it does not look at the
family of marks.

`thresholdDisplay k` marks the sets of `k a` answers. `threshold_obs`: for uniform weights its
obstruction is `(k a - 1) / card`. `slack_askAll`: on a program that asks a list of requests the
slack is the product of the factors, so the bound is `1 - ∏ (1 - (k r - 1) / card r)`.
-/

universe uA uB uC uD v

namespace Spike

open PFunctor

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-! ## The game reading of a display -/

/-- Some configuration all of whose marked answers continue. -/
def gameSpec (S : Display.{uA, uB, uC, uD} P) : OpSpec P Prop :=
  fun a k => ∃ c : S.position a, ∀ b, Nonempty (S.direction a c b) → k b

/-- The game reading holds when a selected tree exists whose leaves satisfy the postcondition. -/
theorem wpFold_gameSpec_iff (S : Display.{uA, uB, uC, uD} P) (acc : α → Prop)
    (t : FreeM P α) :
    t.wpFold (gameSpec S) acc ↔
      Nonempty (FreeM.Displayed (S.toDisplayedAlgebra fun x => PLift (acc x)) t) := by
  induction t with
  | pure x => exact ⟨fun h => ⟨⟨⟨h⟩⟩⟩, fun ⟨s⟩ => s.down.down⟩
  | lift_bind a r ih =>
    constructor
    · rintro ⟨c, h⟩
      exact ⟨⟨c, fun b d => Classical.choice ((ih b).1 (h b ⟨d⟩))⟩⟩
    · rintro ⟨⟨c, k⟩⟩
      exact ⟨c, fun b ⟨d⟩ => (ih b).2 ⟨k b d⟩⟩

/-- One mark is the angelic specification. -/
example (a : P.A) (k : P.B a → Prop) :
    gameSpec (⟨P.B, fun _ c b => PLift (b = c)⟩ : Display.{uA, uB, uB, 0} P) a k ↔
      OpSpec.angelic P a k :=
  ⟨fun ⟨c, h⟩ => ⟨c, h c ⟨⟨rfl⟩⟩⟩, fun ⟨c, h⟩ => ⟨c, fun _ ⟨⟨e⟩⟩ => e ▸ h⟩⟩

/-- Every answer marked is the demonic specification. -/
example (a : P.A) (k : P.B a → Prop) :
    gameSpec (⟨fun _ => PUnit, fun _ _ _ => PUnit⟩ : Display.{uA, uB, 0, 0} P) a k ↔
      OpSpec.demonic P a k :=
  ⟨fun ⟨_, h⟩ b => h b ⟨⟨⟩⟩, fun h => ⟨⟨⟩, fun b _ => h b⟩⟩

/-! ## Weight and slack -/

variable [∀ a, Fintype (P.B a)]

/-- The expectation for answer weights `w`. -/
noncomputable def weightSpec (w : (a : P.A) → P.B a → ℝ) : OpSpec P ℝ :=
  fun a k => ∑ b, w a b * k b

/-- One request keeps the factor `1 - obs a` of the least slack below it. -/
noncomputable def slackSpec (obs : P.A → ℝ) : OpSpec P ℝ :=
  fun a k => (1 - obs a) * ⨅ b, k b

section Threshold

variable (S : Display.{uA, uB, uC, uD} P) (w : (a : P.A) → P.B a → ℝ) (obs : P.A → ℝ)
  (acc : α → Prop) [DecidablePred acc]

/-- The accepting weight of a program. -/
noncomputable abbrev val (t : FreeM P α) : ℝ :=
  t.wpFold (weightSpec w) fun x => if acc x then 1 else 0

/-- The slack of a program. -/
noncomputable abbrev slack (t : FreeM P α) : ℝ :=
  t.wpFold (slackSpec obs) fun _ => 1

theorem val_le_one (hw0 : ∀ a b, 0 ≤ w a b) (hw1 : ∀ a, ∑ b, w a b = 1) (t : FreeM P α) :
    val w acc t ≤ 1 := by
  induction t with
  | pure x => by_cases h : acc x <;> simp [val, h]
  | lift_bind a r ih =>
    calc val w acc (FreeM.liftBind a r) = ∑ b, w a b * val w acc (r b) := rfl
      _ ≤ ∑ b, w a b * 1 :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih b) (hw0 a b)
      _ = 1 := by simp [hw1]

theorem slack_nonneg (hobs1 : ∀ a, obs a ≤ 1) (t : FreeM P α) : 0 ≤ slack obs t := by
  induction t with
  | pure x => simp [slack]
  | lift_bind a r ih =>
    exact mul_nonneg (sub_nonneg.2 (hobs1 a)) (Real.iInf_nonneg ih)

/-- **The threshold.** `obs a` bounds the weight of every set of answers to `a` that contains no
marked set. A program with no accepting selected tree accepts with weight at most one minus its
slack. -/
theorem threshold (hw0 : ∀ a b, 0 ≤ w a b) (hw1 : ∀ a, ∑ b, w a b = 1)
    (hobs1 : ∀ a, obs a ≤ 1)
    (hobs : ∀ a (G : Finset (P.B a)),
      (∀ c : S.position a, ∃ b, Nonempty (S.direction a c b) ∧ b ∉ G) → ∑ b ∈ G, w a b ≤ obs a)
    (t : FreeM P α) (h : ¬ t.wpFold (gameSpec S) acc) :
    val w acc t ≤ 1 - slack obs t := by
  classical
  induction t with
  | pure x =>
    have hx : ¬ acc x := h
    simp [val, slack, hx]
  | lift_bind a r ih =>
    -- The answers below which an accepting selected tree exists.
    set G : Finset (P.B a) := Finset.univ.filter fun b => (r b).wpFold (gameSpec S) acc with hGdef
    set m : ℝ := ⨅ b, slack obs (r b) with hm
    have hm0 : 0 ≤ m := Real.iInf_nonneg fun b => slack_nonneg obs hobs1 (r b)
    have hmle : ∀ b, m ≤ slack obs (r b) := fun b => ciInf_le (Set.finite_range _).bddBelow b
    -- `G` contains no marked set, since the root has no accepting selected tree.
    have hG : ∑ b ∈ G, w a b ≤ obs a := by
      refine hobs a G fun c => ?_
      by_contra hc
      push Not at hc
      exact h ⟨c, fun b hb => by simpa [hGdef] using hc b hb⟩
    have hsplit : ∑ b ∈ G, w a b + ∑ b ∈ Gᶜ, w a b = 1 := by
      rw [Finset.sum_add_sum_compl, hw1]
    have hgood : ∑ b ∈ G, w a b * val w acc (r b) ≤ ∑ b ∈ G, w a b :=
      Finset.sum_le_sum fun b _ =>
        (mul_le_mul_of_nonneg_left (val_le_one w acc hw0 hw1 (r b)) (hw0 a b)).trans_eq
          (mul_one _)
    have hbad : ∑ b ∈ Gᶜ, w a b * val w acc (r b) ≤ (∑ b ∈ Gᶜ, w a b) * (1 - m) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (hw0 a b)
      have hb' : ¬ (r b).wpFold (gameSpec S) acc := by simpa [hGdef] using hb
      linarith [ih b hb', hmle b]
    calc val w acc (FreeM.liftBind a r)
        = ∑ b ∈ G, w a b * val w acc (r b) + ∑ b ∈ Gᶜ, w a b * val w acc (r b) :=
          (Finset.sum_add_sum_compl G _).symm
      _ ≤ ∑ b ∈ G, w a b + (∑ b ∈ Gᶜ, w a b) * (1 - m) := add_le_add hgood hbad
      _ ≤ 1 - (1 - obs a) * m := by nlinarith [mul_le_mul_of_nonneg_right hG hm0]
      _ = 1 - slack obs (FreeM.liftBind a r) := rfl

end Threshold

/-! ## The family of `k` answers -/

/-- The sets of `k a` answers. -/
def thresholdDisplay (k : P.A → ℕ) : Display.{uA, uB, uB, 0} P :=
  ⟨fun a => {s : Finset (P.B a) // s.card = k a}, fun _ s b => PLift (b ∈ s.1)⟩

/-- For uniform weights, a set that contains no set of `k a` answers has weight at most
`(k a - 1) / card`. -/
theorem threshold_obs (k : P.A → ℕ) (a : P.A) (G : Finset (P.B a))
    (hG : ∀ c : (thresholdDisplay k).position a,
      ∃ b, Nonempty ((thresholdDisplay k).direction a c b) ∧ b ∉ G) :
    ∑ _b ∈ G, (1 / (Fintype.card (P.B a) : ℝ)) ≤ ((k a : ℝ) - 1) / Fintype.card (P.B a) := by
  have hcard : G.card + 1 ≤ k a := by
    by_contra hlt
    obtain ⟨s, hsG, hs⟩ := Finset.exists_subset_card_eq (show k a ≤ G.card by omega)
    obtain ⟨b, ⟨⟨hb⟩⟩, hbG⟩ := hG ⟨s, hs⟩
    exact hbG (hsG hb)
  have hcard' : (G.card : ℝ) ≤ (k a : ℝ) - 1 := by
    have : ((G.card + 1 : ℕ) : ℝ) ≤ (k a : ℝ) := by exact_mod_cast hcard
    push_cast at this
    linarith
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  exact div_le_div_of_nonneg_right hcard' (Nat.cast_nonneg _)

/-! ## The product form -/

/-- Ask the requests of a list in order. -/
def askAll : List P.A → FreeM P PUnit.{v + 1}
  | [] => FreeM.pure ⟨⟩
  | a :: as => FreeM.liftBind a fun _ => askAll as

/-- On a program that asks a list of requests, the slack is the product of the factors. -/
theorem slack_askAll [∀ a, Nonempty (P.B a)] (obs : P.A → ℝ) (as : List P.A) :
    slack obs (askAll (P := P) as) = (as.map fun a => 1 - obs a).prod := by
  induction as with
  | nil => simp [slack, askAll]
  | cons a as ih =>
    calc slack obs (askAll (P := P) (a :: as))
        = (1 - obs a) * ⨅ _b : P.B a, slack obs (askAll (P := P) as) := rfl
      _ = (1 - obs a) * (as.map fun a => 1 - obs a).prod := by rw [ciInf_const, ih]
      _ = ((a :: as).map fun a => 1 - obs a).prod := by simp

section Axioms

#print axioms wpFold_gameSpec_iff
#print axioms threshold
#print axioms threshold_obs
#print axioms slack_askAll

end Axioms

end Spike
