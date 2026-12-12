import Mathlib
import PolyFun.PFunctor.Display.Free
import PolyFun.PFunctor.Free.WP

/-!
# Experiment 20 (spike): the finder inequality for every family of marks

Spike file, not library code. Experiment 15 proves that a program with no accepting selected
tree accepts with weight at most one minus its slack. This file proves the statement about a
finder: the accepting weight is at most `κ + (1 - κ) * p`, where `κ` is one minus the slack and
`p` is the probability that a finder returns an accepting selected tree. The family of marks
enters through the same hypothesis as in experiment 15, a bound `obs a` on the weight of every
set of answers that contains no marked set.

## One request

Each answer `b` succeeds with probability `p b`, and the answers are independent. A *table* is
the set of answers that succeed.

* `sum_tableWeight_sum_mem` (pointing): a table with one of its successes marked is a marked
  answer that succeeds together with a table of the other answers.
* `findOne`: the finder draws an answer. If it succeeds, the finder tries every other answer
  once, and it succeeds when the answers that succeeded contain a marked set. By pointing this
  is the mean over tables of the weight of a table that contains a marked set.
* `sum_mul_le_obs_add_findOne`: the mean success is at most `obs + (1 - obs) * findOne`. The
  proof is one inequality for each table.

## A program

`findSpec` folds `findOne` over a program with `FreeM.wpFold`. `finder_threshold` is the finder
inequality for a program that may be adaptive, with weights that need not be uniform.
`find_eq_zero` and `threshold_of_finder` recover the threshold of experiment 15 from it.
`finder_threshold_sets` is the instance at sets of `k a` answers with uniform weights.

## Two answers

For the family of two different answers the obstruction is the largest weight of one answer
(`twoAnswers_obs`). `forkOne` draws two answers, and succeeds when both succeed and they differ.
By pointing twice it is the mean over tables of the weight of two ordered marks
(`forkOne_eq_sum_tables`). `sq_le_forkOne_add` is the bound of the forking experiment with the
obstruction in the place of the largest point mass, and `forkOne_le_findOne` says that the
finder succeeds at least as often as the fork.
-/

universe uA uB uC uD v

namespace Spike

open PFunctor Finset

open scoped Classical in
/-- The indicator of a proposition, as a real number. -/
noncomputable def ind (q : Prop) : ℝ := if q then 1 else 0

theorem ind_of {q : Prop} (h : q) : ind q = 1 := by
  classical exact ite_eq_left h

theorem ind_of_not {q : Prop} (h : ¬ q) : ind q = 0 := by
  classical exact ite_eq_right h

theorem ind_nonneg (q : Prop) : 0 ≤ ind q := by
  by_cases h : q
  · rw [ind_of h]; exact zero_le_one
  · rw [ind_of_not h]

theorem ind_le_one (q : Prop) : ind q ≤ 1 := by
  by_cases h : q
  · rw [ind_of h]
  · rw [ind_of_not h]; exact zero_le_one

/-! ## Tables of one request -/

section Table

variable {B : Type*} [DecidableEq B]

/-- The probability that the answers in `R` succeed and the other answers in `s` fail, when
answer `b` succeeds with probability `p b` and the answers are independent. -/
noncomputable def tableWeight (p : B → ℝ) (s R : Finset B) : ℝ :=
  (∏ b ∈ R, p b) * ∏ b ∈ s \ R, (1 - p b)

theorem tableWeight_nonneg {p : B → ℝ} (hp0 : ∀ b, 0 ≤ p b) (hp1 : ∀ b, p b ≤ 1)
    (s R : Finset B) : 0 ≤ tableWeight p s R :=
  mul_nonneg (prod_nonneg fun b _ => hp0 b) (prod_nonneg fun b _ => sub_nonneg.2 (hp1 b))

theorem sum_tableWeight (p : B → ℝ) (s : Finset B) :
    ∑ R ∈ s.powerset, tableWeight p s R = 1 := by
  simp only [tableWeight]
  rw [← prod_add]
  simp

theorem tableWeight_insert (p : B → ℝ) {s T : Finset B} {b : B} (hT : T ⊆ s.erase b) :
    tableWeight p s (insert b T) = p b * tableWeight p (s.erase b) T := by
  have hb : b ∉ T := fun h => notMem_erase b s (hT h)
  have hsd : s \ insert b T = s.erase b \ T := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_erase]
    tauto
  rw [tableWeight, tableWeight, prod_insert hb, hsd, mul_assoc]

/-- **Pointing.** A table with one of its successes marked is a marked answer that succeeds
together with a table of the other answers. -/
theorem sum_tableWeight_sum_mem (p : B → ℝ) (s : Finset B) (h : Finset B → B → ℝ) :
    ∑ R ∈ s.powerset, tableWeight p s R * ∑ b ∈ R, h R b =
      ∑ b ∈ s, p b * ∑ T ∈ (s.erase b).powerset,
        tableWeight p (s.erase b) T * h (insert b T) b := by
  calc ∑ R ∈ s.powerset, tableWeight p s R * ∑ b ∈ R, h R b
      = ∑ R ∈ s.powerset, ∑ b ∈ s, if b ∈ R then tableWeight p s R * h R b else 0 := by
        refine sum_congr rfl fun R hR => ?_
        rw [mul_sum, sum_ite_mem, inter_eq_right.2 (mem_powerset.1 hR)]
    _ = ∑ b ∈ s, ∑ R ∈ s.powerset, if b ∈ R then tableWeight p s R * h R b else 0 := sum_comm
    _ = _ := by
        refine sum_congr rfl fun b hb => ?_
        have hs : s.powerset = (insert b (s.erase b)).powerset := by rw [insert_erase hb]
        have h0 : ∑ T ∈ (s.erase b).powerset,
            (if b ∈ T then tableWeight p s T * h T b else 0) = 0 :=
          sum_eq_zero fun T hT => ite_eq_right fun hbT => notMem_erase b s (mem_powerset.1 hT hbT)
        rw [hs, sum_powerset_insert (notMem_erase b s), h0, zero_add, mul_sum]
        refine sum_congr rfl fun T hT => ?_
        rw [ite_eq_left (mem_insert_self b T), tableWeight_insert p (mem_powerset.1 hT), mul_assoc]

variable [Fintype B]

/-- The mean success is the mean over tables of the weight of the table. -/
theorem sum_mul_eq_sum_tables (w p : B → ℝ) :
    ∑ b, w b * p b = ∑ R ∈ univ.powerset, tableWeight p univ R * ∑ b ∈ R, w b := by
  rw [sum_tableWeight_sum_mem p univ fun _ b => w b]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_mul, sum_tableWeight, one_mul, mul_comm]

/-- The probability that the finder at one request succeeds. It draws an answer with weights
`w`. If that answer succeeds, it tries every other answer once, and it succeeds when the answers
that succeeded contain a marked set. -/
noncomputable def findOne (w p : B → ℝ) (good : Finset B → Prop) : ℝ :=
  ∑ b, w b * (p b * ∑ T ∈ (univ.erase b).powerset,
    tableWeight p (univ.erase b) T * ind (good (insert b T)))

/-- The finder succeeds with the mean over tables of the weight of a table that contains a
marked set. -/
theorem findOne_eq (w p : B → ℝ) (good : Finset B → Prop) :
    findOne w p good =
      ∑ R ∈ univ.powerset, tableWeight p univ R * ∑ b ∈ R, ind (good R) * w b := by
  rw [sum_tableWeight_sum_mem p univ fun R b => ind (good R) * w b]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_left_comm, mul_sum]
  exact congrArg _ (sum_congr rfl fun T _ => by ring)

theorem findOne_nonneg (w p : B → ℝ) (good : Finset B → Prop) (hw0 : ∀ b, 0 ≤ w b)
    (hp0 : ∀ b, 0 ≤ p b) (hp1 : ∀ b, p b ≤ 1) : 0 ≤ findOne w p good :=
  sum_nonneg fun b _ => mul_nonneg (hw0 b) <| mul_nonneg (hp0 b) <| sum_nonneg fun _ _ =>
    mul_nonneg (tableWeight_nonneg hp0 hp1 _ _) (ind_nonneg _)

omit [DecidableEq B] in
theorem sum_le_one_of_subset {w : B → ℝ} (hw0 : ∀ b, 0 ≤ w b) (hw1 : ∑ b, w b ≤ 1)
    (R : Finset B) : ∑ b ∈ R, w b ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ R) fun b _ _ => hw0 b).trans hw1

theorem findOne_le_one (w p : B → ℝ) (good : Finset B → Prop) (hw0 : ∀ b, 0 ≤ w b)
    (hw1 : ∑ b, w b ≤ 1) (hp0 : ∀ b, 0 ≤ p b) (hp1 : ∀ b, p b ≤ 1) : findOne w p good ≤ 1 := by
  rw [findOne_eq]
  have hR : ∀ R : Finset B, ∑ b ∈ R, ind (good R) * w b ≤ 1 := fun R =>
    (sum_le_sum fun b _ => mul_le_of_le_one_left (hw0 b) (ind_le_one _)).trans
      (sum_le_one_of_subset hw0 hw1 R)
  calc ∑ R ∈ univ.powerset, tableWeight p univ R * ∑ b ∈ R, ind (good R) * w b
      ≤ ∑ R ∈ univ.powerset, tableWeight p univ R * 1 :=
        sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hR R) (tableWeight_nonneg hp0 hp1 _ _)
    _ = 1 := by rw [← sum_mul, sum_tableWeight, one_mul]

/-- **The finder inequality at one request.** `obs` bounds the weight of every set of answers
that contains no marked set. The mean success is at most `obs + (1 - obs) * findOne`. -/
theorem sum_mul_le_obs_add_findOne (w p : B → ℝ) (obs : ℝ) (good : Finset B → Prop)
    (hw0 : ∀ b, 0 ≤ w b) (hw1 : ∑ b, w b ≤ 1) (hp0 : ∀ b, 0 ≤ p b) (hp1 : ∀ b, p b ≤ 1)
    (hobs0 : 0 ≤ obs) (hobs : ∀ R : Finset B, ¬ good R → ∑ b ∈ R, w b ≤ obs) :
    ∑ b, w b * p b ≤ obs + (1 - obs) * findOne w p good := by
  -- One inequality for each table.
  have htable : ∀ R : Finset B,
      ∑ b ∈ R, w b ≤ obs + (1 - obs) * ∑ b ∈ R, ind (good R) * w b := by
    intro R
    by_cases hR : good R
    · simp only [ind_of hR, one_mul]
      nlinarith [mul_nonneg hobs0 (sub_nonneg.2 (sum_le_one_of_subset hw0 hw1 R))]
    · simp only [ind_of_not hR, zero_mul, sum_const_zero, mul_zero, add_zero]
      exact hobs R hR
  calc ∑ b, w b * p b
      = ∑ R ∈ univ.powerset, tableWeight p univ R * ∑ b ∈ R, w b := sum_mul_eq_sum_tables w p
    _ ≤ ∑ R ∈ univ.powerset, tableWeight p univ R *
          (obs + (1 - obs) * ∑ b ∈ R, ind (good R) * w b) :=
        sum_le_sum fun R _ =>
          mul_le_mul_of_nonneg_left (htable R) (tableWeight_nonneg hp0 hp1 _ _)
    _ = (∑ R ∈ univ.powerset, tableWeight p univ R) * obs + (1 - obs) *
          ∑ R ∈ univ.powerset, tableWeight p univ R * ∑ b ∈ R, ind (good R) * w b := by
        rw [sum_mul, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun R _ => by ring
    _ = obs + (1 - obs) * findOne w p good := by rw [sum_tableWeight, one_mul, findOne_eq]

end Table

/-! ## A program -/

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-- A set of answers to `a` contains a marked set of the display. -/
def ContainsMarked (S : Display.{uA, uB, uC, uD} P) (a : P.A) (R : Finset (P.B a)) : Prop :=
  ∃ c : S.position a, ∀ b, Nonempty (S.direction a c b) → b ∈ R

/-- Some configuration all of whose marked answers continue (as in experiment 15). -/
def gameSpec (S : Display.{uA, uB, uC, uD} P) : OpSpec P Prop :=
  fun a k => ∃ c : S.position a, ∀ b, Nonempty (S.direction a c b) → k b

variable [∀ a, Fintype (P.B a)]

/-- The expectation for answer weights `w` (as in experiment 15). -/
noncomputable def weightSpec (w : (a : P.A) → P.B a → ℝ) : OpSpec P ℝ :=
  fun a k => ∑ b, w a b * k b

/-- One request keeps the factor `1 - obs a` of the least slack below it (as in experiment
15). -/
noncomputable def slackSpec (obs : P.A → ℝ) : OpSpec P ℝ :=
  fun a k => (1 - obs a) * ⨅ b, k b

/-- The finder at one request, with the finders below the answers as its successes. -/
noncomputable def findSpec [∀ a, DecidableEq (P.B a)] (S : Display.{uA, uB, uC, uD} P)
    (w : (a : P.A) → P.B a → ℝ) : OpSpec P ℝ :=
  fun a k => findOne (w a) k (ContainsMarked S a)

section Program

variable (S : Display.{uA, uB, uC, uD} P) (w : (a : P.A) → P.B a → ℝ) (obs : P.A → ℝ)
  (acc : α → Prop)

/-- The accepting weight of a program. -/
noncomputable abbrev val (t : FreeM P α) : ℝ :=
  t.wpFold (weightSpec w) fun x => ind (acc x)

/-- The slack of a program. -/
noncomputable abbrev slack (t : FreeM P α) : ℝ :=
  t.wpFold (slackSpec obs) fun _ => 1

/-- The probability that the finder returns an accepting selected tree. -/
noncomputable abbrev find [∀ a, DecidableEq (P.B a)] (t : FreeM P α) : ℝ :=
  t.wpFold (findSpec S w) fun x => ind (acc x)

omit [∀ a, Fintype (P.B a)] in
theorem slack_nonneg (hobs1 : ∀ a, obs a ≤ 1) (t : FreeM P α) : 0 ≤ slack obs t := by
  induction t with
  | pure x => simp [slack]
  | lift_bind a r ih =>
    exact mul_nonneg (sub_nonneg.2 (hobs1 a)) (Real.iInf_nonneg ih)

variable [∀ a, DecidableEq (P.B a)]

theorem find_mem (hw0 : ∀ a b, 0 ≤ w a b) (hw1 : ∀ a, ∑ b, w a b = 1) (t : FreeM P α) :
    0 ≤ find S w acc t ∧ find S w acc t ≤ 1 := by
  induction t with
  | pure x => exact ⟨ind_nonneg _, ind_le_one _⟩
  | lift_bind a r ih =>
    exact ⟨findOne_nonneg (w a) _ _ (hw0 a) (fun b => (ih b).1) fun b => (ih b).2,
      findOne_le_one (w a) _ _ (hw0 a) (hw1 a).le (fun b => (ih b).1) fun b => (ih b).2⟩

/-- **The finder inequality.** `obs a` bounds the weight of every set of answers to `a` that
contains no marked set. With `κ` one minus the slack and `p` the probability that the finder
returns an accepting selected tree, the accepting weight is at most `κ + (1 - κ) * p`. -/
theorem finder_threshold (hw0 : ∀ a b, 0 ≤ w a b) (hw1 : ∀ a, ∑ b, w a b = 1)
    (hobs0 : ∀ a, 0 ≤ obs a) (hobs1 : ∀ a, obs a ≤ 1)
    (hobs : ∀ a (G : Finset (P.B a)),
      (∀ c : S.position a, ∃ b, Nonempty (S.direction a c b) ∧ b ∉ G) → ∑ b ∈ G, w a b ≤ obs a)
    (t : FreeM P α) :
    val w acc t ≤ 1 - slack obs t * (1 - find S w acc t) := by
  induction t with
  | pure x =>
    by_cases h : acc x
    · simp [val, slack, find, ind_of h]
    · simp [val, slack, find, ind_of_not h]
  | lift_bind a r ih =>
    set m : ℝ := ⨅ b, slack obs (r b) with hm
    have hm0 : 0 ≤ m := Real.iInf_nonneg fun b => slack_nonneg obs hobs1 (r b)
    have hmle : ∀ b, m ≤ slack obs (r b) := fun b => ciInf_le (Set.finite_range _).bddBelow b
    set f : P.B a → ℝ := fun b => find S w acc (r b) with hf
    have hf0 : ∀ b, 0 ≤ f b := fun b => (find_mem S w acc hw0 hw1 (r b)).1
    have hf1 : ∀ b, f b ≤ 1 := fun b => (find_mem S w acc hw0 hw1 (r b)).2
    -- The request itself: the finder inequality at one request.
    have hone : ∑ b, w a b * f b ≤
        obs a + (1 - obs a) * findOne (w a) f (ContainsMarked S a) :=
      sum_mul_le_obs_add_findOne (w a) f (obs a) (ContainsMarked S a) (hw0 a) (hw1 a).le hf0 hf1
        (hobs0 a) fun R hR => hobs a R fun c => by
          by_contra hc
          push Not at hc
          exact hR ⟨c, hc⟩
    -- Below each answer: the induction hypothesis, with the least slack.
    have hsub : ∀ b, val w acc (r b) ≤ 1 - m * (1 - f b) := fun b => by
      have h1 : 0 ≤ (slack obs (r b) - m) * (1 - f b) :=
        mul_nonneg (sub_nonneg.2 (hmle b)) (sub_nonneg.2 (hf1 b))
      have h2 := ih b
      simp only [hf]
      linarith
    calc val w acc (FreeM.liftBind a r) = ∑ b, w a b * val w acc (r b) := rfl
      _ ≤ ∑ b, w a b * (1 - m * (1 - f b)) :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hsub b) (hw0 a b)
      _ = 1 - m + m * ∑ b, w a b * f b := by
        have hterm : ∀ b, w a b * (1 - m * (1 - f b)) = (1 - m) * w a b + m * (w a b * f b) :=
          fun b => by ring
        simp only [hterm, sum_add_distrib, ← mul_sum, hw1, mul_one]
      _ ≤ 1 - m + m * (obs a + (1 - obs a) * findOne (w a) f (ContainsMarked S a)) := by
        linarith [mul_le_mul_of_nonneg_left hone hm0]
      _ = 1 - (1 - obs a) * m * (1 - findOne (w a) f (ContainsMarked S a)) := by ring
      _ = 1 - slack obs (FreeM.liftBind a r) * (1 - find S w acc (FreeM.liftBind a r)) := rfl

/-- With no accepting selected tree the finder never succeeds. -/
theorem find_eq_zero (t : FreeM P α) (h : ¬ t.wpFold (gameSpec S) acc) :
    find S w acc t = 0 := by
  induction t with
  | pure x => exact ind_of_not h
  | lift_bind a r ih =>
    change findOne (w a) (fun b => find S w acc (r b)) (ContainsMarked S a) = 0
    refine sum_eq_zero fun b _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_eq_zero fun T hT => ?_
    by_cases hgood : ContainsMarked S a (insert b T)
    · obtain ⟨c, hc⟩ := hgood
      -- Some marked answer has no accepting selected tree below it.
      have hex : ∃ b', Nonempty (S.direction a c b') ∧ ¬ (r b').wpFold (gameSpec S) acc := by
        by_contra hne
        push Not at hne
        exact h ⟨c, hne⟩
      obtain ⟨b', hb', hno⟩ := hex
      have hzero : find S w acc (r b') = 0 := ih b' hno
      rcases mem_insert.1 (hc b' hb') with rfl | hmem
      · beta_reduce
        rw [hzero, zero_mul, mul_zero]
      · have : tableWeight (fun b => find S w acc (r b)) (univ.erase b) T = 0 := by
          rw [tableWeight, prod_eq_zero hmem hzero, zero_mul]
        rw [this, zero_mul, mul_zero, mul_zero]
    · rw [ind_of_not hgood, mul_zero, mul_zero, mul_zero]

/-- The threshold of experiment 15, from the finder inequality. -/
theorem threshold_of_finder (hw0 : ∀ a b, 0 ≤ w a b) (hw1 : ∀ a, ∑ b, w a b = 1)
    (hobs0 : ∀ a, 0 ≤ obs a) (hobs1 : ∀ a, obs a ≤ 1)
    (hobs : ∀ a (G : Finset (P.B a)),
      (∀ c : S.position a, ∃ b, Nonempty (S.direction a c b) ∧ b ∉ G) → ∑ b ∈ G, w a b ≤ obs a)
    (t : FreeM P α) (h : ¬ t.wpFold (gameSpec S) acc) :
    val w acc t ≤ 1 - slack obs t := by
  have hfind := finder_threshold S w obs acc hw0 hw1 hobs0 hobs1 hobs t
  rwa [find_eq_zero S w acc t h, sub_zero, mul_one] at hfind

end Program

/-! ## The family of `k` answers -/

/-- The sets of `k a` answers (as in experiment 15). -/
def thresholdDisplay (k : P.A → ℕ) : Display.{uA, uB, uB, 0} P :=
  ⟨fun a => {s : Finset (P.B a) // s.card = k a}, fun _ s b => PLift (b ∈ s.1)⟩

/-- For uniform weights, a set that contains no set of `k a` answers has weight at most
`(k a - 1) / card` (as in experiment 15). -/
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

/-- The finder inequality for sets of `k a` answers with uniform weights. The family supplies
`threshold_obs`, the lemma it supplies to the threshold of experiment 15. -/
theorem finder_threshold_sets [∀ a, DecidableEq (P.B a)] [∀ a, Nonempty (P.B a)] (k : P.A → ℕ)
    (hk : ∀ a, 1 ≤ k a ∧ k a ≤ Fintype.card (P.B a)) (acc : α → Prop) (t : FreeM P α) :
    val (fun a _ => 1 / (Fintype.card (P.B a) : ℝ)) acc t ≤
      1 - slack (fun a => ((k a : ℝ) - 1) / Fintype.card (P.B a)) t *
        (1 - find (thresholdDisplay k) (fun a _ => 1 / (Fintype.card (P.B a) : ℝ)) acc t) := by
  have hcard : ∀ a, (0 : ℝ) < Fintype.card (P.B a) := fun a => by
    exact_mod_cast Fintype.card_pos
  refine finder_threshold _ _ _ acc (fun a _ => by positivity) (fun a => ?_) (fun a => ?_)
    (fun a => ?_) (fun a G hG => threshold_obs k a G hG) t
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self (hcard a).ne']
  · exact div_nonneg (sub_nonneg.2 (by exact_mod_cast (hk a).1)) (hcard a).le
  · rw [div_le_one (hcard a)]
    have : (k a : ℝ) ≤ Fintype.card (P.B a) := by exact_mod_cast (hk a).2
    linarith

/-! ## Two answers -/

section TwoAnswers

variable {B : Type*} [DecidableEq B] [Fintype B]

omit [DecidableEq B] [Fintype B] in
/-- For the family of two different answers, a set that contains no marked set has one answer
at most, so the obstruction is the largest weight of one answer. -/
theorem twoAnswers_obs (w : B → ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ b, w b ≤ c) (R : Finset B)
    (hR : ¬ 1 < R.card) : ∑ b ∈ R, w b ≤ c := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · simpa using hc0
  · have hR' : R = {b} :=
      eq_singleton_iff_unique_mem.2 ⟨hb, fun x hx => card_le_one_iff.1 (not_lt.1 hR) hx hb⟩
    rw [hR', sum_singleton]
    exact hc b

/-- The finder inequality for two different answers. -/
theorem sum_mul_le_add_findOne_two (w p : B → ℝ) (c : ℝ) (hw0 : ∀ b, 0 ≤ w b)
    (hw1 : ∑ b, w b ≤ 1) (hp0 : ∀ b, 0 ≤ p b) (hp1 : ∀ b, p b ≤ 1) (hc0 : 0 ≤ c)
    (hc : ∀ b, w b ≤ c) :
    ∑ b, w b * p b ≤ c + (1 - c) * findOne w p fun R => 1 < R.card :=
  sum_mul_le_obs_add_findOne w p c _ hw0 hw1 hp0 hp1 hc0 (twoAnswers_obs w c hc0 hc)

/-- The fork at one request: draw an answer, and if it succeeds draw a second one. The fork
succeeds when the second answer differs from the first and succeeds. -/
noncomputable def forkOne (w p : B → ℝ) : ℝ :=
  ∑ b₁, w b₁ * p b₁ * ∑ b₂ ∈ univ.erase b₁, w b₂ * p b₂

/-- The bound of the forking experiment at one request: the square of the mean success is at
most the fork plus the obstruction times the mean success. -/
theorem sq_le_forkOne_add (w p : B → ℝ) (c : ℝ) (hw0 : ∀ b, 0 ≤ w b) (hp0 : ∀ b, 0 ≤ p b)
    (hp1 : ∀ b, p b ≤ 1) (hc : ∀ b, w b ≤ c) :
    (∑ b, w b * p b) ^ 2 ≤ forkOne w p + c * ∑ b, w b * p b := by
  have hsplit : ∀ b₁, w b₁ * p b₁ * ∑ b, w b * p b =
      w b₁ * p b₁ * ∑ b₂ ∈ univ.erase b₁, w b₂ * p b₂ + w b₁ * p b₁ * (w b₁ * p b₁) := by
    intro b₁
    rw [← add_sum_erase univ _ (mem_univ b₁)]
    ring
  have hdiag : ∀ b, w b * p b * (w b * p b) ≤ c * (w b * p b) := fun b =>
    mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (hw0 b) (hp1 b)).trans (hc b))
      (mul_nonneg (hw0 b) (hp0 b))
  calc (∑ b, w b * p b) ^ 2 = ∑ b₁, w b₁ * p b₁ * ∑ b, w b * p b := by rw [sq, sum_mul]
    _ = forkOne w p + ∑ b, w b * p b * (w b * p b) := by
      simp only [hsplit, sum_add_distrib, forkOne]
    _ ≤ forkOne w p + ∑ b, c * (w b * p b) :=
      add_le_add le_rfl (sum_le_sum fun b _ => hdiag b)
    _ = forkOne w p + c * ∑ b, w b * p b := by rw [mul_sum]

/-- By pointing twice, the fork is the mean over tables of the weight of two ordered marks. -/
theorem forkOne_eq_sum_tables (w p : B → ℝ) :
    forkOne w p = ∑ R ∈ univ.powerset, tableWeight p univ R *
      ∑ b₁ ∈ R, w b₁ * ∑ b₂ ∈ R.erase b₁, w b₂ := by
  rw [sum_tableWeight_sum_mem p univ fun R b₁ => w b₁ * ∑ b₂ ∈ R.erase b₁, w b₂]
  refine sum_congr rfl fun b₁ _ => ?_
  have hinner : ∑ T ∈ (univ.erase b₁).powerset, tableWeight p (univ.erase b₁) T *
      (w b₁ * ∑ b₂ ∈ (insert b₁ T).erase b₁, w b₂) =
        w b₁ * ∑ b₂ ∈ univ.erase b₁, w b₂ * p b₂ := by
    calc _ = ∑ T ∈ (univ.erase b₁).powerset,
          w b₁ * (tableWeight p (univ.erase b₁) T * ∑ b₂ ∈ T, w b₂) := by
          refine sum_congr rfl fun T hT => ?_
          rw [erase_insert fun h => notMem_erase b₁ univ (mem_powerset.1 hT h)]
          ring
      _ = w b₁ * ∑ T ∈ (univ.erase b₁).powerset,
          tableWeight p (univ.erase b₁) T * ∑ b₂ ∈ T, w b₂ := by rw [mul_sum]
      _ = w b₁ * ∑ b₂ ∈ univ.erase b₁, w b₂ * p b₂ := by
          rw [sum_tableWeight_sum_mem p (univ.erase b₁) fun _ b₂ => w b₂]
          refine congrArg _ (sum_congr rfl fun b₂ _ => ?_)
          rw [← sum_mul, sum_tableWeight, one_mul, mul_comm]
  rw [hinner]
  ring

/-- The finder for two different answers succeeds at least as often as the fork. -/
theorem forkOne_le_findOne (w p : B → ℝ) (hw0 : ∀ b, 0 ≤ w b) (hw1 : ∑ b, w b ≤ 1)
    (hp0 : ∀ b, 0 ≤ p b) (hp1 : ∀ b, p b ≤ 1) :
    forkOne w p ≤ findOne w p fun R => 1 < R.card := by
  rw [forkOne_eq_sum_tables, findOne_eq]
  refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (tableWeight_nonneg hp0 hp1 _ _)
  by_cases hR : 1 < R.card
  · simp only [ind_of hR, one_mul]
    exact sum_le_sum fun b₁ _ =>
      mul_le_of_le_one_right (hw0 b₁) (sum_le_one_of_subset hw0 hw1 _)
  · simp only [ind_of_not hR, zero_mul, sum_const_zero]
    refine (sum_eq_zero fun b₁ hb₁ => ?_).le
    have hempty : R.erase b₁ = ∅ := card_eq_zero.1 (by rw [card_erase_of_mem hb₁]; omega)
    rw [hempty, sum_empty, mul_zero]

end TwoAnswers

section Axioms

#print axioms sum_tableWeight_sum_mem
#print axioms sum_mul_le_obs_add_findOne
#print axioms finder_threshold
#print axioms threshold_of_finder
#print axioms finder_threshold_sets
#print axioms sq_le_forkOne_add
#print axioms forkOne_eq_sum_tables
#print axioms forkOne_le_findOne

end Axioms

end Spike
