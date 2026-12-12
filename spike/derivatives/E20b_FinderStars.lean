/-!
# Experiment 20, second family (spike): the finder inequality for coordinate stars

Spike file, not library code. It uses `E20_Finder.lean` and `E15b_Stars.lean`, and spike files
cannot import one another. To compile it, join the three files and compile the result:

```
{ cat spike/derivatives/E20_Finder.lean; grep -v '^import ' spike/derivatives/E15b_Stars.lean;
  cat spike/derivatives/E20b_FinderStars.lean; } > /tmp/StarsCheck.lean
lake env lean /tmp/StarsCheck.lean
```

`sum_mul_le_add_findOne_stars` is the finder inequality at one request for coordinate stars with
uniform weights. The family supplies `starFree_density`, the lemma it supplies to the threshold
of experiment 15, with no change.
-/

namespace Spike

open Finset

/-- The finder inequality at one request for coordinate stars with uniform weights. -/
theorem sum_mul_le_add_findOne_stars {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] (k : ι → ℕ)
    (hk : ∀ i, 1 ≤ k i) (p : ((i : ι) → X i) → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) :
    ∑ x, (1 / (Fintype.card ((i : ι) → X i) : ℝ)) * p x ≤
      (∑ i, ((k i : ℝ) - 1) / Fintype.card (X i)) +
        (1 - ∑ i, ((k i : ℝ) - 1) / Fintype.card (X i)) *
          findOne (fun _ => 1 / (Fintype.card ((i : ι) → X i) : ℝ)) p
            (fun R => ∃ s : Star X k, ∀ i, s.arm i ⊆ R) := by
  have hN : (0 : ℝ) < Fintype.card ((i : ι) → X i) := by exact_mod_cast Fintype.card_pos
  refine sum_mul_le_obs_add_findOne _ p _ _ (fun _ => by positivity) ?_ hp0 hp1 ?_
    fun R hR => ?_
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hN.ne']
  · exact sum_nonneg fun i _ =>
      div_nonneg (sub_nonneg.2 (by exact_mod_cast hk i)) (Nat.cast_nonneg _)
  · rw [sum_const, nsmul_eq_mul, mul_one_div]
    exact starFree_density k hk R fun s => by
      by_contra h
      push Not at h
      exact hR ⟨s, h⟩

#print axioms sum_mul_le_add_findOne_stars

end Spike
