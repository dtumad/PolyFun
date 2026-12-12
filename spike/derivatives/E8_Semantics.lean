import PolyFun.PFunctor.Free.Cursor
import ToCslib.Data.PFunctor.Free.Basic
import PolyFun.PFunctor.Free.Measure.Lintegral
import Mathlib.Algebra.Order.Chebyshev

/-!
# Experiment 8 (spike): expectation through contexts, and the fork at a cut

Spike file, not library code. It tests five statements about the fold `wpFold` of a free program.

* For any per-operation spec, a context reads as a map on values, and the fold of a plugged
  program is that map applied to the fold of the subtree (`wpFold_plug`).
* In the integral reading that map is affine: its slope is the probability of the answers along
  the context (`wpFold_plug_lintegral`). Two programs that differ only below a hole differ by at
  most that probability times the value at the hole (`wpFold_plug_le_add`).
* The square passes through the fold (`sq_wpFold_le`), so for a program cut as a prefix followed
  by a residual, the squared expectation is at most the expectation of running the residual twice
  from the same prefix (`sq_wpFold_bind_le_forkAt`). This holds for all subprobability answer
  measures, with no measurability, decidability or finiteness hypothesis.
* When the cut is at a query, the two runs either give the same answer there or different ones.
  The different-answer part is the fork, and the same-answer part is at most the largest point
  mass of the answer measure times the expectation (`sq_wpFold_le_forkAtQuery_add`).
* Summing over a finite family of cuts gives the forking bound for any answer measures
  (`forking_bound`). A cut is any prefix of the program that returns what is left; cutting after a
  number of answers (`forking_bound_depth`) and cutting by a rule on cursors
  (`forking_bound_rules`) are instances. The proof is three lemmas: the shared prefix
  (`wpFold_prefix`), two completions (`wpFold_forkAfter`), and the weighted diagonal
  (`sq_headValue_le`).
-/

universe uA uB v w

namespace Spike

open PFunctor PFunctor.FreeM MeasureTheory
open scoped ENNReal

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-! ## Contexts (as in experiment 4) -/

/-- The derivative: a position with one direction taken out. -/
@[implicit_reducible] def deriv (P : PFunctor.{uA, uB}) : PFunctor.{max uA uB, uB} :=
  ⟨P.Idx, fun i => {b : P.B i.1 // b ≠ i.2}⟩

/-- One frame of context: a query, the answer taken, and the subtrees at the other answers. -/
abbrev Frame (P : PFunctor.{uA, uB}) (α : Type v) : Type (max uA uB v) :=
  (deriv P).Obj (FreeM P α)

/-- A context: the frames from the root down to the hole. -/
abbrev Context (P : PFunctor.{uA, uB}) (α : Type v) : Type (max uA uB v) :=
  List (Frame P α)

/-- Plug a subtree into a frame. -/
def plugFrame [∀ a, DecidableEq (P.B a)] (fr : Frame P α) (x : FreeM P α) : FreeM P α :=
  FreeM.liftBind fr.1.1 fun b => if h : b = fr.1.2 then x else fr.2 ⟨b, h⟩

/-- Plug a subtree into a context. -/
def plug [∀ a, DecidableEq (P.B a)] : Context P α → FreeM P α → FreeM P α
  | [], r => r
  | fr :: ctx, r => plugFrame fr (plug ctx r)

/-! ## The fold through a context, for any spec -/

section Fold

variable {l : Type w}

/-- The reading of a frame: the value at its query as a function of the value at the hole. -/
def frameFold [∀ a, DecidableEq (P.B a)] (Φ : OpSpec P l) (post : α → l) (fr : Frame P α)
    (x : l) : l :=
  Φ fr.1.1 fun b => if h : b = fr.1.2 then x else wpFold Φ (fr.2 ⟨b, h⟩) post

/-- The reading of a context: the value at the root as a function of the value at the hole. -/
def ctxFold [∀ a, DecidableEq (P.B a)] (Φ : OpSpec P l) (post : α → l) : Context P α → l → l
  | [], x => x
  | fr :: ctx, x => frameFold Φ post fr (ctxFold Φ post ctx x)

theorem wpFold_plugFrame [∀ a, DecidableEq (P.B a)] (Φ : OpSpec P l) (post : α → l)
    (fr : Frame P α) (r : FreeM P α) :
    wpFold Φ (plugFrame fr r) post = frameFold Φ post fr (wpFold Φ r post) := by
  change Φ fr.1.1 (fun b => wpFold Φ (if h : b = fr.1.2 then r else fr.2 ⟨b, h⟩) post) = _
  refine congrArg (Φ fr.1.1) (funext fun b => ?_)
  split <;> rfl

/-- **The fold of a plugged program** is the reading of the context applied to the fold of the
subtree. This holds for every spec. -/
theorem wpFold_plug [∀ a, DecidableEq (P.B a)] (Φ : OpSpec P l) (post : α → l)
    (ctx : Context P α) (r : FreeM P α) :
    wpFold Φ (plug ctx r) post = ctxFold Φ post ctx (wpFold Φ r post) := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih => rw [plug, wpFold_plugFrame, ih, ctxFold]

/-! ### A context is a program with one hole leaf -/

/-- A frame as a program: the answer taken leads on, the other answers finish as before. -/
def frameProgram [∀ a, DecidableEq (P.B a)] (fr : Frame P α) (x : FreeM P (Option α)) :
    FreeM P (Option α) :=
  FreeM.liftBind fr.1.1 fun b =>
    if h : b = fr.1.2 then x else (fr.2 ⟨b, h⟩).bind fun y => pure (some y)

/-- A context as a program: it returns `none` at the hole and `some y` at every other leaf. -/
def ctxProgram [∀ a, DecidableEq (P.B a)] : Context P α → FreeM P (Option α)
  | [] => pure none
  | fr :: ctx => frameProgram fr (ctxProgram ctx)

/-- **Plugging is sequencing.** Plugging a subtree into a context runs the context and continues
with the subtree at the hole. -/
theorem plug_eq_bind [∀ a, DecidableEq (P.B a)] (ctx : Context P α) (r : FreeM P α) :
    plug ctx r = (ctxProgram ctx).bind fun o => o.elim r pure := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih =>
    change FreeM.liftBind fr.1.1 (fun b => if h : b = fr.1.2 then plug ctx r else fr.2 ⟨b, h⟩) =
      FreeM.liftBind fr.1.1 fun b =>
        (if h : b = fr.1.2 then ctxProgram ctx
          else (fr.2 ⟨b, h⟩).bind fun y => pure (some y)).bind fun o => o.elim r pure
    refine congrArg (FreeM.liftBind fr.1.1) (funext fun b => ?_)
    split
    · exact ih
    · rw [FreeM.bind_assoc]
      exact (FreeM.bind_pure _).symm

/-- The reading of a context is the fold of its program, with the hole valued `x`. -/
theorem ctxFold_eq_wpFold_ctxProgram [∀ a, DecidableEq (P.B a)] (Φ : OpSpec P l) (post : α → l)
    (ctx : Context P α) (x : l) :
    ctxFold Φ post ctx x = wpFold Φ (ctxProgram ctx) fun o => o.elim x post := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih =>
    change Φ fr.1.1 (fun b => if h : b = fr.1.2 then ctxFold Φ post ctx x
        else wpFold Φ (fr.2 ⟨b, h⟩) post) =
      Φ fr.1.1 fun b => wpFold Φ (if h : b = fr.1.2 then ctxProgram ctx
        else (fr.2 ⟨b, h⟩).bind fun y => pure (some y)) fun o => o.elim x post
    refine congrArg (Φ fr.1.1) (funext fun b => ?_)
    split
    · exact ih
    · rw [wpFold_bind']
      rfl

end Fold

/-! ## The integral reading of a context is affine -/

section Affine

variable [∀ a, MeasurableSpace (P.B a)] (ν : (a : P.A) → Measure (P.B a))

/-- The probability of the answers along a context. -/
noncomputable def reach : Context P α → ℝ≥0∞
  | [] => 1
  | fr :: ctx => ν fr.1.1 {fr.1.2} * reach ctx

/-- What the siblings of one frame contribute to the expectation. -/
noncomputable def frameOff [∀ a, DecidableEq (P.B a)] (post : α → ℝ≥0∞) (fr : Frame P α) :
    ℝ≥0∞ :=
  ∫⁻ b in {fr.1.2}ᶜ,
    (if h : b = fr.1.2 then 0 else wpFold (OpSpec.lintegral ν) (fr.2 ⟨b, h⟩) post) ∂ν fr.1.1

/-- What the runs that leave the context contribute to the expectation. -/
noncomputable def offPath [∀ a, DecidableEq (P.B a)] (post : α → ℝ≥0∞) : Context P α → ℝ≥0∞
  | [] => 0
  | fr :: ctx => ν fr.1.1 {fr.1.2} * offPath post ctx + frameOff ν post fr

theorem frameFold_lintegral [∀ a, DecidableEq (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
    (post : α → ℝ≥0∞) (fr : Frame P α) (x : ℝ≥0∞) :
    frameFold (OpSpec.lintegral ν) post fr x = ν fr.1.1 {fr.1.2} * x + frameOff ν post fr := by
  unfold frameFold frameOff
  rw [OpSpec.lintegral_apply, ← lintegral_add_compl _ (measurableSet_singleton fr.1.2),
    lintegral_singleton]
  simp only [dite_true]
  rw [mul_comm]
  congr 1
  refine setLIntegral_congr_fun (measurableSet_singleton _).compl fun b hb => ?_
  have hb' : b ≠ fr.1.2 := hb
  simp [hb']

theorem ctxFold_lintegral [∀ a, DecidableEq (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
    (post : α → ℝ≥0∞) (ctx : Context P α) (x : ℝ≥0∞) :
    ctxFold (OpSpec.lintegral ν) post ctx x = reach ν ctx * x + offPath ν post ctx := by
  induction ctx with
  | nil => simp [ctxFold, reach, offPath]
  | cons fr ctx ih =>
    rw [ctxFold, ih, frameFold_lintegral, reach, offPath]
    ring

/-- **The expectation is affine in the value at a hole**, and its slope is the probability of
the answers along the context. -/
theorem wpFold_plug_lintegral [∀ a, DecidableEq (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
    (post : α → ℝ≥0∞) (ctx : Context P α) (r : FreeM P α) :
    wpFold (OpSpec.lintegral ν) (plug ctx r) post =
      reach ν ctx * wpFold (OpSpec.lintegral ν) r post + offPath ν post ctx := by
  rw [wpFold_plug, ctxFold_lintegral]

/-- Replacing the subtree at a hole: the two expectations differ exactly by the reach
probability times the difference at the hole, written without subtraction. -/
theorem wpFold_plug_add_swap [∀ a, DecidableEq (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
    (post : α → ℝ≥0∞) (ctx : Context P α) (r r' : FreeM P α) :
    wpFold (OpSpec.lintegral ν) (plug ctx r) post +
        reach ν ctx * wpFold (OpSpec.lintegral ν) r' post =
      wpFold (OpSpec.lintegral ν) (plug ctx r') post +
        reach ν ctx * wpFold (OpSpec.lintegral ν) r post := by
  rw [wpFold_plug_lintegral, wpFold_plug_lintegral]
  ring

/-- **Identical until the hole.** Two programs that differ only below a hole differ by at most
the probability of reaching the hole times the value there. -/
theorem wpFold_plug_le_add [∀ a, DecidableEq (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
    (post : α → ℝ≥0∞) (ctx : Context P α) (r r' : FreeM P α) :
    wpFold (OpSpec.lintegral ν) (plug ctx r) post ≤
      wpFold (OpSpec.lintegral ν) (plug ctx r') post +
        reach ν ctx * wpFold (OpSpec.lintegral ν) r post := by
  rw [← wpFold_plug_add_swap]
  exact le_self_add

/-- The fold of the zero postcondition is zero, for all answer measures. -/
theorem wpFold_zero (t : FreeM P α) : wpFold (OpSpec.lintegral ν) t (fun _ => 0) = 0 := by
  simpa using wpFold_lintegral_const_mul' ν t ENNReal.zero_ne_top fun _ => 0

theorem offPath_zero [∀ a, DecidableEq (P.B a)] (ctx : Context P α) :
    offPath ν (fun _ => 0) ctx = 0 := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih => simp [offPath, frameOff, ih, wpFold_zero]

/-- **The slope is the probability of the hole**: the probability that the context, run as a
program, ends at its hole. -/
theorem reach_eq_wpFold_ctxProgram [∀ a, DecidableEq (P.B a)]
    [∀ a, MeasurableSingletonClass (P.B a)] (ctx : Context P α) :
    reach ν ctx = wpFold (OpSpec.lintegral ν) (ctxProgram ctx) fun o => o.elim 1 fun _ => 0 := by
  rw [← ctxFold_eq_wpFold_ctxProgram, ctxFold_lintegral, offPath_zero, mul_one, add_zero]

end Affine

/-! ## The square passes through the fold -/

theorem two_mul_mul_le_sq_add_sq (a b : ℝ≥0∞) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  rcases eq_or_ne b ∞ with rfl | hb
  · simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast two_mul_le_add_sq a b

/-- Under a measure of total mass at most one, the square of an integral is at most the integral
of the square. No measurability hypothesis: the lower integral is enough. -/
theorem sq_lintegral_le {β : Type*} [MeasurableSpace β] (μ : Measure β) (hμ : μ Set.univ ≤ 1)
    (f : β → ℝ≥0∞) : (∫⁻ b, f b ∂μ) ^ 2 ≤ ∫⁻ b, f b ^ 2 ∂μ := by
  have hconst : ∀ t : ℝ≥0∞, ∫⁻ _, t ∂μ ≤ t := fun t => by
    rw [lintegral_const]
    exact mul_le_of_le_one_right' hμ
  generalize hc : ∫⁻ b, f b ∂μ = c
  rcases eq_or_ne c ∞ with rfl | hfin
  · have h1 : ∀ b, f b ≤ f b ^ 2 + 1 := fun b => by
      rcases le_total (f b) 1 with h | h
      · exact h.trans le_add_self
      · calc f b = f b * 1 := (mul_one _).symm
          _ ≤ f b * f b := mul_le_mul' le_rfl h
          _ = f b ^ 2 := (sq _).symm
          _ ≤ f b ^ 2 + 1 := le_self_add
    have h2 : (∞ : ℝ≥0∞) ≤ ∫⁻ b, f b ^ 2 ∂μ + 1 :=
      calc (∞ : ℝ≥0∞) = ∫⁻ b, f b ∂μ := hc.symm
        _ ≤ ∫⁻ b, (f b ^ 2 + 1) ∂μ := lintegral_mono h1
        _ = ∫⁻ b, f b ^ 2 ∂μ + ∫⁻ _, 1 ∂μ := lintegral_add_right _ measurable_const
        _ ≤ ∫⁻ b, f b ^ 2 ∂μ + 1 := add_le_add le_rfl (hconst 1)
    have h3 : ∫⁻ b, f b ^ 2 ∂μ = ∞ := by
      by_contra h
      exact (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr h, ENNReal.one_lt_top⟩).not_ge h2
    rw [h3]
    exact le_top
  · have h1 : 2 * c * c ≤ ∫⁻ b, f b ^ 2 ∂μ + c ^ 2 :=
      calc 2 * c * c = 2 * c * ∫⁻ b, f b ∂μ := by rw [hc]
        _ = ∫⁻ b, 2 * c * f b ∂μ :=
          (lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin)).symm
        _ ≤ ∫⁻ b, (f b ^ 2 + c ^ 2) ∂μ := lintegral_mono fun b => by
          rw [add_comm]
          exact two_mul_mul_le_sq_add_sq c (f b)
        _ = ∫⁻ b, f b ^ 2 ∂μ + ∫⁻ _, c ^ 2 ∂μ := lintegral_add_right _ measurable_const
        _ ≤ ∫⁻ b, f b ^ 2 ∂μ + c ^ 2 := add_le_add le_rfl (hconst _)
    have h2 : c ^ 2 + c ^ 2 ≤ ∫⁻ b, f b ^ 2 ∂μ + c ^ 2 := by
      calc c ^ 2 + c ^ 2 = 2 * c * c := by ring
        _ ≤ _ := h1
    exact (ENNReal.add_le_add_iff_right (ENNReal.pow_ne_top hfin)).mp h2

section Fork

variable [∀ a, MeasurableSpace (P.B a)] (ν : (a : P.A) → Measure (P.B a))

/-- **The square passes through the fold.** Under subprobability answers, the square of an
expectation is at most the expectation of the square. -/
theorem sq_wpFold_le [∀ a, IsSubprobabilityMeasure (ν a)] (t : FreeM P α) (f : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) t f ^ 2 ≤ wpFold (OpSpec.lintegral ν) t fun x => f x ^ 2 := by
  induction t with
  | pure x => exact le_rfl
  | lift_bind a cont ih =>
    change (∫⁻ b, wpFold (OpSpec.lintegral ν) (cont b) f ∂ν a) ^ 2 ≤
      ∫⁻ b, wpFold (OpSpec.lintegral ν) (cont b) (fun x => f x ^ 2) ∂ν a
    exact (sq_lintegral_le _ (measure_univ_le (ν a)) _).trans (lintegral_mono ih)

/-- Scaling on the left passes into the fold, for all answer measures. -/
theorem mul_wpFold_le (c : ℝ≥0∞) (t : FreeM P α) (f : α → ℝ≥0∞) :
    c * wpFold (OpSpec.lintegral ν) t f ≤ wpFold (OpSpec.lintegral ν) t fun x => c * f x := by
  induction t with
  | pure x => exact le_rfl
  | lift_bind a cont ih =>
    change c * ∫⁻ b, wpFold (OpSpec.lintegral ν) (cont b) f ∂ν a ≤
      ∫⁻ b, wpFold (OpSpec.lintegral ν) (cont b) (fun x => c * f x) ∂ν a
    exact (lintegral_const_mul_le c _).trans (lintegral_mono ih)

/-- Scaling on the right passes into the fold, for all answer measures. -/
theorem wpFold_mul_le (c : ℝ≥0∞) (t : FreeM P α) (f : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) t f * c ≤ wpFold (OpSpec.lintegral ν) t fun x => f x * c := by
  simpa only [mul_comm] using mul_wpFold_le ν c t f

/-- Run the prefix once and the residual twice, from the same prefix. -/
def forkAt {β : Type w} (pre : FreeM P β) (res : β → FreeM P α) : FreeM P (α × α) :=
  pre.bind fun x => (res x).bind fun y₁ => (res x).bind fun y₂ => FreeM.pure (y₁, y₂)

/-- **The two-replay inequality at a cut.** For a program cut as a prefix followed by a
residual, the squared expectation is at most the expectation that two runs of the residual from
the same prefix both succeed. This holds for all subprobability answer measures. -/
theorem sq_wpFold_bind_le_forkAt [∀ a, IsSubprobabilityMeasure (ν a)] {β : Type w}
    (pre : FreeM P β) (res : β → FreeM P α) (S : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) (pre.bind res) S ^ 2 ≤
      wpFold (OpSpec.lintegral ν) (forkAt pre res) fun y => S y.1 * S y.2 := by
  rw [wpFold_bind', forkAt, wpFold_bind']
  refine (sq_wpFold_le ν pre _).trans (wpFold_mono (OpSpec.lintegral_mono ν) pre fun x => ?_)
  rw [wpFold_bind']
  calc wpFold (OpSpec.lintegral ν) (res x) S ^ 2
      = wpFold (OpSpec.lintegral ν) (res x) S * wpFold (OpSpec.lintegral ν) (res x) S := sq _
    _ ≤ wpFold (OpSpec.lintegral ν) (res x) fun y₁ =>
          S y₁ * wpFold (OpSpec.lintegral ν) (res x) S := wpFold_mul_le ν _ _ _
    _ ≤ wpFold (OpSpec.lintegral ν) (res x) fun y₁ =>
          wpFold (OpSpec.lintegral ν) (res x) fun y₂ => S y₁ * S y₂ :=
        wpFold_mono (OpSpec.lintegral_mono ν) _ fun y₁ => mul_wpFold_le ν _ _ _
    _ = _ := by
        simp only [wpFold_bind']
        rfl

/-! ## A cut at a query: the same answer, or a fork -/

/-- The square of an integral splits into the pairs of distinct points and the diagonal, and the
diagonal is at most the largest point mass times the integral. -/
theorem sq_lintegral_le_offDiag_add {β : Type*} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (μ : Measure β) (c : ℝ≥0∞) (hc : ∀ b, μ {b} ≤ c) (g : β → ℝ≥0∞) (hg : ∀ b, g b ≤ 1) :
    (∫⁻ b, g b ∂μ) ^ 2 ≤
      (∫⁻ b₁, ∫⁻ b₂ in {b₁}ᶜ, g b₁ * g b₂ ∂μ ∂μ) + c * ∫⁻ b, g b ∂μ := by
  have hsplit : ∀ b₁, g b₁ * ∫⁻ b, g b ∂μ ≤ (∫⁻ b₂ in {b₁}ᶜ, g b₁ * g b₂ ∂μ) + c * g b₁ := by
    intro b₁
    have h1 : ∫⁻ b, g b ∂μ = g b₁ * μ {b₁} + ∫⁻ b₂ in {b₁}ᶜ, g b₂ ∂μ := by
      rw [← lintegral_add_compl g (measurableSet_singleton b₁), lintegral_singleton]
    have h2 : ∫⁻ b₂ in {b₁}ᶜ, g b₁ * g b₂ ∂μ = g b₁ * ∫⁻ b₂ in {b₁}ᶜ, g b₂ ∂μ :=
      lintegral_const_mul _ Measurable.of_discrete
    rw [h1, h2, mul_add, add_comm]
    refine add_le_add le_rfl ?_
    calc g b₁ * (g b₁ * μ {b₁}) ≤ 1 * (g b₁ * c) :=
          mul_le_mul' (hg b₁) (mul_le_mul' le_rfl (hc b₁))
      _ = c * g b₁ := by ring
  calc (∫⁻ b, g b ∂μ) ^ 2 = (∫⁻ b, g b ∂μ) * ∫⁻ b, g b ∂μ := sq _
    _ ≤ ∫⁻ b₁, g b₁ * ∫⁻ b, g b ∂μ ∂μ := lintegral_mul_const_le _ _
    _ ≤ ∫⁻ b₁, ((∫⁻ b₂ in {b₁}ᶜ, g b₁ * g b₂ ∂μ) + c * g b₁) ∂μ := lintegral_mono hsplit
    _ = (∫⁻ b₁, ∫⁻ b₂ in {b₁}ᶜ, g b₁ * g b₂ ∂μ ∂μ) + ∫⁻ b₁, c * g b₁ ∂μ :=
        lintegral_add_left Measurable.of_discrete _
    _ = _ := by rw [lintegral_const_mul _ Measurable.of_discrete]

/-- Under subprobability answers, a postcondition at most one folds to at most one. -/
theorem wpFold_le_one [∀ a, IsSubprobabilityMeasure (ν a)] (t : FreeM P α) (S : α → ℝ≥0∞)
    (hS : ∀ y, S y ≤ 1) : wpFold (OpSpec.lintegral ν) t S ≤ 1 :=
  (wpFold_mono (OpSpec.lintegral_mono ν) t hS).trans (wpFold_lintegral_const_le ν t 1)

/-- The expectation that two runs from the same prefix give different answers at the cut query
and both succeed, written as an integral over pairs of distinct answers. -/
noncomputable def forkValue {β : Type w} (a : β → P.A) (next : (x : β) → P.B (a x) → FreeM P α)
    (S : α → ℝ≥0∞) (x : β) : ℝ≥0∞ :=
  ∫⁻ b₁, ∫⁻ b₂ in {b₁}ᶜ, wpFold (OpSpec.lintegral ν) (next x b₁) S *
    wpFold (OpSpec.lintegral ν) (next x b₂) S ∂ν (a x) ∂ν (a x)

/-- **The fork at a query, for any answer measures.** For a program cut at a query, the squared
expectation is at most the expectation of a fork with different answers at that query, plus the
largest point mass of the answer measure times the expectation. -/
theorem sq_wpFold_le_forkValue_add [∀ a, DiscreteMeasurableSpace (P.B a)]
    [∀ a, IsSubprobabilityMeasure (ν a)] {β : Type w} (pre : FreeM P β) (a : β → P.A)
    (next : (x : β) → P.B (a x) → FreeM P α) (S : α → ℝ≥0∞) (hS : ∀ y, S y ≤ 1) (c : ℝ≥0∞)
    (hc : ∀ x b, ν (a x) {b} ≤ c) :
    wpFold (OpSpec.lintegral ν) (pre.bind fun x => FreeM.liftBind (a x) (next x)) S ^ 2 ≤
      wpFold (OpSpec.lintegral ν) pre (forkValue ν a next S) +
        c * wpFold (OpSpec.lintegral ν) (pre.bind fun x => FreeM.liftBind (a x) (next x)) S := by
  rw [wpFold_bind']
  calc wpFold (OpSpec.lintegral ν) pre
          (fun x => wpFold (OpSpec.lintegral ν) (FreeM.liftBind (a x) (next x)) S) ^ 2
      ≤ wpFold (OpSpec.lintegral ν) pre
          (fun x => wpFold (OpSpec.lintegral ν) (FreeM.liftBind (a x) (next x)) S ^ 2) :=
        sq_wpFold_le ν pre _
    _ ≤ wpFold (OpSpec.lintegral ν) pre (fun x => forkValue ν a next S x +
          c * wpFold (OpSpec.lintegral ν) (FreeM.liftBind (a x) (next x)) S) :=
        wpFold_mono (OpSpec.lintegral_mono ν) pre fun x =>
          sq_lintegral_le_offDiag_add (ν (a x)) c (hc x)
            (fun b => wpFold (OpSpec.lintegral ν) (next x b) S)
            (fun b => wpFold_le_one ν (next x b) S hS)
    _ = _ := by rw [wpFold_lintegral_add, wpFold_lintegral_const_mul]

/-- What a fork at a query returns: the prefix result, and each run's answer and result. -/
abbrev ForkOut {β : Type w} (a : β → P.A) (α : Type v) : Type (max w uB v) :=
  (x : β) × (P.B (a x) × α) × (P.B (a x) × α)

/-- Run the prefix once, then answer the cut query twice and continue from each answer. -/
def forkAtQuery {β : Type w} (pre : FreeM P β) (a : β → P.A)
    (next : (x : β) → P.B (a x) → FreeM P α) : FreeM P (ForkOut a α) :=
  pre.bind fun x => FreeM.liftBind (a x) fun b₁ => (next x b₁).bind fun y₁ =>
    FreeM.liftBind (a x) fun b₂ => (next x b₂).bind fun y₂ =>
      pure (⟨x, (b₁, y₁), (b₂, y₂)⟩ : ForkOut a α)

/-- The fork event: the two runs gave different answers at the cut query and both succeed. -/
noncomputable def forkPost [∀ a, DecidableEq (P.B a)] {β : Type w} (a : β → P.A) (S : α → ℝ≥0∞)
    (z : ForkOut a α) : ℝ≥0∞ :=
  if z.2.1.1 = z.2.2.1 then 0 else S z.2.1.2 * S z.2.2.2

theorem lintegral_ite_eq_left {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    [DecidableEq β] (μ : Measure β) (b₁ : β) (F : β → ℝ≥0∞) :
    ∫⁻ b₂, (if b₁ = b₂ then 0 else F b₂) ∂μ = ∫⁻ b₂ in {b₁}ᶜ, F b₂ ∂μ := by
  rw [← lintegral_add_compl (μ := μ) _ (measurableSet_singleton b₁), lintegral_singleton]
  simp only [ite_true, zero_mul, zero_add]
  refine setLIntegral_congr_fun (measurableSet_singleton b₁).compl fun b hb => ?_
  have hb' : b₁ ≠ b := fun h => hb h.symm
  simp [hb']

/-- The fork program's expectation of the fork event is the integral over pairs of distinct
answers. -/
theorem wpFold_forkAtQuery [∀ a, DecidableEq (P.B a)] [∀ a, DiscreteMeasurableSpace (P.B a)]
    {β : Type w} (pre : FreeM P β) (a : β → P.A) (next : (x : β) → P.B (a x) → FreeM P α)
    (S : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) (forkAtQuery pre a next) (forkPost a S) =
      wpFold (OpSpec.lintegral ν) pre (forkValue ν a next S) := by
  rw [forkAtQuery, wpFold_bind']
  refine congrArg (wpFold (OpSpec.lintegral ν) pre) (funext fun x => ?_)
  have inner : ∀ b₁ y₁, wpFold (OpSpec.lintegral ν)
      (FreeM.liftBind (a x) fun b₂ => (next x b₂).bind fun y₂ =>
        pure (⟨x, (b₁, y₁), (b₂, y₂)⟩ : ForkOut a α)) (forkPost a S) =
      S y₁ * ∫⁻ b₂ in {b₁}ᶜ, wpFold (OpSpec.lintegral ν) (next x b₂) S ∂ν (a x) := by
    intro b₁ y₁
    have h : ∀ b₂, wpFold (OpSpec.lintegral ν)
        ((next x b₂).bind fun y₂ => pure (⟨x, (b₁, y₁), (b₂, y₂)⟩ : ForkOut a α))
          (forkPost a S) =
        if b₁ = b₂ then 0 else S y₁ * wpFold (OpSpec.lintegral ν) (next x b₂) S := by
      intro b₂
      rw [wpFold_bind']
      change wpFold (OpSpec.lintegral ν) (next x b₂)
        (fun y₂ => if b₁ = b₂ then 0 else S y₁ * S y₂) = _
      split_ifs with hb
      · exact wpFold_zero ν _
      · exact wpFold_lintegral_const_mul ν _ _ _
    change ∫⁻ b₂, wpFold (OpSpec.lintegral ν)
      ((next x b₂).bind fun y₂ => pure (⟨x, (b₁, y₁), (b₂, y₂)⟩ : ForkOut a α))
        (forkPost a S) ∂ν (a x) = _
    simp only [h]
    rw [lintegral_ite_eq_left, lintegral_const_mul _ Measurable.of_discrete]
  change ∫⁻ b₁, wpFold (OpSpec.lintegral ν) ((next x b₁).bind fun y₁ =>
    FreeM.liftBind (a x) fun b₂ => (next x b₂).bind fun y₂ =>
      pure (⟨x, (b₁, y₁), (b₂, y₂)⟩ : ForkOut a α)) (forkPost a S) ∂ν (a x) = _
  refine lintegral_congr fun b₁ => ?_
  rw [wpFold_bind']
  simp only [inner, mul_comm (S _)]
  rw [wpFold_lintegral_const_mul, mul_comm]
  exact (lintegral_const_mul _ Measurable.of_discrete).symm

/-- **The fork at a query, for any answer measures.** For a program cut at a query, the squared
expectation is at most the expectation that the fork program gives different answers at that
query and both runs succeed, plus the largest point mass of the answer measure times the
expectation. Over `h` uniform answers the point mass is `1 / h`. -/
theorem sq_wpFold_le_forkAtQuery_add [∀ a, DecidableEq (P.B a)]
    [∀ a, DiscreteMeasurableSpace (P.B a)] [∀ a, IsSubprobabilityMeasure (ν a)] {β : Type w}
    (pre : FreeM P β) (a : β → P.A) (next : (x : β) → P.B (a x) → FreeM P α) (S : α → ℝ≥0∞)
    (hS : ∀ y, S y ≤ 1) (c : ℝ≥0∞) (hc : ∀ x b, ν (a x) {b} ≤ c) :
    wpFold (OpSpec.lintegral ν) (pre.bind fun x => FreeM.liftBind (a x) (next x)) S ^ 2 ≤
      wpFold (OpSpec.lintegral ν) (forkAtQuery pre a next) (forkPost a S) +
        c * wpFold (OpSpec.lintegral ν) (pre.bind fun x => FreeM.liftBind (a x) (next x)) S := by
  rw [wpFold_forkAtQuery]
  exact sq_wpFold_le_forkValue_add ν pre a next S hS c hc

end Fork

/-! ## Summing over cut positions: the forking bound -/

/-- Cut a program after `i` answers: run it until `i` answers are in, and return what is left. -/
def cutAt : ℕ → FreeM P α → FreeM P (FreeM P α)
  | 0, t => pure t
  | _ + 1, .pure y => pure (FreeM.pure y)
  | i + 1, .liftBind a next => FreeM.liftBind a fun b => cutAt i (next b)

/-- Running the cut and then what is left is the program. -/
theorem cutAt_bind_id : (i : ℕ) → (t : FreeM P α) → (cutAt i t).bind id = t
  | 0, _ => rfl
  | _ + 1, .pure _ => rfl
  | i + 1, .liftBind a next =>
    congrArg (FreeM.liftBind a) (funext fun b => cutAt_bind_id i (next b))

/-- **Shared prefix.** A prefix of a program is a program `pre` that returns what is left, with
`pre.bind id = t`. The fold of the program is the fold of the prefix of the fold of what is
left, for any spec. -/
theorem wpFold_prefix {l : Type w} (Φ : OpSpec P l) {pre : FreeM P (FreeM P α)} {t : FreeM P α}
    (hpre : pre.bind id = t) (post : α → l) :
    wpFold Φ pre (fun r => wpFold Φ r post) = wpFold Φ t post := by
  subst hpre
  rw [wpFold_bind']
  rfl

/-- The fold of a program is the fold to the cut of the fold of what is left, for any spec. -/
theorem wpFold_cutAt {l : Type w} (Φ : OpSpec P l) (i : ℕ) (t : FreeM P α) (post : α → l) :
    wpFold Φ (cutAt i t) (fun r => wpFold Φ r post) = wpFold Φ t post :=
  wpFold_prefix Φ (cutAt_bind_id i t) post

/-- The square of a finite sum is at most the number of terms times the sum of the squares.
Mathlib's `sq_sum_le_card_mul_sum_sq` needs a strict ordered ring, which `ℝ≥0∞` is not. -/
theorem sq_sum_le_card_mul_sum_sq_ennreal {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  by_cases h : ∃ i ∈ s, f i = ∞
  · obtain ⟨i, hi, hfi⟩ := h
    have h1 : ∑ j ∈ s, f j ^ 2 = ∞ := by
      refine top_unique ?_
      calc (∞ : ℝ≥0∞) = f i ^ 2 := by simp [hfi]
        _ ≤ ∑ j ∈ s, f j ^ 2 := Finset.single_le_sum (f := fun j => f j ^ 2)
          (fun _ _ => zero_le) hi
    have h2 : (s.card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩).ne'
    rw [h1, ENNReal.mul_top h2]
    exact le_top
  · push Not at h
    have hg : ∀ i ∈ s, f i = ((f i).toNNReal : ℝ≥0∞) := fun i hi =>
      (ENNReal.coe_toNNReal (h i hi)).symm
    have e1 : ∑ i ∈ s, f i = ((∑ i ∈ s, (f i).toNNReal : NNReal) : ℝ≥0∞) := by
      rw [ENNReal.ofNNReal_finsetSum]
      exact Finset.sum_congr rfl hg
    have e2 : ∑ i ∈ s, f i ^ 2 = ((∑ i ∈ s, (f i).toNNReal ^ 2 : NNReal) : ℝ≥0∞) := by
      rw [ENNReal.ofNNReal_finsetSum]
      exact Finset.sum_congr rfl fun i hi => by rw [ENNReal.coe_pow, ← hg i hi]
    rw [e1, e2]
    exact_mod_cast sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => (f i).toNNReal)

/-- What a fork at the first query returns: the query, and each run's answer and result. -/
abbrev HeadForkOut (P : PFunctor.{uA, uB}) (α : Type v) : Type (max uA uB v) :=
  (a : P.A) × (P.B a × α) × (P.B a × α)

/-- Fork what is left at its first query: answer it twice and continue from each answer. A
finished run returns `none`. -/
def forkHead : FreeM P α → FreeM P (Option (HeadForkOut P α))
  | .pure _ => pure none
  | .liftBind a next =>
    FreeM.liftBind a fun b₁ => (next b₁).bind fun y₁ =>
      FreeM.liftBind a fun b₂ => (next b₂).bind fun y₂ =>
        pure (some (⟨a, (b₁, y₁), (b₂, y₂)⟩ : HeadForkOut P α))

/-- Fork after a prefix: run the prefix, then fork the first query of what is left. -/
def forkAfter (pre : FreeM P (FreeM P α)) : FreeM P (Option (HeadForkOut P α)) :=
  pre.bind forkHead

/-- Fork a program at position `i`: run it until `i` answers are in, then fork the next query. -/
def forkAtDepth (i : ℕ) (t : FreeM P α) : FreeM P (Option (HeadForkOut P α)) :=
  forkAfter (cutAt i t)

/-! ### A cut by a rule on cursors

`runUntil` and its equation are those of experiment 18, repeated here because spike files do not
import each other. -/

/-- Run a program to the first cursor at which `stop` holds, or to its end. -/
def runUntil : (t : FreeM P α) → (Cursor t → Bool) → FreeM P (Cursor t)
  | .pure x, _ => FreeM.pure (Cursor.root (FreeM.pure x))
  | .liftBind a rest, stop =>
    if stop (Cursor.root (FreeM.liftBind a rest)) then
      FreeM.pure (Cursor.root (FreeM.liftBind a rest))
    else
      FreeM.liftBind a fun b =>
        FreeM.map (Cursor.down b) (runUntil (rest b) fun c => stop (Cursor.down b c))

/-- The prefix up to the stopping point, followed by what is left, is the program. -/
theorem runUntil_bind_residual : (t : FreeM P α) → (stop : Cursor t → Bool) →
    (runUntil t stop).bind (fun c => c.residual) = t
  | .pure _, _ => rfl
  | .liftBind a rest, stop => by
    by_cases h : stop (Cursor.root (FreeM.liftBind a rest))
    · rw [runUntil, ite_eq_left h]; rfl
    · rw [runUntil, ite_eq_right h]
      refine congrArg (FreeM.liftBind a) (funext fun b => ?_)
      rw [FreeM.bind_map]
      exact runUntil_bind_residual (rest b) _

/-- The prefix of a program up to a rule, returning what is left. -/
def restAfter (t : FreeM P α) (stop : Cursor t → Bool) : FreeM P (FreeM P α) :=
  FreeM.map (fun c => c.residual) (runUntil t stop)

theorem restAfter_bind_id (t : FreeM P α) (stop : Cursor t → Bool) :
    (restAfter t stop).bind id = t := by
  rw [restAfter, FreeM.bind_map]
  exact runUntil_bind_residual t stop

section ForkBound

variable [∀ a, MeasurableSpace (P.B a)] (ν : (a : P.A) → Measure (P.B a))

/-- The expectation of what is left when it starts with an eligible query; zero otherwise. -/
noncomputable def headValue (E : P.A → Prop) [DecidablePred E] (S : α → ℝ≥0∞) :
    FreeM P α → ℝ≥0∞
  | .pure _ => 0
  | .liftBind a next => if E a then ∫⁻ b, wpFold (OpSpec.lintegral ν) (next b) S ∂ν a else 0

/-- The fork expectation at the first query of what is left: two different answers there, and
both continuations succeed. Zero for a finished run. -/
noncomputable def headForkValue (S : α → ℝ≥0∞) : FreeM P α → ℝ≥0∞
  | .pure _ => 0
  | .liftBind a next =>
    ∫⁻ b₁, ∫⁻ b₂ in {b₁}ᶜ, wpFold (OpSpec.lintegral ν) (next b₁) S *
      wpFold (OpSpec.lintegral ν) (next b₂) S ∂ν a ∂ν a

theorem headValue_le (E : P.A → Prop) [DecidablePred E] (S : α → ℝ≥0∞) :
    (r : FreeM P α) → headValue ν E S r ≤ wpFold (OpSpec.lintegral ν) r S
  | .pure _ => zero_le
  | .liftBind a next => by
    change (if E a then ∫⁻ b, wpFold (OpSpec.lintegral ν) (next b) S ∂ν a else 0) ≤
      ∫⁻ b, wpFold (OpSpec.lintegral ν) (next b) S ∂ν a
    split_ifs
    · exact le_rfl
    · exact zero_le

theorem sq_headValue_le [∀ a, DiscreteMeasurableSpace (P.B a)]
    [∀ a, IsSubprobabilityMeasure (ν a)] (E : P.A → Prop) [DecidablePred E] (S : α → ℝ≥0∞)
    (hS : ∀ y, S y ≤ 1) (c : ℝ≥0∞) (hc : ∀ a, E a → ∀ b, ν a {b} ≤ c) :
    (r : FreeM P α) → headValue ν E S r ^ 2 ≤ headForkValue ν S r + c * headValue ν E S r
  | .pure _ => by simp [headValue, headForkValue]
  | .liftBind a next => by
    by_cases hE : E a
    · simp only [headValue, headForkValue, hE, ↓reduceIte]
      exact sq_lintegral_le_offDiag_add (ν a) c (hc a hE) _ fun b =>
        wpFold_le_one ν (next b) S hS
    · simp [headValue, hE]

/-- **The fork after one prefix.** If a slot succeeds only on runs on which what is left after
the prefix starts with an eligible query, its squared success is at most the fork expectation
there plus the largest point mass of an eligible query's answers times its success. -/
theorem sq_wpFold_le_prefix_add [∀ a, DiscreteMeasurableSpace (P.B a)]
    [∀ a, IsSubprobabilityMeasure (ν a)] (E : P.A → Prop) [DecidablePred E] {t : FreeM P α}
    {pre : FreeM P (FreeM P α)} (hpre : pre.bind id = t) (S : α → ℝ≥0∞) (hS : ∀ y, S y ≤ 1)
    (c : ℝ≥0∞) (hc : ∀ a, E a → ∀ b, ν a {b} ≤ c)
    (hslot : wpFold (OpSpec.lintegral ν) t S ≤
      wpFold (OpSpec.lintegral ν) pre (headValue ν E S)) :
    wpFold (OpSpec.lintegral ν) t S ^ 2 ≤
      wpFold (OpSpec.lintegral ν) pre (headForkValue ν S) +
        c * wpFold (OpSpec.lintegral ν) t S := by
  have heq : wpFold (OpSpec.lintegral ν) t S =
      wpFold (OpSpec.lintegral ν) pre (headValue ν E S) :=
    le_antisymm hslot <|
      (wpFold_mono (OpSpec.lintegral_mono ν) _ (headValue_le ν E S)).trans
        (wpFold_prefix (OpSpec.lintegral ν) hpre S).le
  rw [heq]
  calc wpFold (OpSpec.lintegral ν) pre (headValue ν E S) ^ 2
      ≤ wpFold (OpSpec.lintegral ν) pre (fun r => headValue ν E S r ^ 2) :=
        sq_wpFold_le ν _ _
    _ ≤ wpFold (OpSpec.lintegral ν) pre
          (fun r => headForkValue ν S r + c * headValue ν E S r) :=
        wpFold_mono (OpSpec.lintegral_mono ν) _ (sq_headValue_le ν E S hS c hc)
    _ = _ := by rw [wpFold_lintegral_add, wpFold_lintegral_const_mul]

/-- The fork event: there was a query, the two answers differ, and both runs succeed. -/
noncomputable def headForkPost [∀ a, DecidableEq (P.B a)] (S : α → ℝ≥0∞) :
    Option (HeadForkOut P α) → ℝ≥0∞
  | none => 0
  | some z => if z.2.1.1 = z.2.2.1 then 0 else S z.2.1.2 * S z.2.2.2

theorem wpFold_forkHead [∀ a, DecidableEq (P.B a)] [∀ a, DiscreteMeasurableSpace (P.B a)]
    (S : α → ℝ≥0∞) : (r : FreeM P α) →
    wpFold (OpSpec.lintegral ν) (forkHead r) (headForkPost S) = headForkValue ν S r
  | .pure _ => rfl
  | .liftBind a next => by
    have inner : ∀ b₁ y₁, wpFold (OpSpec.lintegral ν)
        (FreeM.liftBind a fun b₂ => (next b₂).bind fun y₂ =>
          pure (some (⟨a, (b₁, y₁), (b₂, y₂)⟩ : HeadForkOut P α))) (headForkPost S) =
        S y₁ * ∫⁻ b₂ in {b₁}ᶜ, wpFold (OpSpec.lintegral ν) (next b₂) S ∂ν a := by
      intro b₁ y₁
      have h : ∀ b₂, wpFold (OpSpec.lintegral ν)
          ((next b₂).bind fun y₂ => pure (some (⟨a, (b₁, y₁), (b₂, y₂)⟩ : HeadForkOut P α)))
            (headForkPost S) =
          if b₁ = b₂ then 0 else S y₁ * wpFold (OpSpec.lintegral ν) (next b₂) S := by
        intro b₂
        rw [wpFold_bind']
        change wpFold (OpSpec.lintegral ν) (next b₂)
          (fun y₂ => if b₁ = b₂ then 0 else S y₁ * S y₂) = _
        split_ifs with hb
        · exact wpFold_zero ν _
        · exact wpFold_lintegral_const_mul ν _ _ _
      change ∫⁻ b₂, wpFold (OpSpec.lintegral ν)
        ((next b₂).bind fun y₂ => pure (some (⟨a, (b₁, y₁), (b₂, y₂)⟩ : HeadForkOut P α)))
          (headForkPost S) ∂ν a = _
      simp only [h]
      rw [lintegral_ite_eq_left, lintegral_const_mul _ Measurable.of_discrete]
    change ∫⁻ b₁, wpFold (OpSpec.lintegral ν) ((next b₁).bind fun y₁ =>
      FreeM.liftBind a fun b₂ => (next b₂).bind fun y₂ =>
        pure (some (⟨a, (b₁, y₁), (b₂, y₂)⟩ : HeadForkOut P α))) (headForkPost S) ∂ν a =
      ∫⁻ b₁, ∫⁻ b₂ in {b₁}ᶜ, wpFold (OpSpec.lintegral ν) (next b₁) S *
        wpFold (OpSpec.lintegral ν) (next b₂) S ∂ν a ∂ν a
    refine lintegral_congr fun b₁ => ?_
    rw [wpFold_bind']
    simp only [inner, mul_comm (S _)]
    rw [wpFold_lintegral_const_mul, mul_comm]
    exact (lintegral_const_mul _ Measurable.of_discrete).symm

/-- **Two completions.** The fold of the fork after a prefix is the fold of the prefix of the
fork expectation of what is left. -/
theorem wpFold_forkAfter [∀ a, DecidableEq (P.B a)] [∀ a, DiscreteMeasurableSpace (P.B a)]
    (pre : FreeM P (FreeM P α)) (S : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) (forkAfter pre) (headForkPost S) =
      wpFold (OpSpec.lintegral ν) pre (headForkValue ν S) := by
  rw [forkAfter, wpFold_bind']
  exact congrArg _ (funext (wpFold_forkHead ν S))

/-- **The forking bound, for any answer measures and any cuts.** A finite family of slots and
a prefix of the program for each, slot `i` succeeding only on runs on which what is left after
`pre i` starts with an eligible query. Then the square of the total success is at most the
number of slots times the sum of the fork expectations plus the largest point mass of an
eligible query's answers times the total success.

With `q` slots, uniform answers on `h` points and `acc` the total success, this is
`acc² ≤ q · (frk + acc / h)`. -/
theorem forking_bound [∀ a, DecidableEq (P.B a)] [∀ a, DiscreteMeasurableSpace (P.B a)]
    [∀ a, IsSubprobabilityMeasure (ν a)] (E : P.A → Prop) [DecidablePred E] {ι : Type*}
    (s : Finset ι) (t : FreeM P α) (pre : ι → FreeM P (FreeM P α))
    (hpre : ∀ i, (pre i).bind id = t) (S : ι → α → ℝ≥0∞) (hS : ∀ i y, S i y ≤ 1)
    (c : ℝ≥0∞) (hc : ∀ a, E a → ∀ b, ν a {b} ≤ c)
    (hslot : ∀ i ∈ s, wpFold (OpSpec.lintegral ν) t (S i) ≤
      wpFold (OpSpec.lintegral ν) (pre i) (headValue ν E (S i))) :
    (∑ i ∈ s, wpFold (OpSpec.lintegral ν) t (S i)) ^ 2 ≤
      s.card * (∑ i ∈ s, wpFold (OpSpec.lintegral ν) (forkAfter (pre i)) (headForkPost (S i)) +
        c * ∑ i ∈ s, wpFold (OpSpec.lintegral ν) t (S i)) := by
  have key : ∀ i ∈ s, wpFold (OpSpec.lintegral ν) t (S i) ^ 2 ≤
      wpFold (OpSpec.lintegral ν) (forkAfter (pre i)) (headForkPost (S i)) +
        c * wpFold (OpSpec.lintegral ν) t (S i) := fun i hi => by
    rw [wpFold_forkAfter]
    exact sq_wpFold_le_prefix_add ν E (hpre i) (S i) (hS i) c hc (hslot i hi)
  calc (∑ i ∈ s, wpFold (OpSpec.lintegral ν) t (S i)) ^ 2
      ≤ s.card * ∑ i ∈ s, wpFold (OpSpec.lintegral ν) t (S i) ^ 2 :=
        sq_sum_le_card_mul_sum_sq_ennreal s _
    _ ≤ s.card * ∑ i ∈ s,
          (wpFold (OpSpec.lintegral ν) (forkAfter (pre i)) (headForkPost (S i)) +
            c * wpFold (OpSpec.lintegral ν) t (S i)) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum key)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- The bound with each slot cut after a number of answers. -/
theorem forking_bound_depth [∀ a, DecidableEq (P.B a)] [∀ a, DiscreteMeasurableSpace (P.B a)]
    [∀ a, IsSubprobabilityMeasure (ν a)] (E : P.A → Prop) [DecidablePred E] {ι : Type*}
    (s : Finset ι) (cut : ι → ℕ) (t : FreeM P α) (S : ι → α → ℝ≥0∞) (hS : ∀ i y, S i y ≤ 1)
    (c : ℝ≥0∞) (hc : ∀ a, E a → ∀ b, ν a {b} ≤ c)
    (hslot : ∀ i ∈ s, wpFold (OpSpec.lintegral ν) t (S i) ≤
      wpFold (OpSpec.lintegral ν) (cutAt (cut i) t) (headValue ν E (S i))) :
    (∑ i ∈ s, wpFold (OpSpec.lintegral ν) t (S i)) ^ 2 ≤
      s.card * (∑ i ∈ s, wpFold (OpSpec.lintegral ν) (forkAtDepth (cut i) t) (headForkPost (S i)) +
        c * ∑ i ∈ s, wpFold (OpSpec.lintegral ν) t (S i)) :=
  forking_bound ν E s t (fun i => cutAt (cut i) t) (fun i => cutAt_bind_id (cut i) t) S hS c hc
    hslot

/-- The bound with each slot cut by a rule on cursors: slot `i` forks the first query after the
first cursor at which `stop i` holds. -/
theorem forking_bound_rules [∀ a, DecidableEq (P.B a)] [∀ a, DiscreteMeasurableSpace (P.B a)]
    [∀ a, IsSubprobabilityMeasure (ν a)] (E : P.A → Prop) [DecidablePred E] {ι : Type*}
    (s : Finset ι) (t : FreeM P α) (stop : ι → Cursor t → Bool) (S : ι → α → ℝ≥0∞)
    (hS : ∀ i y, S i y ≤ 1) (c : ℝ≥0∞) (hc : ∀ a, E a → ∀ b, ν a {b} ≤ c)
    (hslot : ∀ i ∈ s, wpFold (OpSpec.lintegral ν) t (S i) ≤
      wpFold (OpSpec.lintegral ν) (restAfter t (stop i)) (headValue ν E (S i))) :
    (∑ i ∈ s, wpFold (OpSpec.lintegral ν) t (S i)) ^ 2 ≤
      s.card * (∑ i ∈ s,
        wpFold (OpSpec.lintegral ν) (forkAfter (restAfter t (stop i))) (headForkPost (S i)) +
        c * ∑ i ∈ s, wpFold (OpSpec.lintegral ν) t (S i)) :=
  forking_bound ν E s t (fun i => restAfter t (stop i)) (fun i => restAfter_bind_id t (stop i)) S
    hS c hc hslot

/-- Over discrete answers the fold of a finite sum of postconditions is the sum of the folds, so
the total success above is the success of the sum of the slots. -/
theorem wpFold_finset_sum [∀ a, DiscreteMeasurableSpace (P.B a)] {ι : Type*} (s : Finset ι)
    (t : FreeM P α) (S : ι → α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) t (fun y => ∑ i ∈ s, S i y) =
      ∑ i ∈ s, wpFold (OpSpec.lintegral ν) t (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wpFold_zero ν t
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [wpFold_lintegral_add, ih]

/-- The slot hypothesis of `forking_bound` holds at position `0` for a program that starts with
an eligible query, so the hypothesis can be met. -/
theorem le_headValue_cutAt_zero (E : P.A → Prop) [DecidablePred E] (a : P.A) (hE : E a)
    (next : P.B a → FreeM P α) (S : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) (FreeM.liftBind a next) S ≤
      wpFold (OpSpec.lintegral ν) (cutAt 0 (FreeM.liftBind a next)) (headValue ν E S) := by
  change _ ≤ headValue ν E S (FreeM.liftBind a next)
  simp only [headValue, hE, ↓reduceIte]
  exact le_rfl

end ForkBound

/-! ## Axiom checks -/

#print axioms wpFold_plug
#print axioms wpFold_plug_lintegral
#print axioms sq_wpFold_bind_le_forkAt
#print axioms sq_wpFold_le_forkAtQuery_add
#print axioms forking_bound
#print axioms forking_bound_rules

end Spike
