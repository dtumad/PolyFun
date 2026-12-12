module

public import PolyFun.PFunctor.Free.Cursor.Fork
public import ToCslib.Data.PFunctor.Free.Basic
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.EvalDist.AnswerMeasure

/-!
# Experiment 19 (spike): VCVio's fork basics on stopping rules

Spike file, not library code. It imports VCVio, so it does not compile in this repository:
compile it from a VCVio checkout that is built, with `lake env lean <this file>`.

VCVio's `OracleComp/Constructions/Fork/Basic.lean` states the forking inequality for the fork
before call `n` of one query, through `Cursor.Split`, `Occurrence`, `Located` and `ForkView`.
This file states it for any rule on cursors.

* `PFunctor.FreeM.runUntil` and `runUntil_bind_residual` are copied from `E18_Stopping.lean`.
* `OracleComp.forkPair main stop observe` runs `main` to the stopping point and then runs what
  is left twice.
* `OracleComp.prEvent_sq_le_forkPair` is the inequality of VCVio's
  `prEvent_sq_le_observedForkPair`, for any rule and with no hypothesis that an accepting run
  reaches the stopping point.
* `OracleComp.prEvent_head_eq_withPath` is the law of the answer at the stopping point, stated
  on a program that starts with the query. It takes no cursor.
-/

@[expose] public section

universe uA uB v

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {α : Type v}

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

/-- The first answers of the runs of a program that starts with a request: make the request
and return its answer after running what follows. -/
theorem map_fst_withPath_liftBind (a : P.A) (next : P.B a → FreeM P α) :
    FreeM.map (fun q : Path (FreeM.liftBind a next) => q.1) (withPath (FreeM.liftBind a next)) =
      FreeM.liftBind a fun b => FreeM.map (fun _ => b) (withPath (next b)) := by
  rw [withPath_liftBind, FreeM.map_liftBind]
  exact congrArg (FreeM.liftBind a) (funext fun b => FreeM.map_map _ _ _)

end PFunctor.FreeM

open OracleSpec ENNReal MeasureTheory

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι} {α β : Type}

/-- Run `main` to the first cursor at which `stop` holds, or to its end. -/
@[reducible]
def runUntil (main : OracleComp spec α) (stop : PFunctor.FreeM.Cursor main → Bool) :
    OracleComp spec (PFunctor.FreeM.Cursor main) :=
  ofFreeM (PFunctor.FreeM.runUntil (toFreeM main) stop)

/-- Run `main` to the stopping point, run what is left twice, and observe both outputs. -/
def forkPair (main : OracleComp spec α) (stop : PFunctor.FreeM.Cursor main → Bool)
    (observe : α → β) : OracleComp spec (β × β) := do
  let c ← runUntil main stop
  let a ← ofFreeM c.residual
  let b ← ofFreeM c.residual
  return (observe a, observe b)

/-- The forking inequality for any stopping rule: the square of the probability that the
observed output of `main` satisfies `p` is at most the probability that both observed outputs
of the fork do. -/
theorem prEvent_sq_le_forkPair [AnswerMeasure spec] (main : OracleComp spec α)
    (stop : PFunctor.FreeM.Cursor main → Bool) (observe : α → β) (p : β → Prop) :
    Pr{let output ← main}[p (observe output)] ^ 2 ≤
      Pr{let pair ← forkPair main stop observe}[p pair.1 ∧ p pair.2] := by
  have hmain : observe <$> main =
      runUntil main stop >>= fun c => observe <$> ofFreeM c.residual := by
    rw [← map_bind]
    exact congrArg (observe <$> ·) (PFunctor.FreeM.runUntil_bind_residual main stop).symm
  rw [← prEvent_map main observe p, hmain]
  refine (prEvent_bind_sq_le_bind_pair _ _ p).trans_eq ?_
  simp only [forkPair, map_bind, bind_pure_comp, Functor.map_map, bind_map_left]

/-- The first answer of a run of a program that starts with `query i` is distributed as a fresh
answer to `query i`. -/
theorem evalDist_map_head_withPath [AnswerMeasure spec] (i : ι)
    (rest : spec.Range i → OracleComp spec α) {_ : MeasurableSpace (spec.Range i)} :
    𝒟[(fun q : PFunctor.FreeM.Path (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i rest) ↦ q.1) <$>
        ofFreeM (PFunctor.FreeM.withPath (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i rest))] =
      @Measure.trim _ _ ⊤ (AnswerMeasure.toMeasure (spec := spec) i) le_top := by
  have h : ((fun q : PFunctor.FreeM.Path (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i rest) ↦
        q.1) <$> ofFreeM (PFunctor.FreeM.withPath
          (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i rest)) :
        OracleComp spec (spec.Range i)) =
      (liftM (OracleSpec.query i) : OracleComp spec (spec.Range i)) >>= fun answer ↦
        (fun _ ↦ answer) <$> ofFreeM (PFunctor.FreeM.withPath (toFreeM (rest answer))) :=
    PFunctor.FreeM.map_fst_withPath_liftBind (P := spec.toPFunctor) i rest
  rw [h]
  calc
    _ = 𝒟[(liftM (OracleSpec.query i) : OracleComp spec (spec.Range i)) >>=
        fun answer ↦ pure answer] := by
      apply evalDist_bind_congr
      intro answer
      simp only [OracleComp.evalDist_map_const, evalDist_pure]
    _ = _ := by
      simpa only [bind_pure] using evalDist_liftM_query (spec := spec) i

/-- Given a first answer `a`, a second run of a program that starts with `query i` repeats it
with the probability of `a`. -/
theorem prEvent_head_eq_withPath [AnswerMeasure spec] (i : ι)
    (rest : spec.Range i → OracleComp spec α) (a : spec.Range i) :
    Pr{let q ← ofFreeM (PFunctor.FreeM.withPath
        (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i rest))}[a = q.1] =
      AnswerMeasure.toMeasure (spec := spec) i {a} := by
  let : MeasurableSpace (spec.Range i) := ⊤
  rw [← prEvent_map _ (fun q : PFunctor.FreeM.Path
      (PFunctor.FreeM.liftBind (P := spec.toPFunctor) i rest) ↦ q.1) (fun b ↦ a = b),
    prEvent_eq_evalDist_of_discrete, evalDist_map_head_withPath, MeasureTheory.trim_eq_self]
  congr 1
  ext answer
  simp [eq_comm]

end OracleComp
