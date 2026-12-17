/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.Run
public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Event traces of labeled systems

`DynSystem.Labeled.Trace m s events t` says that some finite orbit of the labeled system `m`
from `s` ends at `t` and emits exactly `events`. It is the labeled counterpart of
`DynSystem.ReachableIn` in `PolyFun/PFunctor/Dynamical/Run.lean` and gives the event sequences
a labeled system can produce between two states. A trace can be cut at any event boundary.
The two pieces share a state, which need not be unique when different directions emit
the same event.

## Main definitions

* `PFunctor.DynSystem.Labeled.Trace` relates states along a finite sequence of events.
* `PFunctor.DynSystem.Labeled.eventLTS` presents the system to CSLib with one label per step.

## Main statements

* `PFunctor.DynSystem.Labeled.trace_iff_mTr` identifies traces with CSLib multistep transitions.
* `PFunctor.DynSystem.Labeled.Trace.cons_iff` recovers a direction for the first event.
* `PFunctor.DynSystem.Labeled.Trace.append_iff` joins and separates traces at a shared state.
* `PFunctor.DynSystem.Labeled.Trace.split` cuts a trace after a given number of events.
* `PFunctor.DynSystem.Labeled.Trace.reachableIn` gives reachability in as many steps as the
  trace has events.
-/

@[expose] public section

universe u uA uB w

namespace PFunctor.DynSystem.Labeled

variable {p : PFunctor.{uA, uB}} (m : Labeled.{u, uA, uB, w} p)

/-- Some finite orbit from `s` ends at `t` with exactly the event trace `events`. -/
def Trace (s : m.State) (events : List m.Event) (t : m.State) : Prop :=
  ∃ (n : ℕ) (orbit : m.toDynSystem.Prefix s n), orbit.events m.event = events ∧ orbit.last = t

/-- The transition relation observed through `m.event`. Each step chooses a direction at the
current position and emits its event. Several directions can emit the same event. -/
def eventLTS : Cslib.LTS m.State m.Event where
  Tr s e t := ∃ d : p.B (m.toDynSystem.expose s),
    m.event s d = e ∧ m.toDynSystem.update s d = t

variable {m}

/-- The empty trace stays put. -/
theorem Trace.nil (s : m.State) : m.Trace s [] s := ⟨0, .nil, rfl, rfl⟩

variable {s t : m.State} {events : List m.Event}

/-- A finite orbit emits the given events exactly when CSLib can follow them between the
same states. Each transition supplies a direction for the corresponding step of the orbit. -/
theorem trace_iff_mTr : m.Trace s events t ↔ m.eventLTS.MTr s events t := by
  constructor
  · rintro ⟨_, orbit, rfl, rfl⟩
    induction orbit with
    | nil => exact .refl
    | step d _ ih => exact .stepL ⟨d, rfl, rfl⟩ ih
  · intro path
    induction path with
    | refl => exact .nil _
    | stepL step _ ih =>
      obtain ⟨d, rfl, rfl⟩ := step
      obtain ⟨_, tail, rfl, rfl⟩ := ih
      exact ⟨_, .step d tail, rfl, rfl⟩

/-- An empty trace has equal endpoints. -/
@[simp] theorem Trace.nil_iff : m.Trace s [] t ↔ s = t :=
  trace_iff_mTr.trans (Cslib.LTS.MTr.nil_iff _ _ _)

/-- A nonempty trace chooses a direction emitting its first event and continues from the
resulting state. -/
theorem Trace.cons_iff {e : m.Event} : m.Trace s (e :: events) t ↔
    ∃ d : p.B (m.toDynSystem.expose s), m.event s d = e ∧
      m.Trace (m.toDynSystem.update s d) events t := by
  simp only [trace_iff_mTr, Cslib.LTS.MTr.cons_iff]
  constructor
  · rintro ⟨_, ⟨d, label, rfl⟩, tail⟩
    exact ⟨d, label, tail⟩
  · rintro ⟨d, label, tail⟩
    exact ⟨_, ⟨d, label, rfl⟩, tail⟩

/-- A trace of a concatenation factors through a state shared by the two traces. -/
theorem Trace.append_iff {first second : List m.Event} :
    m.Trace s (first ++ second) t ↔ ∃ mid, m.Trace s first mid ∧ m.Trace mid second t := by
  simp only [trace_iff_mTr, Cslib.LTS.MTr.append_iff]

/-- Traces concatenate at their shared state. -/
theorem Trace.append {s mid t : m.State} {first second : List m.Event}
    (left : m.Trace s first mid) (right : m.Trace mid second t) :
    m.Trace s (first ++ second) t :=
  Trace.append_iff.mpr ⟨mid, left, right⟩

/-- Split after `n` events. A cut past the last event leaves an empty suffix. -/
theorem Trace.split (trace : m.Trace s events t) (n : ℕ) :
    ∃ mid, m.Trace s (events.take n) mid ∧ m.Trace mid (events.drop n) t :=
  Trace.append_iff.mp (by simpa only [List.take_append_drop] using trace)

/-- A trace witnesses reachability in as many steps as it has events. -/
theorem Trace.reachableIn (trace : m.Trace s events t) :
    m.toDynSystem.ReachableIn events.length s t := by
  obtain ⟨n, orbit, rfl, rfl⟩ := trace
  rw [orbit.length_events m.event]
  exact ⟨orbit, rfl⟩

end PFunctor.DynSystem.Labeled
