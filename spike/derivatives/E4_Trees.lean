import PolyFun.PFunctor.Free.Cursor
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod

/-!
# Experiment 4 (spike): contexts, cursors and forks in free programs

Spike file, not library code. For `T = FreeM P α` it tests three statements.

* A context is a list of frames, each a layer of `P` with one answer taken out and the subtrees
  at the other answers kept: `Context P α := List ((deriv P).Obj (FreeM P α))`.
* A cursor into `t` selecting `r` is the same as a context that plugs `r` back to `t`
  (`spineEquivFibre`), and programs with a cursor are contexts with a subtree (`pointedEquiv`).
* Two paths through `t` either coincide or first differ at exactly one query, where they took
  different answers (`pairEquiv`).

Reading a cursor as a context needs no hypothesis. Plugging rebuilds the continuation of each
node by comparing answers with the hole, so it takes decidable equality on directions.
-/

universe uA uB v

namespace Spike

open PFunctor PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-- The derivative: a position with one direction taken out (as in experiment 1). -/
@[implicit_reducible] def deriv (P : PFunctor.{uA, uB}) : PFunctor.{max uA uB, uB} :=
  ⟨P.Idx, fun i => {b : P.B i.1 // b ≠ i.2}⟩

/-! ## Contexts -/

/-- One frame of context: a query, the answer taken, and the subtrees at the other answers. -/
abbrev Frame (P : PFunctor.{uA, uB}) (α : Type v) : Type (max uA uB v) :=
  (deriv P).Obj (FreeM P α)

/-- A context: the frames from the root down to the hole. -/
abbrev Context (P : PFunctor.{uA, uB}) (α : Type v) : Type (max uA uB v) :=
  List (Frame P α)

/-- The context of a cursor: at each step keep the query, the answer taken, and the siblings.
No hypothesis. -/
def toContext : {t r : FreeM P α} → Cursor.Spine t r → Context P α
  | _, _, .root _ => []
  | _, _, .down (a := a) (next := next) b tail =>
    (⟨⟨a, b⟩, fun b' => next b'.1⟩ : Frame P α) :: toContext tail

/-- Transport a spine along an equality of its source program. -/
def castSpine {t t' r : FreeM P α} (h : t = t') (s : Cursor.Spine t r) : Cursor.Spine t' r :=
  h ▸ s

theorem toContext_castSpine {t t' r : FreeM P α} (h : t = t') (s : Cursor.Spine t r) :
    toContext (castSpine h s) = toContext s := by
  subst h
  rfl

/-- The context determines the cursor. -/
theorem toContext_injective {t r : FreeM P α} :
    Function.Injective (toContext : Cursor.Spine t r → Context P α) := by
  intro s s' h
  induction s with
  | root t =>
    cases s' with
    | root => rfl
    | down b tail => simp [toContext] at h
  | down b tail ih =>
    cases s' with
    | root => simp [toContext] at h
    | down b' tail' =>
      simp only [toContext, List.cons.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      have hb : b = b' := by
        have h₁' := congrArg Sigma.fst h₁
        exact eq_of_heq (Sigma.mk.inj_iff.mp h₁').2
      subst hb
      rw [ih h₂]

/-! ## Plugging -/

section Plug

variable [∀ a, DecidableEq (P.B a)]

/-- Plug a subtree into a frame: rebuild the node, with the subtree at the answer taken. -/
def plugFrame (fr : Frame P α) (x : FreeM P α) : FreeM P α :=
  FreeM.liftBind fr.1.1 fun b => if h : b = fr.1.2 then x else fr.2 ⟨b, h⟩

/-- Plug a subtree into a context. -/
def plug : Context P α → FreeM P α → FreeM P α
  | [], r => r
  | fr :: ctx, r => plugFrame fr (plug ctx r)

/-- Plugging the selected subtree into the context of a cursor gives the program back. -/
theorem plug_toContext {t r : FreeM P α} (s : Cursor.Spine t r) : plug (toContext s) r = t := by
  induction s with
  | root _ => rfl
  | down b tail ih =>
    simp only [toContext, plug, plugFrame, ih]
    congr 1
    funext b'
    by_cases h : b' = b
    · subst h
      simp
    · simp [h]

/-- Every context is the context of a cursor into what it plugs to. -/
theorem exists_spine_of_plug (ctx : Context P α) (r : FreeM P α) :
    ∃ s : Cursor.Spine (plug ctx r) r, toContext s = ctx := by
  induction ctx with
  | nil => exact ⟨.root r, rfl⟩
  | cons fr ctx ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨⟨a, b⟩, f⟩ := fr
    have key : plug ctx r = (if h : b = b then plug ctx r else f ⟨b, h⟩) := by simp
    refine ⟨.down b (castSpine key s), ?_⟩
    simp only [toContext, toContext_castSpine, hs, List.cons.injEq, and_true]
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext b'
    simp [b'.2]

/-- **A cursor is a context that plugs back.** A cursor into `t` selecting `r` is the same as
a context that plugs `r` to `t`. -/
noncomputable def spineEquivFibre (t r : FreeM P α) :
    Cursor.Spine t r ≃ {ctx : Context P α // plug ctx r = t} :=
  Equiv.ofBijective (fun s => ⟨toContext s, plug_toContext s⟩)
    ⟨fun _ _ h => toContext_injective (congrArg Subtype.val h), fun ⟨ctx, h⟩ => by
      subst h
      obtain ⟨s, hs⟩ := exists_spine_of_plug ctx r
      exact ⟨s, Subtype.ext hs⟩⟩

/-- **Programs with a cursor are contexts with a subtree**: `T` pointed at a vertex is
`List (P′ ∘ T) × T`. -/
noncomputable def pointedEquiv : (Σ t : FreeM P α, Cursor t) ≃ Context P α × FreeM P α where
  toFun x := (toContext x.2.spine, x.2.residual)
  invFun x := ⟨plug x.1 x.2, ⟨x.2, (spineEquivFibre _ _).symm ⟨x.1, rfl⟩⟩⟩
  left_inv := by
    rintro ⟨t, ⟨r, s⟩⟩
    have aux : ∀ (ctx : Context P α) (t : FreeM P α) (h : plug ctx r = t) (s : Cursor.Spine t r),
        toContext s = ctx →
        (⟨plug ctx r, ⟨r, (spineEquivFibre _ _).symm ⟨ctx, rfl⟩⟩⟩ : Σ t : FreeM P α, Cursor t) =
          ⟨t, ⟨r, s⟩⟩ := by
      intro ctx t h s hs
      subst h
      congr 2
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext hs.symm
    exact aux _ t (plug_toContext s) s rfl
  right_inv := by
    rintro ⟨ctx, r⟩
    have h := congrArg Subtype.val ((spineEquivFibre (plug ctx r) r).apply_symm_apply ⟨ctx, rfl⟩)
    exact Prod.ext h rfl

/-- Rerunning from a cursor with a different subtree: the same context, a different plug. -/
def replace {t r : FreeM P α} (s : Cursor.Spine t r) (r' : FreeM P α) : FreeM P α :=
  plug (toContext s) r'

theorem replace_self {t r : FreeM P α} (s : Cursor.Spine t r) : replace s r = t :=
  plug_toContext s

end Plug

/-! ## Two paths: the same, or a fork -/

/-- A genuine fork in `t`: either two distinct answers at the root query with a path below
each, or a common answer at the root and a fork below it. -/
def Fork : FreeM P α → Type uB
  | .pure _ => PEmpty
  | .liftBind a next =>
    (Σ p : {p : P.B a × P.B a // p.1 ≠ p.2}, Path (next p.1.1) × Path (next p.1.2)) ⊕
      (Σ b, Fork (next b))

/-- Pairs of indices with data: the diagonal, or an off-diagonal pair. -/
def sigmaPairSplit {β : Type uB} [DecidableEq β] (F : β → β → Type uB) :
    (Σ b₁ b₂, F b₁ b₂) ≃ (Σ b, F b b) ⊕ (Σ p : {p : β × β // p.1 ≠ p.2}, F p.1.1 p.1.2) where
  toFun x :=
    if h : x.1 = x.2.1 then .inl ⟨x.1, cast (congrArg (F x.1) h.symm) x.2.2⟩
    else .inr ⟨⟨(x.1, x.2.1), h⟩, x.2.2⟩
  invFun s := match s with
    | .inl x => ⟨x.1, x.1, x.2⟩
    | .inr x => ⟨x.1.1.1, x.1.1.2, x.2⟩
  left_inv := by
    rintro ⟨b₁, b₂, x⟩
    by_cases h : b₁ = b₂
    · subst h
      simp
    · simp [h]
  right_inv := by
    rintro (⟨b, x⟩ | ⟨⟨⟨b₁, b₂⟩, h⟩, x⟩)
    · simp
    · have h' : ¬ b₁ = b₂ := h
      simp [h']

/- Paths unfold at a leaf and at a node. -/
example (x : α) : Path (FreeM.pure x : FreeM P α) = PUnit := rfl
example (a : P.A) (next : P.B a → FreeM P α) :
    Path (FreeM.liftBind a next) = ((b : P.B a) × Path (next b)) := rfl

/-- **Two paths coincide or fork.** Two paths through `t` are one path taken twice, or a
genuine fork: a first query where they took different answers. Deciding which compares the
answers. -/
def pairEquiv [∀ a, DecidableEq (P.B a)] : (t : FreeM P α) → Path t × Path t ≃ Path t ⊕ Fork t
  | .pure _ =>
    { toFun := fun _ => .inl PUnit.unit
      invFun := fun _ => (PUnit.unit, PUnit.unit)
      left_inv := fun _ => rfl
      right_inv := by
        rintro (_ | e)
        · rfl
        · exact e.elim }
  | .liftBind a next =>
    (show ((b : P.B a) × Path (next b)) × ((b : P.B a) × Path (next b)) ≃
        (Σ b₁ b₂, Path (next b₁) × Path (next b₂)) from
      { toFun := fun x => ⟨x.1.1, x.2.1, x.1.2, x.2.2⟩
        invFun := fun x => (⟨x.1, x.2.2.1⟩, ⟨x.2.1, x.2.2.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans <|
    (sigmaPairSplit fun b₁ b₂ => Path (next b₁) × Path (next b₂)).trans <|
    (Equiv.sumCongr (Equiv.sigmaCongrRight fun b => pairEquiv (next b)) (Equiv.refl _)).trans <|
    (Equiv.sumCongr (Equiv.sigmaSumDistrib _ _) (Equiv.refl _)).trans <|
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))

/-- A path paired with itself lands in the left summand. -/
theorem pairEquiv_diag [∀ a, DecidableEq (P.B a)] :
    (t : FreeM P α) → (p : Path t) → pairEquiv t (p, p) = .inl p
  | .pure _, _ => rfl
  | .liftBind a next, ⟨b, p⟩ => by
    have ih := pairEquiv_diag (next b) p
    have h₁ : sigmaPairSplit (fun b₁ b₂ => Path (next b₁) × Path (next b₂)) ⟨b, b, (p, p)⟩ =
        .inl ⟨b, (p, p)⟩ := by
      simp [sigmaPairSplit]
    show (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)) ((Equiv.sumAssoc _ _ _)
      ((Equiv.sumCongr (Equiv.sigmaSumDistrib _ _) (Equiv.refl _))
        ((Equiv.sumCongr (Equiv.sigmaCongrRight fun b => pairEquiv (next b)) (Equiv.refl _))
          (sigmaPairSplit (fun b₁ b₂ => Path (next b₁) × Path (next b₂)) ⟨b, b, (p, p)⟩)))) = _
    rw [h₁]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sigmaCongrRight_apply, ih]
    rfl

/-- The left summand is the diagonal: it is a path taken twice. -/
theorem pairEquiv_symm_inl [∀ a, DecidableEq (P.B a)] (t : FreeM P α) (p : Path t) :
    (pairEquiv t).symm (.inl p) = (p, p) :=
  (Equiv.symm_apply_eq _).mpr (pairEquiv_diag t p).symm

/-- The right summand holds only pairs of distinct paths. -/
theorem pairEquiv_symm_inr_ne [∀ a, DecidableEq (P.B a)] (t : FreeM P α) (f : Fork t) :
    ((pairEquiv t).symm (.inr f)).1 ≠ ((pairEquiv t).symm (.inr f)).2 := by
  intro h
  have h' : (pairEquiv t).symm (.inr f) =
      (((pairEquiv t).symm (.inr f)).1, ((pairEquiv t).symm (.inr f)).1) := Prod.ext rfl h.symm
  have := pairEquiv_diag t ((pairEquiv t).symm (.inr f)).1
  rw [← h', Equiv.apply_symm_apply] at this
  exact Sum.inr_ne_inl this

end Spike
