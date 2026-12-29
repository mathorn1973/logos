import Logos.Systems.AbsenceBridges.Theorems

universe u v

namespace Logos.Grounding.AbsenceBridges

/-! # Missing arrows among the alternatives

The relation points from a predecessor b to a when b cannot see a.
A descending sequence therefore requires the later world to miss the earlier
one. The argument allows repetitions and imposes no condition outside the
alternatives. -/

variable {F : Frame.{u}} {o : F.World}

/-- Apply the subset test to all alternatives that are not accessible in
the sense of Lean's inductive predicate `Acc`. A target among them would
have only accessible predecessors, a contradiction. -/
theorem wellFounded_of_subset (h : SubsetTarget F o) :
    WellFounded (fun b a : {w // F.access o w} => ¬ F.access b.val a.val) := by
  let D := fun b a : {w // F.access o w} => ¬ F.access b.val a.val
  refine WellFounded.intro ?_
  intro x
  apply Classical.byContradiction
  intro hx
  let S := fun w => ∃ hw : F.access o w, ¬ Acc D ⟨w, hw⟩
  obtain ⟨a, ⟨ha, hbad⟩, ht⟩ := h S
    (by rintro _ ⟨hw, _⟩; exact hw) ⟨x.val, x.property, hx⟩
  apply hbad
  refine Acc.intro _ ?_
  intro b hb
  apply Classical.byContradiction
  intro hbadB
  exact hb (ht b.val ⟨b.property, hbadB⟩)

/-- Well-founded induction excludes a sequence of missing arrows. -/
theorem no_sequence_of_wellFounded
    (h : WellFounded (fun b a : {w // F.access o w} => ¬ F.access b.val a.val)) :
    ¬ ∃ f : Nat → F.World, (∀ n, F.access o (f n)) ∧
      ∀ n, ¬ F.access (f (n + 1)) (f n) := by
  rintro ⟨f, hf, hmiss⟩
  let a (n : Nat) : {w // F.access o w} := ⟨f n, hf n⟩
  refine h.induction (C := fun w => ∀ n, a n = w → False) (a 0) ?_ 0 rfl
  intro w ih n hn
  subst w
  exact ih (a (n + 1)) (hmiss n) (n + 1) rfl

/-- If a nonempty subset has no target, choose for each member a member
missing it. Iterating this choice from one witness produces the sequence. -/
theorem subset_of_no_sequence
    (h : ¬ ∃ f : Nat → F.World, (∀ n, F.access o (f n)) ∧
      ∀ n, ¬ F.access (f (n + 1)) (f n)) :
    SubsetTarget F o := by
  rintro S hS ⟨a, ha⟩
  apply Classical.byContradiction
  intro hbad
  have step : ∀ s : {w // S w}, ∃ t : {w // S w}, ¬ F.access t.val s.val := by
    intro s
    apply Classical.byContradiction
    intro hn
    apply hbad
    refine ⟨s.val, s.property, ?_⟩
    intro b hb
    exact Classical.byContradiction (fun hmiss => hn ⟨⟨b, hb⟩, hmiss⟩)
  obtain ⟨next, hnext⟩ := Classical.axiomOfChoice step
  let f : Nat → {w // S w} := Nat.rec (motive := fun _ => {w // S w})
    ⟨a, ha⟩ (fun _ s => next s)
  exact h ⟨fun n => (f n).val, fun n => hS _ (f n).property, fun n => hnext (f n)⟩

/-- A target in a countable family would be seen by its successor. -/
theorem no_sequence_of_family_nat (h : FamilyTarget F o Nat) :
    ¬ ∃ f : Nat → F.World, (∀ n, F.access o (f n)) ∧
      ∀ n, ¬ F.access (f (n + 1)) (f n) := by
  rintro ⟨f, hf, hmiss⟩
  obtain ⟨n, hn⟩ := h f hf
  exact hmiss n (hn (n + 1))

theorem subset_iff_wellFounded :
    SubsetTarget F o ↔
      WellFounded (fun b a : {w // F.access o w} => ¬ F.access b.val a.val) :=
  ⟨wellFounded_of_subset, fun h => subset_of_no_sequence (no_sequence_of_wellFounded h)⟩

theorem subset_iff_no_sequence :
    SubsetTarget F o ↔
      ¬ ∃ f : Nat → F.World, (∀ n, F.access o (f n)) ∧
        ∀ n, ¬ F.access (f (n + 1)) (f n) :=
  ⟨fun h => no_sequence_of_family_nat (family_of_subset h ⟨0⟩), subset_of_no_sequence⟩

theorem subset_iff_family_nat : SubsetTarget F o ↔ FamilyTarget F o Nat :=
  ⟨fun h => family_of_subset h ⟨0⟩, fun h => subset_of_no_sequence (no_sequence_of_family_nat h)⟩

/-- A single carrier size tests validity on all nonempty carriers. -/
theorem all_strong_iff_nat :
    (∀ X : Type u, Nonempty X → StrongValid F o X) ↔ StrongValid F o Nat :=
  all_strong_iff.trans (subset_iff_family_nat.trans strong_iff.symm)

theorem strong_of_nat {X : Type v} (h : StrongValid F o Nat) (hne : Nonempty X) :
    StrongValid F o X :=
  strong_of_subset (subset_iff_family_nat.mpr (strong_iff.mp h)) hne

/-- This sequence uses the old companions and the original existence table.
The initial candidate supplies the required inhabitant. Terms may repeat. -/
theorem companion_sequence {M : Model.{u, v}} (hc : AbsenceFactsAccompanied M)
    (hn : ¬ ∃ b, Necessary M b) (start : M.Entity) :
    ∃ (x : Nat → M.Entity) (w : Nat → M.frame.World), x 0 = start ∧
      ∀ n, M.frame.access M.actual (w n) ∧ ¬ M.existsAt (w n) (x n) ∧
        Companion M (x n) (x (n + 1)) ∧ ¬ M.frame.access (w (n + 1)) (w n) := by
  obtain ⟨f, hf⟩ := select_absences hn
  obtain ⟨next, hnext⟩ := Classical.axiomOfChoice hc
  let x : Nat → M.Entity := Nat.rec (motive := fun _ => M.Entity) start (fun _ b => next b)
  refine ⟨x, fun n => f (x n), rfl, ?_⟩
  intro n
  have step : Companion M (x n) (x (n + 1)) := hnext (x n)
  exact ⟨(hf (x n)).1, (hf (x n)).2, step,
    missing_edge step (hf (x (n + 1))).1 (hf (x (n + 1))).2 (hf (x n)).2⟩

/-- The converse uses just the first step, but needs every start. -/
theorem countermodel_iff_sequences (M : Model.{u, v}) :
    (AbsenceFactsAccompanied M ∧ ¬ ∃ b, Necessary M b) ↔
    ∀ start : M.Entity, ∃ (x : Nat → M.Entity) (w : Nat → M.frame.World), x 0 = start ∧
      ∀ n, M.frame.access M.actual (w n) ∧ ¬ M.existsAt (w n) (x n) ∧
        Companion M (x n) (x (n + 1)) ∧ ¬ M.frame.access (w (n + 1)) (w n) := by
  constructor
  · exact fun h => companion_sequence h.1 h.2
  · intro h
    constructor
    · intro a
      obtain ⟨x, w, hx, hs⟩ := h a
      subst a
      exact ⟨x 1, (hs 0).2.2.1⟩
    · rintro ⟨b, hb⟩
      obtain ⟨x, w, hx, hs⟩ := h b
      subst b
      exact (hs 0).2.1 (hb _ (hs 0).1)

end Logos.Grounding.AbsenceBridges
