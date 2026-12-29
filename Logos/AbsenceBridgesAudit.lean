import Logos

/-! # ABSENCE-BRIDGES-1 boundary and axiom audit

These signatures spell out access, quantifier order and the existence table.
In particular, the fixed-carrier tests cannot acquire a nonemptiness premise.
The sequence of companions is in the arbitrary input model. -/

universe u v

namespace Logos.Grounding.AbsenceBridges.Audit

variable (F : Frame.{u}) (o : F.World) (X : Type v)

theorem weak :
    (∀ E : F.World → X → Prop,
      (∀ a, F.access o a → ∀ x, (∃ t, F.access a t ∧ ¬ E t x) → ∃ b, E a b) ↔
        ∀ a, F.access o a → ∃ b, E a b) ↔
      ∀ a, F.access o a → Nonempty X ∧ F.access a a :=
  weak_iff (F := F) (o := o) (X := X)

theorem strong :
    (∀ E : F.World → X → Prop,
      (∀ x, ∃ b, ∀ a, F.access o a → (∃ t, F.access a t ∧ ¬ E t x) → E a b) ↔
        ∃ b, ∀ a, F.access o a → E a b) ↔
      ∀ f : X → F.World, (∀ x, F.access o (f x)) → ∃ x, ∀ y, F.access (f y) (f x) :=
  strong_iff (F := F) (o := o) (X := X)

theorem weak_model (M : Model.{u, v})
    (h : ∀ a, M.frame.access M.actual a → Nonempty M.Entity ∧ M.frame.access a a) :
    AbsenceFactsInhabited M ↔ ∀ a, M.frame.access M.actual a → ∃ b, M.existsAt a b :=
  inhabited_iff h

theorem strong_model (M : Model.{u, v})
    (h : ∀ f : M.Entity → M.frame.World, (∀ x, M.frame.access M.actual (f x)) →
      ∃ x, ∀ y, M.frame.access (f y) (f x)) :
    AbsenceFactsAccompanied M ↔ ∃ b, Necessary M b :=
  accompanied_iff h

theorem pair (M : Model.{u, v}) (f : M.Entity → M.frame.World) (x b : M.Entity)
    (hx : ¬ M.existsAt (f x) x) (hb : ¬ M.existsAt (f b) b)
    (h : Companion M x b) : Companion (reduced M.frame M.actual f) x b :=
  keep_companion_at (f := f) hx hb h

theorem selection (M : Model.{u, v}) (f : M.Entity → M.frame.World)
    (hf : ∀ x, ¬ M.existsAt (f x) x) (x b : M.Entity)
    (h : ∀ a, M.frame.access M.actual a → PossiblyAbsent M x a → M.existsAt a b) :
    ∀ a, M.frame.access M.actual a → (∃ t, M.frame.access a t ∧ ¬ (t ≠ f x)) → a ≠ f b :=
  keep_companion (M := M) (x := x) (b := b) hf h

theorem reduction (M : Model.{u, v}) (h : AbsenceFactsAccompanied M)
    (hn : ¬ ∃ b, Necessary M b) :
    ∃ f : M.Entity → M.frame.World,
      (∀ x, M.frame.access M.actual (f x) ∧ ¬ M.existsAt (f x) x) ∧
      AbsenceFactsAccompanied (table M.frame M.actual M.Entity (fun w x => w ≠ f x)) ∧
      ¬ ∃ b, ∀ a, M.frame.access M.actual a → a ≠ f b :=
  reduce_countermodel h hn

theorem all_carriers :
    (∀ Y : Type u, Nonempty Y → StrongValid F o Y) ↔
      ∀ S : F.World → Prop, (∀ a, S a → F.access o a) → (∃ a, S a) →
        ∃ a, S a ∧ ∀ b, S b → F.access b a :=
  all_strong_iff

theorem countable_test (hn : Nonempty X) (h : StrongValid F o Nat) :
    StrongValid F o X :=
  strong_of_nat h hn

theorem well_founded :
    (∀ Y : Type u, Nonempty Y → StrongValid F o Y) ↔
      WellFounded (fun b a : {w // F.access o w} => ¬ F.access b.val a.val) :=
  all_strong_iff.trans subset_iff_wellFounded

theorem no_sequence :
    StrongValid F o Nat ↔
      ¬ ∃ f : Nat → F.World, (∀ n, F.access o (f n)) ∧
        ∀ n, ¬ F.access (f (n + 1)) (f n) :=
  all_strong_iff_nat.symm.trans (all_strong_iff.trans subset_iff_no_sequence)

theorem trace_in_model (M : Model.{u, v}) (h : AbsenceFactsAccompanied M)
    (hn : ¬ ∃ b, Necessary M b) (start : M.Entity) :
    ∃ (x : Nat → M.Entity) (w : Nat → M.frame.World), x 0 = start ∧
      ∀ n, M.frame.access M.actual (w n) ∧ ¬ M.existsAt (w n) (x n) ∧
        (∀ a, M.frame.access M.actual a → PossiblyAbsent M (x n) a →
          M.existsAt a (x (n + 1))) ∧ ¬ M.frame.access (w (n + 1)) (w n) :=
  companion_sequence h hn start

theorem every_start (M : Model.{u, v}) :
    (AbsenceFactsAccompanied M ∧ ¬ ∃ b, Necessary M b) ↔
    ∀ start : M.Entity, ∃ (x : Nat → M.Entity) (w : Nat → M.frame.World), x 0 = start ∧
      ∀ n, M.frame.access M.actual (w n) ∧ ¬ M.existsAt (w n) (x n) ∧
        Companion M (x n) (x (n + 1)) ∧ ¬ M.frame.access (w (n + 1)) (w n) :=
  countermodel_iff_sequences M

end Logos.Grounding.AbsenceBridges.Audit

#print axioms Logos.Grounding.AbsenceBridges.family_of_subset
#print axioms Logos.Grounding.AbsenceBridges.subset_of_shared
#print axioms Logos.Grounding.AbsenceBridges.loops_of_subset
#print axioms Logos.Grounding.AbsenceBridges.family_unit_iff_loops
#print axioms Logos.Grounding.AbsenceBridges.inhabited_iff
#print axioms Logos.Grounding.AbsenceBridges.weak_iff
#print axioms Logos.Grounding.AbsenceBridges.weak_iff_loops
#print axioms Logos.Grounding.AbsenceBridges.select_absences
#print axioms Logos.Grounding.AbsenceBridges.missing_edge
#print axioms Logos.Grounding.AbsenceBridges.keep_companion_at
#print axioms Logos.Grounding.AbsenceBridges.keep_companion
#print axioms Logos.Grounding.AbsenceBridges.reduced_no_necessary
#print axioms Logos.Grounding.AbsenceBridges.reduce_countermodel
#print axioms Logos.Grounding.AbsenceBridges.reduced_companion_iff
#print axioms Logos.Grounding.AbsenceBridges.reduced_accompanied_iff
#print axioms Logos.Grounding.AbsenceBridges.accompanied_iff
#print axioms Logos.Grounding.AbsenceBridges.strong_iff
#print axioms Logos.Grounding.AbsenceBridges.strong_of_subset
#print axioms Logos.Grounding.AbsenceBridges.all_strong_iff
#print axioms Logos.Grounding.AbsenceBridges.wellFounded_of_subset
#print axioms Logos.Grounding.AbsenceBridges.no_sequence_of_wellFounded
#print axioms Logos.Grounding.AbsenceBridges.subset_of_no_sequence
#print axioms Logos.Grounding.AbsenceBridges.no_sequence_of_family_nat
#print axioms Logos.Grounding.AbsenceBridges.subset_iff_wellFounded
#print axioms Logos.Grounding.AbsenceBridges.subset_iff_no_sequence
#print axioms Logos.Grounding.AbsenceBridges.subset_iff_family_nat
#print axioms Logos.Grounding.AbsenceBridges.all_strong_iff_nat
#print axioms Logos.Grounding.AbsenceBridges.strong_of_nat
#print axioms Logos.Grounding.AbsenceBridges.companion_sequence
#print axioms Logos.Grounding.AbsenceBridges.countermodel_iff_sequences
#print axioms Logos.GroundingModels.AbsenceBridges.Chain.subset_target
#print axioms Logos.GroundingModels.AbsenceBridges.Chain.not_shared
#print axioms Logos.GroundingModels.AbsenceBridges.Fork.loops
#print axioms Logos.GroundingModels.AbsenceBridges.Fork.singleton_target
#print axioms Logos.GroundingModels.AbsenceBridges.Fork.singleton_strong_valid
#print axioms Logos.GroundingModels.AbsenceBridges.Fork.not_pair_target
#print axioms Logos.GroundingModels.AbsenceBridges.Fork.not_subset_target
#print axioms Logos.GroundingModels.AbsenceBridges.Fork.actual_contingent
#print axioms Logos.GroundingModels.AbsenceBridges.Fork.every_alternative_inhabited
#print axioms Logos.GroundingModels.AbsenceBridges.Fork.other_is_companion
#print axioms Logos.GroundingModels.AbsenceBridges.Fork.accompanied
#print axioms Logos.GroundingModels.AbsenceBridges.Fork.no_necessary
#print axioms Logos.GroundingModels.AbsenceBridges.Fork.not_strong_valid
#print axioms Logos.GroundingModels.AbsenceBridges.Ascending.finite_maximum
#print axioms Logos.GroundingModels.AbsenceBridges.Ascending.finite_target
#print axioms Logos.GroundingModels.AbsenceBridges.Ascending.finite_strong_valid
#print axioms Logos.GroundingModels.AbsenceBridges.Ascending.not_countable_target
#print axioms Logos.GroundingModels.AbsenceBridges.Ascending.not_subset_target
#print axioms Logos.GroundingModels.AbsenceBridges.Ascending.next_is_companion
#print axioms Logos.GroundingModels.AbsenceBridges.Ascending.accompanied
#print axioms Logos.GroundingModels.AbsenceBridges.Ascending.no_necessary
#print axioms Logos.GroundingModels.AbsenceBridges.Ascending.not_strong_valid
#print axioms Logos.GroundingModels.AbsenceBridges.Ascending.selected_absences
#print axioms Logos.GroundingModels.AbsenceBridges.Ascending.original_accompanied
#print axioms Logos.GroundingModels.AbsenceBridges.Ascending.original_no_necessary
#print axioms Logos.GroundingModels.AbsenceBridges.Ascending.same_at_one
#print axioms Logos.GroundingModels.AbsenceBridges.Ascending.lost_possibility
#print axioms Logos.GroundingModels.AbsenceBridges.Ascending.gained_companion
#print axioms Logos.GroundingModels.AbsenceBridges.MissingLoop.not_loops
#print axioms Logos.GroundingModels.AbsenceBridges.MissingLoop.inhabited_requirement
#print axioms Logos.GroundingModels.AbsenceBridges.MissingLoop.empty_alternative
#print axioms Logos.GroundingModels.AbsenceBridges.MissingLoop.not_weak_valid
#print axioms Logos.GroundingModels.AbsenceBridges.EmptyCases.loop_reflexive
#print axioms Logos.GroundingModels.AbsenceBridges.EmptyCases.loop_not_weak_valid
#print axioms Logos.GroundingModels.AbsenceBridges.EmptyCases.isolated_weak_valid
#print axioms Logos.GroundingModels.AbsenceBridges.EmptyCases.isolated_strong_valid
#print axioms Logos.GroundingModels.AbsenceBridges.EmptyCases.isolated_no_empty_target
#print axioms Logos.GroundingModels.AbsenceBridges.EmptyCases.isolated_not_strong_valid
