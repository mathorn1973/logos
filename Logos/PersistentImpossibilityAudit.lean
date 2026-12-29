import Logos

/-! # PERSISTENT-IMPOSSIBILITY-1 audit

Pin the quantifiers, the two different distances from the root, the
treatment of empty types and the comparison with the earlier target test. -/

universe u v w

namespace Logos.Impossibility.Audit

variable (F : Frame.{u}) (o : F.World) (Y : Type v) (ρ : F.World → Y) (Q : Type w)

theorem named (P : Y → Prop) :
    (¬ ∃ t, F.access o t ∧ P (ρ t)) ↔ ∀ t, F.access o t → ¬ P (ρ t) :=
  impossible_iff_box_not (F := F) (ρ := ρ) (o := o) P

theorem logic (h : ∃ t, F.access o t) :
    (∀ P : Y → Prop, (¬ ∃ t, F.access o t ∧ ¬ P (ρ t)) →
      ∀ t, F.access o t → P (ρ t)) ↔ ∀ p : Prop, (¬ ¬ p) → p :=
  positive_recovery_iff_dne ρ h

theorem persistence :
    (∀ P : Y → Prop, (¬ ∃ t, F.access o t ∧ P (ρ t)) →
      ∀ a, F.access o a → ¬ ∃ t, F.access a t ∧ P (ρ t)) ↔
    ∀ y, (∃ a, F.access o a ∧ ∃ t, F.access a t ∧ ρ t = y) →
      ∃ s, F.access o s ∧ ρ s = y :=
  persists_iff (F := F) (ρ := ρ) (o := o)

theorem paths (h : ∀ a, Persists F ρ a) (P : Y → Prop) (hi : Impossible F ρ o P)
    (n : Nat) (b : F.World) (p : Path F n o b) : Impossible F ρ b P :=
  along_path h hi p

theorem recovery :
    (∀ P : Y → Prop, (∀ a, F.access o a → Impossible F ρ a P) → Impossible F ρ o P) ↔
      ∀ y, (∃ s, F.access o s ∧ ρ s = y) →
        ∃ a, F.access o a ∧ ∃ t, F.access a t ∧ ρ t = y :=
  recover_iff

theorem fixed_size :
    (∀ P : Q → Y → Prop,
      (∀ a, F.access o a → ∃ q, ¬ ∃ t, F.access a t ∧ P q (ρ t)) →
        ∃ q, ∀ a, F.access o a → ¬ ∃ t, F.access a t ∧ P q (ρ t)) ↔
    (∀ f : Q → Y, (∀ q, ∃ a, F.access o a ∧ ∃ t, F.access a t ∧ ρ t = f q) →
      ∃ a, F.access o a ∧ ∀ q, ∃ t, F.access a t ∧ ρ t = f q) :=
  uniform_iff_covers (F := F) (ρ := ρ) (o := o) (Q := Q)

theorem unrestricted :
    (∀ X : Type v, Nonempty X → Uniform F ρ o X) ↔
      (¬ ∃ a, F.access o a) ∨
      (∃ a, F.access o a ∧ ∀ y, Twice F ρ o y → Seen F ρ a y) :=
  all_uniform_iff

theorem arbitrary_universes (h : (¬ ∃ a, F.access o a) ∨ Observer F ρ o)
    (ne : Nonempty Q) : Uniform F ρ o Q := uniform_of_observer_or_empty h ne

theorem self (ho : F.access o o) (h : Persists F ρ o) : Uniform F ρ o Q :=
  uniform_of_self_of_persists ho h

theorem step (a b : F.World) :
    (ρ a, fun y => ∃ t, F.access a t ∧ ρ t = y) =
    (ρ b, fun y => ∃ t, F.access b t ∧ ρ t = y) ↔
    ρ a = ρ b ∧ ∀ P : Y → Prop, Impossible F ρ a P ↔ Impossible F ρ b P :=
  next_view_iff

theorem minimal (σ : F.World → Q)
    (hρ : ∀ a b, σ a = σ b → ρ a = ρ b)
    (hi : ∀ a b, σ a = σ b → ∀ P : Y → Prop, Impossible F ρ a P ↔ Impossible F ρ b P) :
    ∀ a b, σ a = σ b → NextView F ρ a = NextView F ρ b :=
  least_view hρ hi

theorem target_is_previous_test :
    ImpossibilityModels.Order.Target F o ↔ Grounding.AbsenceBridges.SubsetTarget F o :=
  Iff.rfl

theorem arbitrary_size (J : Type u) (ne : Nonempty J) :
    ∃ (G : Frame.{u}) (a : G.World) (r : G.World → J → Bool),
      Transitive G ∧ (∀ b, G.access a b → G.access b b) ∧
      Uniform G r a J ∧ ¬ Uniform G r a (J → Bool) :=
  ImpossibilityModels.Size.exists_separation J ne

open GroundingModels.ImpossibilityExamples.Separate in
theorem separation :
    Reflexive frame ∧ Transitive frame ∧
    (∀ x, Grounding.Contingent M x) ∧
    box frame (fun t => (M.existsAt t false ∨ M.existsAt t true) ∧ ¬ together t) M.actual ∧
    ¬ ∃ x, Grounding.Necessary M x :=
  ⟨reflexive, transitive, each_contingent, necessary_exactly_one, no_necessary⟩

end Logos.Impossibility.Audit

#print axioms Logos.Impossibility.persists_of_transitive
#print axioms Logos.Impossibility.uniform_of_covers
#print axioms Logos.Impossibility.uniform_iff_covers
#print axioms Logos.Impossibility.uniform_of_observer
#print axioms Logos.Impossibility.impossible_iff_box_not
#print axioms Logos.Impossibility.common_iff_two_boxes
#print axioms Logos.Impossibility.persists_iff
#print axioms Logos.Impossibility.persists_id_iff
#print axioms Logos.Impossibility.all_persist_id_iff
#print axioms Logos.Impossibility.recover_iff
#print axioms Logos.Impossibility.recover_of_self
#print axioms Logos.Impossibility.along_path
#print axioms Logos.Impossibility.uniform_of_self_of_persists
#print axioms Logos.Impossibility.uniform_of_empty_alternatives
#print axioms Logos.Impossibility.uniform_empty_iff
#print axioms Logos.Impossibility.uniform_of_observer_or_empty
#print axioms Logos.Impossibility.all_uniform_iff
#print axioms Logos.Impossibility.agree_iff
#print axioms Logos.Impossibility.next_view_iff
#print axioms Logos.Impossibility.least_view
#print axioms Logos.Impossibility.no_refinement_iff
#print axioms Logos.Impossibility.persists_next_view
#print axioms Logos.Impossibility.impossible_failure_iff
#print axioms Logos.Impossibility.recover_positive
#print axioms Logos.Impossibility.recover_positive_classical
#print axioms Logos.Impossibility.positive_recovery_iff_dne
#print axioms Logos.GroundingModels.ImpossibilityExamples.Split.transitive
#print axioms Logos.GroundingModels.ImpossibilityExamples.Split.persists
#print axioms Logos.GroundingModels.ImpossibilityExamples.Split.root_not_reflexive
#print axioms Logos.GroundingModels.ImpossibilityExamples.Split.leaf_loop
#print axioms Logos.GroundingModels.ImpossibilityExamples.Split.leaf_sees_only_itself
#print axioms Logos.GroundingModels.ImpossibilityExamples.Split.not_uniform
#print axioms Logos.GroundingModels.ImpossibilityExamples.Refined.reflexive
#print axioms Logos.GroundingModels.ImpossibilityExamples.Refined.root_middle
#print axioms Logos.GroundingModels.ImpossibilityExamples.Refined.root_misses_last
#print axioms Logos.GroundingModels.ImpossibilityExamples.Refined.observer
#print axioms Logos.GroundingModels.ImpossibilityExamples.Refined.uniform
#print axioms Logos.GroundingModels.ImpossibilityExamples.Refined.not_persistent
#print axioms Logos.GroundingModels.ImpossibilityExamples.Refined.coarse_persists
#print axioms Logos.GroundingModels.ImpossibilityExamples.Refined.same_color
#print axioms Logos.GroundingModels.ImpossibilityExamples.Refined.last_misses_root_color
#print axioms Logos.GroundingModels.ImpossibilityExamples.Refined.no_visible_loss
#print axioms Logos.GroundingModels.ImpossibilityExamples.Refined.refined_fails
#print axioms Logos.GroundingModels.ImpossibilityExamples.Refined.different_next_views
#print axioms Logos.GroundingModels.ImpossibilityExamples.OneStep.serial
#print axioms Logos.GroundingModels.ImpossibilityExamples.OneStep.transitive
#print axioms Logos.GroundingModels.ImpossibilityExamples.OneStep.common_impossibility
#print axioms Logos.GroundingModels.ImpossibilityExamples.OneStep.not_necessary_negation
#print axioms Logos.GroundingModels.ImpossibilityExamples.Separate.reflexive
#print axioms Logos.GroundingModels.ImpossibilityExamples.Separate.transitive
#print axioms Logos.GroundingModels.ImpossibilityExamples.Separate.persists
#print axioms Logos.GroundingModels.ImpossibilityExamples.Separate.possible_elsewhere
#print axioms Logos.GroundingModels.ImpossibilityExamples.Separate.impossible_here
#print axioms Logos.GroundingModels.ImpossibilityExamples.Separate.impossible_at_alternatives
#print axioms Logos.GroundingModels.ImpossibilityExamples.Separate.every_world_inhabited
#print axioms Logos.GroundingModels.ImpossibilityExamples.Separate.absent_opposite
#print axioms Logos.GroundingModels.ImpossibilityExamples.Separate.actual_contingent
#print axioms Logos.GroundingModels.ImpossibilityExamples.Separate.no_necessary
#print axioms Logos.GroundingModels.ImpossibilityExamples.Separate.each_contingent
#print axioms Logos.GroundingModels.ImpossibilityExamples.Separate.necessary_exactly_one
#print axioms Logos.ImpossibilityModels.Order.transitive
#print axioms Logos.ImpossibilityModels.Order.loops
#print axioms Logos.ImpossibilityModels.Order.Up.trans
#print axioms Logos.ImpossibilityModels.Order.Up.reflexive_alternatives
#print axioms Logos.ImpossibilityModels.Order.Up.observer
#print axioms Logos.ImpossibilityModels.Order.Up.uniform
#print axioms Logos.ImpossibilityModels.Order.Up.no_target
#print axioms Logos.ImpossibilityModels.Order.Down.trans
#print axioms Logos.ImpossibilityModels.Order.Down.reflexive_alternatives
#print axioms Logos.ImpossibilityModels.Order.Down.least
#print axioms Logos.ImpossibilityModels.Order.Down.target
#print axioms Logos.ImpossibilityModels.Order.Down.finite_bound
#print axioms Logos.ImpossibilityModels.Order.Down.finite_uniform
#print axioms Logos.ImpossibilityModels.Order.Down.not_uniform_nat
#print axioms Logos.ImpossibilityModels.Order.Down.no_observer
#print axioms Logos.ImpossibilityModels.Size.transitive
#print axioms Logos.ImpossibilityModels.Size.root_not_reflexive
#print axioms Logos.ImpossibilityModels.Size.alternative_reflexive
#print axioms Logos.ImpossibilityModels.Size.persistence
#print axioms Logos.ImpossibilityModels.Size.seen_iff
#print axioms Logos.ImpossibilityModels.Size.covers_index
#print axioms Logos.ImpossibilityModels.Size.uniform_index
#print axioms Logos.ImpossibilityModels.Size.diagonal_missing
#print axioms Logos.ImpossibilityModels.Size.local_impossibility
#print axioms Logos.ImpossibilityModels.Size.each_possible
#print axioms Logos.ImpossibilityModels.Size.no_common_impossibility
#print axioms Logos.ImpossibilityModels.Size.not_uniform_functions
#print axioms Logos.ImpossibilityModels.Size.no_observer
#print axioms Logos.ImpossibilityModels.Size.size_separation
#print axioms Logos.ImpossibilityModels.Size.exists_separation
#print axioms Logos.ImpossibilityModels.Size.nat_separation
