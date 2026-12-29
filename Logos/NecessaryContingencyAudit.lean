import Logos

/-! # NECESSARY-CONTINGENCY-1 audit

Boundary pins: if a statement below is strengthened, for instance by replacing
the local frame condition by a global one or by adding an axiom record to a
hypothesis list, the wrapper stops elaborating. The unfolding pins state what
each new predicate and fact carrier says in terms of `access` and `existsAt`
alone; they stop elaborating if a definition is changed. Then the axioms of
every result of the cut are printed. -/

universe u v w

namespace Logos
namespace Grounding

/-- 5.1 takes no premise at all. -/
theorem audit_necessaryContingency_dichotomy_boundary
    (M : Model.{u, v}) (x : M.Entity) :
    NecessaryFact (possibleAbsence M) x ∨
      diamond M.frame (box M.frame (fun world => M.existsAt world x)) M.actual :=
  possibleAbsence_necessary_or_possibly_necessary M x

/-- 5.2 needs the frame condition at the actual world only, written out here,
and nothing else. -/
theorem audit_necessaryContingency_principle5_boundary
    {M : Model.{u, v}}
    (hShared : ∀ ⦃a b⦄, M.frame.access M.actual a → M.frame.access M.actual b →
      M.frame.access a b)
    (φ : Formula M.frame) (h : diamond M.frame φ M.actual) :
    box M.frame (diamond M.frame φ) M.actual :=
  possible_necessarily_possible_of_sharedAlternatives hShared φ h

/-- The contingency statement of 5.2, with `Contingent` and the frame condition only. -/
theorem audit_necessaryContingency_contingency_boundary
    {M : Model.{u, v}}
    (hShared : ∀ ⦃a b⦄, M.frame.access M.actual a → M.frame.access M.actual b →
      M.frame.access a b)
    {x : M.Entity} (h : Contingent M x) :
    box M.frame (ContingentAt M.frame (fun world => M.existsAt world x)) M.actual :=
  contingency_necessary_of_sharedAlternatives hShared h

/-- The `W` form of 5.2: the body of `W` written out, no named witness, no record. -/
theorem audit_necessaryContingency_witness_boundary
    {M : Model.{u, v}}
    (hShared : ∀ ⦃a b⦄, M.frame.access M.actual a → M.frame.access M.actual b →
      M.frame.access a b)
    (hWitness : ∃ x, Actual M x ∧ ¬ Necessary M x) :
    ∃ x, Actual M x ∧ NecessaryFact (possibleAbsence M) x :=
  exists_necessary_possibleAbsence_of_nonNecessary hShared hWitness

/-- The A0 form of 5.2: the field of A0 written out, no record. -/
theorem audit_necessaryContingency_actual_boundary
    {M : Model.{u, v}}
    (hShared : ∀ ⦃a b⦄, M.frame.access M.actual a → M.frame.access M.actual b →
      M.frame.access a b)
    (hActual : ∃ x, Actual M x) :
    (∃ x, Actual M x ∧ Necessary M x) ∨
      (∃ x, Actual M x ∧ ActualFact (possibleAbsence M) x ∧
        NecessaryFact (possibleAbsence M) x) :=
  necessary_entity_or_necessary_possibleAbsence hShared hActual

/-- The fact carrier of possible absences is fixed by the frame. -/
theorem audit_possibleAbsence_unfolds
    (M : Model.{u, v}) (x : M.Entity) :
    NecessaryFact (possibleAbsence M) x ↔
      ∀ a, M.frame.access M.actual a → ∃ t, M.frame.access a t ∧ ¬ M.existsAt t x :=
  Iff.rfl

/-- The fact carrier of possible failures is fixed by the frame and the carrier. -/
theorem audit_possibleFailure_unfolds
    {M : Model.{u, v}} (F : FactModel.{u, v, w} M) (p : F.Fact) :
    NecessaryFact (possibleFailure F) p ↔
      ∀ a, M.frame.access M.actual a → ∃ t, M.frame.access a t ∧ ¬ F.holdsAt t p :=
  Iff.rfl

/-- The weak bridge mentions only `access` and `existsAt`. -/
theorem audit_absenceFactsInhabited_unfolds
    (M : Model.{u, v}) :
    AbsenceFactsInhabited M ↔
      ∀ a, M.frame.access M.actual a →
        ∀ x, (∃ t, M.frame.access a t ∧ ¬ M.existsAt t x) → ∃ b, M.existsAt a b :=
  Iff.rfl

/-- The strong bridge mentions only `access` and `existsAt`. -/
theorem audit_absenceFactsAccompanied_unfolds
    (M : Model.{u, v}) :
    AbsenceFactsAccompanied M ↔
      ∀ x, ∃ b, ∀ a, M.frame.access M.actual a →
        (∃ t, M.frame.access a t ∧ ¬ M.existsAt t x) → M.existsAt a b :=
  Iff.rfl

/-- 5.5, weak bridge: the frame condition and one possibly absent entity. -/
theorem audit_necessaryContingency_weak_bridge_boundary
    {M : Model.{u, v}}
    (hShared : ∀ ⦃a b⦄, M.frame.access M.actual a → M.frame.access M.actual b →
      M.frame.access a b)
    (hSome : ∃ x, PossiblyAbsent M x M.actual) :
    AbsenceFactsInhabited M ↔
      box M.frame (fun world => ∃ b, M.existsAt world b) M.actual :=
  absenceFactsInhabited_iff_no_empty_alternative hShared hSome

/-- 5.5, strong bridge: the frame condition and one possibly absent entity. -/
theorem audit_necessaryContingency_strong_bridge_boundary
    {M : Model.{u, v}}
    (hShared : ∀ ⦃a b⦄, M.frame.access M.actual a → M.frame.access M.actual b →
      M.frame.access a b)
    (hSome : ∃ x, PossiblyAbsent M x M.actual) :
    AbsenceFactsAccompanied M ↔ ∃ a, Necessary M a :=
  absenceFactsAccompanied_iff_exists_necessary hShared hSome

/-- Added after review: the converse of the weak bridge takes no premise. -/
theorem audit_necessaryContingency_weak_bridge_converse_boundary
    {M : Model.{u, v}}
    (h : box M.frame (fun world => ∃ b, M.existsAt world b) M.actual) :
    AbsenceFactsInhabited M :=
  absenceFactsInhabited_of_no_empty_alternative h

/-- Added after review: the converse of the strong bridge takes no premise. -/
theorem audit_necessaryContingency_strong_bridge_converse_boundary
    {M : Model.{u, v}} (h : ∃ a, Necessary M a) :
    AbsenceFactsAccompanied M :=
  absenceFactsAccompanied_of_exists_necessary h

/-- Added after review: forward, the weak bridge needs the frame condition and
an entity, not a possibly absent one. -/
theorem audit_necessaryContingency_weak_bridge_nonempty_boundary
    {M : Model.{u, v}}
    (hShared : ∀ ⦃a b⦄, M.frame.access M.actual a → M.frame.access M.actual b →
      M.frame.access a b)
    (hEntity : Nonempty M.Entity) (hInhabited : AbsenceFactsInhabited M) :
    box M.frame (fun world => ∃ b, M.existsAt world b) M.actual :=
  no_empty_alternative_of_inhabited_of_nonempty hShared hEntity hInhabited

/-- Added after review: forward, the strong bridge needs the frame condition and
an entity, not a possibly absent one. -/
theorem audit_necessaryContingency_strong_bridge_nonempty_boundary
    {M : Model.{u, v}}
    (hShared : ∀ ⦃a b⦄, M.frame.access M.actual a → M.frame.access M.actual b →
      M.frame.access a b)
    (hEntity : Nonempty M.Entity) (hAccompanied : AbsenceFactsAccompanied M) :
    ∃ a, Necessary M a :=
  exists_necessary_of_accompanied_of_nonempty hShared hEntity hAccompanied

/-- Added after review: the frame condition is principle 5 at the actual world. -/
theorem audit_necessaryContingency_correspondence_boundary
    (M : Model.{u, v}) :
    (∀ ⦃a b⦄, M.frame.access M.actual a → M.frame.access M.actual b →
        M.frame.access a b) ↔
      ∀ φ : Formula M.frame, diamond M.frame φ M.actual →
        box M.frame (diamond M.frame φ) M.actual :=
  sharedAlternatives_iff_principle5_at_actual M

end Grounding
end Logos

-- 5.1
#print axioms Logos.box_diamond_not_or_diamond_box
#print axioms Logos.Grounding.possibleAbsence_necessary_or_possibly_necessary

-- 5.2, predicted axiom-free
#print axioms Logos.Grounding.sharedAlternatives_of_euclidean
#print axioms Logos.Grounding.possible_necessarily_possible_of_sharedAlternatives
#print axioms Logos.Grounding.possibleAbsence_necessary_of_sharedAlternatives
#print axioms Logos.Grounding.contingency_necessary_of_sharedAlternatives
#print axioms Logos.Grounding.possibleFailure_necessary_of_sharedAlternatives

-- 5.2, classical
#print axioms Logos.Grounding.possiblyAbsent_of_not_necessary
#print axioms Logos.Grounding.exists_necessary_possibleAbsence_of_nonNecessary
#print axioms Logos.Grounding.necessary_entity_or_necessary_possibleAbsence

-- 5.5, predicted axiom-free
#print axioms Logos.Grounding.absenceFactsInhabited_of_accompanied
#print axioms Logos.Grounding.absenceFactsInhabited_iff_no_empty_alternative
#print axioms Logos.Grounding.absenceFactsAccompanied_iff_exists_necessary

-- 5.3, the accepted brute entity model
#print axioms Logos.GroundingModels.NecessaryContingency.AcceptedBrute.sharedAlternatives
#print axioms Logos.GroundingModels.NecessaryContingency.AcceptedBrute.no_entity_necessary
#print axioms Logos.GroundingModels.NecessaryContingency.AcceptedBrute.possibleAbsence_actual
#print axioms Logos.GroundingModels.NecessaryContingency.AcceptedBrute.possibleAbsence_necessary
#print axioms Logos.GroundingModels.NecessaryContingency.AcceptedBrute.empty_alternative
#print axioms Logos.GroundingModels.NecessaryContingency.AcceptedBrute.not_absenceFactsInhabited

-- 5.3, the accepted brute totality model
#print axioms Logos.GroundingModels.NecessaryContingency.AcceptedBruteTotality.sharedAlternatives
#print axioms Logos.GroundingModels.NecessaryContingency.AcceptedBruteTotality.no_actual_entity_necessary
#print axioms Logos.GroundingModels.NecessaryContingency.AcceptedBruteTotality.totality_not_necessary
#print axioms Logos.GroundingModels.NecessaryContingency.AcceptedBruteTotality.possibleAbsence_necessary
#print axioms Logos.GroundingModels.NecessaryContingency.AcceptedBruteTotality.possibleFailure_totality_necessary
#print axioms Logos.GroundingModels.NecessaryContingency.AcceptedBruteTotality.sharedAlternatives_without_local_explanation

-- 5.4
#print axioms Logos.GroundingModels.NecessaryContingency.sharedAlternatives_needed
#print axioms Logos.GroundingModels.NecessaryContingency.foundation_package_does_not_give_sharedAlternatives
#print axioms Logos.GroundingModels.NecessaryContingency.sharedAlternatives_does_not_give_A4
#print axioms Logos.GroundingModels.NecessaryContingency.Fork.foundation
#print axioms Logos.GroundingModels.NecessaryContingency.Fork.reflexive
#print axioms Logos.GroundingModels.NecessaryContingency.Fork.transitive
#print axioms Logos.GroundingModels.NecessaryContingency.Fork.alternatives
#print axioms Logos.GroundingModels.NecessaryContingency.Fork.not_euclidean
#print axioms Logos.GroundingModels.NecessaryContingency.Fork.not_sharedAlternatives
#print axioms Logos.GroundingModels.NecessaryContingency.Fork.contingent
#print axioms Logos.GroundingModels.NecessaryContingency.Fork.not_necessary
#print axioms Logos.GroundingModels.NecessaryContingency.Fork.not_possiblyAbsent_at_kept
#print axioms Logos.GroundingModels.NecessaryContingency.Fork.possibleAbsence_not_necessary
#print axioms Logos.GroundingModels.NecessaryContingency.Fork.contingency_not_necessary
#print axioms Logos.GroundingModels.NecessaryContingency.Fork.possibly_necessary
#print axioms Logos.GroundingModels.NecessaryContingency.ForkGrounded.package
#print axioms Logos.GroundingModels.NecessaryContingency.ForkGrounded.alternatives
#print axioms Logos.GroundingModels.NecessaryContingency.ForkGrounded.not_sharedAlternatives
#print axioms Logos.GroundingModels.NecessaryContingency.ForkGrounded.root_necessary
#print axioms Logos.GroundingModels.NecessaryContingency.ForkGrounded.thing_contingent
#print axioms Logos.GroundingModels.NecessaryContingency.ForkGrounded.possibleAbsence_not_necessary

-- 5.6
#print axioms Logos.GroundingModels.NecessaryContingency.sharedAlternatives_does_not_give_inhabited
#print axioms Logos.GroundingModels.NecessaryContingency.inhabited_does_not_give_accompanied
#print axioms Logos.GroundingModels.NecessaryContingency.accompanied_does_not_give_A4
#print axioms Logos.GroundingModels.NecessaryContingency.Relay.foundation
#print axioms Logos.GroundingModels.NecessaryContingency.Relay.a5
#print axioms Logos.GroundingModels.NecessaryContingency.Relay.sharedAlternatives
#print axioms Logos.GroundingModels.NecessaryContingency.Relay.some_possiblyAbsent
#print axioms Logos.GroundingModels.NecessaryContingency.Relay.no_entity_necessary
#print axioms Logos.GroundingModels.NecessaryContingency.Relay.absenceFactsInhabited
#print axioms Logos.GroundingModels.NecessaryContingency.Relay.not_absenceFactsAccompanied
#print axioms Logos.GroundingModels.NecessaryContingency.Beside.foundation
#print axioms Logos.GroundingModels.NecessaryContingency.Beside.a5
#print axioms Logos.GroundingModels.NecessaryContingency.Beside.sharedAlternatives
#print axioms Logos.GroundingModels.NecessaryContingency.Beside.necessary_entity
#print axioms Logos.GroundingModels.NecessaryContingency.Beside.absenceFactsAccompanied
#print axioms Logos.GroundingModels.NecessaryContingency.Beside.nothing_grounds
#print axioms Logos.GroundingModels.NecessaryContingency.Beside.brute_contingent
#print axioms Logos.GroundingModels.NecessaryContingency.Beside.a4_fails

-- added after review: the frame condition, and the directions of 5.5 taken apart
#print axioms Logos.Grounding.sharedAlternatives_iff_principle5_at_actual
#print axioms Logos.Grounding.absenceFactsInhabited_of_no_empty_alternative
#print axioms Logos.Grounding.absenceFactsAccompanied_of_exists_necessary
#print axioms Logos.Grounding.no_empty_alternative_of_inhabited_of_nonempty
#print axioms Logos.Grounding.exists_necessary_of_accompanied_of_nonempty

-- added after review: models for the hypotheses of 5.2 and 5.5
#print axioms Logos.GroundingModels.NecessaryContingency.sharedAlternatives_does_not_give_euclidean
#print axioms Logos.GroundingModels.NecessaryContingency.SharedNotEuclidean.sharedAlternatives
#print axioms Logos.GroundingModels.NecessaryContingency.SharedNotEuclidean.not_euclidean
#print axioms Logos.GroundingModels.NecessaryContingency.SharedNotEuclidean.contingent
#print axioms Logos.GroundingModels.NecessaryContingency.sharedAlternatives_needed_for_weak_bridge
#print axioms Logos.GroundingModels.NecessaryContingency.sharedAlternatives_needed_for_strong_bridge
#print axioms Logos.GroundingModels.NecessaryContingency.DeadEnd.not_sharedAlternatives
#print axioms Logos.GroundingModels.NecessaryContingency.DeadEnd.some_possiblyAbsent
#print axioms Logos.GroundingModels.NecessaryContingency.DeadEnd.absenceFactsAccompanied
#print axioms Logos.GroundingModels.NecessaryContingency.DeadEnd.absenceFactsInhabited
#print axioms Logos.GroundingModels.NecessaryContingency.DeadEnd.empty_alternative
#print axioms Logos.GroundingModels.NecessaryContingency.DeadEnd.no_entity_necessary
#print axioms Logos.GroundingModels.NecessaryContingency.entity_needed_for_weak_bridge
#print axioms Logos.GroundingModels.NecessaryContingency.entity_needed_for_strong_bridge
#print axioms Logos.GroundingModels.NecessaryContingency.Nobody.sharedAlternatives
#print axioms Logos.GroundingModels.NecessaryContingency.Nobody.absenceFactsAccompanied
#print axioms Logos.GroundingModels.NecessaryContingency.Nobody.absenceFactsInhabited
#print axioms Logos.GroundingModels.NecessaryContingency.Nobody.empty_alternative
#print axioms Logos.GroundingModels.NecessaryContingency.Nobody.no_entity_necessary
