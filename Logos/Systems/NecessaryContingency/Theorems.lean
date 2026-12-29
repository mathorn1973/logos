import Logos.Logic.ModalStatus
import Logos.Ontology.Grounding.ModalFacts

universe u v w

namespace Logos
namespace Grounding

/-! # NECESSARY-CONTINGENCY-1

Section numbers refer to `NECESSARY-CONTINGENCY-CONTRACT.md`.

`SharedAlternatives`, `AbsenceFactsInhabited` and `AbsenceFactsAccompanied` are
hypotheses of the theorems below and nothing more. No theorem here takes a
premise record, a relation of explanation or a licensing condition. -/

/-! ## 5.1 read for existence -/

/-- Without any premise: either the possible absence of `x` is a necessary fact,
or at some world accessible from the actual world `x` exists at every world
accessible from there. An instance of `box_diamond_not_or_diamond_box`. -/
theorem possibleAbsence_necessary_or_possibly_necessary
    (M : Model.{u, v}) (x : M.Entity) :
    NecessaryFact (possibleAbsence M) x ∨
      diamond M.frame (box M.frame (fun world => M.existsAt world x)) M.actual :=
  box_diamond_not_or_diamond_box M.frame (fun world => M.existsAt world x) M.actual

/-! ## 5.2 Under shared alternatives, what is possible is necessarily possible -/

/-- A Euclidean frame has shared alternatives at the actual world. -/
theorem sharedAlternatives_of_euclidean
    {M : Model.{u, v}} (hEucl : Euclidean M.frame) :
    SharedAlternatives M :=
  fun _ _ ha hb => hEucl ha hb

/-- Principle 5 at the actual world. This is `valid_5` with the frame condition
weakened to the alternatives of the actual world. -/
theorem possible_necessarily_possible_of_sharedAlternatives
    {M : Model.{u, v}} (hShared : SharedAlternatives M)
    (φ : Formula M.frame) (h : diamond M.frame φ M.actual) :
    box M.frame (diamond M.frame φ) M.actual := by
  obtain ⟨t, ht, hφ⟩ := h
  intro a ha
  exact ⟨t, hShared ha ht, hφ⟩

/-- Added after review. Shared alternatives is exactly principle 5 at the actual
world, for arbitrary formulas, so no weaker frame condition gives 5.2 in that
generality. The direction from the principle to the frame condition
instantiates it at a formula that names a world, which `Formula` allows. -/
theorem sharedAlternatives_iff_principle5_at_actual (M : Model.{u, v}) :
    SharedAlternatives M ↔
      ∀ φ : Formula M.frame, diamond M.frame φ M.actual →
        box M.frame (diamond M.frame φ) M.actual := by
  constructor
  · intro hShared φ h
    exact possible_necessarily_possible_of_sharedAlternatives hShared φ h
  · intro h a b ha hb
    obtain ⟨t, hat, ht⟩ := h (fun world => world = b) ⟨b, hb, rfl⟩ a ha
    exact ht ▸ hat

/-- If `x` is possibly absent, that is a necessary fact. -/
theorem possibleAbsence_necessary_of_sharedAlternatives
    {M : Model.{u, v}} (hShared : SharedAlternatives M) {x : M.Entity}
    (h : PossiblyAbsent M x M.actual) :
    NecessaryFact (possibleAbsence M) x :=
  possible_necessarily_possible_of_sharedAlternatives hShared _ h

/-- If `x` is contingent, it is contingent at every world accessible from the
actual world. -/
theorem contingency_necessary_of_sharedAlternatives
    {M : Model.{u, v}} (hShared : SharedAlternatives M) {x : M.Entity}
    (h : Contingent M x) :
    box M.frame (ContingentAt M.frame (fun world => M.existsAt world x)) M.actual := by
  intro a ha
  exact ⟨possible_necessarily_possible_of_sharedAlternatives hShared _ h.1 a ha,
    possible_necessarily_possible_of_sharedAlternatives hShared _ h.2 a ha⟩

/-- If a fact possibly fails, that is a necessary fact. -/
theorem possibleFailure_necessary_of_sharedAlternatives
    {M : Model.{u, v}} (hShared : SharedAlternatives M)
    (F : FactModel.{u, v, w} M) {p : F.Fact}
    (h : diamond M.frame (fun t => ¬ F.holdsAt t p) M.actual) :
    NecessaryFact (possibleFailure F) p :=
  possible_necessarily_possible_of_sharedAlternatives hShared _ h

/-- An entity that is not necessary is possibly absent. Classical; no premise.
A helper for the two statements below. -/
theorem possiblyAbsent_of_not_necessary
    {M : Model.{u, v}} {x : M.Entity} (h : ¬ Necessary M x) :
    PossiblyAbsent M x M.actual := by
  apply Classical.byContradiction
  intro hNo
  apply h
  intro a ha
  apply Classical.byContradiction
  intro hAbsent
  exact hNo ⟨a, ha, hAbsent⟩

/-- If something actual is not necessary, the possible absence of some actual
entity is a necessary fact. The second hypothesis is the body of `W`, written
out. -/
theorem exists_necessary_possibleAbsence_of_nonNecessary
    {M : Model.{u, v}} (hShared : SharedAlternatives M)
    (hWitness : ∃ x, Actual M x ∧ ¬ Necessary M x) :
    ∃ x, Actual M x ∧ NecessaryFact (possibleAbsence M) x := by
  obtain ⟨x, hx, hNot⟩ := hWitness
  have hAbsent : PossiblyAbsent M x M.actual := possiblyAbsent_of_not_necessary hNot
  exact ⟨x, hx, possibleAbsence_necessary_of_sharedAlternatives hShared hAbsent⟩

/-- If something is actual, then some actual entity is necessary, or the possible
absence of some actual entity is an actual and necessary fact. The second
hypothesis is the field of A0, written out. -/
theorem necessary_entity_or_necessary_possibleAbsence
    {M : Model.{u, v}} (hShared : SharedAlternatives M)
    (hActual : ∃ x, Actual M x) :
    (∃ x, Actual M x ∧ Necessary M x) ∨
      (∃ x, Actual M x ∧ ActualFact (possibleAbsence M) x ∧
        NecessaryFact (possibleAbsence M) x) := by
  obtain ⟨x, hx⟩ := hActual
  rcases Classical.em (Necessary M x) with hNecessary | hNot
  · exact Or.inl ⟨x, hx, hNecessary⟩
  · have hAbsent : PossiblyAbsent M x M.actual := possiblyAbsent_of_not_necessary hNot
    exact Or.inr ⟨x, hx, hAbsent,
      possibleAbsence_necessary_of_sharedAlternatives hShared hAbsent⟩

/-! ## 5.5 Two bridges, and what each is -/

/-- The strong bridge gives the weak one. -/
theorem absenceFactsInhabited_of_accompanied
    {M : Model.{u, v}} (h : AbsenceFactsAccompanied M) :
    AbsenceFactsInhabited M := by
  intro a ha x hAbsent
  obtain ⟨b, hb⟩ := h x
  exact ⟨b, hb a ha hAbsent⟩

/-- Under shared alternatives, and given some possibly absent entity, the weak
bridge says exactly that no world accessible from the actual world is empty. -/
theorem absenceFactsInhabited_iff_no_empty_alternative
    {M : Model.{u, v}} (hShared : SharedAlternatives M)
    (hSome : ∃ x, PossiblyAbsent M x M.actual) :
    AbsenceFactsInhabited M ↔
      box M.frame (fun world => ∃ b, M.existsAt world b) M.actual := by
  constructor
  · intro hInhabited a ha
    obtain ⟨x, hAbsent⟩ := hSome
    exact hInhabited a ha x
      (possibleAbsence_necessary_of_sharedAlternatives hShared hAbsent a ha)
  · intro hNonempty a ha _ _
    exact hNonempty a ha

/-- Under shared alternatives, and given some possibly absent entity, the strong
bridge says exactly that some entity is necessary. -/
theorem absenceFactsAccompanied_iff_exists_necessary
    {M : Model.{u, v}} (hShared : SharedAlternatives M)
    (hSome : ∃ x, PossiblyAbsent M x M.actual) :
    AbsenceFactsAccompanied M ↔ ∃ a, Necessary M a := by
  constructor
  · intro hAccompanied
    obtain ⟨x, hAbsent⟩ := hSome
    obtain ⟨b, hb⟩ := hAccompanied x
    exact ⟨b, fun a ha =>
      hb a ha (possibleAbsence_necessary_of_sharedAlternatives hShared hAbsent a ha)⟩
  · rintro ⟨a, ha⟩ _
    exact ⟨a, fun world hWorld _ => ha world hWorld⟩

/-! ## Added after review: the directions of 5.5 taken apart -/

/-- The converse of the weak bridge equivalence needs no premise. -/
theorem absenceFactsInhabited_of_no_empty_alternative
    {M : Model.{u, v}}
    (h : box M.frame (fun world => ∃ b, M.existsAt world b) M.actual) :
    AbsenceFactsInhabited M :=
  fun a ha _ _ => h a ha

/-- The converse of the strong bridge equivalence needs no premise. -/
theorem absenceFactsAccompanied_of_exists_necessary
    {M : Model.{u, v}} (h : ∃ a, Necessary M a) :
    AbsenceFactsAccompanied M := by
  obtain ⟨a, ha⟩ := h
  exact fun _ => ⟨a, fun world hWorld _ => ha world hWorld⟩

/-- A weaker hypothesis suffices for the forward direction of the weak bridge:
that there is an entity at all. Classical. -/
theorem no_empty_alternative_of_inhabited_of_nonempty
    {M : Model.{u, v}} (hShared : SharedAlternatives M)
    (hEntity : Nonempty M.Entity) (hInhabited : AbsenceFactsInhabited M) :
    box M.frame (fun world => ∃ b, M.existsAt world b) M.actual := by
  obtain ⟨x⟩ := hEntity
  rcases Classical.em (Necessary M x) with hNecessary | hNot
  · exact fun a ha => ⟨x, hNecessary a ha⟩
  · exact (absenceFactsInhabited_iff_no_empty_alternative hShared
      ⟨x, possiblyAbsent_of_not_necessary hNot⟩).1 hInhabited

/-- A weaker hypothesis suffices for the forward direction of the strong bridge:
that there is an entity at all. Classical. -/
theorem exists_necessary_of_accompanied_of_nonempty
    {M : Model.{u, v}} (hShared : SharedAlternatives M)
    (hEntity : Nonempty M.Entity) (hAccompanied : AbsenceFactsAccompanied M) :
    ∃ a, Necessary M a := by
  obtain ⟨x⟩ := hEntity
  rcases Classical.em (Necessary M x) with hNecessary | hNot
  · exact ⟨x, hNecessary⟩
  · exact (absenceFactsAccompanied_iff_exists_necessary hShared
      ⟨x, possiblyAbsent_of_not_necessary hNot⟩).1 hAccompanied

end Grounding
end Logos
