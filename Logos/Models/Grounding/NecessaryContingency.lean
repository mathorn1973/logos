import Logos.Systems.NecessaryContingency.Theorems
import Logos.Systems.AbsoluteGround.Axioms
import Logos.Models.Grounding.Independence
import Logos.Models.Grounding.FactSufficientExplanation

namespace Logos
namespace GroundingModels
namespace NecessaryContingency

open Grounding

/-! # Models for NECESSARY-CONTINGENCY-1

Section numbers refer to `NECESSARY-CONTINGENCY-CONTRACT.md`. The accepted
models of 5.3 are imported and not changed. Every non-redundancy statement
quantifies over all models in `Type`. -/

/-! ## 5.3 The accepted brute models carry a necessary fact -/

/-! ### The accepted brute entity model

`bruteModel` has two worlds that see each other. Its one entity exists at the
actual world only, so the other world is empty. -/

namespace AcceptedBrute

open Independence

theorem sharedAlternatives : SharedAlternatives BM :=
  fun _ _ _ _ => True.intro

theorem no_entity_necessary : ∀ x, ¬ Necessary BM x := by
  intro x
  cases x
  exact brute_not_necessary

/-- The possible absence of the brute entity is an actual fact. -/
theorem possibleAbsence_actual :
    ActualFact (possibleAbsence BM) BruteEntity.brute :=
  brute_contingent.2

/-- And it is a necessary fact, although no entity is necessary. -/
theorem possibleAbsence_necessary :
    NecessaryFact (possibleAbsence BM) BruteEntity.brute :=
  possibleAbsence_necessary_of_sharedAlternatives sharedAlternatives possibleAbsence_actual

/-- The world `absent` is accessible, has no entity, and the possible absence of
the brute entity holds there. -/
theorem empty_alternative :
    BM.frame.access BM.actual BruteWorld.absent ∧
      (∀ x, ¬ BM.existsAt BruteWorld.absent x) ∧
      PossiblyAbsent BM BruteEntity.brute BruteWorld.absent :=
  ⟨True.intro, fun _ h => h, ⟨BruteWorld.absent, True.intro, fun h => h⟩⟩

/-- So the weak bridge fails (5.6). -/
theorem not_absenceFactsInhabited : ¬ AbsenceFactsInhabited BM := by
  intro hInhabited
  obtain ⟨hAccess, hEmpty, hAbsent⟩ := empty_alternative
  obtain ⟨b, hb⟩ := hInhabited BruteWorld.absent hAccess BruteEntity.brute hAbsent
  exact hEmpty b hb

end AcceptedBrute

/-! ### The accepted brute totality model

`IM`, `IFM` and `IR` are the entity model, fact model and regress record on
which `FactSufficientExplanation.BruteTotality` is built. Two worlds that see
each other; every entity and the totality fact are at the actual world only. -/

namespace AcceptedBruteTotality

open TotalityRegress.InternalGround

theorem sharedAlternatives : SharedAlternatives IM :=
  fun _ _ _ _ => True.intro

theorem no_actual_entity_necessary : ∀ x, Actual IM x → ¬ Necessary IM x :=
  every_internal_entity_nonNecessary

theorem totality_not_necessary : ¬ NecessaryFact IFM IR.totality :=
  internal_totality_not_necessary

/-- The possible absence of every entity is a necessary fact. -/
theorem possibleAbsence_necessary (x : IM.Entity) :
    NecessaryFact (possibleAbsence IM) x :=
  possibleAbsence_necessary_of_sharedAlternatives sharedAlternatives
    ⟨IWorld.absent, True.intro, fun h => h⟩

/-- The possible failure of the totality fact is a necessary fact, although the
totality fact is not necessary. -/
theorem possibleFailure_totality_necessary :
    NecessaryFact (possibleFailure IFM) IR.totality :=
  possibleFailure_necessary_of_sharedAlternatives sharedAlternatives IFM
    ⟨IWorld.absent, True.intro, fun h => h⟩

/-- 5.4, reuse on the totality side: shared alternatives hold while local
sufficient explanation fails. A statement about the accepted model, not over
all models. -/
theorem sharedAlternatives_without_local_explanation :
    SharedAlternatives IM ∧
      ¬ LocalFactSufficientExplanation FactSufficientExplanation.BruteTotality.BG IR.totality :=
  ⟨sharedAlternatives, FactSufficientExplanation.BruteTotality.local_totality_EF4_fails⟩

end AcceptedBruteTotality

/-! ## 5.4 Shared alternatives is needed, and it is not a sufficient-reason principle -/

/-! ### Fork: a possibility that depends on where one stands

Three worlds. `here` is actual and sees all three; `kept` and `lost` see only
themselves. One entity, at `here` and at `kept`. Nothing is grounded, so A1 and
A2 hold vacuously. -/

namespace Fork

inductive World where
  | here
  | kept
  | lost
  deriving Repr, DecidableEq

def forkAccess : World → World → Prop
  | .here, _ => True
  | .kept, .kept => True
  | .lost, .lost => True
  | _, _ => False

def forkExists : World → Unit → Prop
  | .lost, _ => False
  | _, _ => True

def M : Grounding.Model where
  frame := { World := World, access := forkAccess }
  Entity := Unit
  actual := .here
  existsAt := forkExists
  directGrounds := fun _ _ _ => False
  created := fun _ => False

theorem foundation : FoundationAxioms M where
  actual_nonempty := ⟨(), True.intro⟩
  grounds_existents := by
    intro _ _ _ h
    exact False.elim h
  grounding_wellFounded := ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩

theorem reflexive : Reflexive M.frame := by
  intro world
  cases world <;> exact True.intro

theorem transitive : Transitive M.frame := by
  intro a b c hab hbc
  cases a <;> cases b <;> cases c <;> first | exact True.intro | exact hab | exact hbc

/-- The actual world sees itself and two further worlds. -/
theorem alternatives :
    M.frame.access M.actual World.here ∧ M.frame.access M.actual World.kept ∧
      M.frame.access M.actual World.lost :=
  ⟨True.intro, True.intro, True.intro⟩

theorem not_euclidean : ¬ Euclidean M.frame := by
  intro h
  exact (h (w := World.here) (v := World.kept) (x := World.lost) True.intro True.intro : False)

theorem not_sharedAlternatives : ¬ SharedAlternatives M := by
  intro h
  exact (h (a := World.kept) (b := World.lost) True.intro True.intro : False)

theorem contingent : Contingent M () :=
  ⟨⟨World.here, True.intro, True.intro⟩, ⟨World.lost, True.intro, fun h => h⟩⟩

theorem not_necessary : ¬ Necessary M () :=
  fun h => h World.lost True.intro

/-- At `kept` the entity is not possibly absent. -/
theorem not_possiblyAbsent_at_kept : ¬ PossiblyAbsent M () World.kept := by
  rintro ⟨t, ht, hAbsent⟩
  cases t with
  | here => exact ht
  | kept => exact hAbsent True.intro
  | lost => exact ht

/-- The possible absence of the entity is an actual fact and not a necessary one. -/
theorem possibleAbsence_not_necessary :
    ActualFact (possibleAbsence M) () ∧ ¬ NecessaryFact (possibleAbsence M) () :=
  ⟨contingent.2, fun h => not_possiblyAbsent_at_kept (h World.kept True.intro)⟩

/-- The entity is contingent, and its contingency is not necessary. -/
theorem contingency_not_necessary :
    ¬ box M.frame (ContingentAt M.frame (fun world => M.existsAt world ())) M.actual :=
  fun h => not_possiblyAbsent_at_kept (h World.kept True.intro).2

/-- At one alternative the entity cannot fail to exist. This is the other side
of 5.1. -/
theorem possibly_necessary :
    diamond M.frame (box M.frame (fun world => M.existsAt world ())) M.actual := by
  refine ⟨World.kept, True.intro, ?_⟩
  intro t ht
  cases t with
  | here => exact False.elim ht
  | kept => exact True.intro
  | lost => exact False.elim ht

end Fork

/-- Shared alternatives is not redundant in 5.2: without it the contingency of a
thing need not be necessary. -/
theorem sharedAlternatives_needed :
    ¬ (∀ (M : Grounding.Model.{0, 0}) (x : M.Entity), Contingent M x →
        box M.frame (ContingentAt M.frame (fun world => M.existsAt world x)) M.actual) :=
  fun h => Fork.contingency_not_necessary (h Fork.M () Fork.contingent)

/-! ### ForkGrounded: the foundation package without shared alternatives

The frame of `Fork`. A root exists at every world and grounds the thing wherever
the thing exists. A0, A1, A2, A4 and A5 hold. -/

namespace ForkGrounded

inductive Entity where
  | root
  | thing
  deriving Repr, DecidableEq

def fgExists : Fork.World → Entity → Prop
  | _, .root => True
  | .lost, .thing => False
  | _, .thing => True

def fgGrounds : Fork.World → Entity → Entity → Prop
  | .here, .root, .thing => True
  | .kept, .root, .thing => True
  | _, _, _ => False

def M : Grounding.Model where
  frame := { World := Fork.World, access := Fork.forkAccess }
  Entity := Entity
  actual := .here
  existsAt := fgExists
  directGrounds := fgGrounds
  created := fun _ => False

/-- The accepted record: A0, A1, A2, A4 and A5. -/
theorem package : NecessaryExistenceAxioms M where
  actual_nonempty := ⟨Entity.root, True.intro⟩
  grounds_existents := by
    intro world a x h
    cases world <;> cases a <;> cases x <;>
      first | exact ⟨True.intro, True.intro⟩ | exact False.elim h
  grounding_wellFounded := by
    have hRoot : Acc (ActualGrounds M) Entity.root :=
      Acc.intro Entity.root (fun y h => by cases y <;> exact False.elim h)
    refine ⟨fun x => ?_⟩
    cases x with
    | root => exact hRoot
    | thing =>
        exact Acc.intro Entity.thing (fun y h => by
          cases y with
          | root => exact hRoot
          | thing => exact False.elim h)
  contingent_is_derived := by
    intro x _ hContingent
    cases x with
    | root =>
        obtain ⟨t, _, hAbsent⟩ := hContingent.2
        exact False.elim (hAbsent (by cases t <;> exact True.intro))
    | thing => exact ⟨Entity.root, True.intro⟩
  actual_reflexive := True.intro

/-- The actual world sees itself and two further worlds. -/
theorem alternatives :
    M.frame.access M.actual Fork.World.here ∧ M.frame.access M.actual Fork.World.kept ∧
      M.frame.access M.actual Fork.World.lost :=
  ⟨True.intro, True.intro, True.intro⟩

theorem not_sharedAlternatives : ¬ SharedAlternatives M := by
  intro h
  exact (h (a := Fork.World.kept) (b := Fork.World.lost) True.intro True.intro : False)

/-- The root is actual and necessary, so the package is not satisfied vacuously. -/
theorem root_necessary : Actual M Entity.root ∧ Necessary M Entity.root :=
  ⟨True.intro, fun world _ => by cases world <;> exact True.intro⟩

theorem thing_contingent : Contingent M Entity.thing :=
  ⟨⟨Fork.World.here, True.intro, True.intro⟩, ⟨Fork.World.lost, True.intro, fun h => h⟩⟩

/-- The possible absence of the contingent thing is an actual fact and not a
necessary one, under the whole foundation package. -/
theorem possibleAbsence_not_necessary :
    ActualFact (possibleAbsence M) Entity.thing ∧
      ¬ NecessaryFact (possibleAbsence M) Entity.thing := by
  refine ⟨thing_contingent.2, ?_⟩
  intro h
  obtain ⟨t, ht, hAbsent⟩ := h Fork.World.kept True.intro
  cases t with
  | here => exact ht
  | kept => exact hAbsent True.intro
  | lost => exact ht

end ForkGrounded

/-- The foundation package does not give shared alternatives. -/
theorem foundation_package_does_not_give_sharedAlternatives :
    ¬ (∀ (M : Grounding.Model.{0, 0}), NecessaryExistenceAxioms M → SharedAlternatives M) :=
  fun h => ForkGrounded.not_sharedAlternatives (h ForkGrounded.M ForkGrounded.package)

/-- Shared alternatives does not give A4: the accepted `bruteModel`. -/
theorem sharedAlternatives_does_not_give_A4 :
    ¬ (∀ (M : Grounding.Model.{0, 0}), SharedAlternatives M →
        ∀ x, Actual M x → Contingent M x → Derived M x) :=
  fun h => Independence.brute_A4_fails (h Independence.BM AcceptedBrute.sharedAlternatives)

/-! ## 5.6 Models for the bridges -/

/-- Shared alternatives does not give the weak bridge: the accepted `bruteModel`. -/
theorem sharedAlternatives_does_not_give_inhabited :
    ¬ (∀ (M : Grounding.Model.{0, 0}), SharedAlternatives M → AbsenceFactsInhabited M) :=
  fun h => AcceptedBrute.not_absenceFactsInhabited
    (h Independence.BM AcceptedBrute.sharedAlternatives)

/-! ### Relay: the weak bridge without the strong one

Two worlds that see each other and two entities, each at its own world. Nothing
is grounded, so A1 and A2 hold vacuously. -/

namespace Relay

def relayExists : Bool → Bool → Prop :=
  fun world x => world = x

def M : Grounding.Model where
  frame := { World := Bool, access := fun _ _ => True }
  Entity := Bool
  actual := true
  existsAt := relayExists
  directGrounds := fun _ _ _ => False
  created := fun _ => False

theorem foundation : FoundationAxioms M where
  actual_nonempty := ⟨true, rfl⟩
  grounds_existents := by
    intro _ _ _ h
    exact False.elim h
  grounding_wellFounded := ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩

theorem a5 : M.frame.access M.actual M.actual := True.intro

theorem sharedAlternatives : SharedAlternatives M :=
  fun _ _ _ _ => True.intro

/-- The actual entity is possibly absent, so the hypothesis of 5.5 is met. -/
theorem some_possiblyAbsent : ∃ x, PossiblyAbsent M x M.actual :=
  ⟨true, false, True.intro, fun (h : false = true) => Bool.noConfusion h⟩

theorem no_entity_necessary : ∀ x, ¬ Necessary M x := by
  intro x h
  cases x with
  | true => exact Bool.noConfusion (h false True.intro : false = true)
  | false => exact Bool.noConfusion (h true True.intro : true = false)

/-- Every world has an entity, so the weak bridge holds. -/
theorem absenceFactsInhabited : AbsenceFactsInhabited M :=
  fun world _ _ _ => ⟨world, rfl⟩

/-- No entity is at both worlds, so the strong bridge fails. -/
theorem not_absenceFactsAccompanied : ¬ AbsenceFactsAccompanied M := by
  intro h
  obtain ⟨a, ha⟩ :=
    (absenceFactsAccompanied_iff_exists_necessary sharedAlternatives some_possiblyAbsent).1 h
  exact no_entity_necessary a ha

end Relay

/-- The weak bridge does not give the strong one. -/
theorem inhabited_does_not_give_accompanied :
    ¬ (∀ (M : Grounding.Model.{0, 0}), SharedAlternatives M → AbsenceFactsInhabited M →
        AbsenceFactsAccompanied M) :=
  fun h => Relay.not_absenceFactsAccompanied
    (h Relay.M Relay.sharedAlternatives Relay.absenceFactsInhabited)

/-! ### Beside: the strong bridge without A4

Two worlds that see each other. The entity `true` exists at both, the entity
`false` at the actual world only. Nothing is grounded, so A1 and A2 hold
vacuously and the necessary entity grounds nothing. -/

namespace Beside

def besideExists : Bool → Bool → Prop :=
  fun world x => x = true ∨ world = true

def M : Grounding.Model where
  frame := { World := Bool, access := fun _ _ => True }
  Entity := Bool
  actual := true
  existsAt := besideExists
  directGrounds := fun _ _ _ => False
  created := fun _ => False

theorem foundation : FoundationAxioms M where
  actual_nonempty := ⟨true, Or.inl rfl⟩
  grounds_existents := by
    intro _ _ _ h
    exact False.elim h
  grounding_wellFounded := ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩

theorem a5 : M.frame.access M.actual M.actual := True.intro

theorem sharedAlternatives : SharedAlternatives M :=
  fun _ _ _ _ => True.intro

/-- One entity is actual and necessary. -/
theorem necessary_entity : Actual M true ∧ Necessary M true :=
  ⟨Or.inl rfl, fun _ _ => Or.inl rfl⟩

/-- That entity accompanies every possible-absence fact, so the strong bridge holds. -/
theorem absenceFactsAccompanied : AbsenceFactsAccompanied M :=
  fun _ => ⟨true, fun _ _ _ => Or.inl rfl⟩

/-- Nothing grounds anything; in particular the necessary entity grounds nothing. -/
theorem nothing_grounds : ∀ a x, ¬ ActualGrounds M a x :=
  fun _ _ h => h

/-- The other entity is actual, contingent and ungrounded. -/
theorem brute_contingent : Actual M false ∧ Contingent M false ∧ ¬ Derived M false := by
  refine ⟨Or.inr rfl, ⟨⟨true, True.intro, Or.inr rfl⟩, ⟨false, True.intro, ?_⟩⟩, ?_⟩
  · intro (h : false = true ∨ false = true)
    exact h.elim (fun e => Bool.noConfusion e) (fun e => Bool.noConfusion e)
  · rintro ⟨_, hGround⟩
    exact hGround

theorem a4_fails : ¬ (∀ x, Actual M x → Contingent M x → Derived M x) :=
  fun h => brute_contingent.2.2 (h false brute_contingent.1 brute_contingent.2.1)

end Beside

/-- The strong bridge does not give A4: it excludes no brute entity. -/
theorem accompanied_does_not_give_A4 :
    ¬ (∀ (M : Grounding.Model.{0, 0}), SharedAlternatives M → AbsenceFactsAccompanied M →
        ∀ x, Actual M x → Contingent M x → Derived M x) :=
  fun h => Beside.a4_fails (h Beside.M Beside.sharedAlternatives Beside.absenceFactsAccompanied)

/-! ## Added after review: the hypotheses of 5.2 and 5.5 -/

/-! ### SharedNotEuclidean: the frame condition is strictly weaker than Euclideanness

`actual` and `other` see themselves and each other. `outside` sees `actual` and
itself. Only `outside` sees `outside`. One entity, at `actual` only. -/

namespace SharedNotEuclidean

inductive World where
  | actual
  | other
  | outside
  deriving Repr, DecidableEq

def sneAccess : World → World → Prop
  | .outside, .actual => True
  | .outside, .outside => True
  | .outside, .other => False
  | _, .outside => False
  | _, _ => True

def sneExists : World → Unit → Prop
  | .actual, _ => True
  | _, _ => False

def M : Grounding.Model where
  frame := { World := World, access := sneAccess }
  Entity := Unit
  actual := .actual
  existsAt := sneExists
  directGrounds := fun _ _ _ => False
  created := fun _ => False

theorem sharedAlternatives : SharedAlternatives M := by
  intro a b ha hb
  cases a <;> cases b <;> first | exact True.intro | exact False.elim ha | exact False.elim hb

theorem not_euclidean : ¬ Euclidean M.frame := by
  intro h
  exact (h (w := World.outside) (v := World.actual) (x := World.outside)
    True.intro True.intro : False)

/-- The model is not degenerate: its entity is contingent. -/
theorem contingent : Contingent M () :=
  ⟨⟨World.actual, True.intro, True.intro⟩, ⟨World.other, True.intro, fun h => h⟩⟩

end SharedNotEuclidean

/-- Shared alternatives does not give a Euclidean frame. -/
theorem sharedAlternatives_does_not_give_euclidean :
    ¬ (∀ (M : Grounding.Model.{0, 0}), SharedAlternatives M → Euclidean M.frame) :=
  fun h => SharedNotEuclidean.not_euclidean
    (h SharedNotEuclidean.M SharedNotEuclidean.sharedAlternatives)

/-! ### DeadEnd: shared alternatives is needed in 5.5

`here` sees itself and `nowhere`; `nowhere` sees nothing. One entity, at `here`
only. Nothing is possibly absent at `nowhere`, because nothing is accessible
from it, so both bridges hold there vacuously. -/

namespace DeadEnd

inductive World where
  | here
  | nowhere
  deriving Repr, DecidableEq

def deadEndAccess : World → World → Prop
  | .here, _ => True
  | .nowhere, _ => False

def deadEndExists : World → Unit → Prop
  | .here, _ => True
  | .nowhere, _ => False

def M : Grounding.Model where
  frame := { World := World, access := deadEndAccess }
  Entity := Unit
  actual := .here
  existsAt := deadEndExists
  directGrounds := fun _ _ _ => False
  created := fun _ => False

theorem not_sharedAlternatives : ¬ SharedAlternatives M := by
  intro h
  exact (h (a := World.nowhere) (b := World.here) True.intro True.intro : False)

theorem some_possiblyAbsent : ∃ x, PossiblyAbsent M x M.actual :=
  ⟨(), World.nowhere, True.intro, fun h => h⟩

theorem absenceFactsAccompanied : AbsenceFactsAccompanied M := by
  intro _
  refine ⟨(), ?_⟩
  intro world _ hAbsent
  cases world with
  | here => exact True.intro
  | nowhere =>
      obtain ⟨_, ht, _⟩ := hAbsent
      exact False.elim ht

theorem absenceFactsInhabited : AbsenceFactsInhabited M :=
  absenceFactsInhabited_of_accompanied absenceFactsAccompanied

/-- `nowhere` is accessible and has no entity. -/
theorem empty_alternative :
    ¬ box M.frame (fun world => ∃ b, M.existsAt world b) M.actual := by
  intro h
  obtain ⟨_, hb⟩ := h World.nowhere True.intro
  exact hb

theorem no_entity_necessary : ¬ ∃ a, Necessary M a := by
  rintro ⟨_, ha⟩
  exact ha World.nowhere True.intro

end DeadEnd

/-- Without shared alternatives the weak bridge does not exclude an empty
alternative. -/
theorem sharedAlternatives_needed_for_weak_bridge :
    ¬ (∀ (M : Grounding.Model.{0, 0}), (∃ x, PossiblyAbsent M x M.actual) →
        AbsenceFactsInhabited M →
        box M.frame (fun world => ∃ b, M.existsAt world b) M.actual) :=
  fun h => DeadEnd.empty_alternative
    (h DeadEnd.M DeadEnd.some_possiblyAbsent DeadEnd.absenceFactsInhabited)

/-- Without shared alternatives the strong bridge does not give a necessary entity. -/
theorem sharedAlternatives_needed_for_strong_bridge :
    ¬ (∀ (M : Grounding.Model.{0, 0}), (∃ x, PossiblyAbsent M x M.actual) →
        AbsenceFactsAccompanied M → ∃ a, Necessary M a) :=
  fun h => DeadEnd.no_entity_necessary
    (h DeadEnd.M DeadEnd.some_possiblyAbsent DeadEnd.absenceFactsAccompanied)

/-! ### Nobody: an entity is needed in 5.5

One world that sees itself and no entity at all. Both bridges hold vacuously.
Under shared alternatives the forward directions of 5.5 fail only in such a
model: `no_empty_alternative_of_inhabited_of_nonempty` and
`exists_necessary_of_accompanied_of_nonempty` need only that an entity exists. -/

namespace Nobody

def M : Grounding.Model where
  frame := { World := Unit, access := fun _ _ => True }
  Entity := Empty
  actual := ()
  existsAt := fun _ _ => False
  directGrounds := fun _ _ _ => False
  created := fun _ => False

theorem sharedAlternatives : SharedAlternatives M :=
  fun _ _ _ _ => True.intro

theorem absenceFactsAccompanied : AbsenceFactsAccompanied M :=
  fun x => nomatch x

theorem absenceFactsInhabited : AbsenceFactsInhabited M :=
  absenceFactsInhabited_of_accompanied absenceFactsAccompanied

theorem empty_alternative :
    ¬ box M.frame (fun world => ∃ b, M.existsAt world b) M.actual := by
  intro h
  obtain ⟨_, hb⟩ := h () True.intro
  exact hb

theorem no_entity_necessary : ¬ ∃ a, Necessary M a :=
  fun ⟨a, _⟩ => nomatch a

end Nobody

/-- Without any entity the weak bridge does not exclude an empty alternative. -/
theorem entity_needed_for_weak_bridge :
    ¬ (∀ (M : Grounding.Model.{0, 0}), SharedAlternatives M → AbsenceFactsInhabited M →
        box M.frame (fun world => ∃ b, M.existsAt world b) M.actual) :=
  fun h => Nobody.empty_alternative
    (h Nobody.M Nobody.sharedAlternatives Nobody.absenceFactsInhabited)

/-- Without any entity the strong bridge does not give a necessary entity. -/
theorem entity_needed_for_strong_bridge :
    ¬ (∀ (M : Grounding.Model.{0, 0}), SharedAlternatives M → AbsenceFactsAccompanied M →
        ∃ a, Necessary M a) :=
  fun h => Nobody.no_entity_necessary
    (h Nobody.M Nobody.sharedAlternatives Nobody.absenceFactsAccompanied)

end NecessaryContingency
end GroundingModels
end Logos
