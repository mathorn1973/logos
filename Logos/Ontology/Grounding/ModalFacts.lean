import Logos.Ontology.Grounding.FactLanguage

universe u v w

namespace Logos
namespace Grounding

/-! # Modal facts of possible absence and possible failure

Language of `necessary-contingency-1` (contract section 3).

The two carriers derive `holdsAt` from accessibility and the given `M.existsAt`
or `F.holdsAt`. They add no free valuation. One frame condition at the actual
world and two predicates about existence where a modal fact holds serve as
hypotheses. None is asserted globally or added to a record. -/

/-- The statement, at a world, that `x` is absent at some world accessible from it. -/
def PossiblyAbsent (M : Model.{u, v}) (x : M.Entity) : Formula M.frame :=
  diamond M.frame (fun world => ¬ M.existsAt world x)

/-- For each entity, the fact that it is possibly absent.

`holdsAt` is `PossiblyAbsent`; nothing about the carrier is free data. No
entity grounds any of these facts here, and nothing is said about what does. -/
def possibleAbsence (M : Model.{u, v}) : FactModel.{u, v, v} M where
  Fact := M.Entity
  holdsAt := fun world x => PossiblyAbsent M x world
  groundsFact := fun _ _ _ => False

/-- For each fact of a carrier, the fact that it possibly fails.

`holdsAt` is fixed by the frame and by `F.holdsAt`. No entity grounds any of
these facts here, and nothing is said about what does. -/
def possibleFailure {M : Model.{u, v}} (F : FactModel.{u, v, w} M) : FactModel.{u, v, w} M where
  Fact := F.Fact
  holdsAt := fun world p => diamond M.frame (fun t => ¬ F.holdsAt t p) world
  groundsFact := fun _ _ _ => False

/-- Every world accessible from the actual world accesses every world accessible
from the actual world.

This is the frame condition of principle 5 at the actual world only. A
Euclidean frame satisfies it. It is a commitment about what "possibly" means
and is used as a hypothesis only. -/
def SharedAlternatives (M : Model.{u, v}) : Prop :=
  ∀ ⦃a b⦄, M.frame.access M.actual a → M.frame.access M.actual b → M.frame.access a b

/-- At every world accessible from the actual world: if some entity is possibly
absent there, some entity exists there.

The definition speaks of existence at a world and of nothing else. That an
entity bears, grounds or makes true a modal fact is a reading, not part of it. -/
def AbsenceFactsInhabited (M : Model.{u, v}) : Prop :=
  box M.frame (fun world => ∀ x, PossiblyAbsent M x world → ∃ b, M.existsAt world b) M.actual

/-- For each entity `x` there is one entity that exists at every world accessible
from the actual world at which `x` is possibly absent.

The definition speaks of existence at worlds and of nothing else. That the
entity bears, grounds or makes true the modal fact is a reading, not part of it. -/
def AbsenceFactsAccompanied (M : Model.{u, v}) : Prop :=
  ∀ x, ∃ b, box M.frame (fun world => PossiblyAbsent M x world → M.existsAt world b) M.actual

end Grounding
end Logos
