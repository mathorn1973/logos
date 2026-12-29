import Logos.Logic.PersistentImpossibility
import Logos.Ontology.Grounding.Language

universe u

namespace Logos.GroundingModels.ImpossibilityExamples

open Logos.Impossibility

/-! # Finite tests for persistent-impossibility-1, section 4 -/

/-! ## A different impossibility on each leaf -/

namespace Split

def frame : Frame where
  World := Option Bool
  access s t := (s = none ∨ s = t) ∧ t ≠ none

theorem transitive : Transitive frame := by
  rintro s t v ⟨h, _⟩ ⟨h', hv⟩
  rcases h with hs | hs
  · exact ⟨Or.inl hs, hv⟩
  · subst s
    exact ⟨h', hv⟩

theorem persists (s : frame.World) : Persists frame id s :=
  persists_of_transitive transitive

theorem root_not_reflexive : ¬ frame.access none none :=
  fun h => h.2 rfl

theorem leaf_loop (b : Bool) : frame.access (some b) (some b) :=
  ⟨Or.inr rfl, by intro h; cases h⟩

theorem leaf_sees_only_itself {b : Bool} {t : frame.World}
    (h : frame.access (some b) t) : some b = t := by
  rcases h.1 with he | he
  · cases he
  · exact he

theorem not_uniform : ¬ Uniform frame id none Bool := by
  intro hu
  have localMiss (a : frame.World) (ha : frame.access none a) :
      ∃ q : Bool, Impossible frame id a (fun y => y = some q) := by
    cases a with
    | none => exact False.elim (ha.2 rfl)
    | some b =>
      refine ⟨!b, ?_⟩
      rintro ⟨t, ht, he⟩
      have h : some b = some (!b) := (leaf_sees_only_itself ht).trans he
      cases b <;> cases h
  obtain ⟨q, hq⟩ := hu (fun q y => y = some q) localMiss
  exact hq (some q) ⟨Or.inl rfl, (leaf_loop q).2⟩ ⟨some q, leaf_loop q, rfl⟩

end Split

/-! ## A common observer, but the root loses an impossibility

The root sees itself and the middle. The middle sees all three worlds.
The last world sees only itself. Identifying the middle and the last
world hides the loss until the reading includes a modal question. -/

namespace Refined

abbrev root : Option Bool := none
abbrev middle : Option Bool := some false
abbrev last : Option Bool := some true

def frame : Frame where
  World := Option Bool
  access s t := s = middle ∨ (s = root ∧ t ≠ last) ∨ s = t

theorem reflexive : Reflexive frame := fun _ => Or.inr (Or.inr rfl)

theorem root_middle : frame.access root middle :=
  Or.inr (Or.inl ⟨rfl, by intro h; cases h⟩)

theorem root_misses_last : ¬ frame.access root last := by
  rintro (h | ⟨_, h⟩ | h)
  · cases h
  · exact h rfl
  · cases h

theorem observer {Y : Type u} (ρ : frame.World → Y) : Observer frame ρ root := by
  refine ⟨middle, root_middle, ?_⟩
  rintro _ ⟨_, _, t, _, he⟩
  exact ⟨t, Or.inl rfl, he⟩

theorem uniform (Q : Type u) : Uniform frame id root Q := by
  intro P h
  obtain ⟨q, hq⟩ := h middle root_middle
  exact ⟨q, fun _ _ ⟨t, _, hp⟩ => hq ⟨t, Or.inl rfl, hp⟩⟩

theorem not_persistent : ¬ Persists frame id root := by
  intro hp
  have hi : Impossible frame id root (fun t => t = last) := by
    rintro ⟨t, ht, he⟩
    change t = last at he
    subst t
    exact root_misses_last ht
  exact hp _ hi middle root_middle ⟨last, Or.inl rfl, rfl⟩

def color (s : frame.World) : Bool := Option.isSome s

theorem coarse_persists (s : frame.World) : Persists frame color s := by
  rintro P hi a ha ⟨t, ht, hp⟩
  rcases ha with he | ⟨he, _⟩ | he
  · subst s
    exact hi ⟨t, Or.inl rfl, hp⟩
  · subst s
    cases t with
    | none => exact hi ⟨root, reflexive _, hp⟩
    | some b => exact hi ⟨middle, root_middle, hp⟩
  · subst s
    exact hi ⟨t, ht, hp⟩

def refined (s : frame.World) : Bool × Prop :=
  (color s, Impossible frame color s (fun c => c = false))

theorem same_color : color middle = color last := rfl

theorem last_misses_root_color : (refined last).2 := by
  rintro ⟨t, h, hc⟩
  rcases h with he | ⟨he, _⟩ | he
  · cases he
  · cases he
  · subst t
    cases hc

theorem no_visible_loss : Impossible frame refined root (fun r => r.2) := by
  rintro ⟨t, ht, hn⟩
  have hr : frame.access t root := by
    cases t with
    | none => exact reflexive _
    | some b =>
      cases b with
      | false => exact Or.inl rfl
      | true => exact False.elim (root_misses_last ht)
  exact hn ⟨root, hr, rfl⟩

theorem refined_fails : ¬ Persists frame refined root :=
  fun hp => hp _ no_visible_loss middle root_middle ⟨last, Or.inl rfl, last_misses_root_color⟩

theorem different_next_views :
    NextView frame color middle ≠ NextView frame color last := by
  intro he
  have h := (next_view_iff.mp he).2 (fun c => c = false)
  exact h.mpr last_misses_root_color ⟨root, Or.inl rfl, rfl⟩

end Refined

/-! ## An outcome seen only in one step

Every world sees the final world. Only the root also sees the intermediate
world. Although access is transitive and serial, the intermediate world
cannot be reached in two steps. -/

namespace OneStep

abbrev root : Option Bool := none
abbrev middle : Option Bool := some false
abbrev last : Option Bool := some true

def frame : Frame where
  World := Option Bool
  access s t := t = last ∨ (s = root ∧ t = middle)

theorem serial : Serial frame := fun _ => ⟨last, Or.inl rfl⟩

theorem transitive : Transitive frame := by
  rintro s t v h (he | ⟨he, _⟩)
  · exact Or.inl he
  · subst t
    rcases h with hl | ⟨_, hm⟩
    · cases hl
    · cases hm

def question (s : frame.World) : Prop := s = middle

theorem common_impossibility :
    ∀ a, frame.access root a → Impossible frame id a question := by
  rintro a ha ⟨t, ht, he⟩
  change t = middle at he
  subst t
  rcases ht with h | ⟨h, _⟩
  · cases h
  · subst a
    rcases ha with hl | ⟨_, hm⟩
    · cases hl
    · cases hm

theorem not_necessary_negation : ¬ box frame (fun s => ¬ question s) root :=
  fun h => h middle (Or.inr ⟨rfl, rfl⟩) rfl

end OneStep

/-! ## An impossibility that persists without any necessary entity

Two mutually accessible worlds each have one occupant. At the third world
both exist. Its only successor is itself. Joint existence is possible there
but is ruled out everywhere accessible from the actual world. -/

namespace Separate

open Logos.Grounding

def frame : Frame where
  World := Option Bool
  access s t := s.isSome = t.isSome

def M : Model where
  frame := frame
  Entity := Bool
  actual := some false
  existsAt w x := w = none ∨ w = some x
  directGrounds := fun _ _ _ => False
  created := fun _ => False

theorem reflexive : Reflexive frame := fun _ => rfl

theorem transitive : Transitive frame := fun _ _ _ h h' => Eq.trans h h'

theorem persists (s : frame.World) : Persists frame id s :=
  persists_of_transitive transitive

def together (w : frame.World) : Prop := M.existsAt w false ∧ M.existsAt w true

theorem possible_elsewhere : diamond frame together none :=
  ⟨none, rfl, Or.inl rfl, Or.inl rfl⟩

theorem impossible_here : Impossible frame id M.actual together := by
  rintro ⟨w, hw, he⟩
  change (w = none ∨ w = some false) ∧ (w = none ∨ w = some true) at he
  rcases he with ⟨h | h, k | k⟩
  · subst w
    cases hw
  · subst w
    cases hw
  · subst w
    cases k
  · subst w
    cases k

theorem impossible_at_alternatives :
    ∀ a, frame.access M.actual a → Impossible frame id a together :=
  persists M.actual together impossible_here

theorem every_world_inhabited (s : frame.World) : ∃ x, M.existsAt s x := by
  cases s with
  | none => exact ⟨false, Or.inl rfl⟩
  | some x => exact ⟨x, Or.inr rfl⟩

theorem absent_opposite (x : Bool) : ¬ M.existsAt (some (!x)) x := by
  rintro (he | he)
  · cases he
  · cases x <;> cases he

theorem actual_contingent : Actual M false ∧ Contingent M false :=
  ⟨Or.inr rfl, ⟨some false, rfl, Or.inr rfl⟩, ⟨some true, rfl, absent_opposite false⟩⟩

theorem no_necessary : ¬ ∃ b, Necessary M b := by
  rintro ⟨b, hb⟩
  exact absent_opposite b (hb (some (!b)) rfl)

/-- Each candidate is individually possible and can also be absent. -/
theorem each_contingent (x : M.Entity) : Contingent M x :=
  ⟨⟨some x, rfl, Or.inr rfl⟩, ⟨some (!x), rfl, absent_opposite x⟩⟩

/-- The exclusive relation is necessary on this model's actual alternatives. -/
theorem necessary_exactly_one :
    box frame (fun t =>
      (M.existsAt t false ∨ M.existsAt t true) ∧ ¬ together t) M.actual := by
  intro t ht
  refine ⟨?_, fun h => impossible_here ⟨t, ht, h⟩⟩
  obtain ⟨b, hb⟩ := every_world_inhabited t
  change Bool at b
  cases b with
  | false => exact Or.inl hb
  | true => exact Or.inr hb

end Separate

end Logos.GroundingModels.ImpossibilityExamples
