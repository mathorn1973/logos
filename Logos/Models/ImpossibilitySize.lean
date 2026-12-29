import Logos.Logic.PersistentImpossibility

universe u

namespace Logos.ImpossibilityModels.Size

open Logos.Impossibility

/-! # A different size bound for each observation space

The root sees all lists of J many Boolean functions on J. A list sees
the lists whose ranges are contained in its own. Observing a list reveals
just one fixed entry. Constant lists let every entry be observed. -/

def access {J : Type u} : Option (J → J → Bool) → Option (J → J → Bool) → Prop
  | _, none => False
  | none, some _ => True
  | some f, some g => ∀ i, ∃ j, f j = g i

def frame (J : Type u) : Frame.{u} where
  World := Option (J → J → Bool)
  access := access

variable {J : Type u}

/-- The root is never a successor, so its observation is immaterial. -/
def observe (j : J) : (frame J).World → J → Bool
  | none => fun _ => false
  | some f => f j

theorem transitive (J : Type u) : Transitive (frame J) := by
  intro a b c hab hbc
  cases c with
  | none => exact False.elim hbc
  | some k =>
    cases b with
    | none => exact False.elim hab
    | some g =>
      cases a with
      | none => exact True.intro
      | some f =>
        intro i
        obtain ⟨m, hm⟩ := hbc i
        obtain ⟨n, hn⟩ := hab m
        exact ⟨n, hn.trans hm⟩

theorem root_not_reflexive (J : Type u) : ¬ (frame J).access none none :=
  fun h => h

theorem alternative_reflexive (J : Type u) :
    ∀ a, (frame J).access none a → (frame J).access a a := by
  rintro (_ | f) ha
  · exact False.elim ha
  · exact fun i => ⟨i, rfl⟩

theorem persistence (j : J) (a : (frame J).World) :
    Persists (frame J) (observe j) a :=
  persists_of_transitive (transitive J)

/-- A constant list observes its value. Conversely the observed entry
of any accessible list must come from the given range. -/
theorem seen_iff (j : J) (f : J → J → Bool) (y : J → Bool) :
    Seen (frame J) (observe j) (some f) y ↔ ∃ i, f i = y := by
  constructor
  · rintro ⟨(_ | g), h, hy⟩
    · exact False.elim h
    · obtain ⟨i, hi⟩ := h j
      exact ⟨i, hi.trans hy⟩
  · rintro ⟨i, hi⟩
    exact ⟨some (fun _ => y), fun _ => ⟨i, hi⟩, rfl⟩

/-- The requested family is itself one of the alternatives. -/
theorem covers_index (j : J) : Covers (frame J) (observe j) none J := by
  intro f _
  exact ⟨some f, True.intro, fun i => (seen_iff j f (f i)).mpr ⟨i, rfl⟩⟩

theorem uniform_index (j : J) : Uniform (frame J) (observe j) none J :=
  uniform_of_covers (covers_index j)

def diagonal (f : J → J → Bool) : J → Bool :=
  fun i => !(f i i)

theorem diagonal_missing (f : J → J → Bool) : ¬ ∃ i, f i = diagonal f := by
  rintro ⟨i, hi⟩
  have h : f i i = !(f i i) := congrFun hi i
  cases e : f i i <;> rw [e] at h <;> cases h

/-- Every alternative misses some singleton question. -/
theorem local_impossibility (j : J) :
    ∀ a, (frame J).access none a →
      ∃ q : J → Bool, Impossible (frame J) (observe j) a (fun y => y = q) := by
  rintro (_ | f) ha
  · exact False.elim ha
  · exact ⟨diagonal f, fun h => diagonal_missing f ((seen_iff j f _).mp h)⟩

/-- Every singleton question is possible somewhere. -/
theorem each_possible (j : J) (q : J → Bool) :
    Twice (frame J) (observe j) none q :=
  ⟨some (fun _ => q), True.intro,
    (seen_iff j (fun _ => q) q).mpr ⟨j, rfl⟩⟩

theorem no_common_impossibility (j : J) :
    ¬ ∃ q : J → Bool, ∀ a, (frame J).access none a →
      Impossible (frame J) (observe j) a (fun y => y = q) := by
  rintro ⟨q, hq⟩
  obtain ⟨a, ha, hs⟩ := each_possible j q
  exact hq a ha hs

theorem not_uniform_functions (j : J) :
    ¬ Uniform (frame J) (observe j) none (J → Bool) :=
  fun h => no_common_impossibility j (h (fun q y => y = q) (local_impossibility j))

theorem no_observer (j : J) : ¬ Observer (frame J) (observe j) none := by
  rintro ⟨a, ha, hall⟩
  obtain ⟨q, hq⟩ := local_impossibility j a ha
  exact hq (hall q (each_possible j q))

theorem size_separation (j : J) :
    Uniform (frame J) (observe j) none J ∧
      ¬ Uniform (frame J) (observe j) none (J → Bool) :=
  ⟨uniform_index j, not_uniform_functions j⟩

/-- The frame and the observation map may depend on the index type. -/
theorem exists_separation (J : Type u) (hne : Nonempty J) :
    ∃ (F : Frame.{u}) (o : F.World) (ρ : F.World → J → Bool),
      Transitive F ∧ (∀ a, F.access o a → F.access a a) ∧
      Uniform F ρ o J ∧ ¬ Uniform F ρ o (J → Bool) := by
  obtain ⟨j⟩ := hne
  exact ⟨frame J, none, observe j, transitive J, alternative_reflexive J, size_separation j⟩

theorem nat_separation :
    Uniform (frame Nat) (observe 0) none Nat ∧
      ¬ Uniform (frame Nat) (observe 0) none (Nat → Bool) :=
  size_separation 0

end Logos.ImpossibilityModels.Size
