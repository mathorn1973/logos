import Logos.Systems.AbsenceBridges.Theorems

namespace Logos.GroundingModels.AbsenceBridges

open Logos.Grounding Logos.Grounding.AbsenceBridges

/-! # Countermodels and size tests for ABSENCE-BRIDGES-1

The first two frames separate the implications of section 2.5. The subsequent
models test the size of the carrier, selection of absences and empty cases. -/

/-! ## A common target need not give shared alternatives -/

namespace Chain

/-- The lower world sees both worlds. The upper world sees only itself. -/
def frame : Frame where
  World := Bool
  access a b := a = false ∨ b = true

def M : Model := table frame false Unit (fun w _ => w = false)

theorem subset_target : SubsetTarget frame false := by
  intro S _ hSome
  rcases Classical.em (S true) with ht | ht
  · exact ⟨true, ht, fun _ _ => Or.inr rfl⟩
  · obtain ⟨t, h⟩ := hSome
    refine ⟨t, h, ?_⟩
    intro b hb
    cases b with
    | false => exact Or.inl rfl
    | true => exact False.elim (ht hb)

theorem not_shared : ¬ SharedAlternatives M := by
  intro h
  have hBack : frame.access true false :=
    h (a := true) (b := false) (Or.inl rfl) (Or.inl rfl)
  rcases hBack with hFalse | hTrue
  · cases hFalse
  · cases hTrue

end Chain

/-! ## Two incomparable alternatives and a two-candidate countermodel -/

namespace Fork

/-- The root sees itself and both leaves. Each leaf sees only itself. -/
def frame : Frame where
  World := Option Bool
  access a b := a = none ∨ a = b

theorem loops : AlternativeLoops frame none :=
  fun _ _ => Or.inr rfl

theorem singleton_target : FamilyTarget frame none Unit :=
  fun _ _ => ⟨(), fun y => by
    cases y
    exact Or.inr rfl⟩

theorem singleton_strong_valid : StrongValid frame none Unit :=
  strong_iff.mpr singleton_target

theorem not_pair_target : ¬ FamilyTarget frame none Bool := by
  intro h
  obtain ⟨x, hx⟩ := h some (fun _ => Or.inl rfl)
  rcases hx (!x) with hRoot | hEq
  · cases hRoot
  · exact (Bool.not_eq_self x).mp (Option.some.inj hEq)

theorem not_subset_target : ¬ SubsetTarget frame none := by
  intro h
  let S : frame.World → Prop := fun a => ∃ x : Bool, a = some x
  obtain ⟨a, ⟨x, rfl⟩, ha⟩ :=
    h S (fun _ _ => Or.inl rfl) ⟨some false, false, rfl⟩
  rcases ha (some (!x)) ⟨!x, rfl⟩ with hRoot | hEq
  · cases hRoot
  · exact (Bool.not_eq_self x).mp (Option.some.inj hEq)

/-- Each entity is missing at the leaf with its own index. -/
def M : Model := reduced frame none (fun x : Bool => some x)

theorem actual_contingent : Actual M false ∧ Contingent M false := by
  have h : Actual M false := by
    change (none : Option Bool) ≠ some false
    intro hEq
    cases hEq
  exact ⟨h, ⟨none, Or.inl rfl, h⟩, ⟨some false, Or.inl rfl, fun hE => hE rfl⟩⟩

theorem every_alternative_inhabited :
    ∀ a, frame.access none a → ∃ b, M.existsAt a b := by
  intro a _
  cases a with
  | none => exact ⟨false, actual_contingent.1⟩
  | some x =>
    exact ⟨!x, fun h => (Bool.not_eq_self x).mp (Option.some.inj h.symm)⟩

theorem other_is_companion (x : Bool) : Companion M x (!x) := by
  rintro a _ ⟨t, hat, ht⟩ hEq
  apply ht
  intro htx
  rcases hat with hRoot | hSame
  · have hImpossible : some (!x) = (none : Option Bool) := hEq.symm.trans hRoot
    cases hImpossible
  · exact (Bool.not_eq_self x).mp (Option.some.inj (hEq.symm.trans (hSame.trans htx)))

theorem accompanied : AbsenceFactsAccompanied M :=
  fun x => ⟨!x, other_is_companion x⟩

theorem no_necessary : ¬ ∃ b, Necessary M b := by
  rintro ⟨b, hb⟩
  exact hb (some b) (Or.inl rfl) rfl

theorem not_strong_valid : ¬ StrongValid frame none Bool :=
  fun h => no_necessary ((h M.existsAt).mp accompanied)

end Fork

/-! ## Every finite nonempty family on the natural numbers has a target -/

namespace Ascending

def frame : Frame where
  World := Nat
  access := Nat.le

/-- Choose a maximum of a nonempty finite list, retaining its index. -/
theorem finite_maximum (n : Nat) (f : Fin (n + 1) → Nat) :
    ∃ i, ∀ j, f j ≤ f i := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    exact Fin.cases (Nat.le_refl _) (fun i => Fin.elim0 i)
  | succ n ih =>
    obtain ⟨i, hi⟩ := ih (fun j => f j.succ)
    rcases Nat.le_total (f 0) (f i.succ) with h | h
    · exact ⟨i.succ, Fin.cases h hi⟩
    · exact ⟨0, Fin.cases (Nat.le_refl _) (fun j => Nat.le_trans (hi j) h)⟩

theorem finite_target (n : Nat) : FamilyTarget frame (0 : Nat) (Fin (n + 1)) :=
  fun f _ => finite_maximum n f

theorem finite_strong_valid (n : Nat) : StrongValid frame (0 : Nat) (Fin (n + 1)) :=
  strong_iff.mpr (finite_target n)

theorem not_countable_target : ¬ FamilyTarget frame (0 : Nat) Nat := by
  intro h
  obtain ⟨i, hi⟩ := h (fun n => n) Nat.zero_le
  exact Nat.not_succ_le_self i (hi (i + 1))

theorem not_subset_target : ¬ SubsetTarget frame (0 : Nat) := by
  intro h
  obtain ⟨i, _, hi⟩ := h (fun _ => True) (fun a _ => Nat.zero_le a) ⟨(0 : Nat), trivial⟩
  exact Nat.not_succ_le_self i (hi (Nat.succ i) trivial)

/-- Entity x is absent only at world x. -/
def M : Model := reduced frame (0 : Nat) (fun x : Nat => x)

theorem next_is_companion (x : Nat) : Companion M x (x + 1) := by
  rintro a _ ⟨t, hat, ht⟩ hEq
  apply ht
  intro htx
  subst a
  subst t
  exact Nat.not_succ_le_self x hat

theorem accompanied : AbsenceFactsAccompanied M :=
  fun x => ⟨Nat.succ x, next_is_companion x⟩

theorem no_necessary : ¬ ∃ b, Necessary M b := by
  rintro ⟨b, hb⟩
  exact hb b (Nat.zero_le b) rfl

theorem not_strong_valid : ¬ StrongValid frame (0 : Nat) Nat :=
  fun h => no_necessary ((h M.existsAt).mp accompanied)

/-! ### What selecting one absence can lose

Start with x absent at x and x+2. Keep the first absence, giving M above.
At world 1 the entire existence profile stays the same, yet entity 0 loses
its possible absence. The original companion for x is x+3. -/

def original : Model := table frame (0 : Nat) Nat (fun w x => w ≠ x ∧ w ≠ x + 2)

theorem selected_absences (x : Nat) :
    frame.access (0 : Nat) x ∧ ¬ original.existsAt x x :=
  ⟨Nat.zero_le x, fun h => h.1 rfl⟩

theorem original_accompanied : AbsenceFactsAccompanied original := by
  intro x
  refine ⟨Nat.succ (Nat.succ (Nat.succ x)), ?_⟩
  rintro a _ ⟨t, hat, ht⟩
  have ha : Nat.le a (Nat.succ (Nat.succ x)) := by
    apply Nat.le_of_not_lt
    intro h
    have hlt : Nat.lt (Nat.succ (Nat.succ x)) t := Nat.lt_of_lt_of_le h hat
    have hle := Nat.le_succ_of_le (Nat.le_succ x)
    exact ht ⟨(Nat.ne_of_lt (Nat.lt_of_le_of_lt hle hlt)).symm,
      (Nat.ne_of_lt hlt).symm⟩
  exact ⟨Nat.ne_of_lt (Nat.lt_succ_of_le ha),
    Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le ha)))⟩

theorem original_no_necessary : ¬ ∃ b, Necessary original b := by
  rintro ⟨b, hb⟩
  exact (selected_absences b).2 (hb b (selected_absences b).1)

theorem same_at_one (x : Nat) :
    original.existsAt (1 : Nat) x ↔ M.existsAt (1 : Nat) x :=
  ⟨fun h => h.1, fun h => ⟨h, Nat.ne_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ x))⟩⟩

theorem lost_possibility :
    frame.access (0 : Nat) (1 : Nat) ∧ PossiblyAbsent original (0 : Nat) (1 : Nat) ∧
      ¬ PossiblyAbsent M (0 : Nat) (1 : Nat) := by
  refine ⟨Nat.zero_le 1, ⟨(2 : Nat), Nat.le_succ 1, fun h => h.2 rfl⟩, ?_⟩
  rintro ⟨t, ht, h⟩
  exact h (Nat.ne_of_lt (Nat.lt_of_succ_le ht)).symm

/-- The inclusion of companion relations in the reduction can be strict. -/
theorem gained_companion :
    ¬ Companion original (0 : Nat) (1 : Nat) ∧ Companion M (0 : Nat) (1 : Nat) :=
  ⟨fun hc => (hc (1 : Nat) (Nat.zero_le 1) lost_possibility.2.1).1 rfl,
    next_is_companion 0⟩

end Ascending

/-! ## An empty world without its own loop -/

namespace MissingLoop

/-- The designated world sees both worlds. The empty alternative sees neither. -/
def frame : Frame where
  World := Bool
  access a _ := a = false

def M : Model := table frame false Unit (fun w _ => w = false)

theorem not_loops : ¬ AlternativeLoops frame false := by
  intro h
  have hFalse : true = false := h true rfl
  cases hFalse

theorem inhabited_requirement : AbsenceFactsInhabited M := by
  rintro _ _ _ ⟨_, h, _⟩
  exact ⟨(), h⟩

theorem empty_alternative :
    frame.access false true ∧ ¬ ∃ b, M.existsAt true b := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, h⟩
  cases h

theorem not_weak_valid : ¬ WeakValid frame false Unit :=
  fun h => empty_alternative.2
    ((h M.existsAt).mp inhabited_requirement true empty_alternative.1)

end MissingLoop

/-! ## An empty carrier and an empty set of alternatives are distinct -/

namespace EmptyCases

def loop : Frame where
  World := Unit
  access _ _ := True

def isolated : Frame where
  World := Unit
  access _ _ := False

theorem loop_reflexive : AlternativeLoops loop () := fun _ _ => trivial

/-- With one alternative but no candidates, the weak requirement holds
vacuously while its conclusion fails, even with a loop. -/
theorem loop_not_weak_valid : ¬ WeakValid loop () Empty := by
  intro h
  have hWeak : AbsenceFactsInhabited (table loop () Empty (fun _ _ => False)) :=
    fun _ _ x => Empty.elim x
  obtain ⟨b, _⟩ := (h _).mp hWeak () trivial
  exact Empty.elim b

/-- With no alternatives, weak validity holds even on an empty carrier. -/
theorem isolated_weak_valid : WeakValid isolated () Empty :=
  fun _ => ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩

/-- No alternatives and one candidate suffice for strong validity. -/
theorem isolated_strong_valid : StrongValid isolated () Unit :=
  fun _ => ⟨fun _ => ⟨(), fun _ h => False.elim h⟩,
    fun _ _ => ⟨(), fun _ h => False.elim h⟩⟩

/-- Even the empty family cannot supply a target when a target is required. -/
theorem isolated_no_empty_target : ¬ FamilyTarget isolated () Empty := by
  intro h
  obtain ⟨i, _⟩ := h (fun _ => ()) (fun i => Empty.elim i)
  exact Empty.elim i

theorem isolated_not_strong_valid : ¬ StrongValid isolated () Empty := by
  intro h
  have hStrong : AbsenceFactsAccompanied (table isolated () Empty (fun _ _ => False)) :=
    fun x => Empty.elim x
  obtain ⟨b, _⟩ := (h _).mp hStrong
  exact Empty.elim b

end EmptyCases

end Logos.GroundingModels.AbsenceBridges
