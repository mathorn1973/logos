import Logos.Ontology.Grounding.ModalFacts

universe u v

namespace Logos.Grounding.AbsenceBridges

/-! # Absence requirements over all existence tables

The frame, designated world and carrier are fixed before quantifying over tables.
No restriction is imposed on worlds beyond the designated alternatives. -/

/-- Only for varying the existence table. The two unused fields have no role. -/
def table (F : Frame.{u}) (o : F.World) (X : Type v)
    (E : F.World → X → Prop) : Model.{u, v} where
  frame := F
  actual := o
  Entity := X
  existsAt := E
  directGrounds := fun _ _ _ => False
  created := fun _ => False

def AlternativeLoops (F : Frame.{u}) (o : F.World) : Prop :=
  ∀ a, F.access o a → F.access a a

/-- A family may repeat worlds. Its common target must be in its image. -/
def FamilyTarget (F : Frame.{u}) (o : F.World) (X : Type v) : Prop :=
  ∀ f : X → F.World, (∀ x, F.access o (f x)) → ∃ x, ∀ y, F.access (f y) (f x)

def SubsetTarget (F : Frame.{u}) (o : F.World) : Prop :=
  ∀ S : F.World → Prop, (∀ a, S a → F.access o a) → (∃ a, S a) →
    ∃ a, S a ∧ ∀ b, S b → F.access b a

def WeakValid (F : Frame.{u}) (o : F.World) (X : Type v) : Prop :=
  ∀ E : F.World → X → Prop, AbsenceFactsInhabited (table F o X E) ↔
    ∀ a, F.access o a → ∃ b, E a b

def StrongValid (F : Frame.{u}) (o : F.World) (X : Type v) : Prop :=
  ∀ E : F.World → X → Prop, AbsenceFactsAccompanied (table F o X E) ↔
    ∃ b, Necessary (table F o X E) b

/-- The designated absence may depend on the candidate. -/
def reduced (F : Frame.{u}) (o : F.World) {X : Type v} (f : X → F.World) : Model.{u, v} :=
  table F o X (fun w x => w ≠ f x)

def Companion (M : Model.{u, v}) (x b : M.Entity) : Prop :=
  ∀ a, M.frame.access M.actual a → PossiblyAbsent M x a → M.existsAt a b

variable {F : Frame.{u}} {o : F.World} {X : Type v}

theorem family_of_subset (h : SubsetTarget F o) (hne : Nonempty X) :
    FamilyTarget F o X := by
  intro f hf
  obtain ⟨x⟩ := hne
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h (fun a => ∃ i, f i = a)
    (by rintro _ ⟨j, rfl⟩; exact hf j) ⟨_, x, rfl⟩
  exact ⟨i, fun j => hi _ ⟨j, rfl⟩⟩

theorem subset_of_shared {M : Model.{u, v}} (h : SharedAlternatives M) :
    SubsetTarget M.frame M.actual := by
  rintro S hS ⟨a, ha⟩
  exact ⟨a, ha, fun b hb => h (hS b hb) (hS a ha)⟩

theorem loops_of_subset (h : SubsetTarget F o) : AlternativeLoops F o := by
  intro a ha
  obtain ⟨_, ht⟩ := family_of_subset h (X := Unit) ⟨()⟩ (fun _ => a) (fun _ => ha)
  exact ht ()

theorem family_unit_iff_loops : FamilyTarget F o Unit ↔ AlternativeLoops F o := by
  constructor
  · intro h a ha
    obtain ⟨_, ht⟩ := h (fun _ => a) (fun _ => ha)
    exact ht ()
  · intro h f hf
    exact ⟨(), fun | () => h (f ()) (hf ())⟩

/-! ## The weak requirement -/

theorem inhabited_iff {M : Model.{u, v}}
    (h : ∀ a, M.frame.access M.actual a → Nonempty M.Entity ∧ M.frame.access a a) :
    AbsenceFactsInhabited M ↔ ∀ a, M.frame.access M.actual a → ∃ b, M.existsAt a b := by
  constructor
  · intro hw a ha
    obtain ⟨⟨x⟩, haa⟩ := h a ha
    rcases Classical.em (M.existsAt a x) with hx | hx
    · exact ⟨x, hx⟩
    · exact hw a ha x ⟨a, haa, hx⟩
  · exact fun hE a ha _ _ => hE a ha

/-- The empty carrier is allowed. If there are no alternatives the weak
conclusion is vacuous even on that carrier. -/
theorem weak_iff :
    WeakValid F o X ↔ ∀ a, F.access o a → Nonempty X ∧ F.access a a := by
  constructor
  · intro hv a ha
    obtain ⟨x, _⟩ := (hv (fun _ _ => True)).mp
      (by rintro _ _ _ ⟨_, _, h⟩; exact False.elim (h trivial)) a ha
    refine ⟨⟨x⟩, ?_⟩
    apply Classical.byContradiction
    intro hloop
    -- No one exists at a. From a no absence can be seen.
    have hw : AbsenceFactsInhabited (table F o X (fun w _ => w ≠ a)) := by
      rintro w _ _ ⟨t, hwt, ht⟩
      refine ⟨x, ?_⟩
      change ¬ (t ≠ a) at ht
      have hta := Classical.byContradiction ht
      subst t
      intro hwa
      subst w
      exact hloop hwt
    obtain ⟨_, hn⟩ := (hv _).mp hw a ha
    exact hn rfl
  · exact fun h E => inhabited_iff (M := table F o X E) h

theorem weak_iff_loops (hne : Nonempty X) : WeakValid F o X ↔ AlternativeLoops F o :=
  weak_iff.trans ⟨fun h a ha => (h a ha).2, fun h a ha => ⟨hne, h a ha⟩⟩

/-! ## One accessible absence per candidate -/

/-- If there is no necessary candidate, choose one accessible failure for each.
The selection assumes classical choice. -/
theorem select_absences {M : Model.{u, v}} (hn : ¬ ∃ b, Necessary M b) :
    ∃ f : M.Entity → M.frame.World,
      ∀ x, M.frame.access M.actual (f x) ∧ ¬ M.existsAt (f x) x := by
  have hex (x : M.Entity) : PossiblyAbsent M x M.actual := by
    apply Classical.byContradiction
    exact fun h => hn ⟨x, fun a ha => Classical.byContradiction (fun he => h ⟨a, ha, he⟩)⟩
  exact ⟨fun x => Classical.choose (hex x), fun x => Classical.choose_spec (hex x)⟩

/-- An old companion cannot be absent at a place that sees the selected failure. -/
theorem missing_edge {M : Model.{u, v}} {x b : M.Entity} {s t : M.frame.World}
    (hc : Companion M x b) (hs : M.frame.access M.actual s)
    (hb : ¬ M.existsAt s b) (hx : ¬ M.existsAt t x) : ¬ M.frame.access s t :=
  fun hst => hb (hc s hs ⟨t, hst, hx⟩)

/-- It suffices that the selected absences be genuine for this pair.
Neither selected world has to be accessible from the actual world. -/
theorem keep_companion_at {M : Model.{u, v}} {f : M.Entity → M.frame.World}
    {x b : M.Entity} (hx : ¬ M.existsAt (f x) x) (hb : ¬ M.existsAt (f b) b)
    (hc : Companion M x b) : Companion (reduced M.frame M.actual f) x b := by
  rintro a ha ⟨t, hat, ht⟩
  change ¬ (t ≠ f x) at ht
  intro heq
  change a = f b at heq
  subst a
  exact ht (fun h => missing_edge hc ha hb hx (h ▸ hat))

/-- Filling in all but one absence per candidate preserves every old companion. -/
theorem keep_companion {M : Model.{u, v}} {f : M.Entity → M.frame.World}
    (hf : ∀ x, ¬ M.existsAt (f x) x) {x b : M.Entity} (hc : Companion M x b) :
    Companion (reduced M.frame M.actual f) x b :=
  keep_companion_at (f := f) (hf x) (hf b) hc

theorem reduced_no_necessary {f : X → F.World} (hf : ∀ x, F.access o (f x)) :
    ¬ ∃ b, Necessary (reduced F o f) b := by
  rintro ⟨b, hb⟩
  exact hb (f b) (hf b) rfl

theorem reduce_countermodel {M : Model.{u, v}}
    (h : AbsenceFactsAccompanied M) (hn : ¬ ∃ b, Necessary M b) :
    ∃ f : M.Entity → M.frame.World,
      (∀ x, M.frame.access M.actual (f x) ∧ ¬ M.existsAt (f x) x) ∧
      AbsenceFactsAccompanied (reduced M.frame M.actual f) ∧
      ¬ ∃ b, Necessary (reduced M.frame M.actual f) b := by
  obtain ⟨f, hf⟩ := select_absences hn
  refine ⟨f, hf, ?_, reduced_no_necessary (fun x => (hf x).1)⟩
  intro x
  obtain ⟨b, hb⟩ := h x
  exact ⟨b, keep_companion (M := M) (f := f) (fun y => (hf y).2) hb⟩

/-- In a reduced table a companion for x is exactly a candidate whose
selected absence cannot see the selected absence of x. -/
theorem reduced_companion_iff {f : X → F.World} {x b : X} (hb : F.access o (f b)) :
    Companion (reduced F o f) x b ↔ ¬ F.access (f b) (f x) := by
  constructor
  · exact fun h => missing_edge h hb (fun he => he rfl) (fun he => he rfl)
  · rintro hn a _ ⟨t, hat, ht⟩ heq
    change a = f b at heq
    subst a
    exact ht (fun h => hn (h ▸ hat))

theorem reduced_accompanied_iff {f : X → F.World} (hf : ∀ x, F.access o (f x)) :
    AbsenceFactsAccompanied (reduced F o f) ↔ ¬ ∃ x, ∀ y, F.access (f y) (f x) := by
  constructor
  · rintro hc ⟨x, hx⟩
    obtain ⟨b, hb⟩ := hc x
    exact (reduced_companion_iff (f := f) (x := x) (hf b)).mp hb (hx b)
  · intro hn x
    apply Classical.byContradiction
    intro h
    apply hn
    exact ⟨x, fun y => Classical.byContradiction (fun hm =>
      h ⟨y, (reduced_companion_iff (f := f) (x := x) (hf y)).mpr hm⟩)⟩

/-! ## Exact test on a fixed carrier -/

/-- Apply the family test to one selected absence of every candidate.
The companion of the target would be present at its own absence. -/
theorem accompanied_iff {M : Model.{u, v}} (h : FamilyTarget M.frame M.actual M.Entity) :
    AbsenceFactsAccompanied M ↔ ∃ b, Necessary M b := by
  constructor
  · intro hc
    apply Classical.byContradiction
    intro hn
    obtain ⟨f, hf⟩ := select_absences hn
    obtain ⟨x, hx⟩ := h f (fun i => (hf i).1)
    obtain ⟨b, hb⟩ := hc x
    exact missing_edge (M := M) hb (hf b).1 (hf b).2 (hf x).2 (hx b)
  · rintro ⟨b, hb⟩ _
    exact ⟨b, fun a ha _ => hb a ha⟩

theorem strong_iff : StrongValid F o X ↔ FamilyTarget F o X := by
  constructor
  · intro hv f hf
    apply Classical.byContradiction
    intro hn
    have hc := (reduced_accompanied_iff hf).mpr hn
    exact reduced_no_necessary hf ((hv (fun a x => a ≠ f x)).mp hc)
  · exact fun ht E => accompanied_iff (M := table F o X E) ht

theorem strong_of_subset (h : SubsetTarget F o) (hne : Nonempty X) : StrongValid F o X :=
  strong_iff.mpr (family_of_subset h hne)

/-- It suffices to test carriers in the universe of worlds. For the converse
direction take the members of the proposed subset themselves as candidates. -/
theorem all_strong_iff :
    (∀ Y : Type u, Nonempty Y → StrongValid F o Y) ↔ SubsetTarget F o := by
  constructor
  · rintro hv S hs ⟨a, ha⟩
    have ht := strong_iff.mp (hv (Subtype S) ⟨⟨a, ha⟩⟩)
    obtain ⟨x, hx⟩ := ht Subtype.val (fun b => hs _ b.property)
    exact ⟨x.val, x.property, fun b hb => hx ⟨b, hb⟩⟩
  · exact fun h _ hne => strong_of_subset h hne

end Logos.Grounding.AbsenceBridges
