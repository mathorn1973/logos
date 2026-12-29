import Logos.Logic.FrameConditions

universe u v w

namespace Logos.Impossibility

/-! # Persistence and uniformity of impossible observations

An observation can identify several worlds. Questions are predicates on the
observations. All tests below use the one fixed observation map supplied to them. -/

variable {F : Frame.{u}} {Y : Type v} {Q : Type w}

def Seen (F : Frame.{u}) (ρ : F.World → Y) (a : F.World) (y : Y) : Prop :=
  ∃ t, F.access a t ∧ ρ t = y

def Twice (F : Frame.{u}) (ρ : F.World → Y) (o : F.World) (y : Y) : Prop :=
  ∃ a, F.access o a ∧ Seen F ρ a y

def Impossible (F : Frame.{u}) (ρ : F.World → Y) (a : F.World) (P : Y → Prop) : Prop :=
  ¬ diamond F (fun t => P (ρ t)) a

def Persists (F : Frame.{u}) (ρ : F.World → Y) (o : F.World) : Prop :=
  ∀ P : Y → Prop, Impossible F ρ o P → ∀ a, F.access o a → Impossible F ρ a P

def Uniform (F : Frame.{u}) (ρ : F.World → Y) (o : F.World) (Q : Type w) : Prop :=
  ∀ P : Q → Y → Prop,
    (∀ a, F.access o a → ∃ q, Impossible F ρ a (P q)) →
      ∃ q, ∀ a, F.access o a → Impossible F ρ a (P q)

def Covers (F : Frame.{u}) (ρ : F.World → Y) (o : F.World) (Q : Type w) : Prop :=
  ∀ f : Q → Y, (∀ q, Twice F ρ o (f q)) →
    ∃ a, F.access o a ∧ ∀ q, Seen F ρ a (f q)

def Observer (F : Frame.{u}) (ρ : F.World → Y) (o : F.World) : Prop :=
  ∃ a, F.access o a ∧ ∀ y, Twice F ρ o y → Seen F ρ a y

variable {ρ : F.World → Y} {o : F.World}

theorem persists_of_transitive (h : Transitive F) : Persists F ρ o := by
  rintro P hn a ha ⟨t, ht, hp⟩
  exact hn ⟨t, h ha ht, hp⟩

theorem uniform_of_covers (h : Covers F ρ o Q) : Uniform F ρ o Q := by
  intro P hlocal
  apply Classical.byContradiction
  intro hn
  have someHit (q : Q) : ∃ y, Twice F ρ o y ∧ P q y := by
    apply Classical.byContradiction
    intro hm
    refine hn ⟨q, ?_⟩
    rintro a ha ⟨t, ht, hp⟩
    exact hm ⟨ρ t, ⟨a, ha, t, ht, rfl⟩, hp⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice someHit
  obtain ⟨a, ha, hall⟩ := h f (fun q => (hf q).1)
  obtain ⟨q, hq⟩ := hlocal a ha
  obtain ⟨t, ht, he⟩ := hall q
  exact hq ⟨t, ht, by change P q (ρ t); rw [he]; exact (hf q).2⟩

theorem uniform_iff_covers : Uniform F ρ o Q ↔ Covers F ρ o Q := by
  refine ⟨?_, uniform_of_covers⟩
  intro hu f hf
  apply Classical.byContradiction
  intro hbad
  have miss (a : F.World) (ha : F.access o a) :
      ∃ q, Impossible F ρ a (fun y => y = f q) := by
    apply Classical.byContradiction
    intro hn
    exact hbad ⟨a, ha, fun q => Classical.byContradiction (fun hm => hn ⟨q, hm⟩)⟩
  obtain ⟨q, hq⟩ := hu (fun q y => y = f q) miss
  obtain ⟨a, ha, hs⟩ := hf q
  exact hq a ha hs

theorem uniform_of_observer (h : Observer F ρ o) : Uniform F ρ o Q := by
  obtain ⟨a, ha, hall⟩ := h
  intro P hlocal
  obtain ⟨q, hq⟩ := hlocal a ha
  refine ⟨q, ?_⟩
  rintro b hb ⟨t, ht, hp⟩
  obtain ⟨s, hs, he⟩ := hall (ρ t) ⟨b, hb, t, ht, rfl⟩
  exact hq ⟨s, hs, by change P q (ρ s); rw [he]; exact hp⟩

/-! ## A fixed question and its negation -/

theorem impossible_iff_box_not (P : Y → Prop) :
    Impossible F ρ o P ↔ box F (fun t => ¬ P (ρ t)) o := by
  constructor
  · exact fun h t ht hp => h ⟨t, ht, hp⟩
  · rintro h ⟨t, ht, hp⟩
    exact h t ht hp

theorem common_iff_two_boxes (P : Y → Prop) :
    (∀ a, F.access o a → Impossible F ρ a P) ↔
      box F (box F (fun t => ¬ P (ρ t))) o :=
  ⟨fun h a ha => (impossible_iff_box_not P).mp (h a ha),
   fun h a ha => (impossible_iff_box_not P).mpr (h a ha)⟩

/-- Persistence excludes new outcomes. It need not preserve old possibilities. -/
theorem persists_iff :
    Persists F ρ o ↔ ∀ y, Twice F ρ o y → Seen F ρ o y := by
  constructor
  · rintro h y ⟨a, ha, hs⟩
    exact Classical.byContradiction (fun hn => h (fun z => z = y) hn a ha hs)
  · rintro h P hn a ha ⟨t, ht, hp⟩
    obtain ⟨s, hs, he⟩ := h (ρ t) ⟨a, ha, t, ht, rfl⟩
    apply hn
    exact ⟨s, hs, by change P (ρ s); rw [he]; exact hp⟩

theorem persists_id_iff :
    Persists F id o ↔ ∀ a t, F.access o a → F.access a t → F.access o t := by
  constructor
  · intro h a t ha ht
    obtain ⟨s, hs, he⟩ := persists_iff.mp h t ⟨a, ha, t, ht, rfl⟩
    change s = t at he
    exact he ▸ hs
  · rintro h P hn a ha ⟨t, ht, hp⟩
    exact hn ⟨t, h a t ha ht, hp⟩

theorem all_persist_id_iff : (∀ a, Persists F id a) ↔ Transitive F :=
  ⟨fun h o a t ha ht => persists_id_iff.mp (h o) a t ha ht,
    fun h _ => persists_of_transitive h⟩

/-- The reverse inclusion answers a different question. When does a
prohibition at every alternative imply a prohibition at the root? -/
theorem recover_iff :
    (∀ P : Y → Prop, (∀ a, F.access o a → Impossible F ρ a P) → Impossible F ρ o P) ↔
      ∀ y, Seen F ρ o y → Twice F ρ o y := by
  constructor
  · intro h y hs
    apply Classical.byContradiction
    intro hn
    exact h (fun z => z = y) (fun a ha hit => hn ⟨a, ha, hit⟩) hs
  · rintro h P hall ⟨t, ht, hp⟩
    obtain ⟨a, ha, s, hs, he⟩ := h (ρ t) ⟨t, ht, rfl⟩
    exact hall a ha ⟨s, hs, by change P (ρ s); rw [he]; exact hp⟩

theorem recover_of_self (ho : F.access o o) {P : Y → Prop}
    (h : ∀ a, F.access o a → Impossible F ρ a P) : Impossible F ρ o P :=
  h o ho

/-- A path of exactly n edges. -/
def Path (F : Frame.{u}) : Nat → F.World → F.World → Prop
  | 0, a, b => a = b
  | n+1, a, b => ∃ t, Path F n a t ∧ F.access t b

theorem along_path (h : ∀ a, Persists F ρ a) {P : Y → Prop} (hi : Impossible F ρ o P)
    {n : Nat} {b : F.World} (p : Path F n o b) : Impossible F ρ b P := by
  induction n generalizing b with
  | zero =>
    change o = b at p
    exact p ▸ hi
  | succ n ih =>
    obtain ⟨t, hp, he⟩ := p
    exact h t P (ih hp) b he

/-! ## From an unnamed prohibition to a single name -/

/-- Here the premise already covers the designated world. -/
theorem uniform_of_self_of_persists (ho : F.access o o) (h : Persists F ρ o) :
    Uniform F ρ o Q := by
  intro P hl
  obtain ⟨q, hq⟩ := hl o ho
  exact ⟨q, h (P q) hq⟩

theorem uniform_of_empty_alternatives (h : ¬ ∃ a, F.access o a) (ne : Nonempty Q) :
    Uniform F ρ o Q := by
  obtain ⟨q⟩ := ne
  exact fun _ _ => ⟨q, fun a ha => False.elim (h ⟨a, ha⟩)⟩

/-- An empty list of names cannot supply a name. If an alternative exists,
even the premise fails, making the implication vacuously true. -/
theorem uniform_empty_iff : Uniform F ρ o Empty ↔ ∃ a, F.access o a := by
  constructor
  · intro hu
    apply Classical.byContradiction
    intro h
    obtain ⟨q, _⟩ := hu (fun _ _ => False) (fun a ha => False.elim (h ⟨a, ha⟩))
    exact Empty.elim q
  · rintro ⟨a, ha⟩ _ hl
    obtain ⟨q, _⟩ := hl a ha
    exact Empty.elim q

theorem uniform_of_observer_or_empty
    (h : (¬ ∃ a, F.access o a) ∨ Observer F ρ o) (ne : Nonempty Q) :
    Uniform F ρ o Q :=
  h.elim (fun hn => uniform_of_empty_alternatives hn ne) uniform_of_observer

theorem all_uniform_iff :
    (∀ Q : Type v, Nonempty Q → Uniform F ρ o Q) ↔
      (¬ ∃ a, F.access o a) ∨ Observer F ρ o := by
  constructor
  · intro hu
    rcases Classical.em (∃ a, F.access o a) with ⟨a, ha⟩ | hn
    · right
      rcases Classical.em (∃ y, Twice F ρ o y) with ⟨y, hy⟩ | hn
      · have hc := uniform_iff_covers.mp (hu (Subtype (Twice F ρ o)) ⟨⟨y, hy⟩⟩)
        obtain ⟨b, hb, hp⟩ := hc Subtype.val (fun z => z.property)
        exact ⟨b, hb, fun z hz => hp ⟨z, hz⟩⟩
      · exact ⟨a, ha, fun z hz => False.elim (hn ⟨z, hz⟩)⟩
    · exact Or.inl hn
  · exact fun h _ ne => uniform_of_observer_or_empty h ne

/-! ## The least refinement for one more question

Minimality is by inclusion of distinctions. An arbitrary code can be used
for the same distinctions. This is not a count of bits. -/

def NextView (F : Frame.{u}) (ρ : F.World → Y) (a : F.World) : Y × (Y → Prop) :=
  (ρ a, Seen F ρ a)

theorem agree_iff {a b : F.World} :
    (∀ P : Y → Prop, Impossible F ρ a P ↔ Impossible F ρ b P) ↔
      ∀ y, Seen F ρ a y ↔ Seen F ρ b y := by
  constructor
  · intro h y
    have hn : (¬ Seen F ρ a y) ↔ (¬ Seen F ρ b y) := h (fun z => z = y)
    exact ⟨fun ha => Classical.byContradiction (fun hb => hn.mpr hb ha),
      fun hb => Classical.byContradiction (fun ha => hn.mp ha hb)⟩
  · intro h P
    constructor
    · rintro ha ⟨t, ht, hp⟩
      obtain ⟨s, hs, he⟩ := (h (ρ t)).mpr ⟨t, ht, rfl⟩
      exact ha ⟨s, hs, by change P (ρ s); rw [he]; exact hp⟩
    · rintro hb ⟨t, ht, hp⟩
      obtain ⟨s, hs, he⟩ := (h (ρ t)).mp ⟨t, ht, rfl⟩
      exact hb ⟨s, hs, by change P (ρ s); rw [he]; exact hp⟩

theorem next_view_iff {a b : F.World} :
    NextView F ρ a = NextView F ρ b ↔
      ρ a = ρ b ∧ ∀ P : Y → Prop, Impossible F ρ a P ↔ Impossible F ρ b P := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h, agree_iff.mpr ?_⟩
    exact fun y => Iff.of_eq (congrFun (congrArg Prod.snd h) y)
  · rintro ⟨he, hi⟩
    exact Prod.ext he (funext (fun y => propext (agree_iff.mp hi y)))

theorem least_view {σ : F.World → Q}
    (keep : ∀ a b, σ a = σ b → ρ a = ρ b)
    (answers : ∀ a b, σ a = σ b →
      ∀ P : Y → Prop, Impossible F ρ a P ↔ Impossible F ρ b P) :
    ∀ a b, σ a = σ b → NextView F ρ a = NextView F ρ b :=
  fun a b h => next_view_iff.mpr ⟨keep a b h, answers a b h⟩

theorem no_refinement_iff :
    (∀ a b, ρ a = ρ b → NextView F ρ a = NextView F ρ b) ↔
      ∀ a b, ρ a = ρ b → ∀ y, Seen F ρ a y ↔ Seen F ρ b y :=
  ⟨fun h a b he => agree_iff.mp (next_view_iff.mp (h a b he)).2,
   fun h a b he => next_view_iff.mpr ⟨he, agree_iff.mpr (h a b he)⟩⟩

/-- If the additional answers are already determined by the original
observation, no question about the pair can invalidate persistence. -/
theorem persists_next_view (h : Persists F ρ o)
    (hc : ∀ a b, ρ a = ρ b → ∀ y, Seen F ρ a y ↔ Seen F ρ b y) :
    Persists F (NextView F ρ) o := by
  apply persists_iff.mpr
  rintro _ ⟨a, ha, t, ht, rfl⟩
  obtain ⟨s, hs, he⟩ := persists_iff.mp h (ρ t) ⟨a, ha, t, ht, rfl⟩
  exact ⟨s, hs, no_refinement_iff.mpr hc s t he⟩

/-! ## How much logic does positive recovery need? -/

theorem impossible_failure_iff (P : Y → Prop) :
    Impossible F ρ o (fun y => ¬ P y) ↔ box F (fun t => ¬ ¬ P (ρ t)) o :=
  impossible_iff_box_not (fun y => ¬ P y)

theorem recover_positive {P : Y → Prop}
    (stable : ∀ t, F.access o t → (¬ ¬ P (ρ t)) → P (ρ t))
    (hi : Impossible F ρ o (fun y => ¬ P y)) :
    box F (fun t => P (ρ t)) o :=
  fun t ht => stable t ht ((impossible_failure_iff P).mp hi t ht)

theorem recover_positive_classical {P : Y → Prop}
    (hi : Impossible F ρ o (fun y => ¬ P y)) :
    box F (fun t => P (ρ t)) o :=
  recover_positive (P := P) (fun _ _ => Classical.byContradiction) hi

/-- Constant questions test the full logical strength of this inference.
The equivalence itself uses no appeal to excluded middle. -/
theorem positive_recovery_iff_dne (ρ : F.World → Y) (h : ∃ t, F.access o t) :
    (∀ P : Y → Prop, Impossible F ρ o (fun y => ¬ P y) →
      box F (fun t => P (ρ t)) o) ↔ (∀ p : Prop, (¬ ¬ p) → p) := by
  constructor
  · intro recover p hnn
    obtain ⟨t, ht⟩ := h
    refine recover (fun _ => p) ?_ t ht
    rintro ⟨_, _, hn⟩
    exact hnn hn
  · exact fun dne P => recover_positive (P := P) (fun _ _ => dne _)

end Logos.Impossibility
