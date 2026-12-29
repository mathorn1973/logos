import Logos.Logic.PersistentImpossibility

universe u v

namespace Logos.ImpossibilityModels.Order

open Logos.Impossibility

/-! # A common observer and a common target

The root sees every natural number and is itself seen by nobody. Reversing
the order among the alternatives reverses which of the two tests succeeds.
Observation is identity throughout. -/

/-- The subset condition of absence-bridges-1, pinned against it in the audit. -/
def Target (F : Frame.{u}) (o : F.World) : Prop :=
  ∀ S : F.World → Prop, (∀ a, S a → F.access o a) → (∃ a, S a) →
    ∃ a, S a ∧ ∀ b, S b → F.access b a

def relation (r : Nat → Nat → Prop) : Option Nat → Option Nat → Prop
  | _, none => False
  | none, some _ => True
  | some a, some b => r a b

def frame (r : Nat → Nat → Prop) : Frame where
  World := Option Nat
  access := relation r

theorem transitive {r : Nat → Nat → Prop}
    (h : ∀ i j k, r i j → r j k → r i k) : Transitive (frame r) := by
  intro a b c hab hbc
  cases c with
  | none => exact False.elim hbc
  | some k =>
    cases b with
    | none => exact False.elim hab
    | some j =>
      cases a with
      | none => trivial
      | some i => exact h i j k hab hbc

theorem loops {r : Nat → Nat → Prop} (h : ∀ i, r i i) :
    ∀ a, (frame r).access none a → (frame r).access a a := by
  intro a ha
  cases a with
  | none => exact False.elim ha
  | some i => exact h i

namespace Up

def F : Frame := frame Nat.le

theorem trans : Transitive F :=
  transitive (r := Nat.le) fun _ _ _ => Nat.le_trans

theorem reflexive_alternatives : ∀ a, F.access none a → F.access a a :=
  loops (r := Nat.le) Nat.le_refl

theorem observer : Observer F id none := by
  refine ⟨some 0, trivial, ?_⟩
  rintro _ ⟨a, _, t, hat, rfl⟩
  cases t with
  | none => exact False.elim hat
  | some n => exact ⟨some n, Nat.zero_le n, rfl⟩

theorem uniform (Q : Type v) : Uniform F id none Q :=
  uniform_of_observer observer

theorem no_target : ¬ Target F none := by
  intro h
  obtain ⟨a, ha, hall⟩ := h (F.access none) (fun _ h' => h') ⟨some 0, trivial⟩
  cases a with
  | none => exact ha
  | some n => exact Nat.not_succ_le_self n (hall (some (n + 1)) trivial)

end Up

namespace Down

def F : Frame := frame fun i j => j ≤ i

theorem trans : Transitive F :=
  transitive (r := fun i j => j ≤ i) fun _ _ _ h₁ h₂ => Nat.le_trans h₂ h₁

theorem reflexive_alternatives : ∀ a, F.access none a → F.access a a :=
  loops (r := fun i j => j ≤ i) Nat.le_refl

theorem least (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Classical.em (∃ k, k < n ∧ P k) with ⟨k, hk, hp⟩ | h
    · exact ih k hk hp
    · exact ⟨n, hn, fun k hp => Nat.le_of_not_lt (fun hlt => h ⟨k, hlt, hp⟩)⟩

theorem target : Target F none := by
  rintro S hS ⟨a, ha⟩
  cases a with
  | none => exact False.elim (hS none ha)
  | some n =>
    obtain ⟨m, hm, hall⟩ := least (fun i => S (some i)) n ha
    refine ⟨some m, hm, ?_⟩
    intro b hb
    cases b with
    | none => trivial
    | some k => exact hall k hb

/-- An upper bound suffices. It need not belong to the family. -/
theorem finite_bound (n : Nat) (f : Fin n → Nat) : ∃ m, ∀ i, f i ≤ m := by
  induction n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih (fun i => f i.succ)
    refine ⟨max (f 0) m, ?_⟩
    exact Fin.cases (Nat.le_max_left _ _) (fun i => Nat.le_trans (hm i) (Nat.le_max_right _ _))

theorem finite_uniform (n : Nat) : Uniform F id none (Fin n) := by
  apply uniform_of_covers
  intro f hf
  obtain ⟨m, hm⟩ := finite_bound n (fun i => (f i : Option Nat).getD 0)
  refine ⟨some m, trivial, ?_⟩
  intro i
  have hb := hm i
  obtain ⟨a, ha, t, hat, he⟩ := hf i
  rw [← he] at hb ⊢
  cases t with
  | none => exact False.elim hat
  | some k => exact ⟨some k, hb, rfl⟩

/-- At each n the question asking for n+1 is impossible. Every question
asking for a natural number is possible at that very number. -/
theorem not_uniform_nat : ¬ Uniform F id none Nat := by
  intro h
  have hlocal : ∀ a, F.access none a → ∃ q, Impossible F id a (fun t => t = some q) := by
    intro a ha
    cases a with
    | none => exact False.elim ha
    | some n =>
      refine ⟨n + 1, ?_⟩
      rintro ⟨t, ht, he⟩
      change t = some (n + 1) at he
      subst t
      exact Nat.not_succ_le_self n ht
  obtain ⟨q, hq⟩ := h (fun q t => t = some q) hlocal
  exact hq (some q) trivial ⟨some q, Nat.le_refl q, rfl⟩

theorem no_observer : ¬ Observer F id none :=
  fun h => not_uniform_nat (uniform_of_observer h)

end Down

end Logos.ImpossibilityModels.Order
