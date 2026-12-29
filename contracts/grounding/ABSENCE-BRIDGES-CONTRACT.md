# ABSENCE-BRIDGES-1 DESIGN CONTRACT

Status: **IN REVIEW**. Sections 0 to 6 are frozen before the Lean implementation.

Base: `main` at `a9a27e80c159c7c344e9df0661d1d35d1526b29e` (2026-12-29).
Project governance is in `PROJECT-RULES.md`.

## 0. Question and provenance

> On which pointed frames does each of the two absence requirements of
> `necessary-contingency-1` amount to its conclusion for every existence table?

The question arose during a machine review of #43 and #44. The old proof uses shared
alternatives, the exact condition for preserving every possible proposition at the
actual world. The two implications ask much less. Changing a table is a test of validity.
It is not a move between worlds.

The arguments and small candidate models were discussed before this freeze. A reviewer
already tried small finite relations for the unrestricted conditions. This is not a blind
preregistration. No Lean implementation of this cut precedes this contract. No claim of
priority is made.

## 1. Semantics and claim types

Use `Frame`, `Grounding.Model`, `Necessary`, `PossiblyAbsent`,
`AbsenceFactsInhabited` and `AbsenceFactsAccompanied` unchanged.
Write R for access, o for the designated world, A for {w | R o w}, X for the entity
type and E(w,x) for existence. X is a constant domain of candidates. Its being inhabited
says nothing about actual existence. R need not be reflexive, serial or transitive.

* **Definitions.** The weak requirement says that at each a in A, if any x can be
  absent from a (some t with R a t lacks x), something exists at a. Its conclusion is
  that every a in A is inhabited.
* The strong requirement says that for each x some b exists at every a in A from
  which x can be absent. The same b must work at all those a for this x. It can depend
  on x. Its conclusion is that some b exists at every a in A.
* `table F o X E` fills the two unused fields with empty predicates. The direct
  implications must also be proved for arbitrary models with arbitrary such fields.
  Existence is varied on **all** worlds, including worlds outside A.
* **Frame tests.** `AlternativeLoops F o` means each a in A sees itself.
  `FamilyTarget F o X` means that for every f from X into A, some x in X satisfies
  R(f y, f x) for every y in X. Repetitions are allowed. The target belongs to the
  family. `SubsetTarget F o` means that each nonempty subset S of A contains a t
  with R(s,t) for all s in S. No test is assumed of reality.

## 2. Theorem targets

1. Weak validity on X is equivalent to every a in A having both a loop and
   `Nonempty X`. For nonempty X it is exactly `AlternativeLoops`.
   This must handle empty A separately from empty X.
2. Strong validity on X is equivalent to `FamilyTarget F o X`, even for empty X.
   Validity here and above quantifies over every E and uses an **iff** for each table.
   The directions from the conclusions to the requirements need no frame assumption.
3. **Reduction of a countermodel.** Given a strong countermodel, keep any one
   accessible absence f(x) per x. Put E'(w,x) iff w differs from f(x). Every original
   companion must still work, and no entity becomes necessary. Prove preservation
   with a supplied selection and the existence of a reduced witness.
   Construct a countermodel from a family with no target. Do not claim preservation
   of all modal information or of the original existence table.
4. Strong validity for all nonempty carriers in the universe of the worlds is
   equivalent to `SubsetTarget`. Sufficiency must work for any entity universe.
   Necessity may take X to be the subtype of members of a bad S.
   Prove equivalence to well-foundedness on A of the relation
   D(b,a) iff **b does not see a**. The order of arguments matters.
   Test the further equivalence to the single carrier of natural numbers, and
   to exclusion of a sequence with D(w(n+1), w(n)) at every step.
5. Shared alternatives imply `SubsetTarget`, which implies `AlternativeLoops`.
   Prove both implications and separate both converses. These are nested tests,
   not claims of two-way independence or of a new sufficient-reason principle.

## 3. Countermodels and size tests

* A two-world chain with loops passes the subset test without shared alternatives.
* Two incomparable reflexive alternatives admit a two-entity table with the strong
  requirement and no necessary entity. On that frame the one-entity test passes.
  Exhibit an actual contingent entity and no empty alternative in the failing table.
* On the natural numbers with o = 0 and access given by the usual order, every
  nonempty finite family indexed by `Fin (n+1)` has a target. Yet with X the natural
  numbers, x absent only at x and companion x+1, the strong requirement holds and
  no entity is necessary. Prove the finite result for every n, not by enumeration.
* Include a failed weak implication at a missing loop and the two empty cases.
  Universal non-implications may be given by direct witnesses.

## 4. Reading

One selected absence per candidate can suffice to refute validity. It need not
describe which possibilities the original model has. Determine which statements
survive the reduction and why. The fixed-X result asks how much of the pattern
of missing access a carrier of that size can expose.

A missing arrow between worlds is not a grounding edge between entities. A common
target within each group is not a single world selected for every group. A necessary
candidate need not exist at o without an additional condition. A companion need
neither ground nor explain anything.

## 5. Scope and acceptance

* Add theorem modules under `Logos/Systems/AbsenceBridges/`, a model module,
  a dedicated audit, umbrella imports and CI checks. Use the language of #43 through
  a single explicit import of `Logos.Ontology.Grounding.ModalFacts` in
  `Theorems.lean`. Amend confinement only for this file and this import. Do not
  import its proofs or models. The new library modules have no other consumers.
* No changed Lean declaration from prior cuts. No new axiom, record or class. No
  A0 to A8 record, constitution law, explanation, licensing, other research line,
  physical or theological predicate, or external mathematical library as a premise.
  The empty fields in `table` do no work. Do not infer any conclusion about all
  possible bridges. No route to a necessary ground is claimed.
* Run the pinned Lean build, the full existing workflow and the new audit. Pin the
  tests, quantifiers and principal signatures by Lean wrappers. Print the axioms
  of all new library theorems. Check the new scope guards with violations and
  record the machine review. Report the use of classical reasoning.
* Review corrections to the exposition of #43 separately from all new theorems.
  Preserve its original contract, recording the review by an appended amendment.

## 6. Closure plan

After successful checks and promotion, update MAP, STATUS, the grounding changelog
and this status line. State the validity quantifiers and finite/infinite distinction.
The original licensing and self-citation questions stay open. Revise the short answer
only to the extent the results warrant. Record deviations and review below.

## 7. Additional acceptance test before implementing it

Section 2.4 tests validity by varying the table. A subsequent question is whether
the failure also leaves a trace **inside the original model**. Starting at any given
candidate in a strong countermodel, construct a sequence of candidates and accessible
absences in the unchanged table. Each next candidate is a companion of its predecessor.
Each next world fails to see the preceding world. Repetition is allowed. Prove also
that testing all tables on the single carrier Nat suffices for every nonempty carrier.
No new frame hypotheses. This addition was proposed after the initial frame proofs.

The only permitted change to the historical import boundary of #43 is the one
specified in section 5. Append it explicitly to the old contract.
