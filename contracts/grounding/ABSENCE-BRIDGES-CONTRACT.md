# ABSENCE-BRIDGES-1 DESIGN CONTRACT

Status: **ACCEPTED CUT CONTRACT - ON MAIN**. Sections 0 to 6 are frozen before the Lean implementation.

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

## 8. Outcome and review

The Lean sources at `8b1e517fa25fc75f3902372ae4b6481550f09794` satisfy sections 2, 3
and 7. These are statements of conditional consequence. No frame test has been
adopted as a premise about reality.

### Exact conclusions

* `weak_iff` and `weak_iff_loops` handle both empty cases. An empty carrier
  makes strong validity false on every frame. The empty family has no member.
* `strong_iff` asks for a target in each family indexed by the given carrier.
  In a model without a necessary candidate, select one accessible absence per
  candidate. If x indexes a target, its companion b must be present at the very
  world selected for b's absence. Conversely, if a family lacks a target, let
  each candidate be absent only where the family puts it. A companion for x
  is then exactly a b whose selected world cannot see the one selected for x
  (`reduced_companion_iff`).
* `all_strong_iff`, `subset_iff_wellFounded`, `subset_iff_no_sequence` and
  `all_strong_iff_nat` give the unrestricted test. Only the complement of
  accessibility **restricted to the alternatives** is tested for well-foundedness.
  This does not use well-founded entity grounding. If A is nonempty it has a
  target itself, but every smaller nonempty group must also have a target
  among its own members.
* `Ascending.finite_strong_valid` holds for every n on `Fin (n+1)`.
  `Ascending.not_strong_valid` refutes the inference to Nat. The countable
  test quantifies over every existence table on Nat. It is not a finite procedure.
* `countermodel_iff_sequences` states the result inside the original model.
  Each next candidate accompanies the preceding one. Its selected world misses
  the preceding world. The steps need not be forward accessibility edges.
  Repetitions are allowed. The converse takes one step **for each start**.
  On the empty domain the right side is vacuous and the two left conjuncts hold.

### What the reduction forgets

The question of validity survives a reduction of counterexamples. Full modal
information does not. In `Ascending.original`, x is absent at x and x+2.
In `Ascending.M` it is absent just at x. World 1 has the same occupants in both.
Originally it sees world 2 where candidate 0 is missing. In the reduced table it
cannot see any absence of 0. Thus 1 can now accompany 0, though it could not do
so before (`same_at_one`, `lost_possibility`, `gained_companion`).
Neither reduction nor the sequence argument licenses an identification between
accessibility and an explanation.

### Review and verification

A separate AI reviewer who wrote none of this cut's Lean read its three modules
against the contract. No human review is recorded. The review led to three
refinements. The proof of preservation now has a local version requiring only
the two selected absences (`keep_companion_at`). A model shows the inclusion
can be strict. The converse of section 7 is stated for every start. These additions
followed review and were checked in Lean. No original target was dropped.
The retrospective review of #43 is in section 12 of its contract. Section 13
records the exact import exception.

On a clean worktree on aarch64 Linux with Lean 4.30.0 and no packages, the build
completed 83 jobs. All 44 shell steps of the workflow passed locally. The 18
existing build warnings were unchanged. The gate checked 3370 declarations.
The audit checks 13 signatures and prints all 68 new library theorems.
38 have no axioms, 2 use only `propext`, 6 use it and `Quot.sound`, and 22
use those two and `Classical.choice`. In particular selecting witnesses and
the countable reduction are classical. Keeping a supplied companion, given
selected absences, is axiom-free. The scope checks rejected all 15 seeded
violations in a disposable copy. These checks do not report a hosted CI result.
