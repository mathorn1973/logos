# PERSISTENT-IMPOSSIBILITY-1 DESIGN CONTRACT

Status: **ACCEPTED CUT CONTRACT - ON MAIN**. Sections 0 to 6 frozen before Lean.

Base: `main` at `c285127b92c78c40a0932685bf8652d5b83e8fa3`. The project rules in PROJECT-RULES.md apply.

## 0. Question and provenance

> Does preserving impossibility preserve a necessity if we forget *which*
> outcome was impossible?

The owner asked the question after `absence-bridges-1`. The following statements
are targets. The proof ideas and candidate examples were discussed before the
freeze. There was no prior Lean implementation of this cut. No priority claim.
The distinction between an answer and the information needed to continue is
motivation only. Here continuation may branch. We compare sets of observed
outcomes, with neither probabilities nor multiplicities.

## 1. Definitions and quantifiers

Fix a frame F with access R, a designated world o and an observation map
ρ from worlds to a type Y. Write A for the direct alternatives of o. Write
C(a) for the set of observations of direct successors of a. A question P is a
predicate on Y. I(a,P) means no direct successor of a has an observation
satisfying P. This includes dead ends. An index q in Q names a question P(q).
Two names may ask the same question. No seriality, finiteness, self-access,
transitivity, expressibility restriction on predicates on Y, or nonemptiness
is implicit.

* Persistence at a means I(a,P) implies I(b,P) for every such P and aRb.
* Uniformity for Q means that for **all** families of questions indexed by Q,
  if each member of A has some impossible question, a single question is
  impossible at every member of A. This is a validity test across families.
* Coverage for Q means that every Q-indexed family of observations drawn
  from the union of C(a) over A is contained in some one C(a) with a in A.
  The witnessing alternative may depend on the family.

## 2. Named questions

1. I(a,P) is equivalent to necessity of the negation at a. Persistence is
   equivalent to C(b) being contained in C(a) for every aRb. Test the reverse
   with singleton questions. With identity observation this becomes exactly
   transitivity at a. Global persistence propagates a named impossibility down
   every finite continuation. Do not assume that persistence at the root alone
   controls arbitrarily long paths.
2. If o sees itself and its impossibilities persist to its alternatives,
   uniformity follows for every Q. A witness already exists at o in the premise.
   A common impossible question says that its negation holds two steps out.
   Determine exactly when this gives necessity one step out for all P. The
   test is C(o) contained in the union of C(a) over A. Self-access at o
   suffices. Persistence gives the reverse inclusion.

## 3. Forgetting the name

1. Uniformity for fixed Q is equivalent to coverage for Q, including both
   empty cases. For the substantive direction, select one possible observation
   per question in a counterexample. Conversely, singleton questions suffice
   to refute uniformity when coverage fails.
2. For all nonempty Q (it suffices to quantify in the universe of Y), the exact
   condition is that A be empty or some member of A see every observation in
   that union. Prove sufficiency across universes. Distinguish a common observer
   from a common target inside every group in #45.
3. Stronger size test. For any inhabited index type J, construct a transitive
   frame with all alternatives reflexive and an observation map which passes
   the J test but fails the test indexed by functions J → Bool. Let alternatives
   list J many functions, order them by inclusion of ranges, and observe one
   fixed entry. Use the diagonal complement. In particular even the Nat test
   need not settle unrestricted uniformity. The frame and observation map
   may depend on J. The universal statement does not concern one fixed frame
   resisting every index type.

## 4. Countermodels and independence

* Persistence with failure of uniformity for two questions on two disjoint
  reflexive leaves. The root does not see itself. Also exhibit uniformity
  for all nonempty Q with persistence failing at a reflexive root.
* A reflexive and transitive frame can have persistence and no necessary
  entity. Explicitly show a nonconstant, genuinely impossible outcome and
  an actual contingent entity, without relying only on a dead end.
* Show that a common impossibility need not give a one-step necessity, and
  that persistence for a coarse observation can fail for the refined
  observation recording whether another question is impossible. Use explicit
  finite witnesses. Explain what the original observation forgets.
* Separate the common-observer test and the common-target test of #45 in
  both directions on transitive frames with reflexive alternatives, using
  identity observation. Write the old condition out or compare in the audit.
  No import exception for #45.

## 5. Boundary and interpretation

These are conditional modal results. No premise asserts that impossibilities
of reality persist. A fixed question already supplies its content. Neither
the complement of a proposition nor an index for it is an entity. No creation,
grounding, explanation, licensing, theological or physical hypothesis. No new
axiom, record, class or external package. No appeal to other research lines.
No assertion of the existence of a common impossibility without the stated
premises. Do not confuse two accessible steps with truth at actuality.

## 6. Acceptance

Use the logic layer for theorems. Only a model module may additionally import
the bare grounding language for the entity witness. Add umbrella imports, a
separate audit with signature checks and axiom reports, and workflow guards.
Run Lean 4.30.0, the axiom gate and all workflow shell steps. Exercise guards
with deliberate violations outside the working tree. Record adverse findings,
classical dependencies and any deviations. Leave accepted-cut counts and
promotion text on main unchanged pending a separate promotion decision.

## 7. Follow-up test before its implementation

The three-world example raises a sharper question. What extra information
is necessary and sufficient to keep the original observation and answer
every one-step impossibility question? Test the pair consisting of the
observation and the set of available next observations. Prove exactness
by agreement on all questions, so any reading that preserves those answers
and the old observation must separate every pair it separates.
Test when no refinement is needed, and whether then persistence survives
adding the answers. This is a claim about distinctions, without a choice
of code, bit count or physical memory. This extension was formulated after
the core tests, before its own implementation.

## 8. Logical strength test before its implementation

For the question asking for failure of P, distinguish necessity of the
double negation from necessity of P. Prove the latter under stability at
the accessible worlds. Test whether uniform recovery for all predicates
at a root with even one successor implies double-negation elimination for
arbitrary propositions by taking P constant. This last comparison concerns
the logic of the inference, not a new premise about worlds.

## 9. Outcome, limits and review

The implementation is at `cbff2c28794c7ed7a8822edece8ef512d5ef8051`. The targets
in sections 2 to 4, 7 and 8 hold. No premise has been adopted about reality.

### Named impossibility

`impossible_iff_box_not` follows by unfolding the modal definitions and using
the rules for negation and existence. Keeping a prohibition across a step
is a further condition. By `persists_iff`, no observation available two steps
out may be new relative to the one-step observations. For identity observation
this is precisely transitivity at the source. In the other direction,
`recover_iff` asks that every one-step observation be available in two steps.
`OneStep` shows that even transitivity and seriality do not give this.
`along_path` assumes persistence at every source.

`impossible_failure_iff` gives necessity of double negation. Pointwise stability
on the accessible worlds suffices for the positive conclusion. With any successor,
positive recovery for all predicates is equivalent to double-negation elimination
for propositions (`positive_recovery_iff_dne`). The reverse test uses a constant
predicate. The equivalence uses no axioms. This is an account of the logical
strength of an inference. No independence result about the foundations of Lean
is claimed.

### Losing the name

`uniform_iff_covers` holds with unrestricted questions on the chosen observations.
If no name works everywhere, choose one possible observation for each question.
An alternative seeing them all would lack a prohibition. Conversely a family
without such an observer refutes uniformity with singleton questions.
`all_uniform_iff` takes the entire union of observations as the index type
when it is nonempty. With no alternatives and a nonempty set of names the result
is vacuous. With no names, uniformity holds precisely if there is an alternative.
When the root sees itself and its prohibitions persist, the premise itself gives
a name at the root (`uniform_of_self_of_persists`).

`Split` preserves named impossibilities and fails uniformity. `Refined` has a
common observer for every observation map but fails persistence with identity.
In `Order.Up`, zero sees all numbers but the whole group has no common target.
In `Order.Down`, every nonempty group has a least member seen by all members,
but nobody sees all numbers. Its finite tests hold and its Nat test fails.
The audit identifies the target predicate with the test of #45 by definitional
equality. Both order examples have a root outside the alternatives.

For any inhabited J, `Size.exists_separation` uses worlds listing J many
Boolean functions on J. Every J-indexed list is available as one alternative.
For each list, flipping each function at its own index gives a missing function.
Yet every function appears on a constant list. These are different examples
as J varies. The size result places no lower bound on the tests needed for
a particular finite frame.

### Limits of a reading

`next_view_iff` and `least_view` identify exactly the distinctions needed to retain
the current observation and every one-step impossibility answer. Observations
already agreeing on successor sets need no extra information. In that case
`persists_next_view` gives a sufficient condition for retaining persistence after
refinement. There is no converse claim and no minimality claim for arbitrary
depth. The middle and last states of `Refined` agree in color but disagree on
whether the root color is impossible. The refined test fails.

In `Separate`, exactly one of two candidates exists at every alternative.
Both candidates are contingent and neither is necessary. They coexist only
at a world inaccessible from the actual world. The necessity is of a
proposition about the pair. No extra entity is introduced for that proposition.

### Checks

A separate AI reader reviewed the core through section 7 and the finite and
size models, excluding the order models that reader wrote. The review found
no strengthened premise and emphasized the limits of the one-step claim and
the inaccessible world. Section 8 was added subsequently. No human review
is recorded. The reading of these formal objects remains open.

A fresh worktree at the implementation commit passed the pinned Lean 4.30.0
build (87 jobs, no packages) and all 47 shell steps on aarch64 Linux. The
same 18 warnings occur on the base. The axiom gate checked 3502 declarations.
The dedicated audit pins 14 boundaries and prints all 91 new library theorems.
68 use no axioms, one uses only propext, and 22 use propext, Classical.choice
and Quot.sound. The observer sufficiency proof, the self-access argument and
the exclusive relation in Separate use no axioms. The general coverage test
uses classical reasoning and selection of witnesses. Both new guards passed
on the clean tree and rejected all 14 seeded violations. These are local
results. At the time of these checks the cut had not been submitted.

## 10. Promotion

[PR #47](https://github.com/mathorn1973/logos/pull/47) merged at
`cd5fcfd8c949581973a826abc7aa1de18a5d4dc2` on 2026-12-29. The prospective
wording in sections 0 to 8, including the hold in section 6, records the
pre-implementation plan. The accepted scope is given in section 9.
A further independent AI source review of the submitted head covered
section 8, both orders and the import boundary. It found no blocking issue.
The run links are in history/CHANGELOG.md. No human review is recorded.
