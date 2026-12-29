# NECESSARY-CONTINGENCY-1 DESIGN CONTRACT

Status: **ACCEPTED CUT CONTRACT - ON MAIN**.

Base: `main` at `be250f1`.

Local record for one cut. Project-wide governance is in `PROJECT-RULES.md`.

## 0. Provenance

Read this before treating the contract as a preregistration. It is not one.

The cut came out of a conversation with the owner on 2026-12-29. His remark: the break between
"it might not have been" and "it could not have failed to be" is where something necessary
becomes unavoidable. The question in section 1 is that remark made exact.

A scratch Lean file outside the repository was written before this text (`Zlom.lean` in the
owner's working documents, sha256
`9839f2c2d8f8a9c1b970281548e03ad991a4656a59bccdc9e1e9e7997f9dac2b`). It compiles against `main`
at `be250f1` with Lean 4.30.0, no packages, warnings as errors: 37 theorems, no `sorry`, no
`native_decide`, axioms within `propext`, `Classical.choice` and `Quot.sound`. It checked, under
other names, every target of section 5 except three kinds of statement that were written for
this contract and are predictions: the general lemma that opens 5.2, the non-redundancy
statements of 5.4 and 5.6 in their form quantified over all models, and the statement in 5.4
that reuses `BruteTotality`. The scratch states `W` with the named `ContingencyWitness`; this
contract writes it out (section 4).

So most targets are not predictions. What this contract freezes before anything of the cut
enters the repository is the names, the placement, the weakest hypotheses, the boundary, the
reading and the closure wording. The scratch file is not a source of the cut: the cut is
rewritten in the repository's modules. A reviewer should treat the risk of tailoring after the
fact as real and check sections 6, 7 and 11 against it.

Sources read while drafting: `Logic/Frame.lean`, `Logic/Modal.lean`, `Logic/FrameConditions.lean`,
`Ontology/Grounding/Language.lean`, `FactLanguage.lean`, the definition of `W` in
`TotalityConstitution.lean`, the ontology module of `grounded-modality-1` and an excerpt of its
contract, `Systems/AbsoluteGround/Axioms.lean`, the central theorem in
`Systems/AbsoluteGround/Theorems.lean`, `Models/Grounding/Independence.lean` (`bruteModel`),
`Models/Grounding/TotalityRegress.lean` (`InternalGround`), the `BruteTotality` namespace of
`Models/Grounding/FactSufficientExplanation.lean`, the headers of `InfiniteRegress.lean` and
`CarrierSchema.lean`, the models and audit file of `necessitation-1` for their form, and
`README.md`, `MAP.md`, `STATUS.md`, `PROJECT-RULES.md` and the workflow file.

No novelty. The formal content is principle 5 and an instance of excluded middle. The step from
truths that cannot fail to a being that cannot fail to be is an old argument, and so is the
objection that it assumes what it wants.

## 1. Motivation

`README.md`, answer 1, says "Pure contingency is consistent" and points to `bruteModel` and
`BruteTotality`. Both live on frames where every world sees every world. On such a frame the
statement that the brute entity might not have existed holds at every world, including the world
where nothing exists. So in the two witnesses of pure contingency one fact is necessary. The map
does not say so, and it does not say what a denier of every necessary reality has to hold about
that fact. The stated output of the programme is that map.

One question:

> Is the contingency of a thing itself contingent, and if it is not, does that give a necessary
> reality?

## 2. Claim type

```text
formal definition   PossiblyAbsent, possibleAbsence, possibleFailure, SharedAlternatives,
                    AbsenceFactsInhabited, AbsenceFactsAccompanied
proved theorem      5.1, 5.2, 5.5
countermodel        5.3 (accepted models), 5.4, 5.6 (new models and reuse)
interpretation      sections 7 and 11 only
```

`SharedAlternatives`, `AbsenceFactsInhabited` and `AbsenceFactsAccompanied` are **premises**.
They appear only as hypotheses of this cut's theorems, are never asserted globally and are never
added to an accepted record.

## 3. Language

Inherited: `Frame`, `Formula`, `box`, `diamond`, `mNot`, `ContingentAt`, `Euclidean`, `Model`,
`Actual`, `Necessary`, `Contingent`, `Derived`, `ActualGrounds`, `FactModel`, `ActualFact`,
`NecessaryFact`, `FoundationAxioms`, `NecessaryExistenceAxioms`, and, in one model statement
only, `LocalFactSufficientExplanation`.

New definitions:

```text
PossiblyAbsent M x : Formula M.frame :=
    diamond M.frame (fun w => not (M.existsAt w x))

possibleAbsence M : FactModel M
    Fact := M.Entity
    holdsAt w x := PossiblyAbsent M x w
    groundsFact := empty

possibleFailure F : FactModel M                      (for a fact carrier F over M)
    Fact := F.Fact
    holdsAt w p := diamond M.frame (fun t => not (F.holdsAt t p)) w
    groundsFact := empty

SharedAlternatives M :=
    forall a b, M.frame.access M.actual a -> M.frame.access M.actual b -> M.frame.access a b

AbsenceFactsInhabited M :=
    box M.frame (fun w => forall x, PossiblyAbsent M x w -> exists b, M.existsAt w b) M.actual

AbsenceFactsAccompanied M :=
    forall x, exists b,
      box M.frame (fun w => PossiblyAbsent M x w -> M.existsAt w b) M.actual
```

Four deliberate choices.

**Facts by definition.** `possibleAbsence` and `possibleFailure` have their `holdsAt` fixed by the
frame. Nothing about them is free data. Their `groundsFact` is empty and the cut says nothing
about what grounds or explains them.

**Weakest frame condition.** `SharedAlternatives` is the frame condition of principle 5 at the
actual world only: every alternative of the actual world sees every alternative of the actual
world. `Euclidean M.frame` implies it. The theorems are stated with the weaker one.

**No primitive of bearing.** The two bridge predicates say only that something exists where a
fact holds. That an entity bears, grounds or makes true a modal fact is a reading of them. It is
not in the definition, and the names are chosen to describe the formal content only.

**Confined to alternatives.** Both bridge predicates quantify over worlds accessible from the
actual world. No premise about inaccessible worlds enters.

Placement:

```text
Logos/Logic/ModalStatus.lean                        5.1, logic layer, imports FrameConditions only
Logos/Ontology/Grounding/ModalFacts.lean            the definitions above
Logos/Systems/NecessaryContingency/Theorems.lean    5.1 read for existence, 5.2, 5.5
Logos/Models/Grounding/NecessaryContingency.lean    5.3, 5.4, 5.6
Logos/NecessaryContingencyAudit.lean                axioms and boundary pins
```

## 4. Assumptions

The three premises of section 2, as hypotheses only. No new `structure`, `class` or `axiom`.

Two bare hypotheses occur in 5.2, written out with the types they have on `main`:
`exists x, Actual M x` (the field of A0) and `exists x, Actual M x /\ not (Necessary M x)` (the
body of `W`). `ContingencyWitness` is not imported, so the cut does not touch the module that
holds the constitution law.

A0, A1, A2, A4 and A5 as records occur in models and in non-redundancy statements only.

## 5. Targets

### 5.1 Without any premise: the break stays or it moves

```text
(logic layer; any frame F, any formula phi, any world a)
    box F (diamond F (mNot F phi)) a  \/  diamond F (box F phi) a

(read for existence)
    NecessaryFact (possibleAbsence M) x
      \/  diamond M.frame (box M.frame (fun w => M.existsAt w x)) M.actual
```

Classical, no premise. It is excluded middle with the duality of `box` and `diamond`, and it
carries little. It is listed because it fixes the only alternative to 5.2: if the possible
absence of a thing is not a necessary fact, then at some alternative the thing could not have
failed to exist.

### 5.2 Under shared alternatives the contingency of a thing is necessary

```text
Euclidean M.frame -> SharedAlternatives M

(any formula phi)
SharedAlternatives M -> diamond M.frame phi M.actual ->
    box M.frame (diamond M.frame phi) M.actual

SharedAlternatives M -> PossiblyAbsent M x M.actual -> NecessaryFact (possibleAbsence M) x

SharedAlternatives M -> Contingent M x ->
    box M.frame (ContingentAt M.frame (fun w => M.existsAt w x)) M.actual

SharedAlternatives M -> diamond M.frame (fun t => not (F.holdsAt t p)) M.actual ->
    NecessaryFact (possibleFailure F) p
```

Predicted axiom-free. The last three are instances of the second.

```text
SharedAlternatives M -> (exists x, Actual M x /\ not (Necessary M x)) ->
    exists x, Actual M x /\ NecessaryFact (possibleAbsence M) x

SharedAlternatives M -> (exists x, Actual M x) ->
    (exists x, Actual M x /\ Necessary M x)
      \/  (exists x, Actual M x /\ ActualFact (possibleAbsence M) x
                                /\ NecessaryFact (possibleAbsence M) x)
```

Classical, for the step from "not necessary" to "possibly absent".

All of these are the accepted `valid_5` read at the actual world. Nothing more.

### 5.3 The accepted brute models carry a necessary fact

```text
bruteModel             SharedAlternatives holds; no entity is necessary;
                       ActualFact and NecessaryFact (possibleAbsence BM) brute

IM, IFM, IR            (the entity model, fact model and regress record on which BruteTotality
                       is built) SharedAlternatives holds; no actual entity is necessary; the
                       totality fact is not necessary; for every actual entity x,
                       NecessaryFact (possibleAbsence IM) x; and
                       NecessaryFact (possibleFailure IFM) IR.totality
```

The accepted models are imported and not changed. If import confinement forbids using one,
rebuild its shape and say so.

### 5.4 Shared alternatives is needed, and it is not a sufficient-reason principle

New models:

```text
Fork            three worlds: here (actual), kept, lost. here sees all three; kept and lost see
                only themselves. Reflexive and transitive, not Euclidean; SharedAlternatives
                fails. One entity, at here and kept. A0, A1, A2 hold. The entity is contingent,
                its possible absence is not a necessary fact, and at one alternative it cannot
                fail to exist.

ForkGrounded    the same frame; a second entity exists at every world and grounds the first
                wherever the first exists. NecessaryExistenceAxioms holds (A0, A1, A2, A4, A5).
                SharedAlternatives fails, and the possible absence of the contingent entity is
                not a necessary fact.
```

Non-redundancy, quantified over all models in `Type`:

```text
not (forall M, forall x, Contingent M x ->
       box M.frame (ContingentAt M.frame (fun w => M.existsAt w x)) M.actual)        Fork

not (forall M, NecessaryExistenceAxioms M -> SharedAlternatives M)                    ForkGrounded

not (forall M, SharedAlternatives M ->
       forall x, Actual M x -> Contingent M x -> Derived M x)                        bruteModel
```

Reuse on the totality side, as a statement about the accepted model and not over all models:
`IM` has `SharedAlternatives` and `BruteTotality` fails local sufficient explanation there.

```text
SharedAlternatives and the          independent in both directions: bruteModel, ForkGrounded
foundation package

SharedAlternatives and local        one direction only: BruteTotality. A model with local
sufficient explanation              sufficient explanation and without SharedAlternatives is
                                    NOT attempted in this cut and is listed as open.
```

### 5.5 From a necessary fact to something that exists: two bridges, and what each is

```text
AbsenceFactsAccompanied M -> AbsenceFactsInhabited M

SharedAlternatives M -> (exists x, PossiblyAbsent M x M.actual) ->
    (AbsenceFactsInhabited M
       <->  box M.frame (fun w => exists b, M.existsAt w b) M.actual)

SharedAlternatives M -> (exists x, PossiblyAbsent M x M.actual) ->
    (AbsenceFactsAccompanied M  <->  exists a, Necessary M a)
```

Predicted axiom-free.

What they record. Under shared alternatives each bridge premise is equivalent to the conclusion
one would want from it. The weak one is "no alternative is empty". The strong one is "some
entity is necessary". Neither is a route to necessity. Each is the destination stated as a
premise. This is a dead end of the kind kept in `MAP.md` section 7, and it is the main negative
result of the cut.

### 5.6 Models for the bridges

```text
bruteModel      fails AbsenceFactsInhabited. Its alternative `absent` has no entity, and the
                possible absence of the brute entity holds there.

Relay           two worlds that see each other; two entities, each at its own world. A0, A1, A2
                and A5 hold. SharedAlternatives and AbsenceFactsInhabited hold.
                AbsenceFactsAccompanied fails, and no entity is necessary.

Beside          two worlds that see each other; one entity at both, one at the actual world
                only; no grounding. SharedAlternatives and AbsenceFactsAccompanied hold; an
                actual entity is necessary; nothing grounds anything; A4 fails.
```

Non-redundancy, quantified over all models in `Type`:

```text
not (forall M, SharedAlternatives M -> AbsenceFactsInhabited M)                       bruteModel

not (forall M, SharedAlternatives M -> AbsenceFactsInhabited M ->
       AbsenceFactsAccompanied M)                                                    Relay

not (forall M, SharedAlternatives M -> AbsenceFactsAccompanied M ->
       forall x, Actual M x -> Contingent M x -> Derived M x)                        Beside
```

`Relay` separates the two bridges. `Beside` shows that the strong bridge excludes no brute
entity, and that the necessary entity it yields need not ground or explain anything.

## 6. What each outcome would mean, stated in advance

Because the scratch exists, the outcomes are mostly about the repository implementation.

```text
all targets hold as stated     README answer 1 gains a qualification (section 11). MAP gains the
                               frame condition as a commitment of a side axis, the two bridges
                               as a recorded dead end, and two open questions. No position of
                               MAP section 1 is removed. No entry of the premise register is
                               discharged.

a target needs a stronger      recorded by addendum; in particular if 5.2 needs global
hypothesis than stated         Euclidean, or 5.5 needs every world to see every world

an axiom-free prediction       recorded; no change to the target
fails

Fork or ForkGrounded cannot    SharedAlternatives is redundant or the independence claim is
be built                       false; reported as a result, not absorbed

Relay or Beside cannot be      the two bridges collapse into one, or the strong bridge entails
built                          A4; reported, and section 7 is corrected

a reviewer exhibits a bridge   the dead end of 5.5 is narrower than stated; recorded, and the
predicate strictly between     closure wording of section 11 is weakened accordingly
no premise and its own
conclusion
```

## 7. What this does not establish

Nothing about an absolute, a God, or any theological notion.

Not that a necessary reality exists. Under shared alternatives a *fact* is necessary. A fact
carrier in this language is a family of world-indexed propositions, here one fixed by the frame.
Whether a fact that cannot fail is anything that exists is not a formal question in this
language. The cut does not answer it, and 5.5 shows that the premises which would answer it are
the answer.

Not that real possibility has shared alternatives. Principle 5 is a contested commitment about
what "might" means. It fails for a possibility that depends on where one stands (`Fork`).

Not that pure contingency of entities is inconsistent. 5.3 leaves `bruteModel` and
`BruteTotality` exactly as consistent as before. It adds what else is true in them.

Not that a brute fact or a brute modality is a contradiction.

Not a third route to necessity beside A4 and local sufficient explanation.

Nothing about A4, local sufficient explanation, adequacy, `W`, or which position of `MAP.md`
section 1 is correct.

Nothing that makes the necessary entity of the strong bridge a ground or an explanation of
anything (`Beside`). The necessary-reality position of `MAP.md` section 1 asks for that.

Relation to `grounded-modality-1`. That cut asks whether each possible failure has a licensing
condition, with conditions as a separate carrier. This cut uses no conditions. Under shared
alternatives the modal facts are necessary whether or not they are licensed. No theorem here
connects the two cuts, and none is claimed.

Proximity. The strong bridge is equivalent to its conclusion by theorem, not by suspicion. The
countermodels `Relay` and `Beside` show that it is not redundant relative to other premises.
They do not make it a discovery.

## 8. Boundary

```text
NO A0-A5 record as a premise of a positive   they occur in models and in non-redundancy
result                                       statements only
NO A3 / A6-A8 anywhere in the cut            NO explainsFact, NO constitution law,
                                             NO ContingencyWitness token
NO ModalVariationModel, NO conditions        NO fact grounding (groundsFact is empty in both
                                             new carriers)
NO primitive "bears", "makes true" or        NO God predicate, NO theological or physical
"grounds the fact"                           predicate
NO TWIST-J, NO mathlib                       NO new structure, class or axiom
NO global assertion of SharedAlternatives, AbsenceFactsInhabited or AbsenceFactsAccompanied
NO change to any existing theorem signature, model or module, except the root import list
NO claim that a necessary fact is a necessary reality
NO claim that either bridge is an independent route
```

`LocalFactSufficientExplanation` occurs once, in the model statement that reuses
`BruteTotality` (5.4), and in no theorem about arbitrary models.

Structural requirement: the new modules are leaves, except that the root `Logos.lean` imports
them so that the axiom gate covers them.

## 9. Acceptance tests

```text
T1   lake build succeeds from the pinned toolchain
T2   no sorry, sorryAx or native_decide in the new files
T3   #print axioms on every result; the results stated as axiom-free are checked
     individually and recorded
T4   the theorems of 5.2 take SharedAlternatives, not Euclidean
T5   the bridge predicates mention only existsAt, PossiblyAbsent and box; the audit
     pins their unfolding
T6   every model of 5.4 and 5.6 is exhibited with each premise proved and the failing
     premise refuted explicitly
T7   each non-redundancy statement of 5.4 and 5.6 quantifies over all models in Type
T8   Fork and ForkGrounded are reflexive at the actual world and have two further
     alternatives; ForkGrounded's NecessaryExistenceAxioms is the accepted record
T9   the theorems of 5.3 are stated about the accepted models themselves, or the
     rebuild is declared
T10  static guards: no structure, class or axiom declaration in the new files; no A3 or
     A6-A8 token; no explainsFact, ModalVariationModel, ContingencyWitness or
     constitution-law token
T11  no module outside the cut imports it, except the audit file and the root
T12  no existing theorem signature changes
T13  the audit file and the guards are wired into CI in the same PR
T14  the closure wording of section 11 is settled with the owner before merge
```

## 10. Outcome

Added after implementation. Sections 0 to 9 and 11 are unchanged since the contract commit.

```text
5.1   holds; classical, no premise; the statement for existence is an instance of the
      logic-layer lemma
5.2   holds; the first five statements axiom-free, the last two classical; the three
      instances are proved from the general lemma; one helper is added,
      possiblyAbsent_of_not_necessary (classical, no premise)
5.3   holds; the statements about bruteModel are axiom-free, those about IM, IFM and IR
      use propext only; for IM the possible absence of every entity is a necessary fact
5.4   Fork and ForkGrounded exhibited; the three non-redundancy statements hold over all
      models in Type; the statement that reuses BruteTotality holds
5.5   holds; all three statements axiom-free
5.6   Relay and Beside exhibited; the three non-redundancy statements hold over all
      models in Type
T1-T13  pass; Logos/NecessaryContingencyAudit.lean prints the axioms of all 88 theorems
      of the cut (51 axiom-free, 30 propext only, 7 classical); the only changes to
      pre-existing files are four import lines in Logos.lean and the new steps of the
      workflow
T14   see section 11: the owner asked for the cut to be taken through merge in the
      same session and did not ask for a change of wording
```

By section 6 that is the first row. The predictions named in section 0 held.

**No independent review was done.** Earlier cuts record a review by someone who had not written
the implementation. Here the author of the implementation reviewed it, before any Lean of the
cut was pushed. That is a weaker check, and the cut should be read with that in mind. The
review found the following. Each is recorded here rather than absorbed.

**1. Section 11 says more than 5.5 shows.** The proposed sentence for `README.md` ends "the
premises that would turn one into the other are equivalent to that conclusion". Read plainly
that is a claim about every premise that could bridge a necessary fact and a necessary entity.
5.5 is about the two predicates of this cut and nothing else. At closure the sentence names
them. Section 6, last row, already said the wording would be weakened if the dead end turned
out narrower than stated; this is the same correction made before anyone had to exhibit a
counterexample.

**2. "Weakest frame condition" was an adjective.** Section 3 calls `SharedAlternatives` the
weakest frame condition and gives only the implication from `Euclidean`. Two results were
added. `sharedAlternatives_iff_principle5_at_actual`: the condition holds exactly when
principle 5 holds at the actual world for every formula, so nothing weaker gives 5.2 in that
generality. Its direction from the principle to the frame condition instantiates the principle
at a formula that names a world, which `Formula` allows; a reader who admits only formulas
that name no world is not given that direction. `SharedNotEuclidean`, with
`sharedAlternatives_does_not_give_euclidean`: the condition is strictly weaker than
Euclideanness, on a model whose entity is contingent.

**3. A weaker hypothesis suffices in 5.5.** The forward directions do not need a possibly
absent entity. They need only that an entity exists
(`no_empty_alternative_of_inhabited_of_nonempty`, `exists_necessary_of_accompanied_of_nonempty`;
classical). The converse directions need no premise at all
(`absenceFactsInhabited_of_no_empty_alternative`, `absenceFactsAccompanied_of_exists_necessary`).
The equivalences of 5.5 stand as stated; these four take them apart.

**4. The hypotheses of 5.5 had no models.** Added after review, each with non-redundancy
statements over all models in `Type`. `DeadEnd`: without shared alternatives both bridges hold
while an alternative is empty and no entity is necessary
(`sharedAlternatives_needed_for_weak_bridge`, `sharedAlternatives_needed_for_strong_bridge`).
`Nobody`: with shared alternatives and no entity at all both bridges hold vacuously and both
conclusions fail (`entity_needed_for_weak_bridge`, `entity_needed_for_strong_bridge`).

**5. What 5.2 and 5.3 are.** 5.2 is a property of the frame condition. Under shared
alternatives every possibility statement is necessary, whatever it is about. So 5.3 says
nothing about the two accepted models beyond their frames, and nothing that their authors could
not have read off. What the cut adds for the programme is the placement: answer 1 of
`README.md` stated the consistency of pure contingency without this qualification.

**6. Facts about what is not there.** A fact of `possibleAbsence` holds of an entity also at
worlds where that entity does not exist; in `bruteModel` it holds at a world with no entity at
all. In this language a fact is a world-indexed proposition and nothing requires its subject to
exist where it holds. The weak bridge is exactly the requirement that such a world have some
entity, and by 5.5 that is all it is.

**7. Vacuity, recorded.** Nothing is grounded in `Fork`, `Relay`, `Beside`,
`SharedNotEuclidean`, `DeadEnd` and `Nobody`, so A1 and A2 hold there vacuously wherever they
are stated. `ForkGrounded` is the one new model with grounding, and its package is not
vacuous: the root is necessary and the thing is contingent and derived. In `DeadEnd` the second
world accesses nothing, itself included, and both bridges hold there because nothing is
possible from it. In `Nobody` both bridges hold because there is no entity. Every model of the
cut that has shared alternatives, except `SharedNotEuclidean`, is on a frame where every world
sees every world.

**8. Names.** The namespaces `AcceptedBrute` and `AcceptedBruteTotality` hold statements about
accepted models and declare no model. `AcceptedBrute` is about `Independence.bruteModel`.
`AcceptedBruteTotality` is about `TotalityRegress.InternalGround.IM`, `IFM` and `IR`, and its
one statement about local sufficient explanation uses
`FactSufficientExplanation.BruteTotality`; a namespace with the same last name exists in
`Logos.Models.Grounding.ContingentAbsolute`.

**9. One direction stays open.** As 5.4 says, a model with local sufficient explanation and
without shared alternatives was not attempted. The independence of the frame condition from
the totality-side principle is recorded in one direction only.

## 11. Closure wording, proposed

The owner was pointed to this section on 2026-12-29, before the contract was frozen, and
directed the cut to proceed through merge without asking for a change. The wording below is
therefore applied at closure as written. It stays his to change.

`README.md`, answer 1. Now: "Logic alone does not force a necessary reality. Pure contingency is
consistent." Proposed:

> 1. **Logic alone does not force a necessary reality.** No entity need be necessary. There are
>    models with an actual, ungrounded entity that need not exist (`bruteModel`), and models in
>    which nothing actual is necessary and the totality of contingent things is an actual fact
>    that is neither necessary nor explained (`BruteTotality`). This is contingency of entities
>    and of the totality fact, not of everything. Where every alternative sees every
>    alternative, the fact that a thing might not have existed cannot itself fail, and both
>    models carry such a fact (`necessary-contingency-1`). A necessary fact is not a necessary
>    entity: the premises that would turn one into the other are equivalent to that conclusion.

`MAP.md`:

```text
section 1   one paragraph after "All four are consistent in the formal language": what the
            consistency of the two brute positions covers and what it does not

section 6   one row
            shared alternatives   commitment of a side   necessary-contingency-1   contingent
                                  axis                                             contingency
                                                                                   (does not
                                                                                   close the fork)

section 7   one entry
            necessary-contingency-1   under shared alternatives the contingency of a thing is a
                                      necessary fact; a premise that puts an entity wherever
                                      that fact holds is equivalent to "no alternative is
                                      empty", and with one entity for all alternatives to
                                      "something is necessary"; not a route

section 9   two open questions: whether real possibility has shared alternatives; whether a
            fact that cannot fail requires anything that exists
```

`STATUS.md`: the accepted-cuts table, the frame condition in the register as a commitment
confined to this cut, the second open question above, and the cut's CI guards.

A note for the register entry "No brute modality". Under shared alternatives modal facts are
necessary on their own. Requiring an existent wherever such a fact holds is equivalent to its
conclusion. The open question about that premise narrows to the second question above.

## 12. Independent review after closure

Review of `a9a27e80c159c7c344e9df0661d1d35d1526b29e` after PRs #43 and #44. Two AI reviewers
independent of the implementation checked the Lean statements and proofs, the model definitions
and the reading in the documents. This was a machine review. It included no human review.
The review compared the axiom reports for all 88 theorems in the
[CI run](https://github.com/mathorn1973/logos/actions/runs/52422786049/job/162162644145)
with section 10. The counts agree. The reviewers found no error in the proofs. Sections 0
through 11 retain their original wording, including the state of review at promotion.

1. **The two bridges have different conclusions.** Section 5.5 assumes shared alternatives
   and some possibly absent entity. For both forward implications the classical proofs in
   section 10, finding 3, need only shared alternatives and `Nonempty M.Entity`. Both converses
   need no assumptions. `Nobody` refutes both forward implications if the domain can be empty.
   A nonempty domain does not require anything to exist at the actual world. The weak bridge
   gives an inhabitant at each alternative. Only the strong one gives the same witness at every
   alternative. Actual existence of that witness follows if the actual world accesses itself.
   The two equivalences concern just the predicates of section 3. They impose no restriction on
   what other requirements can be expressed.

2. **The frame preserves a possibility.** The premise `diamond M.frame phi M.actual` in
   section 5.2 matters. A possibility of the actual world persists at every alternative.
   Alternatives may have additional possibilities. For example, let the successors of `a`, `b`
   and `c` be `{a,b}`, `{a,b,c}` and `{c}` respectively. With `a` actual, shared alternatives
   hold even though `b` also sees `c`. This illustrates the definition. The modal facts in
   section 3 depend on the underlying existence or fact valuation as well as accessibility.
   In `SharedNotEuclidean`, only `outside` accesses `outside`. The comments on the fact carriers
   and this model have been corrected.

3. **The witnesses do not exhaust the positions.** The two specific models in section 5.3
   lack a necessary entity. In `Beside` a necessary entity coexists with a contingent ungrounded
   one. In `TotalityConstitution.Witnessed.ContingentAbsolute` the root is necessary and the
   totality fact is contingent and unexplained. These are readings of the model definitions
   and results `root_necessary` and `third_disjunct`.

4. **Licensing remains a separate question.** The final proposal of section 11 to narrow the
   question about brute modality does not follow. `NoBruteModalVariationAt V p` requires a
   condition available at the actual world for each accessible failure of `p`. Persistence of
   the possibility of failure requires no such condition in section 5.2. The register keeps
   both questions open.

The corrections affect documentation and comments only. No assumption, definition, theorem
signature or proof of this cut has changed.

## 13. Import amendment for absence-bridges-1

The historical leaf rule in section 8 and test T11 in section 9 have one new
exception. Only `Logos/Systems/AbsenceBridges/Theorems.lean` may additionally import
`Logos.Ontology.Grounding.ModalFacts`. It reuses the two definitions under a change
of existence table. The new proof does not import this cut's logic lemma, theorem
module or models. CI checks the exception by exact file and import text.
The restrictions on the original modules and their premises remain in force.
