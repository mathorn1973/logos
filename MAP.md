# MAP

The logical map of LOGOS: the positions on the question, the two routes to a necessary reality,
the premises that decide between them, and the countermodels that keep those premises apart.

Every claim is relative to the definitions and premises stated in the repository. Names in
backticks are Lean identifiers or model namespaces on `main`, cut names, or file names; `W`
abbreviates `ContingencyWitness`. A result marked *propositional* follows from the definitions by
propositional logic alone, uses no axiom and no premise of its route, and carries no information
beyond the definitions; it is listed because it fixes what a premise means, not because it
discovers anything. A statement marked *reading* is an interpretation of several results
together, not a theorem.

## 1. The question and the positions

> If anything exists at all, must there be, at the deepest level, some necessary reality, or
> could everything in the end be contingent?

Four positions answer it. All four are consistent in the formal language.

```text
position            claim                                            model on main
------------------  -----------------------------------------------  ------------------------------
necessary reality   something actual exists necessarily and is the   freeCreationModel,
                    ground or the explanation of the rest            Witnessed.NecessaryExplainer
brute entity        an actual, ungrounded entity that need not       bruteModel
                    exist
brute totality      the totality of contingent things is actual,     BruteTotality,
                    not necessary and unexplained                    Witnessed.ContingentAbsolute
necessitarianism    every actual entity is necessary (the denial     Necessitarian
                    of W)
```

The programme's question presupposes `W` (`ContingencyWitness`): something actual is not
necessary. Necessitarianism denies `W`. It is not refuted here. It grants every conclusion of
the form "something is necessary" for free, and so empties the question rather than answering it.

Nothing in the formal layer rules out a brute entity or a brute totality. Each is excluded by one
principle of sufficient reason, and by nothing weaker that has been found.

What that consistency covers. In the particular models `bruteModel` and `BruteTotality` no
entity is necessary. Neither brute position entails this. In `Beside` a necessary entity
coexists with an ungrounded contingent one. In `Witnessed.ContingentAbsolute` the root is
necessary and the totality fact is contingent and unexplained.

`necessary-contingency-1` defines two new fact carriers. `possibleAbsence` says of each entity
that it is absent at some accessible world. `possibleFailure` says of each fact of a given
carrier that it fails at some accessible world. Their truth values follow from accessibility
and the original existence or fact valuation. `SharedAlternatives` says that each alternative of
the actual world accesses all of the actual world's alternatives. It may also access other
worlds. The condition is exactly principle 5 at the actual world for arbitrary world predicates
(`sharedAlternatives_iff_principle5_at_actual`). It is strictly weaker than a Euclidean frame
(`SharedNotEuclidean`) and is a hypothesis only.

```text
no premise            the possible absence of a thing is a necessary fact, or the thing is
                      possibly necessary (possibleAbsence_necessary_or_possibly_necessary;
                      classical, and little more than excluded middle)
shared alternatives   whatever is possible at the actual world remains possible at every
                      alternative (possible_necessarily_possible_of_sharedAlternatives).
                      If an entity is contingent, it is contingent at every alternative.
                      If a fact can fail, its possible failure is a necessary fact
                      (contingency_necessary_of_sharedAlternatives,
                      possibleFailure_necessary_of_sharedAlternatives)
bruteModel            shared alternatives; no entity is necessary; the possible absence of the
                      brute entity is a necessary fact
                      (AcceptedBrute.possibleAbsence_necessary)
BruteTotality         shared alternatives; no actual entity is necessary and the totality fact
                      is not; the possible failure of the totality fact is a necessary fact
                      (AcceptedBruteTotality.possibleFailure_totality_necessary)
Fork                  no shared alternatives; a thing is contingent and its contingency is not
                      necessary (sharedAlternatives_needed)
ForkGrounded          A0, A1, A2, A4 and A5 hold without shared alternatives
                      (foundation_package_does_not_give_sharedAlternatives); bruteModel has
                      shared alternatives without A4 (sharedAlternatives_does_not_give_A4)
```

The frame condition preserves any possibility once established. In `bruteModel` and
`BruteTotality` the valuations supply a witness to possible absence. The resulting necessary
fact does not by itself give the necessary ground or explainer of the first position. Section 7
records the two additional requirements tested. Section 6 lists the frame condition as a
commitment about possibility. Whether local sufficient explanation can hold without it has
not been attempted.

Under `W` the necessary-reality position has a further cost. With A1, A2, A4 and A5, some link out
of necessary grounds fails to necessitate its target; on the totality route the explanation of
the totality fact fails to necessitate it, provided the constitution law holds. Section 5 has the
theorems and the countermodel that shows the law is needed.

## 2. Foundation route: entities

Premises (`Logos/Systems/AbsoluteGround/Axioms.lean`):

```text
A0  something is actual
A1  grounding relates entities that exist at the world in question
A2  actual grounding is well founded
A4  an actual contingent entity is derived (has a ground)
A5  the actual world accesses itself
```

`NecessaryExistenceAxioms` is exactly A0, A1, A2, A4, A5.

```text
exists_necessary_ungrounded
    NecessaryExistenceAxioms M -> exists a, Ungrounded M a and Necessary M a
```

How it works: A0 to A2 give an actual ungrounded entity (`exists_ungrounded`). A4 says an
ungrounded actual entity is not contingent, and A5 turns "not contingent" into "necessary"
(`ungrounded_is_necessary`). The conclusion is A4 applied to the witness A2 supplies. Under A5,
A4 is equivalent to A4' (`NonNecessaryIsDerived`): what actually exists but need not exist is
derived (`nonNecessary_is_derived`, `contingent_is_derived_of_nonNecessary`).

Extensions, not premises of the theorem above:

```text
A3      any two actual entities have a common actual ground ancestor; gives uniqueness
        and universal ancestry (exists_unique_ungrounded, ungrounded_ancestor_all)
A6-A8   created order and essential aseity; used only by the theorems about
        AbsoluteGround (exists_unique_absoluteGround needs A0 to A6), never by a
        theorem the answer rests on
```

Countermodels (`Logos/Models/Grounding/`):

```text
cycleModel          A2 fails through a grounding cycle
regressModel        A2 fails through an acyclic bottomless order; A0, A1, A3, A4, A5 hold
  (InfiniteRegress) and nothing is ungrounded (regress_no_ungrounded)
bruteModel          A4 fails: an actual, ungrounded, non-necessary entity
twoRootModel        A3 fails: two distinct necessary roots, on a degenerate frame (below)
createdRootModel    A6 fails
accidentalModel     A8 fails
freeCreationModel   A0 to A7 hold and a created entity is contingent, so the premises do
                    not make everything actual necessary
```

A caveat about frames. On a frame where the actual world accesses only itself, `Necessary`
coincides with `Actual`, A4 is vacuous, and the theorem says only what `exists_ungrounded` says
(`necessary_iff_actual_of_singleSuccessor`,
`exists_necessary_ungrounded_iff_exists_ungrounded_of_singleSuccessor`). `twoRootModel` lives on
such a frame (`twoRoot_singleSuccessor`). The premises do not force that frame
(`freeCreationModel`), and `W` excludes it (`not_singleSuccessor_of_contingencyWitness`).

## 3. Totality route: the fact that all contingent things exist

This route does not assume A2. Its language adds a separate fact carrier, a designated totality
fact over a represented regress (`RegressTotality`), and a primitive explanation relation
between entities and facts (`explainsFact`).

The core (`TotalityExplanationCore`, in `Logos/Systems/FactSufficientExplanation/Axioms.lean`):

```text
ES  a source that explains the totality fact is actual
LA  an explanation of the totality fact adequately explains every actual member;
    adequacy (AdequateExplainsEntity) forbids a non-necessary entity from counting
    as its own explanation
C   every actual non-necessary entity is a member of the represented totality
```

The engine, stated for any carrier (`ScopeClosureAxioms`) and instantiated by the core
(`TotalityExplanationCore.toScopeClosureAxioms`):

```text
closure_explainer_is_necessary
    a contingent explainer would be a member (C), would then have to explain itself
    adequately (LA), and adequacy forbids exactly that
```

The fork, from excluded middle plus the engine:

```text
totality_necessary_or_necessary_explainer_or_contingent_absolute
    NecessaryFact(totality)
    or  an actual necessary source explains the totality fact
    or  the totality fact is a contingent explanatory absolute:
        actual, not necessary, unexplained
```

The principle that decides the fork is local sufficient explanation
(`LocalFactSufficientExplanation`): if the totality fact is not necessary, something explains it.
Rejecting it at an actual fact is the same as accepting that fact as a contingent explanatory
absolute (`not_localFactSufficientExplanation_iff_contingentAbsolute`, *propositional*). So the
principle cannot be defended by pointing at the third disjunct; the two are one commitment.
With it, the third disjunct goes
(`local_totality_sufficient_explanation_forces_necessary_reality`).

The constitution law (`ConstitutedTotality`, a commitment confined to `totality-constitution-1`)
says what the totality fact is: it obtains at a world exactly when every member exists there,
with membership fixed across worlds. Under the law and C, the first disjunct is exactly the
denial of `W` (`necessaryFact_iff_not_contingencyWitness`). With `W` the fork has two branches,
a necessary explanatory source or a contingent explanatory absolute
(`necessary_explainer_or_contingent_absolute`), and local sufficient explanation picks the first
(`necessary_explainer_of_localEF4`).

Countermodels:

```text
Necessitarian                  law, core, not W       first disjunct
BareWitness                    W, core, no law        first disjunct still holds: the law is
                                                      load-bearing
Witnessed.NecessaryExplainer   law, core, W           middle disjunct; local principle holds
Witnessed.ContingentAbsolute   law, core, W           third disjunct; local principle fails
BruteTotality                  core                   third disjunct, and no entity is necessary
CompletenessExempt,            one-item carriers      C, scope and adequacy are each
ScopeExempt, AdequacyExempt                           separately load-bearing for the engine
SelfExplanation.               adequacy dropped       a wholly contingent world closed by
  ContingentSelfCitation                              circular self-citation
```

What the route does not give: the necessary explanatory source need not be ungrounded.
`GroundedExplainer` satisfies the core with a necessary source that is itself grounded
(`core_fixes_necessity_not_grounding`), while `UngroundedExplainer` has an ungrounded one.
The core fixes the modal status of the explainer, not its position in the grounding order. So
the totality route alone never concludes that anything is ungrounded; that conclusion comes only
from the foundation route.

## 4. How the two routes relate

- **Their presuppositions split the ground structurally.** Actual grounding is either well
  founded or carries a bare regress record (`wellFounded_or_regressTotality`), and a regress
  record refutes A2 (`regressTotality_refutes_wellFoundedness`,
  `regressTotality_refutes_necessaryExistenceAxioms`), so a theorem stated over both packages is
  vacuous (`seam_bridge_is_vacuous`). The full premise packages are not exhaustive: both can
  fail together. In `bruteModel` grounding is well founded, so no regress record exists, and A4
  fails, so the foundation package fails too. "One route applies whenever the other does not"
  is neither proved nor true in general.
- **Their principles are independent** (`a4-fact-independence-1`, under a shared hypothesis
  schema). `FactBruteEntityRegular` satisfies A4 and A4' while local sufficient explanation fails;
  `EntityBruteFactRegular` satisfies local sufficient explanation while A4 and A4' fail. These
  are two non-entailments and nothing more. What follows for arguments is a *reading*: an
  argument whose conclusion is A4 does not thereby reach local sufficient explanation, and
  conversely, so a result that only rules out brute entities leaves the brute-totality position
  standing.
- **The bare regress record is weak.** It is an infinite descending chain plus a label; its fact
  layer and membership predicate are largely free data (`bare_totality_necessary`). Every
  substantive claim of the totality route comes from the premises stated over the record, not
  from the record.

## 5. The link from source to target

Both routes end in a necessary source of something contingent, and neither `directGrounds` nor
`explainsFact` carries a modal law of its own. `necessitation-1` asks what happens when the link
must necessitate: wherever the source exists, its target exists or obtains too. The premises are
`GroundingNecessitates` (for the plurality of actual immediate grounds of each derived entity)
and `ExplanationNecessitates` (for the explanatory sources of one fact, when it is explained).
They are hypotheses of that cut's theorems only.

```text
foundation route   A1, A2, A4, A5  ->
                       GroundingNecessitates M  <->  every actual entity is necessary
                   groundingNecessitates_iff_actual_necessary; A0 is not used.
                   The forward direction needs necessitation only at links whose actual
                   grounds are all necessary (actual_necessary_of_necessary_links).

totality route     core  ->
                       ExplanationNecessitates  <->  (explained -> NecessaryFact(totality))
                   explanationNecessitates_iff_explained_imp_necessaryFact
                   core, local sufficient explanation  ->
                       ExplanationNecessitates  <->  NecessaryFact(totality)
                   explanationNecessitates_iff_necessaryFact
```

On the foundation route necessitating grounding is necessitarianism under another name. The
forward direction is a real well-founded induction, and necessitation is not redundant:
`freeCreationModel` satisfies A1, A2, A4 and A5 with a contingent creature, and its grounding does
not necessitate (`FreeCreation.not_grounding_necessitates`).

On the totality route the equivalence is close to a renaming. Under the core every explainer of
the totality fact is already necessary, so necessitating explanation says only that the totality
fact, if explained, is necessary. The converse direction, `explanationNecessitates_of_necessaryFact`,
is *propositional*. The step from a necessary totality fact to the denial of `W` needs the
constitution law (`necessaryFact_iff_not_contingencyWitness`). That composition is a *reading*,
not a Lean theorem, because the law is confined to its own cut. Without the law `W` survives
necessitating explanation (`LawlessNecessitation`, `law_needed_for_W_reading`).

Countermodels (`Logos/Models/Grounding/Necessitation.lean`):

```text
UnactualGround, NecessitatingRegress,    A1, A2, A4 and A5 are each load-bearing for
Brute (bruteModel), NoSelfAccess         the foundation direction
FreeCreation (freeCreationModel)         necessitation is load-bearing
NecessaryCreation                        the necessitating side, on a non-degenerate frame
NonNecessitatingExplainer,               necessitation, local sufficient explanation and
BruteTotalityReuse (the accepted         the core are each load-bearing on the totality side
  BruteTotality), SelfCitingExplainer
NecessaryTotality                        the necessitating side of the totality equivalence
LawlessNecessitation                     the law is needed for the reading against W
```

*Reading*: given `W`, the necessary-reality position of section 1 is available only with a link
that does not necessitate. On the foundation route that follows from A1, A2, A4 and A5; on the
totality route it follows only under the constitution law as well.
`freeCreationModel` provably has such a link. `Witnessed.NecessaryExplainer` has one by the
totality equivalence, since it satisfies the core and local sufficient explanation with a
non-necessary totality fact; that instance is not stated as a separate theorem. What a
non-necessitating link is, and whether it explains why the contingent world obtains rather than
fails, is open (section 9).

## 6. The premises that decide

```text
premise                        kind                    where it acts            it excludes
-----------------------------  ----------------------  -----------------------  ------------------
A4 / A4'                       commitment              foundation route         brute entity
local sufficient explanation   commitment              totality route           brute totality
adequacy of self-citation      commitment, normative   totality route (LA)      contingent world
                                                                                closed by
                                                                                self-citation
W                              presupposition          the question itself      necessitarianism
constitution law               commitment, confined    reduction of the fork    (none; it fixes
                               to one cut                                       what the fact is)
no brute modality              commitment of a side    grounded-modality-1      (does not close
                               axis                                             the fork)
shared alternatives            commitment of a side    necessary-contingency-1  contingency that is
                               axis                                             itself contingent
                                                                                (does not close
                                                                                the fork)
full comprehension             commitment, confined    Scott placement          (none)
                               to one cut
```

Each brute position of section 1 is reached by denying one line of this table and keeping the
rest of its route: `bruteModel` satisfies A0 to A3 and A5 and fails only A4 among A0 to A5;
`BruteTotality` satisfies the whole core and fails local sufficient explanation. (Every model
of the totality route carries a regress record and so fails A2 by construction.) Denying A2 is
not a position by itself: it only makes the foundation route unavailable and moves the question
to the totality route.

The necessitation premises of section 5 are not in this table. They are hypotheses of one cut.
Under `W`, a position that keeps a necessary reality must deny the grounding premise if it holds
A1, A2, A4 and A5, and must deny the explanation premise if it holds the core, local sufficient
explanation and the constitution law.

The current wording of each commitment, and what is known about it, is in the register in
`STATUS.md`.

## 7. Recorded dead ends

Attempts to reach necessity without paying for one of the two principles. Each is kept as a
result.

```text
contingent-absolute-1   explanatory ultimacy -> necessity is equivalent to the local
                        principle (totality_ultimateModalStability_iff_localEF4); not an
                        independent route
grounded-modality-1     under no brute modality, modal unconditionedness is equivalent to
                        being actual and necessary
                        (modallyUnconditioned_iff_modallyAbsolute_of_noBrute), so it
                        partitions necessity rather than deriving it; ConditionedBrute has
                        no brute modality and a brute totality
                        (no_brute_modality_permits_contingent_explanatory_absolute)
carrier-schema-1        a contingent explainer refutes the closure conditions
                        (escape_requires_exemption); an actual one can explain the target
                        only at a carrier exempt from C, scope or adequacy
totality-externality-1  separating constitution from explanation made externality weaker and
                        the sufficient-reason commitment strictly stronger under the natural
                        bridge G (bridged_F4_not_EF4); *reading*: the total premise package
                        did not get weaker
necessary-contingency-1 With shared alternatives and some possibly absent entity, the weak
                        bridge AbsenceFactsInhabited is equivalent to "every alternative is
                        inhabited" (absenceFactsInhabited_iff_no_empty_alternative). Under
                        the same hypotheses the strong bridge AbsenceFactsAccompanied is
                        equivalent to "the same entity exists at every alternative"
                        (absenceFactsAccompanied_iff_exists_necessary). Relay separates the
                        bridges. In Beside the necessary entity grounds nothing and a brute
                        entity sits beside it (accompanied_does_not_give_A4).
```

With shared alternatives, a nonempty entity domain already suffices for both forward
implications by classical reasoning (`no_empty_alternative_of_inhabited_of_nonempty`,
`exists_necessary_of_accompanied_of_nonempty`). Both converses hold without assumptions.
`Nobody` has an empty domain and a reflexive world. Both bridges hold there and both
conclusions fail. A domain element need not exist at the actual world. Even the strong
conclusion gives existence only at the alternatives, which include the actual world under A5.

### Exact conditions for the two absence requirements

`absence-bridges-1` fixes the actual world o, its alternatives A and a domain X.
The question is when a requirement gives its conclusion **for every existence table**
on that frame. A particular table may satisfy both even when the frame fails the test.

| Test | Exact condition |
| --- | --- |
| Weak, X nonempty | Each alternative sees itself (`weak_iff_loops`). |
| Strong, X fixed | In every family of alternatives indexed by X, some member is seen by all members (`strong_iff`). |
| Strong, all nonempty X | Every nonempty subset of A contains a member seen by every member of that subset (`all_strong_iff`). |

Members may repeat. With empty X, strong validity fails and weak validity holds exactly
when A is empty. The subset test lies strictly between shared alternatives and the
loop test. `Chain` and `Fork` separate the two implications. There is no new premise
of either route to sufficient reason here.

**Proof idea.** Suppose each x has a companion b and no candidate is necessary.
Choose one accessible world f(x) lacking each x. The world f(b) cannot see f(x).
If it did, the requirement on b would put b at f(b). This gives a missing arrow
for each x. Conversely, from a family without a common target let x be absent
only at f(x). For each x a missed arrow provides its companion.

**How much can be forgotten.** Selecting one absence per candidate preserves every
old companion (`keep_companion_at`). It can add companions. In `Ascending.original`
x is absent at x and x+2. After keeping only the first absence, world 1 has exactly
the same occupants but loses the possible absence of 0. Candidate 1 now accompanies 0.
This preserves the counterexample and changes a modal answer.

**How much must be tested.** Within A put D(b,a) exactly when b cannot see a. The subset test
is equivalent to well-foundedness of D, hence to exclusion of a sequence in which each
next world cannot see the preceding one. Repetitions count. Testing all tables on Nat
suffices (`all_strong_iff_nat`, classical). All finite sizes together do not. On Nat
with access given by the usual order, every nonempty finite family has a maximum.
Let x be absent only at x. Its companion x+1 exists wherever x can be absent.
No candidate is necessary (`Ascending`).

Inside one unchanged model the strong requirement and the lack of any necessary
candidate hold together exactly when such a sequence of absences and successive
companions can start at **each** candidate (`countermodel_iff_sequences`).
This says nothing about grounding, time or explanation.

### What survives a change of alternatives

In `persistent-impossibility-1`, fix an observation of each world. Write C(a)
for the observations of the direct successors of a. A question P picks out
observations. It is impossible at a if no member of C(a) satisfies P.

* **Keep the question fixed.** Every impossibility at o persists at every
  alternative a exactly when C(a) is contained in C(o) for each such a
  (`persists_iff`). A new observation would refute this by a singleton test.
  For identity observation the condition is transitivity at o, the reverse
  inclusion to shared alternatives. Persistence at every world carries each
  prohibition along every finite path.
* **Forget which question.** Suppose each alternative has some impossible
  question from a family indexed by Q. When does one name work everywhere,
  for every such family? Exactly when every Q-indexed list drawn from the
  union of the C(a) is seen together at some alternative (`uniform_iff_covers`).
  For all nonempty index types together, either there are no alternatives
  or one of them sees the whole union. Self-access at o and persistence
  suffice by taking the name given at o. `Split` has persistence alone and
  fails the test. `Refined` passes the test and fails identity persistence.
  `Order.Up` and `Order.Down` separate a common observer from a common target
  inside each group in both directions. `Size` passes a chosen inhabited J
  and fails the test indexed by functions from J to Bool.
* **Count the steps.** A common prohibition concerns two steps out. Recovery
  of a prohibition at o for all P requires exactly that the union cover C(o)
  (`recover_iff`). Even a serial transitive frame can miss this (`OneStep`).
  Impossibility of failure gives necessity of double negation. With a successor,
  positive recovery for all predicates is equivalent to double-negation
  elimination (`positive_recovery_iff_dne`).
* **Count the distinctions.** The current observation paired with C(a) makes
  precisely the distinctions needed for that observation and all one-step
  impossibility answers (`least_view`). Two places of the same color in
  `Refined` disagree about a next color. No claim about longer histories
  follows. In `Separate` exactly one of two candidates exists at each
  alternative. Each can be absent. Their joint presence is outside the
  accessible worlds. The necessary proposition supplies no necessary entity.

## 8. Side lines

**Goedel-Scott line** (`contracts/goedel-scott/`). `scott-collapse-1` states Scott's axioms over
a LOGOS frame. Under full comprehension, A1, A2 and A5 of Scott's package with back-access at
the actual world force the actual world to access only itself (`seesOnlyItself_of_scottCore`),
which is necessitarianism (`not_contingencyWitness_of_scottCore`). The ontological argument in
this form does not compete with the programme's question; it sits on the position that empties
it. The placement turns on full comprehension, which in Lean is a type choice (a property is
any function from individuals and worlds to propositions), and nothing is claimed under
restricted comprehension.

**Semantic self-reference line** (`contracts/semantic/`): `internal-truth-1`, `self-closure-1`,
`truth-fact-seam-1`. A separate study. It isolates when a language can carry a total, correct
truth predicate for its own sentences, and exhibits languages that reach the bound
(`MaxLang`, `OmegaMaxLang`). It does not bear on the programme's question, and no module of the
grounding line imports it.

It is kept apart for a stated reason. It was motivated by an informal argument: if reality is
exhaustively a formal structure, the truth of its complete description cannot be one more item
inside it, so something escapes the structure. That argument needs a transfer premise from
definability to ontology, named SemanticClosure in `INTERNAL-TRUTH-CONTRACT.md`, which the line
deliberately does not formalize. Without it the line says nothing about what exists. Joining it
to the question would take a cut that states that premise and tests it; until then it stays a
side line.

## 9. Open questions

Philosophical, and not settled by any theorem here:

- whether A4 is true, and whether local sufficient explanation is true;
- whether an identity citation "P because P" can count as an adequate complete explanation of a
  contingent P;
- whether exempting a carrier from completeness, scope or adequacy can be principled;
- whether a necessary explanatory source that is itself grounded deserves the name the
  foundation route earns;
- whether reality can have two or more independent necessary foundations (A3);
- whether every possibility of the actual world remains open at each of its alternatives,
  a condition that fails in `Fork` (section 1).
- which observations matter for real possibility and whether moving to an alternative
  can introduce a previously impossible observation (section 7).

- whether a fact that cannot fail requires anything that exists. The two requirements tested
  for possible absence reduce to their respective conclusions under the hypotheses of section 7.
- whether a necessary source can adequately ground or explain something contingent without
  necessitating it, and whether such a link is itself a brute element. Section 5 shows that,
  under `W`, the necessary-reality position needs such a link: on the foundation route from its
  premises, on the totality route only under the constitution law as well.

Formal, and not yet attempted:

- the composition of section 5 with the constitution law as a Lean theorem, which needs the
  confinement of that law in `totality-constitution-1` to be amended by a reviewed change;
- a model with local sufficient explanation and without shared alternatives
  (`NECESSARY-CONTINGENCY-CONTRACT.md` section 5.4); the independence of that frame condition
  from the totality-side principle is recorded in one direction only;
- on the semantic side line: whether maximality needs choice at arbitrary size
  (`SELF-CLOSURE-CONTRACT.md` section 9). `TRUTH-FACT-SEAM-CONTRACT.md` section 10 records that
  the truth predicate stays free off the image of the coding map; that is a finding, not an open
  target;
- on the Goedel-Scott line: a variant of the argument that avoids the collapse beside `W`, and
  the placement under restricted comprehension.

## 10. Retired vocabulary

Older contracts and `history/CHANGELOG.md` use premise names that are no longer part of the
current argument. The theorems stated with them remain on `main` and remain valid; they are
superseded as formulations, not refuted.

```text
F4        every actual non-necessary fact has an entity ground        totality-regress-1
E         every ground of the totality fact lies outside the regress  totality-regress-1
EF4       every actual non-necessary fact has an explanatory source   totality-externality-1
E_expl    every explanatory source of the totality lies outside       totality-externality-1
G         explanation implies grounding                               totality-externality-1
S         an explanation of the totality covers every member          totality-externality-1
I         no actual entity explains itself                            totality-externality-1
```

What became of them: E was replaced by its explanatory form E_expl, which S and I derive
(`totality_explainer_is_outside`; old E itself fails in a model where G and E_expl hold,
`old_externality_fails`); I was reduced to local adequacy, now LA (`self-explanation-1`); global
EF4 was removed from the core, leaving only the local principle at the one totality fact
(`fact-sufficient-explanation-1`). The records `ExternalRegressTotalityAxioms`,
`CompleteContingentTotalityAxioms`, `CompleteScopedExplanationAxioms` and
`AdequateTotalityScopeAxioms` belong to those stages; `TotalityExplanationCore` replaces them as
the current core.
