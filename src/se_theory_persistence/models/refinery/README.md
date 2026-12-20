# Refinery Models

Partial models for exploring the formal theory of persistence
using [Refinery](https://refinery.tools/).

The models are run and checked by
[se-formal-model-kit-java](https://github.com/structural-explainability/se-formal-model-kit-java).
This folder holds only problems, scenarios, and expected outcomes;
it contains no runner or fetch code.

## Purpose

The Z3 and Alloy models decide each status on a fully stated body of commitments.
Refinery works on **partial** models with four truth values
(`true`, `false`, `unknown`, `error`) and two separate procedures:

- **propagation** derives what must hold in every completion, by forward rules;
- **generation** searches for a consistent completion, within scopes.

That split matches the theory's own split between
**syntactic** statuses (Lean's definitions of `Required` and `Forbidden` through `Generated`)
and **semantic** statuses (every admissible relation identifies, or separates, the pair).
The Lean coincidence theorems say the two agree on consistent commitments.
Refinery lets each side be computed by a different procedure and compared.

Incomplete information can also be studied in Alloy, by leaving relations underconstrained
and asking whether a property holds in every instance or in some.
What Refinery adds is an explicit partial model:
commitments whose truth is not recorded, states whose existence is not settled,
and a cardinality assumption written as a scope are stated as `unknown` values,
which propagation narrows and generation refines.
The retrospective and prospective scenarios use that representation.

## Getting Started

From the repository root, with **Java 25 or later**
(Refinery 0.3.0's requirement; the Alloy models need only Java 21):

```shell
curl -fsSL -o se-formal-model-kit-java.jar https://github.com/structural-explainability/se-formal-model-kit-java/releases/latest/download/se-formal-model-kit-java.jar
java -jar se-formal-model-kit-java.jar check
```

`check` reads the scenarios in [scenarios/](scenarios/) and in `../alloy/scenarios/`,
fetches the Refinery libraries into the user cache on first use,
prints the kit, Java, and Refinery versions and a results table per scenario,
and exits 1 on any failure.
Refinery support requires se-formal-model-kit-java 0.2.0 or later.

## Files

| File | Purpose |
| ---- | ------- |
| [commitments.refinery](commitments.refinery) | Shared module: `P`, `D`, `E`; admissibility as error predicates; the equivalence laws as propagation rules. Declares no nodes. |
| [forced_distinction.problem](forced_distinction.problem) | Carrier {a, b, c, d}; a~b asserted same, b and c asserted distinct. |
| [inconsistent_commitments.problem](inconsistent_commitments.problem) | Carrier {a, b, c, d}; a~b and b~c asserted same, a and c asserted distinct. |
| [localized_contradiction.problem](localized_contradiction.problem) | Carrier {s0, s1, s2, s3, s4}; a contradicted generated class beside an unaffected one, with a distinction transferred out of the contradicted class. |
| [class_limit.problem](class_limit.problem) | Carrier {s0, s1, s2}; s0, s1 and s1, s2 asserted distinct; class labels with a scope. |
| [observed_fork.problem](observed_fork.problem) | Retrospective: a recorded fork whose targets an observer separates; which transitions preserved identity is unknown. |
| [planned_fork.problem](planned_fork.problem) | Prospective: a proposed fork whose successors must stay distinct and whose origin must continue. |
| [planned_intermediate.problem](planned_intermediate.problem) | Prospective with an open carrier: a proposal routed through a state that may never exist. |

## Interpretation

| Class or relation | Meaning |
| ----------------- | ------- |
| `State` | An element of the carrier. |
| `P` | Same-commitments: pairs asserted identical. Closed by default; `?P(x, y)` leaves one unknown. |
| `D` | Distinct-commitments: pairs asserted distinct. Closed by default. |
| `E` | A candidate identity relation, left unknown for Refinery to complete. |
| `Step` | A recorded or proposed transition; a same-commitment must lie on one. |
| `Label`, `cls` | Class labels; `E` is equality of labels. A scope on `Label` is `AtMostClasses k`. |
| `Origin`, `continues` | The continuation requirement of the planned fork, a constraint on `E` (Gamma). |
| `multi m`, `?exists(m)` | A state that may or may not come to exist (at most one node). |

The two encodings in [commitments.refinery](commitments.refinery) are kept apart on purpose.
Error predicates state `PS.DEF.ADMISSIBLE`, so every generated `E` is admissible.
Propagation rules state the closure that defines `Generated`
and the transfer of a distinction along identities that defines `Forbidden`.
Each rule is sound for every admissible relation.
Whether together they are complete was first tested in Experiment 03;
for the mathematical closure it is now proved (Open Questions, item 4).

## Experiments

Expected outcomes were written into the scenario files before the first run.
Two expectations were informed by prototype runs while the kit was being built:
the forced-distinction statuses (Experiment 03) and the placement of `error`
under inconsistency (Experiment 03b). The `localized_contradiction` expectations were
derived from `PS.THM.GENERATED_AND_TRANSFERRED_DISTINCT_IFF` after that observation.
All others were predicted without a prior run.
Every task was observed as predicted.

| Experiment | Question | Scenarios |
| ---------- | -------- | --------- |
| 03. Status as four-valued propagation | Do propagation and generation each reproduce Lean's statuses, and agree? | `forced_distinction`, `inconsistent_commitments`, `localized_contradiction`, `class_limit` |
| 04. Retrospective and prospective | Do the same judgments decide an observed and a proposed transformation? | `observed_fork`, `planned_fork`, `planned_intermediate` |

(Experiments 01 and 02 are the Z3 and Alloy experiments; see `../alloy/README.md`.)

### Experiment 03: Status as Four-Valued Propagation

**Forced distinction** (consistent commitments, closed carrier of four states).

| Pair | Lean status | Propagation | Generation |
| ---- | ----------- | ----------- | ---------- |
| a~b | Required | `true` | separating it: `unsatisfiable` |
| a~c, b~c | Forbidden | `false` | identifying a~c: `unsatisfiable` |
| a~d, b~d, c~d | Undetermined | `unknown` | a~d and c~d each way: `success` |
| a~d and c~d jointly | (not a pairwise status) | | identifying both: `unsatisfiable` |

Generation found exactly **3** admissible relations, as counted in advance.
On this carrier, the propagation rules are complete for both `Generated` and `Forbidden`:
the four-valued fixpoint is the status table.
The two procedures share no rule, and they agree pair by pair.
This is the content of `PS.THM.REQUIRED_IFF_ALL_ADMISSIBLE`,
`PS.THM.FORBIDDEN_IFF_ALL_ADMISSIBLE`, and `PS.THM.UNDETERMINED_IFF`
observed on one carrier: evidence, not proof.

**Inconsistent commitments.**
Propagation reports `inconsistent`, with `error` on every pair inside the
generated class {a, b, c}, reflexive pairs included.
Pairs involving d are untouched: a~d stays `unknown` and d~d `true`.
Generation is `unsatisfiable` (no admissible relation, `PS.THM.CONSISTENT_IFF_EXISTS_ADMISSIBLE`).

Lean's `Forbidden`, by contrast, holds for **every** pair once the commitments are
inconsistent, including a~d (and a~b, which is also `Required`):
`PS.DEF.FORBIDDEN` asks only that some distinct pair become generated-identical,
and under inconsistency one already is.
So `error` corresponds to "Required and Forbidden" only inside the contradicted class.
Refinery's Belnap semantics localizes a contradiction; the theory's `Forbidden` does not.
Neither is wrong: Lean's definition is chosen to coincide with the semantic reading
(`PS.THM.FORBIDDEN_IFF_ALL_ADMISSIBLE` holds without consistency, vacuously).
The local notion is now defined and proved in Lean (Open Questions, item 1):
`PS.THM.FORBIDDEN_IFF_CONTRADICTION_OR_TRANSFERRED_DISTINCT` splits `Forbidden`
into a global contradiction disjunct and the closure's transferred distinctions,
and `PS.THM.GENERATED_AND_TRANSFERRED_DISTINCT_IFF` places the overlap
exactly inside contradicted classes.

**Localized contradiction** (five states; s0~s1~s2 generated, s3~s4 generated,
s0 and s2 asserted distinct, s0 and s3 asserted distinct).

| Pairs | Lean (`SETest.Persistence.Closure`) | Propagation |
| ----- | ----------------------------------- | ----------- |
| s0~s2, s1~s2, s0~s0, s1~s1 | generated and transferred distinct (class {s0, s1, s2} contradicted) | `error` |
| s3~s4, s3~s3, s4~s4 | generated, not transferred distinct, yet `Forbidden` (global) | `true` |
| s0~s3, s1~s4, s2~s4 | transferred distinct, not generated | `false` |

Propagation reports `inconsistent` and generation `unsatisfiable`, as predicted.
All ten values were written before the run from the localization theorem; all matched.
The class {s3, s4} is untouched by the contradiction, and the distinction s0~s3
is transferred out of the contradicted class to s1~s4 and s2~s4.
The scenario uses the same rule module as the others, so it is evidence
about the encoding on a new carrier, not independent evidence for the theorem.

**Class limit.**
With the equivalence laws alone, s0~s2 is `unknown`.
With the scope `Label = 0..2` added, propagation still leaves s0~s2 `unknown`,
yet generation with s0~s2 separated is `unsatisfiable`:
s0 and s2 are forced same (`PS.THM.PATH_DISTINCT_FORCED_SAME`).
Without the limit (scope `0..3`), both completions exist (`PS.THM.PATH_DISTINCT_NOT_REQUIRED`).
Under two classes, exactly one interpretation exists.

So `unknown` after propagation means "not forced by the equivalence laws",
not "open under the constraint".
This is the point of `SE.Persistence.Commitment.Interpretation`
("extra constraints can force more than generated identity"),
shown mechanically: the parity argument (`PS.THM.TWO_CLASSES_EVEN_FORCES_SAME`)
is a search fact, not a propagation.
The kit's `requires` guard is not enough here;
a scenario that reads `OpenUnder` must use generation, never propagation alone.

### Experiment 04: Retrospective and Prospective Reasoning

The question: do the theory's definitions apply equally to observed and possible
states and transformations?

**Paired fork scenarios.**

| Judgment | Retrospective (`observed_fork`) | Prospective (`planned_fork`) | Lean |
| -------- | ------------------------------- | ---------------------------- | ---- |
| Targets/successors identified | `false` by propagation | `false` by propagation | `PS.THM.FORBIDDEN_OF_SEPARATED`, `PS.THM.FORBIDDEN_IMP_FORCED_DISTINCT` |
| Both transitions preserving | `unsatisfiable` | `unsatisfiable` | `PS.THM.NOT_DISTINCT_OF_FORK` |
| First, or second, preserving | each `success` | each `success` | `PS.THM.UNDETERMINED_IFF`, `PS.DEF.OPEN_UNDER` |
| Neither preserving | `success` | `unsatisfiable` | the continuation requirement (Gamma) |
| One branch preserving, the other identified | `false` by propagation | | `PS.THM.FORK_BRANCH_FORBIDDEN` |
| Interpretations / realizations | **5** | **4** | counted in advance |

The formal judgments transfer **unchanged**.
In both directions the same `Consistent`, `Forbidden`, and `Undetermined`
decide the same questions on the same structure.
The only difference in outcome comes from an extra assumption in the proposal,
the requirement that the origin continue,
and the theory already has a place for it: a constraint Gamma on identity relations
(`PS.DEF.ADMISSIBLE_UNDER`), giving `ForcedSame`, `ForcedDistinct`, and `OpenUnder`.

Two further observations:

- In the retrospective case the same-commitments themselves are unknown.
  Lean's statuses are defined for a given body of commitments,
  but by `PS.THM.REQUIRED_MONO` and `PS.THM.FORBIDDEN_MONO` a status that holds
  for the recorded commitments holds for every completion of them,
  and whether a candidate transition can be read as preserving is exactly
  `¬ Forbidden` of its pair. So the judgments over completions reduce to Lean's
  statuses on what is recorded, and joint questions to `Consistent` of an extension.
  No new definition is needed for these scenarios.
- After one branch is asserted preserving, propagation decides the identity
  of the other branch (`false`) but leaves its candidate commitment `P` `unknown`.
  Error predicates are checked, not propagated.
  The judgment lands on `E`, where `PS.THM.FORK_BRANCH_FORBIDDEN` puts it;
  generation is what rules out the commitment.

**Open carrier** (`planned_intermediate`).
A proposal asserts a~m and m~b for a state m that may never exist.

| Question | Refinery |
| -------- | -------- |
| a~m | `true` (holds if m exists) |
| a~b, existence of m unknown | `unknown`: transitivity is not applied through a state that may not exist |
| a~b, m observed (retrospective counterpart) | `true`, and separating it is `unsatisfiable`: Required |
| a~b, m never exists | identified and separated both `success`: Undetermined |
| require a and b to stay distinct | propagates `exists(m) = false` |

On each fixed carrier the theory's statuses apply as they are.
What this theory cannot state is the last row:
an inference from a requirement on existing states to the non-existence of a planned one,
and more generally a status that depends on which states exist.
`C` is a fixed type in every Persistence definition.
By design: se-theory-individuation states such statuses through eligible domains
(`IND.DEF.WITHIN`), and domain eligibility is its responsibility (Open Questions, item 2).

## Limitations

- Every result is for a closed, named carrier (or one optional state).
  `unsatisfiable` is the generator's report within the problem's scopes, not a proof.
  Lean remains authoritative (SR-003).
- Agreement of propagation and generation on one carrier is evidence for the coincidence theorems;
  the completeness of the mathematical closure is proved in Lean (Open Questions, item 4),
  but that the Refinery rules compute it is shown only on the carriers here.
- Solution counts are up to Refinery's state equivalence. They matched counts made by hand;
  they are not a proof that no other model exists.
- The module was written from the same Lean definitions as the Alloy module and the Z3 encoding.
  A misreading shared by all three would not appear as a disagreement.
- The class limit is a scope on anonymous label nodes; it represents `AtMostClasses k`
  only for the constraint used here, not for every Gamma.
- The prospective requirements (distinguishable successors, continuation) are taken as given.
  The theory says nothing about whether such requirements are warranted,
  and neither do these models.
- Refinery's `requires` guard checks one earlier task; it does not check that a whole
  scenario's premises are jointly consistent.

## Open Questions

For review; nothing here changes a Lean definition.

1. **Localized inconsistency: defined and proved.**
   `PS.DEF.CONTRADICTED` (in `SE.Persistence.Commitment.Closure`) marks a generated class that contains a pair asserted distinct.
   `PS.THM.GENERATED_AND_TRANSFERRED_DISTINCT_IFF` proves that the pairs the closure both identifies and separates are exactly the pairs inside contradicted classes.
   The `localized_contradiction` scenario observes the same placement of `error` on a new carrier (bounded evidence for the encoding, not for the theorem).
   Whether audits need this local notion in practice remains an interpretation question.
2. **Existence-relative status: resolved.**
   Prospective reasoning needs statuses relative to which states come to exist,
   and Persistence has none, because `C` is fixed.
   - *Theoretical finding:* the condition is expressible in the existing SE theories,
     through se-theory-individuation's `IND.DEF.WITHIN` (statuses within an eligible
     domain on a common carrier). The exclusion seen in `planned_intermediate`
     follows from the existing `Within`, `Required`, and `Consistent` results.
   - *Computational evidence:* the Individuation Refinery models reproduce the
     `planned_intermediate` pattern in those terms; all ten tasks were observed
     as predicted. Bounded evidence, not proof.
   - *Consequence:* resolved through `IND.DEF.WITHIN`. Domain eligibility remains
     the responsibility of Individuation, which determines which entities are
     eligible to participate in the domain; Persistence retains its fixed-carrier
     semantics and determines what identity commitments are warranted within a
     given domain. Keeping the responsibilities separate preserves the generality
     and composability of both theories, and no demonstrated need calls for an
     additional Lean definition in Persistence.
3. **Warrant of commitments.** The judgments transfer unchanged between observed
   and proposed transformations because they depend only on `(P, D)` and Gamma.
   Whether a proposed distinct-commitment should be treated like an observed one
   is a scientific assumption outside the theory (`SE.Persistence.Commitment.Observed`
   already states that it adds no hypothesis about warrant).
4. **Completeness of the propagation rules: proved for the mathematical closure.**
   `PS.THM.FORBIDDEN_IFF_TRANSFERRED_DISTINCT_OF_CONSISTENT` proves that, under consistent commitments, the closure decides exactly the forbidden pairs; `PS.THM.FORBIDDEN_IFF_CONTRADICTION_OR_TRANSFERRED_DISTINCT` shows why consistency is needed.
   That Refinery computes this closure remains a separate claim, supported only by bounded computational evidence.
