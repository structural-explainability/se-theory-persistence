# Alloy Models

Executable models for exploring the formal theory of persistence
using the [Alloy Analyzer](https://alloytools.org/).

The models are run and checked by
[se-formal-model-kit-java](https://github.com/structural-explainability/se-formal-model-kit-java).
This folder holds only models, scenarios, and expected outcomes;
it contains no runner or fetch code.

## Purpose

The Z3 models check named finite scenarios.
The Alloy models quantify over relations, so they also check the
commitment theorems over **every** same- and distinct-commitment set
and every candidate identity relation, up to a stated scope.

For a general introduction to Alloy,
see the [SE Alloy guide](https://github.com/structural-explainability/.github/blob/main/docs/en/tools/models/alloy.md).

## Getting Started

From the repository root, with Java 21 or later:

```shell
curl -fsSL -o se-formal-model-kit-java.jar https://github.com/structural-explainability/se-formal-model-kit-java/releases/latest/download/se-formal-model-kit-java.jar
java -jar se-formal-model-kit-java.jar check
```

`check` reads every scenario in [scenarios/](scenarios/),
fetches the latest Alloy release into the user cache when needed,
prints the kit, Java, and Alloy versions and a results table,
and exits 1 on any failure.
The jar is git-ignored.

## Models

| File | Purpose |
| ---- | ------- |
| [commitments.als](commitments.als) | Shared module: `Admissible`, generated identity, `Consistent`, `Required`, `Forbidden`, `Undetermined`, and class labels. Declares no commands. |
| [commitment_theorems.als](commitment_theorems.als) | Bounded checks of the commitment theorems over every commitment set on up to five states. |
| [class_limit.als](class_limit.als) | The Z3 class-limit scenario: with at most two classes, 0 and 2 are forced same, though not required. |
| [forced_distinction.als](forced_distinction.als) | The Z3 forced-distinction scenario: each status read through every admissible relation and from the Lean definitions. |
| [inconsistent_commitments.als](inconsistent_commitments.als) | The Z3 inconsistent-commitments scenario: no admissible relation exists, so assertions over admissible relations hold vacuously. |
| [assumption_sensitivity.als](assumption_sensitivity.als) | Experiment 02: the commitment theorems with admissibility weakened by dropping reflexivity, symmetry, or transitivity. |

| Scenario | Model | Expected |
| -------- | ----- | -------- |
| [commitment_theorems.toml](scenarios/commitment_theorems.toml) | `commitment_theorems.als` | No counterexample to any theorem within scope 5; an undetermined pair exists; the negative control is refuted. |
| [class_limit.toml](scenarios/class_limit.toml) | `class_limit.als` | Forced same under two classes; not required; undetermined without the limit; the negative control is refuted. |
| [forced_distinction.toml](scenarios/forced_distinction.toml) | `forced_distinction.als` | a~b required; b~c and a~c forbidden; a~d and c~d undetermined; both readings agree; a~d and c~d cannot both be identified; the negative control is refuted. |
| [inconsistent_commitments.toml](scenarios/inconsistent_commitments.toml) | `inconsistent_commitments.als` | No admissible relation; contradictory assertions both pass vacuously; Lean's Forbidden holds even for a pair asserted same. |
| [assumption_sensitivity.toml](scenarios/assumption_sensitivity.toml) | `assumption_sensitivity.als` | Each weakened variant breaks each theorem on a stated smallest carrier; full admissibility holds there. |

## Experiments

| Experiment | Question | Models |
| ---------- | -------- | ------ |
| 01. Commitment status | Do the computational representations agree on the existing finite scenarios? | `forced_distinction`, `inconsistent_commitments`, `class_limit`, `commitment_theorems` |
| 02. Assumption sensitivity | Which conclusions survive when one property of admissibility is removed? | `assumption_sensitivity` |

Experiment 02 results (expected outcomes predicted before the first run; all observed as predicted):

| Theorem (forward direction) | Without transitivity | Without symmetry | Without reflexivity |
| --------------------------- | -------------------- | ---------------- | ------------------- |
| `PS.THM.CONSISTENT_OF_ADMISSIBLE` | fails on 3 states | fails on 2 states | fails on 1 state |
| `PS.THM.REQUIRED_IFF_ALL_ADMISSIBLE` | fails on 3 states | fails on 2 states | fails on 1 state |
| `PS.THM.FORBIDDEN_IFF_ALL_ADMISSIBLE` | fails on 3 states | fails on 2 states | fails on 2 states |

Over unrestricted commitments, each theorem depends on all three properties.

**Why Forbidden needs two states without reflexivity.**
A symmetric, transitive relation need not be reflexive;
it may leave some states out entirely, and even the empty relation qualifies.
Generated identity, by contrast, is reflexive by construction:
every pair x ~ x is required,
and a distinct-commitment x ≠ x is always inconsistent.

- Consistency and Required fail on one state.
  The empty relation respects every commitment,
  yet x ≠ x is inconsistent and x ~ x is required.
  The theorems fail because a relation can *omit* a reflexive pair.
- Forbidden fails only on two states.
  Its theorem says a forbidden pair is *never contained* in a relation
  that respects the commitments.
  On one state the only pair is x ~ x,
  and it is forbidden only when x ≠ x is asserted,
  in which case no relation respecting the commitments contains it.
  A second state b allows b ≠ b to make a ~ a forbidden,
  since every generated relation contains b ~ b,
  while the relation {a ~ a} contains a ~ a and respects b ≠ b.

The two-state Forbidden counterexample asserts b ≠ b,
so its commitments are already inconsistent.
That observation leads to the refinement below.

### Restricted to Consistent Commitments

Rerunning the checks with `Consistent[P, D]` as a hypothesis
(predicted before the run; all observed as predicted):

| Theorem (forward direction) | Without transitivity | Without symmetry | Without reflexivity |
| --------------------------- | -------------------- | ---------------- | ------------------- |
| `PS.THM.REQUIRED_IFF_ALL_ADMISSIBLE` | fails on 3 states | fails on 2 states | fails on 1 state |
| `PS.THM.FORBIDDEN_IFF_ALL_ADMISSIBLE` | fails on 3 states | fails on 2 states | **no counterexample within 5 states; proved in Lean** |

(`PS.THM.CONSISTENT_OF_ADMISSIBLE` is trivial under this restriction.)

Under consistent commitments, Forbidden no longer depends on reflexivity.
A symmetric, transitive relation is reflexive on the states it relates;
adding the missing diagonal pairs completes it to an equivalence.
The completion still contains P,
and it adds only pairs x ~ x,
none of which is asserted distinct when the commitments are consistent,
because `Generated P x x` always holds.
So the completion is admissible, and it separates every forbidden pair;
hence so does the original relation.

Lean proves this as `PS.THM.NOT_MEM_OF_FORBIDDEN_SYMM_TRANS`,
from the weaker hypothesis that no pair asserted distinct is reflexive
(`PS.THM.NOT_MEM_OF_FORBIDDEN_SYMM_TRANS_OF_IRREFL`).
Required still depends on reflexivity, since omitting x ~ x needs no inconsistency;
transitivity and symmetry remain necessary for both theorems.

**Transitivity and similarity thresholds.**
The transitivity failure is the pattern a = b, b = c, a ≠ c:
inconsistent in Lean's sense, yet a reflexive and symmetric relation,
such as a similarity threshold, respects every commitment.
Each step passes while the generated relation fails.
Operational Identity's step-level audit relies on transitivity of treatment
for the same reason.

## Interpretation

| Signature or relation | Meaning |
| --------------------- | ------- |
| `State` | An element of the carrier. |
| `P` | Same-commitments: pairs asserted identical. |
| `D` | Distinct-commitments: pairs asserted distinct. |
| `E` | A candidate identity relation. |
| `generated[P]` | The equivalence relation generated by `P` (generated identity). |
| `Class`, `cls` | Class labels; `cls` maps each state to one label, and `E = cls.~cls`. |

`AtMostClasses k` is expressed as `E = cls.~cls` with at most `k` labels used
(`#State.cls <= k`).
The `Class` scope must be at least the number of states,
so that the scope does not silently impose a class limit.

## Checking "iff all admissible" Theorems

`PS.THM.REQUIRED_IFF_ALL_ADMISSIBLE` and `PS.THM.FORBIDDEN_IFF_ALL_ADMISSIBLE`
quantify over every admissible relation.
Alloy can check a universal claim, but not one that needs
"every admissible relation" inside a negation,
which would be higher-order.
Each theorem is therefore checked as two assertions:

- the forward direction, over every admissible `E`;
- a witness for the converse: the generated relation
  (with the pair added, for `Forbidden`), shown to be admissible
  and to decide the pair.

For the same reason, ForcedSame without Required
is shown on the concrete carrier of `class_limit.als`,
not as a general assertion.

## Limitations

- No counterexample within scope 5 is bounded evidence, not proof.
  Lean remains authoritative (SR-003).
- `class_limit.als` fixes the carrier at exactly three states,
  so its results are exhaustive for that carrier only.
- The class-limit theorems are checked for the `AtMostClasses` constraint only,
  not for every constraint.
- The module and the Z3 encoding were both written from the same Lean definitions.
  A misreading shared by both would not appear as a disagreement.
- Each model with an admissible relation includes a negative control,
  a false assertion expected to produce a counterexample,
  so every run confirms that the encoding can refute a claim:
  "every admissible relation identifies every pair that is not forbidden",
  "without the class limit, 0 and 2 are forced same",
  and "every admissible relation identifies a and d".
  `inconsistent_commitments.als` has none: with no admissible relation,
  no assertion over admissible relations can fail.
