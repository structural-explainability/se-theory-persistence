# Z3 Models

Executable models for exploring the formal theory of persistence
using the [Z3 Theorem Prover](https://github.com/Z3Prover/z3)
and its Python interface, Z3Py.

These models support experimentation, counterexample discovery,
and investigation of the relationships between commitments,
constraints, and identity judgments.

## Purpose

The models check, on finite cases, whether declared commitments are consistent
and whether a proposed identity is required, forbidden, or undetermined,
with or without a limit on the number of identity classes.

For a general introduction to Z3 and Z3Py,
see the [SE Z3 guide](https://github.com/structural-explainability/.github/blob/main/docs/en/tools/models/z3.md).

## Getting Started

From the repository root:

1. Prepare the project environment.
2. Verify the installed Z3 version.
3. Run the scenarios.

```shell
uv sync
uv run python -c "import z3; print(z3.get_version_string())"
uv run python -m se_theory_persistence.models.z3.run_scenarios
```

## Models

Each scenario in [scenarios/](scenarios/) is evaluated by
[run_scenarios.py](run_scenarios.py) using [encoding.py](encoding.py).

| Scenario                                                                 | Purpose                                                                                                  |
| ------------------------------------------------------------------------ | -------------------------------------------------------------------------------------------------------- |
| [forced_distinction.toml](scenarios/forced_distinction.toml)             | Required, forbidden, and undetermined pairs from one same and one distinct commitment.                   |
| [inconsistent_commitments.toml](scenarios/inconsistent_commitments.toml) | Inconsistent commitments, reported as inconsistent rather than as vacuously forbidden.                   |
| [no_class_limit.toml](scenarios/no_class_limit.toml)                     | Two distinctions on three states with no class limit: 0 and 2 undetermined.                              |
| [class_limit.toml](scenarios/class_limit.toml)                           | The same commitments with at most two classes: 0 and 2 forced same, though not required.                 |
| [triangle_two_classes.toml](scenarios/triangle_two_classes.toml)         | Three pairwise distinctions with at most two classes: consistent, but no interpretation meets the limit. |

## From Satisfiability to Commitment Classification

Let $C$ represent the encoded commitments and admissibility conditions.

Let $P$ represent the claim under investigation.

### Step 1. Establish consistency

Determine whether the commitments can be satisfied together.

| Check $C$ | Interpretation                                                 |
| --------- | -------------------------------------------------------------- |
| `sat`     | The commitments are consistent. Proceed with claim evaluation. |
| `unsat`   | The commitments are inconsistent.                              |
| `unknown` | Consistency remains unresolved.                                |

### Step 2. Evaluate the claim and its negation

For consistent commitments, investigate whether the claim
and its negation are individually satisfiable.

| Check $C \land P$ | Check $C \land \neg P$ | Classification |
| ----------------- | ---------------------- | -------------- |
| `sat`             | `unsat`                | Required       |
| `unsat`           | `sat`                  | Forbidden      |
| `sat`             | `sat`                  | Undetermined   |

### Step 3. Interpret the result

- **Required:** Every admissible interpretation satisfies the claim.
- **Forbidden:** Every admissible interpretation rejects the claim.
- **Undetermined:** Admissible interpretations exist that satisfy the claim, and others exist that reject it.

An `unknown` outcome leaves the corresponding solver query unresolved.

**Undetermined is a property of the commitments and the claim.
Unknown is a limitation of the solver's determination.**

### Under a class limit

A scenario may set `max_classes = k`.
Let $L$ represent the constraint that the relation has at most $k$ classes
(`PS.DEF.AT_MOST_CLASSES`).
Step 1 is unchanged: inconsistency is decided on $C$ alone.
For consistent commitments, the limit is then checked,
and the claim is evaluated with $L$ added.

| Check $C \land L$ | Check $C \land L \land P$ | Check $C \land L \land \neg P$ | Classification    |
| ----------------- | ------------------------- | ------------------------------ | ----------------- |
| `unsat`           | not evaluated             | not evaluated                  | no-interpretation |
| `sat`             | `sat`                     | `unsat`                        | forced-same       |
| `sat`             | `unsat`                   | `sat`                          | forced-distinct   |
| `sat`             | `sat`                     | `sat`                          | open-under        |

- **Forced same** (`ForcedSame`): every interpretation within the limit satisfies the claim.
- **Forced distinct** (`ForcedDistinct`): every interpretation within the limit rejects the claim.
- **Open under** (`OpenUnder`): interpretations within the limit exist that satisfy the claim, and others exist that reject it.
- **No interpretation:** the commitments are consistent, but no admissible relation meets the limit (`PS.DEF.ADMITS_CLASSES` fails).
  Forced same and forced distinct then both hold vacuously.

Required implies forced same (`PS.THM.REQUIRED_IMP_FORCED_SAME`),
but not the reverse.
The `reference` column reports results from a Python implementation
of the Lean definitions of Required and Forbidden.
These definitions are independent of the class limit,
so the reference column retains the unrestricted classifications.
The scenario runner does not invoke Lean directly.
