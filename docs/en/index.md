# SE Theory: Persistence

> Lean 4 formalization of foundational Persistence theory
> for Structural Explainability.

This repository formalizes identity continuation and breakage
under transformation, together with identity commitments,
generated relations, invariance, and observation.

Lean source files under `SE/` are authoritative for formal definitions,
predicates, assumptions, theorems, and proof obligations.

- [Lean API Reference](https://structural-explainability.github.io/se-theory-persistence/lean/)
- [Leanguish Readings](https://structural-explainability.github.io/se-theory-persistence/leanguish/)
- [GitHub Repository](https://github.com/structural-explainability/se-theory-persistence)
- [Research Doubts and Open Questions](https://github.com/structural-explainability/se-theory-persistence/blob/main/DOUBTS.md)
- [Research Decisions](https://github.com/structural-explainability/se-theory-persistence/blob/main/DECISIONS.md)

## Persistence

Persistence investigates the conditions under which
states or stages are treated as maintaining identity
across transformations.

The theory provides formal constructions for persistence,
breakage, identity commitments, and observational relationships.

Its results depend on supplied classifications, dynamics,
identity commitments, and observation assumptions.

Generated identity relations are mathematical constructions.
Their interpretation as identity of intended real-world
referents requires independently justified identity criteria.

## Scope

Repository scope is defined in `SE_MANIFEST.toml`.

## Exclusions

Repository exclusions are defined in `SE_MANIFEST.toml`.

## Import

Downstream Lean projects should import the public surface:

`import SE.Persistence`

## Plain Language Explanation

Persistence theory admits two kinds of declarations
about a set of things:
**these two are the same** and
**these two are different**.
The theory then says what follows.

Take four things, `a, b, c, d`, and declare
`a = b` and `b ≠ c`. Then:

- `a = b` is required. It was declared.
- `a = c` is forbidden. If a were c, then b would be c, which was ruled out.
- `a = d` is undetermined. No declaration settles it either way.

The Lean theory establishes the corresponding results
for arbitrary carriers and consistent commitments.

### Lean Limits

Lean checks proofs for every case at once.
Those proofs, however, concern the definitions as written.
If a definition says something slightly different
from what was intended,
the theorems can remain provable while concerning the wrong thing.

Independent computational investigations can help identify
discrepancies between formal definitions and their
intended interpretations.

### Z3

Z3 is a satisfiability solver.
It reports whether some assignment satisfies a set of constraints (`sat`),
whether none does (`unsat`),
or whether it could not decide (`unknown`).
For a general introduction, see the
[SE Z3 guide](https://github.com/structural-explainability/.github/blob/main/docs/en/tools/models/z3.md).

A question about what is required becomes a question about what is possible.
To determine whether `a = c` is required,
Z3 is asked whether `a = c` can be false while every commitment holds.
If it cannot be false, `a = c` is required.
If it cannot be true, `a = c` is forbidden.
If both are possible, `a = c` is undetermined.

Undetermined and unknown are different.
**Undetermined** describes the commitments:
both answers remain possible.
**Unknown** describes the solver:
it did not reach an answer.
The models report a solver result of unknown as unresolved,
never as undetermined.

### Two Readings of Required

Lean defines required by a recipe:
two things are required to be identical when a finite chain
of declared "same" pairs connects them.
A theorem (`PS.THM.REQUIRED_IFF_ALL_ADMISSIBLE`) states that the recipe
agrees with a second reading:
the two things are identical in every grouping
that respects the commitments.
Forbidden and undetermined have matching theorems
(`PS.THM.FORBIDDEN_IFF_ALL_ADMISSIBLE`, `PS.THM.UNDETERMINED_IFF`).

The Z3 models compute both readings separately.
Z3 considers every grouping and never uses the recipe.
A short Python program follows the recipe and never searches.
Each scenario file records the expected status of each claim
under each reading,
and a claim passes only when each reading matches its expected status.
Without a class limit, the two expected statuses are the same.
Under a class limit they differ by design,
because the recipe cannot see the limit.

### What Was Checked

- The number of valid groupings of one to four things
  matches the Bell numbers (1, 2, 5, 15),
  which supports that "every grouping" is encoded correctly.
- Scenario files cover forced and undetermined pairs,
  contradictory commitments,
  and the same commitments with and without a class limit.
- Every combination of same and distinct declarations
  on three things (64 in total) gives the same status from Z3 and from the recipe.
- With class limits of one, two, and three,
  the tests check `PS.THM.CONSISTENT_OF_ADMITS_CLASSES`,
  `PS.THM.REQUIRED_IMP_FORCED_SAME`,
  and `PS.THM.FORBIDDEN_IMP_FORCED_DISTINCT`.
  Under each limit, Z3 agrees exactly with a separate listing
  of every assignment of the things to at most `k` groups
  (the map into `Fin k` of `PS.DEF.ADMITS_CLASSES`),
  computed without Z3.
  When the limit is as large as the set, it cannot bind,
  and Z3 and the recipe must agree exactly.

### What Was Learned

**Contradictory commitments.**
In Lean, every pair is forbidden when the commitments contradict themselves,
which is true but hides the cause.
The models report inconsistent instead.

**Class limits.**
Suppose `0 ≠ 1`, `1 ≠ 2`, and at most two groups are allowed.
Then `0` and `2` must share a group,
because nowhere else is left for them
(`PS.THM.PATH_DISTINCT_FORCED_SAME`).
Without the limit, `0 = 2` is not required
(`PS.THM.PATH_DISTINCT_NOT_REQUIRED`).
The chain recipe cannot see a limit,
so Z3 is what exposes the difference.

**Different words under a limit.**
Under a class limit, the statuses are forced same,
forced distinct, and open (`ForcedSame`, `ForcedDistinct`, `OpenUnder`).
Required implies forced same, but not the reverse,
so the plain words would overstate what was shown.

**Limits that cannot be met.**
Commitments can be consistent and still fit no grouping within the limit.
Three things declared pairwise distinct cannot fit in two groups
(`PS.THM.NOT_ADMITS_TWO_CLASSES_OF_TRIANGLE`).
The scenario `triangle-two-classes` reports this as no interpretation.

**Graph coloring.**
A class limit is a coloring problem.
Distinct pairs act as edges, and `k` groups means `k` colors.
For two groups this is the parity law:
an odd cycle of distinctions cannot be two-colored.
NP-completeness for limits above two is documented
but not formalized.

### What This Adds

- An independent reading of the definitions.
  A disagreement may reveal a discrepancy between
  a formal definition, its computational encoding,
  and its intended interpretation.
- Runnable examples with recorded expectations and a fixed random seed,
  with the Z3 version printed on each run,
  so that any reader can reproduce them.
- A low-cost way to look for counterexamples
  before a theorem is formalized.

### Limits of the Evidence

Agreement on finite cases is evidence, not proof.
Results hold for the declared set size and class limit.
Lean remains authoritative.
A disagreement calls for investigating both the theory and the encoding.

### Run the Scenarios

```shell
uv run python -m se_theory_persistence.models.z3.run_scenarios
```

Scenario files are under
`src/se_theory_persistence/models/z3/scenarios/`.
