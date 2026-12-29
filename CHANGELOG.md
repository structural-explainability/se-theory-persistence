# Changelog

<!-- markdownlint-disable MD024 -->

All notable changes to this project will be documented in this file.

The format is based on **[Keep a Changelog](https://keepachangelog.com/en/1.1.0/)**
and this project adheres to **[Semantic Versioning](https://semver.org/spec/v2.0.0.html)**.

---

## [Unreleased]

---

## [0.11.0] - 2026-12-29

### Added

- Checks that `Reach`, `Generated`, and `SymmStep` keep their names, arguments,
  and dot notation (`SETest.Persistence.Generated`).
- Notes citing the related Mathlib results in the documentation of
  `Commitment.Cardinality` and `Relation.Invariance`.

### Changed

- **`Reach`, `Generated`, and `SymmStep` are now other names for the closures
  `ReflTransGen`, `EqvGen`, and `SymmGen` of `MathlibMini.Relation`**, which are
  proved to agree with Mathlib's. They relate the same pairs as before.
  Their names, research IDs, and theorems are unchanged, and so are the arguments
  of `Reach.refl`, `Reach.tail`, `Generated.rel`, `Generated.refl`,
  `Generated.symm`, and `Generated.trans`, which are now theorems.
  To migrate, update proofs by `induction` or `cases` on a `Generated`
  hypothesis, because the cases now name the related elements first:

  | Before | After |
  | ------ | ----- |
  | `rel h` | `rel _ _ h` |
  | `symm _ ih` | `symm _ _ _ ih` |
  | `trans _ _ ih1 ih2` | `trans _ _ _ _ _ ih1 ih2` |

  Cases on `Reach` are unchanged. Names that Lean generated for the earlier
  definitions, such as `Generated.rec`, are gone; use `MathlibMini.Relation.EqvGen.rec`.
- Updated `mathlib-mini` to v0.3.0. Its set-builder notation is now scoped, so
  a file that writes `{ x | p x }` needs `open scoped MathlibMini`.
- Updated Lean to v4.37.1 in the library and `lint/`, with Batteries v4.37.0
  in `lint/`.
- Batteries stays at v4.37.0 with Lean v4.37.1. Batteries has no v4.37.1 tag,
  and v4.37.0 builds and lints without warnings on Lean v4.37.1.
- The lint driver imports `Batteries.Linter` in place of the deprecated
  `Batteries.Tactic.Lint`, and no longer has a `module` header.
  It now also checks theorem proofs and the bodies of
  definitions that are not exposed, which the header hid from
  the linters. The list of linters is unchanged. One of them,
  `unusedHavesSuffices`, finds nothing at present, because Batteries has turned
  its test off.

---

## [0.10.0] - 2026-12-27

### Added

- Leanguish pages on the documentation site, one for each Lean file,
  updated after every push.
- Introduction and recommended starting points for the Leanguish pages,
  in `reference/leanguish.toml`.
- **Finite commitment checks** (`SE.Persistence.Commitment.Finite`): `requiredCheck`,
  `consistentCheck`, `forbiddenCheck`, and `undeterminedCheck` compute the commitment
  statuses from finite lists of pairs. Each is proved to agree with its definition for
  every pair of lists, including inconsistent commitments.
  Existing definitions are unchanged. Examples in `SETest.Persistence.Finite`.

---

## [0.9.0] - 2026-12-24

### Added

- **Adding one commitment** (`SE.Persistence.Commitment.Addition`): `Joins` (`PS.DEF.JOINS`) and
  `CarriesDistinction` (`PS.DEF.CARRIES_DISTINCTION`), with exact conditions for one added commitment to settle an
  undetermined pair. Asserting two states the same can establish that two others are distinct
  (`forbidden_extend_same_iff`, `exists_same_commitment_forbids`); the research plan's R4.4 had omitted this case.
- **Settling a pair by queries** (`SE.Persistence.Commitment.Query`): `MaySettle` and `GuaranteesSettlement` separate
  queries whose answers may settle a claim from queries that settle it whatever the admissible answers. With no limit
  on the number of individuals, a guarantee needs a query joining the two classes
  (`guaranteesSettlement_iff_exists_joins`). With at most two individuals, indirect queries can suffice
  (`guaranteesSettlement_twoClasses_iff`). With three, neither rule is exact
  (`threeClasses_connected_not_guarantees`, `threeClasses_guarantees_not_joins`); a characterization is open.
  Queries are fixed in advance and answered truthfully.
- Existing definitions are unchanged. Examples in `SETest.Persistence.Addition` and `SETest.Persistence.Query`.

### Changed

- Updated the shared Lean workflows, `rel.ps1`, and Markdown lint settings.

---

## [0.8.0] - 2026-12-21

### Added

- **Commitment closure and localized contradiction** (`SE.Persistence.Commitment.Closure`):
  `TransferredDistinct` (`PS.DEF.TRANSFERRED_DISTINCT`) and `Contradicted` (`PS.DEF.CONTRADICTED`), with
  `generated_extend_iff`, `forbidden_iff_contradiction_or_transferredDistinct` (constructive) and its classical form,
  `forbidden_of_transferredDistinct`, `forbidden_iff_transferredDistinct_of_consistent`, `forbidden_of_contradiction`,
  `forbidden_of_not_consistent`, `not_consistent_iff_contradiction`, `Contradicted.of_generated`,
  `consistent_iff_forall_not_contradicted`, `generated_and_transferredDistinct_iff`, and `pathDistinct_open_by_closure`.
  Existing definitions are unchanged. Finite examples in `SETest.Persistence.Closure`. A new Refinery scenario,
  `localized_contradiction`, observed all ten values predicted from the localization theorem before it was run.

- **Refinery models** (`src/se_theory_persistence/models/refinery/`): partial models
  checked by se-formal-model-kit-java 0.2.0 or later (needs Java 25 or
  later). Expected outcomes were written before the first run;
  every task was observed as predicted.
  - **Experiment 03, status as four-valued propagation.** On the forced-distinction
    carrier, propagation of the equivalence laws gives `true` exactly for Required,
    `false` for Forbidden, and `unknown` for Undetermined, and generation over
    admissible relations agrees pair by pair (3 admissible relations).
    Under inconsistent commitments, Refinery's `error` is confined to the
    contradicted class, while Lean's Forbidden holds for every pair.
    Under a two-class limit, propagation leaves s0~s2 `unknown` although
    generation shows it forced same: `unknown` is not `OpenUnder`.
  - **Experiment 04, retrospective and prospective.** A recorded fork (unknown
    same-commitments, observer separation) and a proposed fork (required
    distinction, continuation requirement as Gamma) are decided by the same
    judgments; the only difference comes from Gamma. A proposal routed through
    a state that may never exist shows statuses that depend on existence,
    which Persistence, with a fixed carrier, cannot state
    (se-theory-individuation states them through eligible domains).
  - Open questions for review: localized inconsistency, warrant of proposed
    commitments, and completeness of the propagation rules as a possible Lean
    statement. Existence-relative status is resolved through
    se-theory-individuation's `IND.DEF.WITHIN` (theoretical finding), supported
    by that repository's Refinery models (computational evidence). Domain
    eligibility remains the responsibility of Individuation; Persistence retains
    its fixed-carrier semantics.

### Changed

- **Semantic readability (breaking for Lean names; citation IDs unchanged).**
  Lean identifiers now say what they mean. Every `cite_id`, every
  `RR.DEFINES` annotation, every registry `id`, and the `Spec.lean`
  citation inventory are unchanged; each citation ID still names the same
  declaration. Definitions and theorem statements are unchanged up to the
  renames below.
  - `Classification.IsPrs` → `Classification.IsIdentityPreserving` (`PS.DEF.IS_PRS`)
  - `Classification.IsBrk` → `Classification.IsIdentityBreaking` (`PS.DEF.IS_BRK`)
  - `Classification.stepRel` → `Classification.preservingStep` (`PS.DEF.STEP_REL`)
  - `Classification.stepBrk` → `Classification.breakingStep` (`PS.DEF.STEP_BRK`)
  - `not_isPrs_of_isBrk` → `not_isIdentityPreserving_of_isIdentityBreaking`,
    `identityRel_eq_of_prs_iff` → `identityRel_eq_of_isIdentityPreserving_iff`,
    `invariant_of_prs_subset` → `invariant_of_isIdentityPreserving_subset`,
    `prs_difference_of_nonCollapsing` → `isIdentityPreserving_difference_of_nonCollapsing`,
    `not_identityRel_of_stepBrk_free` → `not_identityRel_of_breakingStep_free`,
    `stepBrk_not_separating` → `breakingStep_not_separating`,
    `applicable_of_isPrs` → `applicable_of_isIdentityPreserving`,
    `applicable_of_isBrk` → `applicable_of_isIdentityBreaking`, and
    `survives_of_stepRel` → `survives_of_preservingStep` (all in `Classification`).
  - Unchanged: the classification values `ign`, `prs`, `brk` (paper notation
    IGN, PRS, BRK), and `coarse_eq_prs_iff` and `coarse_eq_brk_iff` (where `prs`
    and `brk` name those values).
- **American spelling: `Licence` → `License` (breaking for Lean names; citation IDs unchanged).**
  Citation IDs, `RR.DEFINES` annotations and registry `id`s keep the published `LICENCE` / `Licence` spelling.
  - Module `SE.Persistence.Relation.Licence` → `SE.Persistence.Relation.License`.
  - `Licence` → `License`; its members `identityRel`, `identityRel_equivalence`, `OperatorLevelOn`
    and `exists_licensed_step_witness` keep their names.
  - `Licence.stepRel` → `License.licensedStep` (`PS.DEF.LICENCE_STEP_REL`), matching
    `Classification.preservingStep`.
  - `Classification.toLicence` → `Classification.toLicense`, and likewise `toLicence_identityRel`
    and `toLicence_operatorLevelOn`; `toLicence_stepRel` → `toLicense_licensedStep`.
- **Statement parameters.** `Classification` declarations name their parameters
  `classification`, `transformation`, and `dynamics` instead of `c`, `t`, and
  `d`. The private pair `(t, false)`, `(t, true)` of the free dynamics keeps
  `t`. Commitment-calculus notation (`P`, `D`, `E`, `Γ`, `π`) is unchanged.
- **Parallel English.** Docstrings of the classification, survival, identity
  relation, breakage, invariance, non-collapse, observability, and observed
  commitment declarations now state the formal statement with its quantifiers
  and conditions, using "for every", "there exists at least one ... such that",
  "if ... then", "if and only if", and "it is not the case that". Registry
  descriptions follow the new docstrings, and 30 registry display names that
  were abbreviations (for example "Is prs", "Step brk", "Identity rel") are
  written out.

---

## [0.7.0] - 2026-12-19

### Highlights

- **Three computational representations agree.** Z3 and the Lean
  definitions give the same commitment statuses on every recorded scenario and
  on every commitment set over three elements. Alloy gives the same statuses on
  the recorded scenarios and finds no counterexample to the commitment
  theorems within five states. This is finite evidence; Lean remains
  authoritative.
- **Each commitment theorem depends on all three properties of an
  equivalence.** Experiment 02 weakens admissibility one property at a time
  and finds the smallest carrier on which each theorem fails.
- **One dependence disappears under consistency.** Explaining why Forbidden
  needed two states without reflexivity led to a new Lean theorem: under
  consistent commitments, Forbidden does not need reflexivity.
- **Pairwise statuses do not compose.** Two identifications that are each
  undetermined can be jointly forbidden, so individually permissible identity
  decisions need not be jointly permissible.

### Added

- **Z3 models** (`src/se_theory_persistence/models/z3/`): finite scenarios that
  compute each claim's status two ways, with Z3 over every admissible relation
  and from the Lean definitions of Required and Forbidden, and compare both
  against expected statuses.
- **Class limit:** scenarios may set `max_classes`. Z3 then reads the claim
  under `AtMostClasses` and reports forced-same, forced-distinct, open-under,
  or no-interpretation; the Lean definitions ignore the limit.
- **Scenarios:** forced distinction, inconsistent commitments, no class limit,
  class limit (`PS.THM.PATH_DISTINCT_FORCED_SAME`,
  `PS.THM.PATH_DISTINCT_NOT_REQUIRED`), and a triangle in two classes
  (`PS.THM.NOT_ADMITS_TWO_CLASSES_OF_TRIANGLE`).
- **Encoding checks** (`tests/test_encoding.py`): admissible relations counted
  against Bell numbers, every scenario, and every commitment set on three
  elements, with and without class limits of 1, 2, and 3.
- **Alloy models** (`src/se_theory_persistence/models/alloy/`): a shared
  `commitments` module and bounded checks of the commitment theorems over
  every commitment set and candidate relation on up to five states,
  including `PS.THM.REQUIRED_IFF_ALL_ADMISSIBLE` and
  `PS.THM.FORBIDDEN_IFF_ALL_ADMISSIBLE` (each as a forward direction plus a
  converse witness), the class-limit scenario
  (`PS.THM.PATH_DISTINCT_FORCED_SAME`, `PS.THM.PATH_DISTINCT_NOT_REQUIRED`),
  and the forced-distinction and inconsistent-commitments scenarios, which
  repeat the first Z3 experiments and read each status both through every
  admissible relation and from the Lean definitions.
  Each model with an admissible relation includes a negative control that
  must produce a counterexample.
- **Alloy experiment 02, assumption sensitivity**
  (`assumption_sensitivity.als`): the forward directions of
  `PS.THM.CONSISTENT_OF_ADMISSIBLE`, `PS.THM.REQUIRED_IFF_ALL_ADMISSIBLE`, and
  `PS.THM.FORBIDDEN_IFF_ALL_ADMISSIBLE` each fail when admissibility drops
  transitivity, symmetry, or reflexivity, with the smallest failing carrier
  bracketed for each case.
- `SE.Persistence.not_mem_of_forbidden_symm_trans`
  (`PS.THM.NOT_MEM_OF_FORBIDDEN_SYMM_TRANS`): under consistent commitments, a
  symmetric, transitive relation containing P and no pair of D separates every
  forbidden pair, so the forward direction of
  `PS.THM.FORBIDDEN_IFF_ALL_ADMISSIBLE` does not need reflexivity.
  `not_mem_of_forbidden_symm_trans_of_irrefl` proves it from the weaker
  hypothesis that no pair asserted distinct is reflexive.
  Motivated by experiment 02, whose checks restricted to consistent
  commitments show this is the only dependence that disappears.
- **Joint choices** (`forced_distinction.als`): two pairs that are each
  undetermined cannot both be identified, so pairwise statuses do not compose.
- **CI-Formal-Models workflow** (`.github/workflows/ci-formal-models.yml`):
  downloads the latest se-formal-model-kit-java release and runs
  `java -jar se-formal-model-kit-java.jar check`, uploading the JSON results.

### Changed

- Updated supporting files with `uvx pup-up@0.3.1`.

### Planned

- Carrier-sensitive comparison of identity relations across distinct carriers and dynamics
- Further investigation of contextual and history-dependent continuation licensing

---

## [0.6.1] - 2026-10-30

### Updated

- Updated the Lean toolchain (see `lean-toolchain`).
- `rel.ps1`: added `lake clean`, a `leanchecker` kernel re-check, an axiom
  audit (`propext`, `Classical.choice`, `Quot.sound` only),
  `CITATION.cff` validation, and Markdown lint.
- `ci-lean.yml`: added the same checks plus SE manifest validation, and
  cancellation of superseded runs on the same branch.

---

## [0.6.0] - 2026-10-26

### Updated

- moved out lint/
- replaced Mathlib with MathlibMini
- minor documentation updates
- partial uvx pup-up of supporting files
- clarifications
- Updated license notice.
- Added headers to Lean files.

---

## [0.5.0] - 2026-10-17

### Added

- **Identity commitment calculus:** consistency and admissibility of identity relations under required-same and required-distinct commitments, with finite-chain explanations.
- **Identity statuses:** required, forbidden, and undetermined judgments, with semantic characterizations, monotonicity, and derived distinctions.
- **Cardinality constraints:** bounded identity classes, including additional forced identities and parity results for two-class models.
- **Fork and merge theorems:** conditions under which competing continuations conflict with required distinctness.
- **Rule comparison:** localization of disagreements between sets of identity commitments.
- **Step-level licensing:** generalized preservation decisions beyond operator-level classification, with the existing classification model as a special case.
- **Observation bridge:** characterization of presentation soundness through distinctness constraints, keeping completeness separate.

### Notes

- Existing classification and observability interfaces remain unchanged.
- History-dependent licensing requires history to be represented in the state.
- NP-completeness for fixed class limits above two is documented but not formalized.
- New theorem identifiers await registry, specification, reference, and conformance integration.

---

## [0.4.0] - 2026-10-16

### Changed

- Persistence no longer depends on the Transformation theory; it now depends
  only on Mathlib
- Removed the Transformation requirement from `lakefile.toml`, `lake-manifest.json`
  and `SE_MANIFEST.toml`

### Removed

- SE.Persistence.Reference.Lift (moved to the new
  se-theory-transformation-persistence package, module family
  SE.TransformationPersistence, with its declarations unchanged in the
  SE.Persistence namespace)
- The lift conformance guards `liftFamily_coarse_all` and `liftKind_coarse_all`
  from SE.Persistence.Conformance, and the lift checks in SETest
- The reference entries and citation constants for `liftFamily`, `liftKind`,
  `liftFamily_pattern_eq` and `liftKind_pattern_eq`

---

## [0.3.0] - 2026-10-16

### Added

- SE.Persistence.Relation.Observability

### Changed

- Moved to 3.14 from 3.15 for zensical docs
- Updated tooling

---

## [0.2.0] - 2026-10-06

### Added

- Generic observational equivalence and the full characterization of generated
  equivalence by all step invariants, including the classification-level result.
- Preservation equivalence and observational completeness via invariant
  saturation, without selecting carrier or identity basis semantics.

---

## [0.1.1] - 2026-10-06

### Fixed

- Aligned the semantic Transformation dependency declaration with the existing
  `v0.5.1` Lake pin and documented the taxonomy-only integration boundary.
- Corrected reference-tool command names, public-source and clone paths, the
  documentation workflow link, and the release-validation snapshot directory.
- Removed the manifest summary's unsupported admissibility qualifier; formal
  definitions and proofs are unchanged.

---

## [0.1.0] - 2026-10-03

### Added

- Initial Lean 4 formalization of foundational persistence theory under `SE.Persistence`.
- `ClassificationValue` (`ign`, `prs`, `brk`) and `Classification`, which records
  applicability and class together as `T → Option ClassificationValue`.
  Inapplicable is the absence of a value, so it is structurally distinct from `ign`.
- `Classification.coarse`, the total matrix that sends inapplicable to `ign`, with
  proofs that it preserves the preserving and breaking sets.
- `Dynamics` and `freeDynamics`, with the generic closures `Reach` (directed) and
  `Generated` (equivalence).
- Directed survival (`Survives`), the identity relation (`identityRel`), breakage
  (`stepBrk`), and persistence invariants (`Invariant`).
- Theorems: `identityRel` is an equivalence generated only by preserving steps;
  survival implies identity; invariance under preserving steps is respect for the
  identity relation; classifications with equal preserving sets never separate,
  and on the free dynamics the converse holds; survival is strictly weaker than
  the identity relation; a breaking step can connect identity-related states.
- `SE.Persistence.Reference.Lift`, which lifts family-level and kind-level
  classifications to operator codes through the Transformation theory.
- `Registry` and `Conformance` finite guards, `Spec` citation identifiers, and the
  Lean test suite under `SETest/Persistence`.
- Reference artifacts: `theory-reference.toml` and the type, vocabulary,
  predicate, and theorem registries.

### Notes

- Persistence depends only on the Transformation theory, and only through `Lift`.
- Persistence defines no identity regimes, regime profiles, carriers, or
  admissibility notion. Those belong downstream.

---

## Notes on versioning and releases

- We use **SemVer**:
  - **MAJOR** - breaking changes
  - **MINOR** - backward-compatible additions
  - **PATCH** - fixes, documentation, tooling
- Versions are driven by git tags.
- Tag `vX.Y.Z` to release.
- During `0.x` development, breaking formal-surface changes
  may occur in a **MINOR** release.

## Release Procedure (Required)

Follow these steps exactly when creating a new release.

### One-Time Zenodo Authorization

1. Sign in to Zenodo.
2. Open your profile menu in the upper-right.
3. Select GitHub.
4. Click Sync now.
5. Find structural-explainability/ this repo.
6. Turn on the repository toggle/slider.
7. Refresh the page and confirm it appears as enabled.
8. Zenodo will ingest future GitHub Releases from this repo.

### Task 1. Update release metadata (manual edits)

1.1. `CITATION.cff`: update version and date-released
1.2. `lakefile.toml`: update version
1.3. `CHANGELOG.md`: add section, move unreleased entries, update links
1.4. `pyproject.toml`: update `[tool.hatch]` `version.fallback-version`

### Task 2. Set Up and Validate

Recommended on Windows. Keep tools updated and check Markdown (requires extra tooling).

```shell
git update-git-for-windows
uv self update
uvx pup-clean@latest
uvx pup-clean@latest --delete
npx markdownlint-cli2 --fix
```

Required. Update GitHub Actions and
pin all action references to specific vx.y.z SHAs.
Then audit the resulting GitHub configuration
for security findings.
Informational/ignored and some suppressed are fine.

```shell
uvx gha-tools@latest autoupdate --pin=all -s specific --write .github/workflows
uvx zizmor@latest .github/
```

Always last. Get situated for release.
If Mac/linux, use `bash sit.sh`.

```shell
./rel.ps1
./sit.ps1
uvx cffconvert --validate
uvx --with packaging validate-pyproject pyproject.toml
uvx se-manifest-schema validate-manifest --strict
```

Review all generated and modified files before committing.

### Task 3. Git Add-Commit-Push, Then Tag

```shell
git add -A
git commit -m "Prep X.Y.Z"
git push -u origin main
```

Verify actions run on GitHub. After success:

```shell
git tag vX.Y.Z -m "X.Y.Z"
git push origin vX.Y.Z
```

### Task 4. Verify the Release and Zenodo archive

The release-on-tag workflow publishes a GitHub Release
for MAJOR and MINOR tags only (vX.Y.0).
PATCH tags (vX.Y.Z, Z > 0) stay as tags.

To verify:

```shell
gh release view vX.Y.Z  # confirm Release exists with notes + artifacts
gh run list --workflow=release-pypi.yml   # confirm the workflow succeeded
```

If Zenodo archiving is enabled, confirm that the release has a
version-specific DOI and is linked to the repository's concept DOI.
Record the DOI in CITATION.cff only when it has been assigned and verified.

```shell
uvx --from se-manifest-schema se-manifest check-version --require-tag
```

Confirms CITATION.cff version matches the pushed git tag.
Run this after `git push origin vX.Y.Z`; it will fail before that point.

## Only As Needed (delete a tag)

```shell
git tag -d vX.Y.Z
git push origin :refs/tags/vX.Y.Z
```

## Links

[Unreleased]: https://github.com/structural-explainability/se-theory-persistence/compare/v0.11.0...HEAD
[0.11.0]: https://github.com/structural-explainability/se-theory-persistence/releases/tag/v0.11.0
[0.10.0]: https://github.com/structural-explainability/se-theory-persistence/releases/tag/v0.10.0
[0.9.0]: https://github.com/structural-explainability/se-theory-persistence/releases/tag/v0.9.0
[0.8.0]: https://github.com/structural-explainability/se-theory-persistence/releases/tag/v0.8.0
[0.7.0]: https://github.com/structural-explainability/se-theory-persistence/releases/tag/v0.7.0
[0.6.1]: https://github.com/structural-explainability/se-theory-persistence/releases/tag/v0.6.1
[0.6.0]: https://github.com/structural-explainability/se-theory-persistence/releases/tag/v0.6.0
[0.5.0]: https://github.com/structural-explainability/se-theory-persistence/releases/tag/v0.5.0
[0.4.0]: https://github.com/structural-explainability/se-theory-persistence/releases/tag/v0.4.0
[0.3.0]: https://github.com/structural-explainability/se-theory-persistence/releases/tag/v0.3.0
[0.2.0]: https://github.com/structural-explainability/se-theory-persistence/releases/tag/v0.2.0
[0.1.1]: https://github.com/structural-explainability/se-theory-persistence/releases/tag/v0.1.1
[0.1.0]: https://github.com/structural-explainability/se-theory-persistence/releases/tag/v0.1.0
