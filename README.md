# SE Theory: Persistence

[![Docs Site](https://img.shields.io/badge/docs-site-blue?logo=github)](https://structural-explainability.github.io/se-theory-persistence/)
[![Repo](https://img.shields.io/badge/repo-GitHub-black?logo=github)](https://github.com/structural-explainability/se-theory-persistence)
[![Tooling](https://img.shields.io/badge/python-3.15%2B-blue?logo=python)](./pyproject.toml)
[![License](https://img.shields.io/badge/license-Apache--2.0-yellow.svg)](./LICENSE)

[![CI-Lean](https://github.com/structural-explainability/se-theory-persistence/actions/workflows/ci-lean.yml/badge.svg?branch=main)](https://github.com/structural-explainability/se-theory-persistence/actions/workflows/ci-lean.yml)
[![CI](https://github.com/structural-explainability/se-theory-persistence/actions/workflows/ci-python-zensical.yml/badge.svg?branch=main)](https://github.com/structural-explainability/se-theory-persistence/actions/workflows/ci-python-zensical.yml)
[![Docs](https://github.com/structural-explainability/se-theory-persistence/actions/workflows/deploy-zensical-lean.yml/badge.svg?branch=main)](https://github.com/structural-explainability/se-theory-persistence/actions/workflows/deploy-zensical-lean.yml)
[![Links](https://github.com/structural-explainability/se-theory-persistence/actions/workflows/links.yml/badge.svg?branch=main)](https://github.com/structural-explainability/se-theory-persistence/actions/workflows/links.yml)

> Lean 4 formalization of foundational persistence theory
> for Structural Explainability (SE).

This repository formalizes persistence relations and identity-commitment reasoning.

For the full theory description, results, and limitations,
see [`docs/en/index.md`](./docs/en/index.md).

## Authority

Lean source files are authoritative for formal definitions, predicates, axioms,
theorems, proof obligations, and reference rules.

Reference artifacts under `reference/` and generated artifacts under
`data/` mirror the Lean public surface.
They do not define theory semantics independently of Lean.

The CI-Lean workflow builds the declared public Lean surface with
`lake build --wfail`,
failing on reported warnings, including `sorry`.
Successful compilation verifies formal declarations against their
stated assumptions; it does not establish the scientific adequacy
of those assumptions or interpretations.

The Z3 models under `src/se_theory_persistence/models/z3/` are checks,
not definitions.
They compare finite cases against the Lean definitions
and do not establish the Lean theorems.

The Alloy models under `src/se_theory_persistence/models/alloy/`
are also checks, not definitions.
They search every commitment set up to a stated scope
for counterexamples to the commitment theorems.
A missing counterexample is bounded evidence, not proof.
The CI-Formal-Models workflow runs them with
[se-formal-model-kit-java](https://github.com/structural-explainability/se-formal-model-kit-java).

The Refinery models under `src/se_theory_persistence/models/refinery/`
are checks on partial models, not definitions.
They compare four-valued propagation with generation on finite carriers,
and pair a retrospective with a prospective reading of the same judgments.
The same workflow runs them; they need Java 25 or later.

## Import

Downstream Lean projects should import the public surface:

```text
import SE.Persistence
```

The public import surface is curated in:

```text
SE/Persistence.lean
```

## Developer

Maintain:

- `lakefile.toml`
- `lean-toolchain`
- `reference/theory-reference.toml` - hand-maintained configuration
- `reference/*.toml` - reference source artifacts
- Lean source and RR traceability comments (`-- RR.DEFINES`, `-- RR.IMPLEMENTS`) - hand-maintained theory source

### Clone and Open Project in VS Code

Open a machine terminal where you want the project:

```shell
git clone https://github.com/structural-explainability/se-theory-persistence

cd se-theory-persistence
code .
```

### Setup and Run

Use VS Code Menu:
View / Command Palette / `Developer: Reload Window` to refresh.

```shell
.\sit.ps1
.\rel.ps1

# inspect shared theory-reference command surface
uvx se-theory-reference-kit@latest --help
uvx se-theory-reference-kit@latest validate --help
uvx se-theory-reference-kit@latest scaffold --help
uvx se-theory-reference-kit@latest export --help
uvx se-theory-reference-kit@latest catalog --help
uvx se-theory-reference-kit@latest inspect --help

# validate reference artifacts against the declared Lean public surface
uvx se-theory-reference-kit@latest validate
uvx se-theory-reference-kit@latest validate --strict

# scaffold reference artifacts from Lean public declarations
uvx se-theory-reference-kit@latest scaffold
uvx se-theory-reference-kit@latest scaffold --dry-run

# regenerate or check generated JSON artifacts from reference TOML
uvx se-theory-reference-kit@latest export
uvx se-theory-reference-kit@latest export --check

# build or verify the generated reference catalog
uvx se-theory-reference-kit@latest catalog
uvx se-theory-reference-kit@latest catalog --check

# inspect resolved repository configuration and reference declarations
uvx se-theory-reference-kit@latest inspect

# validate SE manifest file
uvx se-manifest-schema validate-manifest --path SE_MANIFEST.toml --strict

# run z3
uv run python -m se_theory_persistence.models.z3.run_scenarios

# run alloy and refinery (Java 21 or later for Alloy, 25 or later for Refinery;
# fetches the kit jar, which fetches Alloy and the Refinery libraries)
curl -fsSL -o se-formal-model-kit-java.jar https://github.com/structural-explainability/se-formal-model-kit-java/releases/latest/download/se-formal-model-kit-java.jar
java -jar se-formal-model-kit-java.jar check

# save progress
git add -A
git commit -m "update"
git push -u origin main
```

---

## Authority Manifest

[.accountability/surfaces.toml](./.accountability/surfaces.toml)

## Changelog

[CHANGELOG.md](./CHANGELOG.md)

## Citation

[CITATION.cff](./CITATION.cff)

## Documentation

[Documentation](https://structural-explainability.github.io/se-theory-persistence/)

## License

[Apache 2.0](./LICENSE)

## Repository Manifest

[SE_MANIFEST.toml](./SE_MANIFEST.toml)
