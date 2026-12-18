"""run_scenarios.py

Run Z3 scenarios and report observed against expected statuses.

Usage (from the repository root):
    uv run python -m se_theory_persistence.models.z3.run_scenarios
    uv run python -m se_theory_persistence.models.z3.run_scenarios src/se_theory_persistence/models/z3/scenarios/forced_distinction.toml

Each claim is evaluated two ways: with Z3 (every admissible relation) and from
the Lean definitions (generated identity). A claim passes when each matches
its expected status. Without a class limit the two expected statuses are the
same. With one, Z3 reads the limit and reports forced-same, forced-distinct,
open-under, or no-interpretation, while the Lean definitions ignore the limit.
The exit code is 1 if any claim fails.
"""

from pathlib import Path
import sys

import z3

from se_theory_persistence.models.z3.encoding import evaluate, load_scenario

SCENARIO_DIR = Path(__file__).parent / "scenarios"


def main(argv: list[str]) -> int:
    """Main entry point."""
    paths = [Path(a) for a in argv] or sorted(SCENARIO_DIR.glob("*.toml"))
    print(f"Z3 version: {z3.get_version_string()}")

    failures = 0
    for path in paths:
        scenario = load_scenario(path)
        print(f"\n{scenario.id} (seed {scenario.seed})")
        print(f"  question: {scenario.question}")
        print(f"  Lean declarations: {', '.join(scenario.lean)}")
        limit = scenario.commitments.max_classes
        if limit is not None:
            print(f"  class limit: at most {limit} (z3 only)")
        print(f"  {'claim':<10}{'expected':<34}{'z3':<19}{'reference':<14}result")
        for r in evaluate(scenario):
            label = f"{r.pair[0]}~{r.pair[1]}"
            expected = r.expected.value
            if r.expected_lean != r.expected:
                expected += f" / {r.expected_lean.value}"
            outcome = "ok" if r.ok else "FAIL"
            failures += 0 if r.ok else 1
            print(
                f"  {label:<10}{expected:<34}"
                f"{r.z3.value:<19}{r.lean.value:<14}{outcome}"
            )
        if scenario.limitations:
            print(f"  limitations: {scenario.limitations}")

    print(f"\nFailures: {failures}")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
