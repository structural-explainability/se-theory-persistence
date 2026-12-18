"""encoding.py

Z3 encoding of persistence commitments, and an independent computation of
the same statuses from the Lean definitions.

Lean definitions (reference/persistence-predicates.toml):
    PS.DEF.ADMISSIBLE, PS.DEF.CONSISTENT, PS.DEF.REQUIRED,
    PS.DEF.FORBIDDEN, PS.DEF.UNDETERMINED
Lean theorems linking the two readings (reference/persistence-theorems.toml):
    PS.THM.REQUIRED_IFF_ALL_ADMISSIBLE, PS.THM.FORBIDDEN_IFF_ALL_ADMISSIBLE,
    PS.THM.UNDETERMINED_IFF
Class limit (optional, per scenario):
    PS.DEF.AT_MOST_CLASSES, PS.DEF.FORCED_SAME, PS.DEF.FORCED_DISTINCT,
    PS.DEF.OPEN_UNDER, PS.DEF.ADMITS_CLASSES, PS.THM.REQUIRED_IMP_FORCED_SAME,
    PS.THM.FORBIDDEN_IMP_FORCED_DISTINCT, PS.THM.CONSISTENT_OF_ADMITS_CLASSES

Two readings of status are computed and compared:
    z3_status    "every admissible relation", searched with Z3.
    lean_status  the generated-identity definitions of Required and Forbidden.

With a class limit k, z3_status reads "every admissible relation with at most
k classes" and reports forced-same (ForcedSame), forced-distinct
(ForcedDistinct), or open-under (OpenUnder). When the commitments are
consistent but no relation meets the limit (AdmitsClasses fails), it reports
no-interpretation; ForcedSame and ForcedDistinct then both hold vacuously.
Inconsistent still means no admissible relation at all, limit or not.
lean_status ignores the limit, since generated identity cannot see it, and
still reports Required and Forbidden.

Variables and domains:
    One Boolean per ordered pair (x, y) of carrier elements.
    True means x and y are the same.
    With a class limit k, one integer per element in 0..k-1 (the map into
    Fin k of PS.DEF.AT_MOST_CLASSES); x and y are the same exactly when
    their integers are equal.

Analysis bound:
    The finite carrier declared in each scenario.

Limitation:
    Agreement on finite scenarios does not establish the Lean theorems.
    A disagreement calls for investigating both the theory and the encoding.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import itertools
from pathlib import Path
import tomllib

import z3

SCENARIO_SCHEMA = "se-z3-scenario-1"

Pair = tuple[str, str]
Relation = dict[Pair, z3.BoolRef]


class Status(Enum):
    """Status of a pair under the Z3 encoding and Lean definitions."""

    REQUIRED = "required"
    FORBIDDEN = "forbidden"
    UNDETERMINED = "undetermined"
    INCONSISTENT = "inconsistent"
    UNRESOLVED = "unresolved"
    FORCED_SAME = "forced-same"
    FORCED_DISTINCT = "forced-distinct"
    OPEN_UNDER = "open-under"
    NO_INTERPRETATION = "no-interpretation"


# Without a class limit, the three outcomes of a consistent check.
UNLIMITED = (Status.REQUIRED, Status.FORBIDDEN, Status.UNDETERMINED)
# With a class limit, the same three outcomes under the limit.
LIMITED = (Status.FORCED_SAME, Status.FORCED_DISTINCT, Status.OPEN_UNDER)

# Guard literal for the class limit. Checks assume it only when a limit is set,
# so the same solver can tell inconsistent from no-interpretation.
LIMIT = z3.Bool("class_limit")


@dataclass(frozen=True)
class Commitments:
    """Commitments of a scenario, specifying which pairs are the same or distinct.

    max_classes, when set, is the constraint AtMostClasses k on interpretations.
    Only the Z3 reading uses it.
    """

    carrier: tuple[str, ...]
    same: tuple[Pair, ...] = ()
    distinct: tuple[Pair, ...] = ()
    max_classes: int | None = None


@dataclass(frozen=True)
class Claim:
    """A claim about the status of a specific pair.

    expected is the Z3 status. expected_lean is the Lean status. Without a
    class limit it defaults to expected. With one the readings use different
    names, so a scenario must give it.
    """

    pair: Pair
    expected: Status
    expected_lean: Status


@dataclass(frozen=True)
class Scenario:
    """A scenario containing commitments, claims, and associated metadata."""

    id: str
    question: str
    lean: tuple[str, ...]
    seed: int
    commitments: Commitments
    claims: tuple[Claim, ...]
    limitations: str = ""


@dataclass(frozen=True)
class Result:
    """The result of evaluating a claim under both Z3 and Lean definitions."""

    pair: Pair
    expected: Status
    expected_lean: Status
    z3: Status
    lean: Status

    @property
    def ok(self) -> bool:
        """Check if the Z3 and Lean statuses match their expected statuses."""
        return self.z3 == self.expected and self.lean == self.expected_lean


# === Z3 encoding (reads: every admissible relation) ===


def make_relation(carrier: tuple[str, ...]) -> Relation:
    """Create a Z3 relation for all pairs in the carrier."""
    return {(x, y): z3.Bool(f"same_{x}_{y}") for x in carrier for y in carrier}


def admissibility(rel: Relation, carrier: tuple[str, ...]) -> list[z3.BoolRef]:
    """Generate Z3 constraints enforcing equivalence relation properties: reflexive, symmetric, transitive."""
    constraints = [rel[x, x] for x in carrier]
    for x, y in itertools.product(carrier, repeat=2):
        constraints.append(z3.Implies(rel[x, y], rel[y, x]))
    for x, y, w in itertools.product(carrier, repeat=3):
        constraints.append(z3.Implies(z3.And(rel[x, y], rel[y, w]), rel[x, w]))
    return constraints


def class_limit(rel: Relation, carrier: tuple[str, ...], k: int) -> list[z3.BoolRef]:
    """PS.DEF.AT_MOST_CLASSES: rel is equality of values of some map into Fin k."""
    cls = {x: z3.Int(f"class_{x}") for x in carrier}
    constraints = [z3.And(0 <= cls[x], cls[x] < k) for x in carrier]
    for x, y in itertools.product(carrier, repeat=2):
        constraints.append(rel[x, y] == (cls[x] == cls[y]))
    return constraints


def build_solver(c: Commitments) -> tuple[z3.Solver, Relation]:
    """Build a Z3 solver with the admissibility constraints and the scenario's commitments.

    A class limit is added behind the guard LIMIT; see z3_status.
    """
    rel = make_relation(c.carrier)
    solver = z3.Solver()
    solver.add(*admissibility(rel, c.carrier))
    if c.max_classes is not None:
        solver.add(
            z3.Implies(LIMIT, z3.And(*class_limit(rel, c.carrier, c.max_classes)))
        )
    for x, y in c.same:
        solver.add(rel[x, y])
    for x, y in c.distinct:
        solver.add(z3.Not(rel[x, y]))
    return solver, rel


def z3_status(
    solver: z3.Solver, rel: Relation, pair: Pair, limited: bool = False
) -> Status:
    """Determine the status of a pair under the Z3 encoding.

    limited says whether the solver was built with a class limit. If so, the
    pair is read under the limit and reported with the LIMITED names.
    """
    claim = rel[pair]
    base = solver.check()
    if base == z3.unsat:
        return Status.INCONSISTENT
    if base == z3.unknown:
        return Status.UNRESOLVED

    assumptions = [LIMIT] if limited else []
    same, distinct, open_ = LIMITED if limited else UNLIMITED
    if limited:
        within = solver.check(*assumptions)
        if within == z3.unsat:
            return Status.NO_INTERPRETATION
        if within == z3.unknown:
            return Status.UNRESOLVED

    claim_result = solver.check(*assumptions, claim)
    negation_result = solver.check(*assumptions, z3.Not(claim))

    if claim_result == z3.unknown or negation_result == z3.unknown:
        return Status.UNRESOLVED
    if claim_result == z3.sat and negation_result == z3.unsat:
        return same
    if claim_result == z3.unsat and negation_result == z3.sat:
        return distinct
    if claim_result == z3.sat and negation_result == z3.sat:
        return open_
    raise RuntimeError("Commitments are satisfiable but both queries are unsat.")


# === Lean definitions (reads: generated identity) ===


def generated(c: Commitments) -> dict[str, str]:
    """Class label for each element under the equivalence generated by same."""
    parent = {x: x for x in c.carrier}

    def find(x: str) -> str:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x, y in c.same:
        parent[find(x)] = find(y)
    return {x: find(x) for x in c.carrier}


def consistent(c: Commitments) -> bool:
    """PS.DEF.CONSISTENT: no distinct pair is generated-identical."""
    classes = generated(c)
    return all(classes[a] != classes[b] for a, b in c.distinct)


def required(c: Commitments, pair: Pair) -> bool:
    """PS.DEF.REQUIRED: the pair is generated-identical."""
    classes = generated(c)
    return classes[pair[0]] == classes[pair[1]]


def forbidden(c: Commitments, pair: Pair) -> bool:
    """PS.DEF.FORBIDDEN: asserting the pair identical makes the commitments inconsistent."""
    extended = Commitments(c.carrier, c.same + (pair,), c.distinct, c.max_classes)
    return not consistent(extended)


def lean_status(c: Commitments, pair: Pair) -> Status:
    """Status from the Lean definitions.

    Inconsistent commitments are reported as inconsistent. Lean's Forbidden
    holds for every pair in that case (PS.THM.FORBIDDEN_IFF_ALL_ADMISSIBLE).
    A class limit is ignored here.
    """
    if not consistent(c):
        return Status.INCONSISTENT
    if required(c, pair):
        return Status.REQUIRED
    if forbidden(c, pair):
        return Status.FORBIDDEN
    return Status.UNDETERMINED


# === Scenarios ===


def load_scenario(path: Path) -> Scenario:
    """Load a scenario from a TOML file."""
    with path.open("rb") as f:
        data = tomllib.load(f)
    if data.get("schema") != SCENARIO_SCHEMA:
        raise ValueError(f"{path}: expected schema {SCENARIO_SCHEMA!r}")

    carrier = tuple(data["carrier"])
    same = tuple((x, y) for x, y in data.get("same", []))
    distinct = tuple((x, y) for x, y in data.get("distinct", []))
    max_classes = data.get("max_classes")
    if max_classes is not None and (type(max_classes) is not int or max_classes < 1):
        raise ValueError(f"{path}: max_classes must be a positive integer")
    if max_classes is not None and any(
        "expected_lean" not in cl for cl in data["claim"]
    ):
        raise ValueError(
            f"{path}: every claim needs expected_lean when max_classes is set"
        )
    claims = tuple(
        Claim(
            (cl["pair"][0], cl["pair"][1]),
            Status(cl["expected"]),
            Status(cl.get("expected_lean", cl["expected"])),
        )
        for cl in data["claim"]
    )

    names = set(carrier)
    for x, y in (*same, *distinct, *(cl.pair for cl in claims)):
        if x not in names or y not in names:
            raise ValueError(f"{path}: {x!r} or {y!r} is not in the carrier")

    return Scenario(
        id=data["id"],
        question=data.get("question", ""),
        lean=tuple(data.get("lean", [])),
        seed=data.get("seed", 0),
        commitments=Commitments(carrier, same, distinct, max_classes),
        claims=claims,
        limitations=data.get("limitations", ""),
    )


def evaluate(scenario: Scenario) -> list[Result]:
    """Evaluate all claims in a scenario and return the results."""
    z3.set_param("smt.random_seed", scenario.seed)
    solver, rel = build_solver(scenario.commitments)
    limited = scenario.commitments.max_classes is not None
    return [
        Result(
            pair=claim.pair,
            expected=claim.expected,
            expected_lean=claim.expected_lean,
            z3=z3_status(solver, rel, claim.pair, limited),
            lean=lean_status(scenario.commitments, claim.pair),
        )
        for claim in scenario.claims
    ]
