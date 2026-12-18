"""Encoding fidelity checks, run in the standard pytest flow.

Imports the models from the package under src/ (pytest setting: pythonpath = ["src"]).
"""

import itertools
from pathlib import Path

import pytest
import z3

from se_theory_persistence.models.z3.encoding import (
    LIMITED,
    UNLIMITED,
    Commitments,
    Status,
    admissibility,
    build_solver,
    consistent,
    evaluate,
    forbidden,
    lean_status,
    load_scenario,
    make_relation,
    z3_status,
)

SCENARIOS = sorted(
    (
        Path(__file__).parents[1]
        / "src"
        / "se_theory_persistence"
        / "models"
        / "z3"
        / "scenarios"
    ).glob("*.toml")
)
assert SCENARIOS, "no scenario files found"
BELL_NUMBERS = {1: 1, 2: 2, 3: 5, 4: 15}


def carrier_of(size: int) -> tuple[str, ...]:
    return tuple(chr(ord("a") + i) for i in range(size))


def count_admissible(size: int) -> int:
    carrier = carrier_of(size)
    rel = make_relation(carrier)
    solver = z3.Solver()
    solver.add(*admissibility(rel, carrier))
    variables = list(rel.values())
    count = 0
    while True:
        result = solver.check()
        if result == z3.unsat:
            return count
        assert result == z3.sat, "enumeration unresolved"
        model = solver.model()
        count += 1
        solver.add(
            z3.Or([v != model.eval(v, model_completion=True) for v in variables])
        )


@pytest.mark.parametrize("size", sorted(BELL_NUMBERS))
def test_admissible_relations_match_bell_number(size: int) -> None:
    assert count_admissible(size) == BELL_NUMBERS[size]


@pytest.mark.parametrize("path", SCENARIOS, ids=lambda p: p.stem)
def test_scenario_matches_expected(path: Path) -> None:
    scenario = load_scenario(path)
    for r in evaluate(scenario):
        assert r.ok, (
            f"{scenario.id} {r.pair}: expected {r.expected.value}, "
            f"z3 {r.z3.value}, lean {r.lean.value}"
        )


def test_z3_and_lean_agree_on_every_commitment_set_of_three_elements() -> None:
    carrier = carrier_of(3)
    pairs = list(itertools.combinations(carrier, 2))
    subsets = [
        tuple(p for p, keep in zip(pairs, mask) if keep)
        for mask in itertools.product([False, True], repeat=len(pairs))
    ]
    for same in subsets:
        for distinct in subsets:
            c = Commitments(carrier, same, distinct)
            solver, rel = build_solver(c)
            for pair in pairs:
                z3_result = z3_status(solver, rel, pair)
                lean_result = lean_status(c, pair)
                assert z3_result == lean_result, (same, distinct, pair)
                if lean_result == Status.INCONSISTENT:
                    assert not consistent(c)
                    assert forbidden(c, pair)  # vacuous, per the Lean theorem


def status_from_class_maps(c: Commitments, pair: tuple[str, str]) -> Status:
    """Status under the limit, by listing every map into Fin k (PS.DEF.ADMITS_CLASSES).

    Independent of Z3. Uses the map form of AtMostClasses: the pair is
    identified by an interpretation exactly when the map sends both to one value.
    """
    assert c.max_classes is not None
    if not consistent(c):
        return Status.INCONSISTENT
    maps = [
        dict(zip(c.carrier, values))
        for values in itertools.product(range(c.max_classes), repeat=len(c.carrier))
    ]
    fits = [
        f
        for f in maps
        if all(f[x] == f[y] for x, y in c.same)
        and all(f[x] != f[y] for x, y in c.distinct)
    ]
    if not fits:
        return Status.NO_INTERPRETATION
    same = {fit[pair[0]] == fit[pair[1]] for fit in fits}
    if same == {True}:
        return Status.FORCED_SAME
    if same == {False}:
        return Status.FORCED_DISTINCT
    return Status.OPEN_UNDER


@pytest.mark.parametrize("k", [1, 2, 3])
def test_class_limit_on_every_commitment_set_of_three_elements(k: int) -> None:
    """Under AtMostClasses k, on every commitment set of three elements.

    Z3 agrees with a listing of every map into Fin k. Also checked:
    PS.THM.CONSISTENT_OF_ADMITS_CLASSES: a meetable limit implies consistency.
    PS.THM.REQUIRED_IMP_FORCED_SAME: required implies forced same.
    PS.THM.FORBIDDEN_IMP_FORCED_DISTINCT: forbidden implies forced distinct.
    With k at least the carrier size the limit removes nothing.
    No-interpretation means ForcedSame and ForcedDistinct hold vacuously.
    """
    carrier = carrier_of(3)
    pairs = list(itertools.combinations(carrier, 2))
    subsets = [
        tuple(p for p, keep in zip(pairs, mask) if keep)
        for mask in itertools.product([False, True], repeat=len(pairs))
    ]
    unlimited_name = dict(zip(LIMITED, UNLIMITED))
    for same in subsets:
        for distinct in subsets:
            c = Commitments(carrier, same, distinct, max_classes=k)
            solver, rel = build_solver(c)
            for pair in pairs:
                z3_result = z3_status(solver, rel, pair, limited=True)
                lean_result = lean_status(c, pair)
                case = (k, same, distinct, pair)
                assert z3_result == status_from_class_maps(c, pair), case
                assert (z3_result == Status.INCONSISTENT) == (
                    lean_result == Status.INCONSISTENT
                ), case
                if z3_result in LIMITED:
                    assert consistent(c), case
                if lean_result == Status.REQUIRED:
                    assert z3_result in (
                        Status.FORCED_SAME,
                        Status.NO_INTERPRETATION,
                    ), case
                if lean_result == Status.FORBIDDEN:
                    assert z3_result in (
                        Status.FORCED_DISTINCT,
                        Status.NO_INTERPRETATION,
                    ), case
                if k >= len(carrier):
                    assert unlimited_name.get(z3_result, z3_result) == lean_result, case


def test_triangle_has_no_interpretation_in_two_classes() -> None:
    """PS.THM.NOT_ADMITS_TWO_CLASSES_OF_TRIANGLE, with Consistent still true."""
    distinct = (("a", "b"), ("b", "c"), ("a", "c"))
    c = Commitments(carrier_of(3), (), distinct, max_classes=2)
    assert consistent(c)
    solver, rel = build_solver(c)
    for pair in itertools.combinations(c.carrier, 2):
        assert z3_status(solver, rel, pair, limited=True) == Status.NO_INTERPRETATION
