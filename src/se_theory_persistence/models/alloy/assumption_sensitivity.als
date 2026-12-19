-- assumption_sensitivity.als
--
-- Experiment 02: which commitment theorems survive when admissibility is
-- weakened by dropping one property of an equivalence relation?
--
-- Lean definitions (reference/persistence-predicates.toml):
--   PS.DEF.ADMISSIBLE, PS.DEF.CONSISTENT, PS.DEF.REQUIRED, PS.DEF.FORBIDDEN
-- Lean theorems (reference/persistence-theorems.toml):
--   PS.THM.CONSISTENT_OF_ADMISSIBLE,
--   PS.THM.REQUIRED_IFF_ALL_ADMISSIBLE (forward direction),
--   PS.THM.FORBIDDEN_IFF_ALL_ADMISSIBLE (forward direction)
--
-- PS.DEF.ADMISSIBLE requires E to be reflexive, symmetric, and transitive.
-- Three weakened variants each drop one property:
--   Tolerance   reflexive, symmetric        (no transitivity; e.g. similarity
--                                             thresholds)
--   Preorder    reflexive, transitive       (no symmetry)
--   NoRefl      symmetric, transitive       (no reflexivity)
-- Required, Forbidden, and Consistent keep their Lean definitions
-- (generated identity), which build in all three properties.
--
-- For each variant and theorem, the commands bracket the boundary:
-- no counterexample on the carrier one smaller than the smallest failing
-- carrier (omitted when the smallest failing carrier has one state),
-- and a counterexample on the smallest failing carrier.
-- "exactly N State" fixes the carrier size, so each pair of results
-- gives the smallest failing carrier exactly, within this encoding.

open commitments

-- === Weakened admissibility ===

pred Tolerance[E, P, D: State -> State] {
  (iden & State -> State) in E
  E = ~E
  P in E
  no D & E
}

pred Preorder[E, P, D: State -> State] {
  (iden & State -> State) in E
  E.E in E
  P in E
  no D & E
}

pred NoRefl[E, P, D: State -> State] {
  E = ~E
  E.E in E
  P in E
  no D & E
}

-- === PS.THM.CONSISTENT_OF_ADMISSIBLE under each variant ===

assert ConsistentOfTolerance {
  all P, D, E: State -> State | Tolerance[E, P, D] implies Consistent[P, D]
}
ConsistentOfTolerance_2: check ConsistentOfTolerance for exactly 2 State, 2 Class
ConsistentOfTolerance_3: check ConsistentOfTolerance for exactly 3 State, 3 Class

assert ConsistentOfPreorder {
  all P, D, E: State -> State | Preorder[E, P, D] implies Consistent[P, D]
}
ConsistentOfPreorder_1: check ConsistentOfPreorder for exactly 1 State, 1 Class
ConsistentOfPreorder_2: check ConsistentOfPreorder for exactly 2 State, 2 Class

assert ConsistentOfNoRefl {
  all P, D, E: State -> State | NoRefl[E, P, D] implies Consistent[P, D]
}
ConsistentOfNoRefl_1: check ConsistentOfNoRefl for exactly 1 State, 1 Class

-- === PS.THM.REQUIRED_IFF_ALL_ADMISSIBLE, forward, under each variant ===

assert RequiredInEveryTolerance {
  all P, D, E: State -> State, x, y: State |
    (Tolerance[E, P, D] and Required[P, x, y]) implies x -> y in E
}
RequiredInEveryTolerance_2: check RequiredInEveryTolerance for exactly 2 State, 2 Class
RequiredInEveryTolerance_3: check RequiredInEveryTolerance for exactly 3 State, 3 Class

assert RequiredInEveryPreorder {
  all P, D, E: State -> State, x, y: State |
    (Preorder[E, P, D] and Required[P, x, y]) implies x -> y in E
}
RequiredInEveryPreorder_1: check RequiredInEveryPreorder for exactly 1 State, 1 Class
RequiredInEveryPreorder_2: check RequiredInEveryPreorder for exactly 2 State, 2 Class

assert RequiredInEveryNoRefl {
  all P, D, E: State -> State, x, y: State |
    (NoRefl[E, P, D] and Required[P, x, y]) implies x -> y in E
}
RequiredInEveryNoRefl_1: check RequiredInEveryNoRefl for exactly 1 State, 1 Class

-- === PS.THM.FORBIDDEN_IFF_ALL_ADMISSIBLE, forward, under each variant ===

assert ForbiddenInNoTolerance {
  all P, D, E: State -> State, x, y: State |
    (Tolerance[E, P, D] and Forbidden[P, D, x, y]) implies x -> y not in E
}
ForbiddenInNoTolerance_2: check ForbiddenInNoTolerance for exactly 2 State, 2 Class
ForbiddenInNoTolerance_3: check ForbiddenInNoTolerance for exactly 3 State, 3 Class

assert ForbiddenInNoPreorder {
  all P, D, E: State -> State, x, y: State |
    (Preorder[E, P, D] and Forbidden[P, D, x, y]) implies x -> y not in E
}
ForbiddenInNoPreorder_1: check ForbiddenInNoPreorder for exactly 1 State, 1 Class
ForbiddenInNoPreorder_2: check ForbiddenInNoPreorder for exactly 2 State, 2 Class

assert ForbiddenInNoNoRefl {
  all P, D, E: State -> State, x, y: State |
    (NoRefl[E, P, D] and Forbidden[P, D, x, y]) implies x -> y not in E
}
ForbiddenInNoNoRefl_1: check ForbiddenInNoNoRefl for exactly 1 State, 1 Class
ForbiddenInNoNoRefl_2: check ForbiddenInNoNoRefl for exactly 2 State, 2 Class

-- === Control: full admissibility on the largest carrier used here ===

assert ForbiddenInNoAdmissible3 {
  all P, D, E: State -> State, x, y: State |
    (Admissible[E, P, D] and Forbidden[P, D, x, y]) implies x -> y not in E
}
ForbiddenInNoAdmissible3_3: check ForbiddenInNoAdmissible3 for exactly 3 State, 3 Class

-- === The pattern behind the transitivity failure ===
-- a and b asserted same, b and c asserted same, a and c asserted distinct:
-- inconsistent in Lean's sense, yet a tolerance relation respects every
-- commitment. Each step passes; the generated relation does not.
run InconsistentButTolerated {
  some disj a, b, c: State, E: State -> State |
    Tolerance[E, a -> b + b -> c, a -> c] and
    not Consistent[a -> b + b -> c, a -> c]
} for exactly 3 State, 3 Class

-- === Restricted to consistent commitments ===
-- The counterexamples above may use inconsistent commitments (for example
-- b ≠ b). Restricting to Consistent[P, D] asks whether each dependence
-- survives when the original commitments are consistent.
-- PS.THM.CONSISTENT_OF_ADMISSIBLE is trivial under this restriction.
-- Prediction: only Forbidden without reflexivity recovers. A symmetric,
-- transitive E completed with the diagonal is an equivalence; consistency
-- rules out any x ≠ x in D, so the completion still respects D.

assert RequiredInEveryToleranceConsistent {
  all P, D, E: State -> State, x, y: State |
    (Consistent[P, D] and Required[P, x, y] and Tolerance[E, P, D]) implies x -> y in E
}
RequiredInEveryToleranceConsistent_2: check RequiredInEveryToleranceConsistent for exactly 2 State, 2 Class
RequiredInEveryToleranceConsistent_3: check RequiredInEveryToleranceConsistent for exactly 3 State, 3 Class

assert RequiredInEveryPreorderConsistent {
  all P, D, E: State -> State, x, y: State |
    (Consistent[P, D] and Required[P, x, y] and Preorder[E, P, D]) implies x -> y in E
}
RequiredInEveryPreorderConsistent_1: check RequiredInEveryPreorderConsistent for exactly 1 State, 1 Class
RequiredInEveryPreorderConsistent_2: check RequiredInEveryPreorderConsistent for exactly 2 State, 2 Class

assert RequiredInEveryNoReflConsistent {
  all P, D, E: State -> State, x, y: State |
    (Consistent[P, D] and Required[P, x, y] and NoRefl[E, P, D]) implies x -> y in E
}
RequiredInEveryNoReflConsistent_1: check RequiredInEveryNoReflConsistent for exactly 1 State, 1 Class

assert ForbiddenInNoToleranceConsistent {
  all P, D, E: State -> State, x, y: State |
    (Consistent[P, D] and Forbidden[P, D, x, y] and Tolerance[E, P, D]) implies x -> y not in E
}
ForbiddenInNoToleranceConsistent_2: check ForbiddenInNoToleranceConsistent for exactly 2 State, 2 Class
ForbiddenInNoToleranceConsistent_3: check ForbiddenInNoToleranceConsistent for exactly 3 State, 3 Class

assert ForbiddenInNoPreorderConsistent {
  all P, D, E: State -> State, x, y: State |
    (Consistent[P, D] and Forbidden[P, D, x, y] and Preorder[E, P, D]) implies x -> y not in E
}
ForbiddenInNoPreorderConsistent_1: check ForbiddenInNoPreorderConsistent for exactly 1 State, 1 Class
ForbiddenInNoPreorderConsistent_2: check ForbiddenInNoPreorderConsistent for exactly 2 State, 2 Class

assert ForbiddenInNoNoReflConsistent {
  all P, D, E: State -> State, x, y: State |
    (Consistent[P, D] and Forbidden[P, D, x, y] and NoRefl[E, P, D]) implies x -> y not in E
}
ForbiddenInNoNoReflConsistent_5: check ForbiddenInNoNoReflConsistent for 5 State, 5 Class

-- The diagonal is the only thing consistency contributes: without
-- consistency, it suffices that D has no reflexive pair.
assert ForbiddenInNoNoReflIrreflexiveD {
  all P, D, E: State -> State, x, y: State |
    (no (D & iden) and Forbidden[P, D, x, y] and NoRefl[E, P, D]) implies x -> y not in E
}
ForbiddenInNoNoReflIrreflexiveD_5: check ForbiddenInNoNoReflIrreflexiveD for 5 State, 5 Class
