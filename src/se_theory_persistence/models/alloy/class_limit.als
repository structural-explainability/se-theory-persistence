-- class_limit.als
--
-- The class-limit scenario of the Z3 models, in Alloy:
-- carrier {0, 1, 2}, 0 and 1 asserted distinct, 1 and 2 asserted distinct.
--
-- Lean definitions (reference/persistence-predicates.toml):
--   PS.DEF.AT_MOST_CLASSES, PS.DEF.FORCED_SAME, PS.DEF.OPEN_UNDER,
--   PS.DEF.ADMITS_CLASSES, PS.DEF.REQUIRED, PS.DEF.UNDETERMINED
-- Lean theorems (reference/persistence-theorems.toml):
--   PS.THM.PATH_DISTINCT_FORCED_SAME, PS.THM.PATH_DISTINCT_NOT_REQUIRED
--
-- With at most two classes, 0 and 2 are forced same, though not required.
-- ForcedSame does not imply Required, so this is checked on a concrete
-- carrier: Alloy cannot check that converse in general, because ForcedSame
-- quantifies over every interpretation.
--
-- The carrier is exactly three states, so each command searches every
-- relation on it: within this carrier the results are exhaustive.

open commitments

one sig S0, S1, S2 extends State {}

fun P: State -> State { none -> none }

fun D: State -> State { S0 -> S1 + S1 -> S2 }

-- PS.DEF.FORCED_SAME under AtMostClasses 2: every admissible relation
-- with at most two classes identifies 0 and 2.
assert ForcedSameUnderTwoClasses {
  all E: State -> State, cls: State -> one Class |
    (Admissible[E, P, D] and ClassesOf[E, cls] and #State.cls <= 2) implies S0 -> S2 in E
}
check ForcedSameUnderTwoClasses for exactly 3 State, 3 Class

-- PS.DEF.ADMITS_CLASSES for two classes: an interpretation exists,
-- so the forced-same result above is not vacuous.
run AdmitsTwoClasses {
  some E: State -> State, cls: State -> one Class |
    Admissible[E, P, D] and ClassesOf[E, cls] and #State.cls <= 2
} for exactly 3 State, 3 Class

-- PS.DEF.REQUIRED: 0 and 2 are not required.
assert NotRequired02 {
  not Required[P, S0, S2]
}
check NotRequired02 for exactly 3 State, 3 Class

-- PS.DEF.UNDETERMINED without the limit: one admissible relation
-- identifies 0 and 2, and another separates them.
run IdentifiedWithoutLimit {
  some E: State -> State | Admissible[E, P, D] and S0 -> S2 in E
} for exactly 3 State, 3 Class

run SeparatedWithoutLimit {
  some E: State -> State | Admissible[E, P, D] and S0 -> S2 not in E
} for exactly 3 State, 3 Class

-- Negative control, expected to fail: without the class limit,
-- 0 and 2 are not forced same.
assert ForcedSameWithoutLimit {
  all E: State -> State | Admissible[E, P, D] implies S0 -> S2 in E
}
check ForcedSameWithoutLimit for exactly 3 State, 3 Class
