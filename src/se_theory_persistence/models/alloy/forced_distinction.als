-- forced_distinction.als
--
-- The forced-distinction scenario of the Z3 models, in Alloy:
-- carrier {a, b, c, d}, a and b asserted same, b and c asserted distinct.
--
-- Lean definitions (reference/persistence-predicates.toml):
--   PS.DEF.ADMISSIBLE, PS.DEF.CONSISTENT, PS.DEF.REQUIRED,
--   PS.DEF.FORBIDDEN, PS.DEF.UNDETERMINED
-- Lean theorems (reference/persistence-theorems.toml):
--   PS.THM.REQUIRED_IFF_ALL_ADMISSIBLE, PS.THM.FORBIDDEN_IFF_ALL_ADMISSIBLE,
--   PS.THM.UNDETERMINED_IFF, PS.THM.FORBIDDEN_OF_REQUIRED_OF_DISTINCT
--
-- Each status is read two ways, as in the Z3 models:
--   every admissible relation  assertions over all E, and runs for some E;
--   the Lean definitions       Required, Forbidden, Undetermined from the module.
--
-- The carrier is exactly four states, so each command searches every
-- relation on it: within this carrier the results are exhaustive.

open commitments

one sig Sa, Sb, Sc, Sd extends State {}

fun P: State -> State { Sa -> Sb }

fun D: State -> State { Sb -> Sc }

-- PS.DEF.CONSISTENT: an admissible relation exists,
-- so the assertions below are not vacuous.
run SomeAdmissible {
  some E: State -> State | Admissible[E, P, D]
} for exactly 4 State, 4 Class

-- a~b required: every admissible relation identifies a and b.
assert AB_IdentifiedInEveryAdmissible {
  all E: State -> State | Admissible[E, P, D] implies Sa -> Sb in E
}
check AB_IdentifiedInEveryAdmissible for exactly 4 State, 4 Class

assert AB_Required { Required[P, Sa, Sb] }
check AB_Required for exactly 4 State, 4 Class

-- b~c and a~c forbidden: no admissible relation identifies them.
assert BC_SeparatedInEveryAdmissible {
  all E: State -> State | Admissible[E, P, D] implies Sb -> Sc not in E
}
check BC_SeparatedInEveryAdmissible for exactly 4 State, 4 Class

assert BC_Forbidden { Forbidden[P, D, Sb, Sc] }
check BC_Forbidden for exactly 4 State, 4 Class

assert AC_SeparatedInEveryAdmissible {
  all E: State -> State | Admissible[E, P, D] implies Sa -> Sc not in E
}
check AC_SeparatedInEveryAdmissible for exactly 4 State, 4 Class

assert AC_Forbidden { Forbidden[P, D, Sa, Sc] }
check AC_Forbidden for exactly 4 State, 4 Class

-- a~d undetermined: one admissible relation identifies a and d,
-- and another separates them.
run AD_Identified {
  some E: State -> State | Admissible[E, P, D] and Sa -> Sd in E
} for exactly 4 State, 4 Class

run AD_Separated {
  some E: State -> State | Admissible[E, P, D] and Sa -> Sd not in E
} for exactly 4 State, 4 Class

assert AD_Undetermined { Undetermined[P, D, Sa, Sd] }
check AD_Undetermined for exactly 4 State, 4 Class

-- c~d undetermined.
run CD_Identified {
  some E: State -> State | Admissible[E, P, D] and Sc -> Sd in E
} for exactly 4 State, 4 Class

run CD_Separated {
  some E: State -> State | Admissible[E, P, D] and Sc -> Sd not in E
} for exactly 4 State, 4 Class

assert CD_Undetermined { Undetermined[P, D, Sc, Sd] }
check CD_Undetermined for exactly 4 State, 4 Class

-- Joint choices: a~d and c~d are each undetermined, but an implementation
-- cannot identify both, since that identifies a and c, which is forbidden.
-- Pairwise statuses do not compose; joint compatibility needs its own check.
run AD_CD_BothIdentified {
  some E: State -> State | Admissible[E, P, D] and Sa -> Sd in E and Sc -> Sd in E
} for exactly 4 State, 4 Class

run AD_CD_BothSeparated {
  some E: State -> State | Admissible[E, P, D] and Sa -> Sd not in E and Sc -> Sd not in E
} for exactly 4 State, 4 Class

-- Negative control, expected to fail: a and d are not identified
-- in every admissible relation.
assert AD_IdentifiedInEveryAdmissible {
  all E: State -> State | Admissible[E, P, D] implies Sa -> Sd in E
}
check AD_IdentifiedInEveryAdmissible for exactly 4 State, 4 Class
