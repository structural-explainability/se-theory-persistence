-- inconsistent_commitments.als
--
-- The inconsistent-commitments scenario of the Z3 models, in Alloy:
-- carrier {a, b, c, d}, a and b asserted same, b and c asserted same,
-- a and c asserted distinct.
--
-- Lean definitions (reference/persistence-predicates.toml):
--   PS.DEF.ADMISSIBLE, PS.DEF.CONSISTENT, PS.DEF.FORBIDDEN
-- Lean theorems (reference/persistence-theorems.toml):
--   PS.THM.CONSISTENT_IFF_EXISTS_ADMISSIBLE, PS.THM.FORBIDDEN_IFF_ALL_ADMISSIBLE
--
-- No admissible relation exists. Every assertion over all admissible
-- relations then holds vacuously: a and d are both identified and
-- separated "in every admissible relation". This is the vacuous Forbidden
-- that the Z3 models report as inconsistent instead.
--
-- No negative control is possible here: with no admissible relation,
-- no assertion over admissible relations can fail.
--
-- The carrier is exactly four states, so each command searches every
-- relation on it: within this carrier the results are exhaustive.

open commitments

one sig Sa, Sb, Sc, Sd extends State {}

fun P: State -> State { Sa -> Sb + Sb -> Sc }

fun D: State -> State { Sa -> Sc }

-- PS.DEF.CONSISTENT, read through admissible relations: none exists.
run SomeAdmissible {
  some E: State -> State | Admissible[E, P, D]
} for exactly 4 State, 4 Class

-- PS.DEF.CONSISTENT, read from the Lean definition: not consistent.
assert NotConsistent { not Consistent[P, D] }
check NotConsistent for exactly 4 State, 4 Class

-- Vacuous: both hold because no admissible relation exists.
assert AD_IdentifiedInEveryAdmissible {
  all E: State -> State | Admissible[E, P, D] implies Sa -> Sd in E
}
check AD_IdentifiedInEveryAdmissible for exactly 4 State, 4 Class

assert AD_SeparatedInEveryAdmissible {
  all E: State -> State | Admissible[E, P, D] implies Sa -> Sd not in E
}
check AD_SeparatedInEveryAdmissible for exactly 4 State, 4 Class

-- PS.DEF.FORBIDDEN holds for every pair of inconsistent commitments,
-- including a pair asserted same.
assert AB_Forbidden { Forbidden[P, D, Sa, Sb] }
check AB_Forbidden for exactly 4 State, 4 Class
