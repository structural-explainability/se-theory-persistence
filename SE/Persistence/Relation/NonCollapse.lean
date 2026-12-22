/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.Persistence.Relation.Breakage
public import SE.Persistence.Relation.Invariance

set_option autoImplicit false

/-!
# Non-Collapse

SE.Persistence.Relation.NonCollapse

Results that two notions do not coincide.

Between classifications: two classifications collapse on a dynamics when they
generate the same identity relation.

- on every dynamics, a difference in generated relations forces a difference
  in preserving sets (equal preserving sets never separate classifications);
- on the free dynamics, the converse holds.

Between relations:

- survival is strictly weaker than the identity relation: on the free dynamics
  a preserving step survives forward but not backward;
- breakage does not separate: a breaking step and an identity-relating path can
  coexist.

Scope: both classifications act on one shared carrier. A carrier that differs
per classification is not modeled here, so a pair separated only by carrier is
outside these results.
-/

namespace SE.Persistence

@[expose] public section

variable {T C : Type}

-- RR.DEFINES: PS.DEF.NON_COLLAPSING
/--
`classification` and `classification'` are non-collapsing on `dynamics`: it is
not the case that their identity relations on `dynamics` are equal.
-/
def Classification.NonCollapsing (dynamics : Dynamics T C)
    (classification classification' : Classification T) : Prop :=
  classification.identityRel dynamics ≠ classification'.identityRel dynamics

-- RR.DEFINES: PS.THM.PRS_DIFFERENCE_OF_NON_COLLAPSING
/--
If `classification` and `classification'` are non-collapsing on some dynamics,
then there exists at least one transformation such that it is not the case
that it is identity-preserving under `classification` if and only if it is
identity-preserving under `classification'`.
-/
theorem Classification.isIdentityPreserving_difference_of_nonCollapsing
    {classification classification' : Classification T} {dynamics : Dynamics T C}
    (h : Classification.NonCollapsing dynamics classification classification') :
    ∃ transformation, ¬ (classification.IsIdentityPreserving transformation ↔
      classification'.IsIdentityPreserving transformation) :=
  Classical.byContradiction fun hne =>
    h (Classification.identityRel_eq_of_isIdentityPreserving_iff dynamics fun t =>
      Classical.byContradiction fun hn => hne ⟨t, hn⟩)

-- RR.DEFINES: PS.THM.NON_COLLAPSING_FREE_IFF
/--
On the free dynamics, `classification` and `classification'` are
non-collapsing if and only if there exists at least one transformation such
that it is not the case that it is identity-preserving under `classification`
if and only if it is identity-preserving under `classification'`.
-/
theorem Classification.nonCollapsing_free_iff
    (classification classification' : Classification T) :
    Classification.NonCollapsing (freeDynamics T) classification classification' ↔
      ∃ transformation, ¬ (classification.IsIdentityPreserving transformation ↔
        classification'.IsIdentityPreserving transformation) := by
  constructor
  · exact Classification.isIdentityPreserving_difference_of_nonCollapsing
  · rintro ⟨t, ht⟩ heq
    apply ht
    rw [← Classification.identityRel_free_iff classification t,
      ← Classification.identityRel_free_iff classification' t, heq]

/--
On the free dynamics, identity survives from `(t, false)` to `(t, true)` under
`classification` if and only if `t` is identity-preserving under
`classification`.
-/
theorem Classification.survives_free_iff (classification : Classification T) (t : T) :
    classification.Survives (freeDynamics T) (t, false) (t, true) ↔
      classification.IsIdentityPreserving t := by
  constructor
  · intro h
    exact (Classification.identityRel_free_iff classification t).1
      (Classification.survives_identityRel h)
  · intro h
    exact Classification.survives_of_preservingStep ⟨t, h, rfl, rfl⟩

-- RR.DEFINES: PS.THM.SURVIVES_NE_IDENTITY_REL_FREE
/--
Survival is strictly weaker than the identity relation. On the free dynamics,
if `t` is identity-preserving under `classification`, then identity survives
from `(t, false)` to `(t, true)`, and it is not the case that identity survives
from `(t, true)` to `(t, false)`, and `(t, true)` and `(t, false)` are
identity-related.
-/
theorem Classification.survives_ne_identityRel_free (classification : Classification T)
    {t : T} (h : classification.IsIdentityPreserving t) :
    classification.Survives (freeDynamics T) (t, false) (t, true) ∧
      ¬ classification.Survives (freeDynamics T) (t, true) (t, false) ∧
      classification.identityRel (freeDynamics T) (t, true) (t, false) := by
  have hf : classification.Survives (freeDynamics T) (t, false) (t, true) :=
    (Classification.survives_free_iff classification t).2 h
  refine ⟨hf, ?_, ?_⟩
  · intro hs
    have := Classification.survives_free_true classification hs
    simp at this
  · exact (Classification.identityRel_equivalence classification (freeDynamics T)).symm
      (Classification.survives_identityRel hf)

-- RR.DEFINES: PS.THM.STEP_BRK_NOT_SEPARATING
/--
Breakage does not separate in general: there exist at least one
classification, dynamics, and states `x`, `y` such that there is an
identity-breaking step from `x` to `y` and `x` and `y` are identity-related.
-/
theorem Classification.breakingStep_not_separating :
    ∃ (classification : Classification Bool) (dynamics : Dynamics Bool Unit) (x y : Unit),
      classification.breakingStep dynamics x y ∧ classification.identityRel dynamics x y := by
  refine ⟨⟨fun b => if b then some ClassificationValue.prs
      else some ClassificationValue.brk, fun _ => False⟩,
    ⟨fun _ _ _ => True⟩, (), (), ⟨false, rfl, trivial⟩, ?_⟩
  exact Generated.rel ⟨true, rfl, trivial⟩

end

end SE.Persistence
