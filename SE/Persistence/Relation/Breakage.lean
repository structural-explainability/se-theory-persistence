/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.Persistence.Relation.Equivalence

set_option autoImplicit false

/-!
# Breakage

SE.Persistence.Relation.Breakage

A breaking step is a step of a transformation classified as breaking.

Breakage is not the negation of survival. On an arbitrary dynamics a breaking
step can connect states that are identity-related by some other path (see
`SE.Persistence.Relation.NonCollapse`). Only when no other path exists, as on
the free dynamics, does a breaking step separate its endpoints.
-/

namespace SE.Persistence

@[expose] public section

variable {T C : Type}

-- RR.DEFINES: PS.DEF.STEP_BRK
/--
`breakingStep x y`: there exists at least one transformation that is
identity-breaking under `classification` and such that `dynamics` relates `x`
to `y` by one step of it.
-/
def Classification.breakingStep (classification : Classification T)
    (dynamics : Dynamics T C) : C → C → Prop :=
  fun x y => ∃ transformation,
    classification.IsIdentityBreaking transformation ∧ dynamics.step transformation x y

-- RR.DEFINES: PS.THM.NOT_IDENTITY_REL_OF_STEP_BRK_FREE
/--
On the free dynamics, for every `x` and `y`: if there is an identity-breaking
step from `x` to `y` under `classification`, then it is not the case that `x`
and `y` are identity-related under `classification`.
-/
theorem Classification.not_identityRel_of_breakingStep_free
    (classification : Classification T)
    {x y : T × Bool} (h : classification.breakingStep (freeDynamics T) x y) :
    ¬ classification.identityRel (freeDynamics T) x y := by
  obtain ⟨t, hb, hx, hy⟩ := h
  subst hx
  subst hy
  intro hid
  exact Classification.not_isIdentityPreserving_of_isIdentityBreaking hb
    ((Classification.identityRel_free_iff classification t).1 hid)

end

end SE.Persistence
