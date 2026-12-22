/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.Persistence.Domain.Classification
public import SE.Persistence.Relation.Generated

set_option autoImplicit false

/-!
# Survival

SE.Persistence.Relation.Survival

Identity survives from `x` to `y` when `y` is reachable from `x` by a finite
sequence of preserving steps.

Survival is directed. Its symmetric closure is the identity relation of
`SE.Persistence.Relation.Equivalence`, and the two differ: on the free
dynamics a preserving step survives forward but not backward.
-/

namespace SE.Persistence

@[expose] public section

variable {T C : Type}

-- RR.DEFINES: PS.DEF.STEP_REL
/--
`preservingStep x y`: there exists at least one transformation that is
identity-preserving under `classification` and such that `dynamics` relates
`x` to `y` by one step of it.
-/
def Classification.preservingStep (classification : Classification T)
    (dynamics : Dynamics T C) : C → C → Prop :=
  fun x y => ∃ transformation,
    classification.IsIdentityPreserving transformation ∧ dynamics.step transformation x y

-- RR.DEFINES: PS.DEF.SURVIVES
/--
Identity survives from `x` to `y` under `classification` on `dynamics`: `y` is
reached from `x` by a finite chain of identity-preserving steps.
-/
def Classification.Survives (classification : Classification T) (dynamics : Dynamics T C) :
    C → C → Prop :=
  fun x y => Reach (classification.preservingStep dynamics) x y

/-- For every state `x`, identity survives from `x` to `x`. -/
theorem Classification.survives_refl (classification : Classification T)
    (dynamics : Dynamics T C) (x : C) : classification.Survives dynamics x x :=
  Reach.refl

/--
If there is an identity-preserving step from `x` to `y`, then identity survives
from `x` to `y`.
-/
theorem Classification.survives_of_preservingStep {classification : Classification T}
    {dynamics : Dynamics T C} {x y : C} (h : classification.preservingStep dynamics x y) :
    classification.Survives dynamics x y :=
  Reach.single h

/--
If identity survives from `x` to `y` and from `y` to `z`, then identity survives
from `x` to `z`.
-/
theorem Classification.Survives.trans {classification : Classification T}
    {dynamics : Dynamics T C} {x y z : C} (h1 : classification.Survives dynamics x y)
    (h2 : classification.Survives dynamics y z) :
    classification.Survives dynamics x z :=
  Reach.trans h1 h2

-- RR.DEFINES: PS.THM.SURVIVES_MONO
/--
If every transformation identity-preserving under `classification` is
identity-preserving under `classification'`, then for every `x` and `y`: if
identity survives from `x` to `y` under `classification` on `dynamics`, then it
survives from `x` to `y` under `classification'` on `dynamics`.
-/
theorem Classification.survives_mono {classification classification' : Classification T}
    {dynamics : Dynamics T C}
    (h : ∀ transformation, classification.IsIdentityPreserving transformation →
      classification'.IsIdentityPreserving transformation)
    {x y : C} (hs : classification.Survives dynamics x y) :
    classification'.Survives dynamics x y :=
  Reach.mono (fun _ _ ⟨t, ht, hst⟩ => ⟨t, h t ht, hst⟩) hs

/--
On the free dynamics, if identity survives from `(t, true)` to `y`, then
`y = (t, true)`: nothing leaves a state of the form `(t, true)`.
-/
theorem Classification.survives_free_true (classification : Classification T) {t : T}
    {y : T × Bool} (h : classification.Survives (freeDynamics T) (t, true) y) :
    y = (t, true) := by
  unfold Classification.Survives at h
  induction h with
  | refl => rfl
  | tail _ hr ih =>
    obtain ⟨s, _, hx, _⟩ := hr
    rw [ih] at hx
    simp at hx

end

end SE.Persistence
