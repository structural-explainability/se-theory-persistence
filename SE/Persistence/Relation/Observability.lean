/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.Persistence.Relation.Invariance

set_option autoImplicit false

/-!
# Observability

SE.Persistence.Relation.Observability

A presentation is a function `π : C → O` from states to what an observer
receives.
The predicates it can express are exactly those that depend on a
state only through `π`.

This module relates a presentation to the identity relation `~_P` using
`observationalEquivalence` and `relationInvariants` from the Invariance module.

- Sound: identity-related states have equal presentations.
- Complete: states with equal presentations are identity-related.

Soundness and completeness are hypotheses.
This module does not say how either is warranted.
A sound presentation can certify non-identity.
Certifying identity needs completeness.
A presentation that is not complete is blind:
some states it cannot separate are not identity-related, and
`presentation_blind_example` shows this can happen.
-/

namespace SE.Persistence

open MathlibMini

@[expose] public section

variable {T C O O' : Type}

-- RR.DEFINES: PS.DEF.PRESENTABLE
/-- The predicates a presentation can express: those of the form `P (π x)`. -/
def presentable (π : C → O) : Set (C → Prop) :=
  {φ | ∃ P : O → Prop, ∀ x, φ x ↔ P (π x)}

-- RR.DEFINES: PS.THM.OBSERVATIONAL_EQUIVALENCE_PRESENTABLE_IFF
/-- Observational equivalence over the presentable predicates is equality of
presentations. -/
theorem observationalEquivalence_presentable_iff (π : C → O) (x y : C) :
    observationalEquivalence (presentable π) x y ↔ π x = π y := by
  constructor
  · intro h
    have hmem : (fun z => π z = π x) ∈ presentable π := by
      change ∃ P : O → Prop, ∀ z, (π z = π x) ↔ P (π z)
      exact ⟨fun o => o = π x, fun z => Iff.rfl⟩
    have h1 : π y = π x := (h _ hmem).mp rfl
    exact h1.symm
  · intro h φ hφ
    obtain ⟨P, hP⟩ := hφ
    exact (hP x).trans ((iff_of_eq (congrArg P h)).trans (hP y).symm)

-- RR.DEFINES: PS.DEF.PRESENTATION_SOUND
/--
`π` is sound for `classification` on `dynamics`: for every `x` and `y`, if `x`
and `y` are identity-related, then `π x = π y`.
-/
def Classification.PresentationSound (classification : Classification T)
    (dynamics : Dynamics T C) (π : C → O) : Prop :=
  ∀ x y, classification.identityRel dynamics x y → π x = π y

-- RR.DEFINES: PS.DEF.PRESENTATION_COMPLETE
/--
`π` is complete for `classification` on `dynamics`: for every `x` and `y`, if
`π x = π y`, then `x` and `y` are identity-related.
-/
def Classification.PresentationComplete (classification : Classification T)
    (dynamics : Dynamics T C) (π : C → O) : Prop :=
  ∀ x y, π x = π y → classification.identityRel dynamics x y

-- RR.DEFINES: PS.THM.PRESENTATION_SOUND_IFF
/--
`π` is sound for `classification` on `dynamics` if and only if every
presentable predicate of `π` is an invariant of the identity-preserving steps.
-/
theorem Classification.presentationSound_iff (classification : Classification T)
    (dynamics : Dynamics T C) (π : C → O) :
    classification.PresentationSound dynamics π ↔
      presentable π ⊆ relationInvariants (classification.preservingStep dynamics) := by
  have key : classification.PresentationSound dynamics π ↔
      ∀ x y, Generated (classification.preservingStep dynamics) x y →
        observationalEquivalence (presentable π) x y := by
    constructor
    · intro h x y hxy
      exact (observationalEquivalence_presentable_iff π x y).2 (h x y hxy)
    · intro h x y hxy
      exact (observationalEquivalence_presentable_iff π x y).1 (h x y hxy)
  exact key.trans
    (observables_invariant_iff_generated_respects
      (classification.preservingStep dynamics) (presentable π)).symm

-- RR.DEFINES: PS.THM.PRESENTATION_COMPLETE_IFF
/--
`π` is complete for `classification` on `dynamics` if and only if every
invariant of the identity-preserving steps is an invariant of observational
equivalence over the presentable predicates of `π`.
-/
theorem Classification.presentationComplete_iff (classification : Classification T)
    (dynamics : Dynamics T C) (π : C → O) :
    classification.PresentationComplete dynamics π ↔
      relationInvariants (classification.preservingStep dynamics) ⊆
        relationInvariants (observationalEquivalence (presentable π)) := by
  have key : classification.PresentationComplete dynamics π ↔
      ∀ x y, observationalEquivalence (presentable π) x y →
        Generated (classification.preservingStep dynamics) x y := by
    constructor
    · intro h x y hxy
      exact h x y ((observationalEquivalence_presentable_iff π x y).1 hxy)
    · intro h x y hxy
      exact h x y ((observationalEquivalence_presentable_iff π x y).2 hxy)
  exact key.trans
    (observational_completeness_iff_invariant_saturation
      (classification.preservingStep dynamics) (presentable π))

-- RR.DEFINES: PS.THM.PRESENTATION_COMPLETE_IFF_INVARIANTS_DETERMINED
/--
`π` is complete for `classification` on `dynamics` if and only if for every
invariant `φ` of `classification` on `dynamics` and every `x` and `y`: if
`π x = π y`, then `φ x` if and only if `φ y`.
-/
theorem Classification.presentationComplete_iff_invariants_determined
    (classification : Classification T) (dynamics : Dynamics T C) (π : C → O) :
    classification.PresentationComplete dynamics π ↔
      ∀ φ : C → Prop, classification.Invariant dynamics φ →
        ∀ x y, π x = π y → (φ x ↔ φ y) := by
  refine (classification.presentationComplete_iff dynamics π).trans ?_
  constructor
  · intro h φ hφ x y hxy
    have hmem : φ ∈ relationInvariants (classification.preservingStep dynamics) := hφ
    exact (h hmem) x y ((observationalEquivalence_presentable_iff π x y).2 hxy)
  · intro h φ hφ x y hxy
    exact h φ hφ x y ((observationalEquivalence_presentable_iff π x y).1 hxy)

-- RR.DEFINES: PS.THM.NOT_IDENTITY_REL_OF_SOUND_OF_NE
/--
Separation: if `π` is sound for `classification` on `dynamics` and
`π x ≠ π y`, then it is not the case that `x` and `y` are identity-related.
-/
theorem Classification.not_identityRel_of_sound_of_ne {classification : Classification T}
    {dynamics : Dynamics T C} {π : C → O} (hs : classification.PresentationSound dynamics π)
    {x y : C} (hne : π x ≠ π y) : ¬ classification.identityRel dynamics x y :=
  fun h => hne (hs x y h)

-- RR.DEFINES: PS.THM.IDENTITY_REL_OF_COMPLETE_OF_EQ
/--
Identification: if `π` is complete for `classification` on `dynamics` and
`π x = π y`, then `x` and `y` are identity-related.
-/
theorem Classification.identityRel_of_complete_of_eq {classification : Classification T}
    {dynamics : Dynamics T C} {π : C → O}
    (hc : classification.PresentationComplete dynamics π) {x y : C}
    (h : π x = π y) : classification.identityRel dynamics x y :=
  hc x y h

-- RR.DEFINES: PS.THM.NOT_COMPLETE_IFF_BLIND
/--
It is not the case that `π` is complete for `classification` on `dynamics` if
and only if `π` is blind: there exist at least one `x` and `y` such that
`π x = π y` and it is not the case that `x` and `y` are identity-related.
-/
theorem Classification.not_presentationComplete_iff_blind
    (classification : Classification T) (dynamics : Dynamics T C) (π : C → O) :
    ¬ classification.PresentationComplete dynamics π ↔
      ∃ x y, π x = π y ∧ ¬ classification.identityRel dynamics x y := by
  constructor
  · intro h
    exact Classical.byContradiction fun hno =>
      h (fun x y hxy =>
        Classical.byContradiction fun hn => hno ⟨x, y, hxy, hn⟩)
  · rintro ⟨x, y, hxy, hn⟩ hc
    exact hn (hc x y hxy)

-- RR.DEFINES: PS.THM.PRESENTATION_SOUND_OF_FACTOR
/--
If `π` is sound for `classification` on `dynamics`, then for every
`g : O → O'`, the coarser presentation `fun x => g (π x)` is sound.
-/
theorem Classification.presentationSound_of_factor {classification : Classification T}
    {dynamics : Dynamics T C} {π : C → O} (g : O → O')
    (hs : classification.PresentationSound dynamics π) :
    classification.PresentationSound dynamics (fun x => g (π x)) :=
  fun x y h => congrArg g (hs x y h)

-- RR.DEFINES: PS.THM.PRESENTATION_COMPLETE_OF_FACTOR
/--
If the coarser presentation `fun x => g (π x)` is complete for `classification`
on `dynamics`, then `π` is complete.
-/
theorem Classification.presentationComplete_of_factor {classification : Classification T}
    {dynamics : Dynamics T C} {π : C → O} (g : O → O')
    (hc : classification.PresentationComplete dynamics (fun x => g (π x))) :
    classification.PresentationComplete dynamics π :=
  fun x y h => hc x y (congrArg g h)

-- RR.DEFINES: PS.THM.PRESENTATION_BLIND_EXAMPLE
/--
Blindness occurs: there exist at least one classification, dynamics,
presentation `π`, and states `x`, `y` such that `π x = π y` and it is not the
case that `x` and `y` are identity-related.
-/
theorem presentation_blind_example :
    ∃ (classification : Classification Unit) (dynamics : Dynamics Unit Bool)
      (π : Bool → Unit) (x y : Bool),
      π x = π y ∧ ¬ classification.identityRel dynamics x y := by
  refine ⟨⟨fun _ => none, fun _ => False⟩, ⟨fun _ _ _ => False⟩,
    fun _ => (), false, true, rfl, ?_⟩
  intro h
  have heq : false = true :=
    Generated.le_of_equivalence (s := fun a b : Bool => a = b)
      ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (fun a b hab => by
        obtain ⟨t, _, hs⟩ := hab
        exact False.elim hs) h
  exact absurd heq (by decide)

end

end SE.Persistence
