/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.Persistence.Domain.ClassificationValue

set_option autoImplicit false

/-!
# Classification

SE.Persistence.Domain.Classification

A persistence classification over an abstract transformation domain `T`.

The domain is a parameter. This module does not decide which transformation
vocabulary is classified, and it does not define identity regimes or regime
profiles: a regime profile is a classification together with a carrier and an
identity basis, and belongs downstream.

Applicability and classification are encoded together as
`T → Option ClassificationValue`:

- `none` is inapplicable; no classification exists;
- `some v` is applicable with class `v`.

N/A is the absence of a value, and IGN is a value.
-/

namespace SE.Persistence

@[expose] public section

-- RR.DEFINES: PS.TYPE.CLASSIFICATION
/--
A persistence classification over the transformation domain `T`.

`pattern transformation` is the applicability-and-class pair for
`transformation`. `persist` is the declared persistence set. Its relation to
the identity-preserving transformations is the predicate
`Classification.WellFormed`, stated separately rather than carried as a field.
-/
structure Classification (T : Type) where
  /-- Applicability and class: `none` is inapplicable, `some v` is applicable with class `v`. -/
  pattern : T → Option ClassificationValue
  /-- The declared persistence set. -/
  persist : T → Prop

variable {T : Type}

-- RR.DEFINES: PS.DEF.APPLICABLE
/-- `transformation` is applicable under `classification`. -/
def Classification.Applicable (classification : Classification T) (transformation : T) :
    Prop :=
  classification.pattern transformation ≠ none

-- RR.DEFINES: PS.DEF.IS_PRS
/-- `transformation` is applicable and identity-preserving under `classification`. -/
def Classification.IsIdentityPreserving (classification : Classification T)
    (transformation : T) : Prop :=
  classification.pattern transformation = some ClassificationValue.prs

-- RR.DEFINES: PS.DEF.IS_BRK
/-- `transformation` is applicable and identity-breaking under `classification`. -/
def Classification.IsIdentityBreaking (classification : Classification T)
    (transformation : T) : Prop :=
  classification.pattern transformation = some ClassificationValue.brk

-- RR.DEFINES: PS.DEF.WELL_FORMED
/--
For every transformation, if it is in the declared persistence set of
`classification`, then it is identity-preserving under `classification`.
-/
def Classification.WellFormed (classification : Classification T) : Prop :=
  ∀ transformation,
    classification.persist transformation →
      classification.IsIdentityPreserving transformation

-- RR.DEFINES: PS.DEF.COARSE
/--
The total three-valued matrix obtained by sending inapplicable to `ign`.

This forgets applicability. `coarse_eq_prs_iff` shows that the coarse value is
`prs` exactly at the identity-preserving transformations.
-/
def Classification.coarse (classification : Classification T) (transformation : T) :
    ClassificationValue :=
  (classification.pattern transformation).getD ClassificationValue.ign

/-- Applicability is decidable, so finite statements can be checked with `decide`. -/
instance (classification : Classification T) (transformation : T) :
    Decidable (classification.Applicable transformation) :=
  inferInstanceAs (Decidable (classification.pattern transformation ≠ none))

/-- Preservation is decidable, so finite statements can be checked with `decide`. -/
instance (classification : Classification T) (transformation : T) :
    Decidable (classification.IsIdentityPreserving transformation) :=
  inferInstanceAs
    (Decidable (classification.pattern transformation = some ClassificationValue.prs))

/-- Breakage is decidable, so finite statements can be checked with `decide`. -/
instance (classification : Classification T) (transformation : T) :
    Decidable (classification.IsIdentityBreaking transformation) :=
  inferInstanceAs
    (Decidable (classification.pattern transformation = some ClassificationValue.brk))

-- RR.DEFINES: PS.THM.APPLICABLE_IFF
/--
`transformation` is applicable under `classification` if and only if there
exists at least one value `v` such that the pattern of `transformation` is
`some v`.
-/
theorem Classification.applicable_iff (classification : Classification T)
    (transformation : T) :
    classification.Applicable transformation ↔
      ∃ v, classification.pattern transformation = some v := by
  unfold Classification.Applicable
  cases h : classification.pattern transformation with
  | none => simp
  | some v => simp

/-- If `transformation` is identity-preserving under `classification`, then it is applicable. -/
theorem Classification.applicable_of_isIdentityPreserving
    {classification : Classification T} {transformation : T}
    (h : classification.IsIdentityPreserving transformation) :
    classification.Applicable transformation := by
  unfold Classification.IsIdentityPreserving at h
  unfold Classification.Applicable
  simp [h]

/-- If `transformation` is identity-breaking under `classification`, then it is applicable. -/
theorem Classification.applicable_of_isIdentityBreaking
    {classification : Classification T} {transformation : T}
    (h : classification.IsIdentityBreaking transformation) :
    classification.Applicable transformation := by
  unfold Classification.IsIdentityBreaking at h
  unfold Classification.Applicable
  simp [h]

-- RR.DEFINES: PS.THM.NOT_IS_PRS_OF_IS_BRK
/--
If `transformation` is identity-breaking under `classification`, then it is not
the case that `transformation` is identity-preserving under `classification`.
-/
theorem Classification.not_isIdentityPreserving_of_isIdentityBreaking
    {classification : Classification T} {transformation : T}
    (h : classification.IsIdentityBreaking transformation) :
    ¬ classification.IsIdentityPreserving transformation := by
  unfold Classification.IsIdentityBreaking at h
  unfold Classification.IsIdentityPreserving
  rw [h]
  simp

/-- If `transformation` is inapplicable under `classification`, then its coarse value is `ign`. -/
theorem Classification.coarse_of_pattern_none
    {classification : Classification T} {transformation : T}
    (h : classification.pattern transformation = none) :
    classification.coarse transformation = ClassificationValue.ign := by
  unfold Classification.coarse
  rw [h]
  rfl

/-- If the pattern of `transformation` is `some v`, then its coarse value is `v`. -/
theorem Classification.coarse_of_pattern_some
    {classification : Classification T} {transformation : T}
    {v : ClassificationValue} (h : classification.pattern transformation = some v) :
    classification.coarse transformation = v := by
  unfold Classification.coarse
  rw [h]
  rfl

-- RR.DEFINES: PS.THM.COARSE_EQ_PRS_IFF
/--
The coarse value of `transformation` under `classification` is `prs` if and
only if `transformation` is identity-preserving under `classification`.
-/
theorem Classification.coarse_eq_prs_iff (classification : Classification T)
    (transformation : T) :
    classification.coarse transformation = ClassificationValue.prs ↔
      classification.IsIdentityPreserving transformation := by
  unfold Classification.coarse Classification.IsIdentityPreserving
  cases h : classification.pattern transformation with
  | none => simp
  | some v => cases v <;> simp

/--
The coarse value of `transformation` under `classification` is `brk` if and
only if `transformation` is identity-breaking under `classification`.
-/
theorem Classification.coarse_eq_brk_iff (classification : Classification T)
    (transformation : T) :
    classification.coarse transformation = ClassificationValue.brk ↔
      classification.IsIdentityBreaking transformation := by
  unfold Classification.coarse Classification.IsIdentityBreaking
  cases h : classification.pattern transformation with
  | none => simp
  | some v => cases v <;> simp

/--
If for every transformation the patterns of `classification` and
`classification'` are equal, then for every transformation their coarse values
are equal.
-/
theorem Classification.coarse_eq_of_pattern_eq
    {classification classification' : Classification T}
    (h : ∀ transformation,
      classification.pattern transformation = classification'.pattern transformation)
    (transformation : T) :
    classification.coarse transformation = classification'.coarse transformation := by
  unfold Classification.coarse
  rw [h transformation]

/--
If there exists at least one transformation at which the coarse values of
`classification` and `classification'` differ, then there exists at least one
transformation at which their patterns differ.
-/
theorem Classification.pattern_ne_of_coarse_ne
    {classification classification' : Classification T}
    (h : ∃ transformation,
      classification.coarse transformation ≠ classification'.coarse transformation) :
    ∃ transformation,
      classification.pattern transformation ≠ classification'.pattern transformation := by
  rcases h with ⟨t, ht⟩
  refine ⟨t, fun heq => ht ?_⟩
  unfold Classification.coarse
  rw [heq]

end

end SE.Persistence
