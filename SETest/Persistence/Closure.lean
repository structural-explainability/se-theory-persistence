/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.Persistence.Commitment.Closure
public import SETest.Persistence.Commitment

set_option autoImplicit false

/-!
# Closure Checks

Concrete checks for commitment closure and localized contradiction on small
finite carriers:

- consistent commitments where the closure establishes a required pair and a
  forbidden pair and leaves another pair undetermined;
- a contradicted generated class beside an unaffected one;
- the difference between the global `Forbidden`, which holds for every pair once
  any class is contradicted, and the local contradiction;
- an extra class constraint forcing a pair the closure leaves open.
-/

namespace SETest.Persistence

open SE.Persistence

/-- Generated identity respects any map that agrees on the generating pairs. -/
theorem eq_of_generated_of_invariant {C β : Type} {P : C → C → Prop} (f : C → β)
    (hP : ∀ x y, P x y → f x = f y) {x y : C} (h : Generated P x y) : f x = f y :=
  Generated.le_of_equivalence (s := fun a b => f a = f b)
    ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ hP h

/-! ### Consistent commitments

The carrier of `SETest.Persistence.Commitment`: `0 ~ 1` asserted same and
`1 ≠ 2` asserted distinct, on four states. -/

/-- Identifies `0` with `1` and keeps every other state apart. -/
def mergeZeroOne (i : Fin 4) : Nat :=
  if i = 0 then 1 else i.val

theorem mergeZeroOne_respects :
    ∀ x y, sameZeroOne x y → mergeZeroOne x = mergeZeroOne y := by
  rintro x y ⟨rfl, rfl⟩
  decide

theorem consistent_sameZeroOne_distinctOneTwo : Consistent sameZeroOne distinctOneTwo := by
  rintro x y ⟨rfl, rfl⟩ h
  exact absurd (eq_of_generated_of_invariant mergeZeroOne mergeZeroOne_respects h) (by decide)

-- `0 ~ 1` is required: the closure identifies them.
example : Required sameZeroOne 0 1 :=
  Generated.rel ⟨rfl, rfl⟩

-- `0 ≠ 2` is a transferred distinction: `1 ≠ 2` carried along `0 ~ 1`.
theorem transferredDistinct_zero_two : TransferredDistinct sameZeroOne distinctOneTwo 0 2 :=
  ⟨1, 2, ⟨rfl, rfl⟩, Or.inl ⟨Generated.rel ⟨rfl, rfl⟩, Generated.refl 2⟩⟩

-- Under consistency the closure decides it: `0` and `2` are forbidden.
example : Forbidden sameZeroOne distinctOneTwo 0 2 :=
  (forbidden_iff_transferredDistinct_of_consistent
    consistent_sameZeroOne_distinctOneTwo).2 transferredDistinct_zero_two

-- `2` and `3` are neither identified nor separated by the closure.
theorem not_transferredDistinct_two_three :
    ¬ TransferredDistinct sameZeroOne distinctOneTwo 2 3 := by
  rintro ⟨u, v, ⟨rfl, rfl⟩, ⟨h2u, -⟩ | ⟨h3u, -⟩⟩
  · exact absurd (eq_of_generated_of_invariant mergeZeroOne mergeZeroOne_respects h2u)
      (by decide)
  · exact absurd (eq_of_generated_of_invariant mergeZeroOne mergeZeroOne_respects h3u)
      (by decide)

-- So, under consistency, `2` and `3` are undetermined.
example : Undetermined sameZeroOne distinctOneTwo 2 3 :=
  ⟨fun h => absurd (eq_of_generated_of_invariant mergeZeroOne mergeZeroOne_respects h)
      (by decide),
    fun h => not_transferredDistinct_two_three
      ((forbidden_iff_transferredDistinct_of_consistent
        consistent_sameZeroOne_distinctOneTwo).1 h)⟩

/-! ### A contradicted class beside an unaffected class

Five states. Asserted same: `0 ~ 1`, `1 ~ 2`, `3 ~ 4`. Asserted distinct:
`0 ≠ 2` and `0 ≠ 3`. The class `{0, 1, 2}` contains the distinction `0 ≠ 2`
and is contradicted; the class `{3, 4}` is not. -/

def chainSame : Fin 5 → Fin 5 → Prop :=
  fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 3 ∧ y = 4)

def chainDistinct : Fin 5 → Fin 5 → Prop :=
  fun x y => (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3)

/-- The generated class of each state: `{0, 1, 2}` and `{3, 4}`. -/
def chainClass (i : Fin 5) : Nat :=
  if i.val ≤ 2 then 0 else 1

theorem chainClass_respects :
    ∀ x y, chainSame x y → chainClass x = chainClass y := by
  rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem generated_chain_zero_two : Generated chainSame 0 2 :=
  Generated.trans (Generated.rel (Or.inl ⟨rfl, rfl⟩))
    (Generated.rel (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem generated_chain_three_four : Generated chainSame 3 4 :=
  Generated.rel (Or.inr (Or.inr ⟨rfl, rfl⟩))

-- The class of `0` is contradicted, and so is the class of `1`.
theorem contradicted_chain_zero : Contradicted chainSame chainDistinct 0 :=
  ⟨0, 2, Or.inl ⟨rfl, rfl⟩, generated_chain_zero_two, Generated.refl 0⟩

example : Contradicted chainSame chainDistinct 1 :=
  contradicted_chain_zero.of_generated (Generated.rel (Or.inl ⟨rfl, rfl⟩))

-- The class of `3` is not contradicted: every distinction starts in `{0, 1, 2}`.
theorem not_contradicted_chain_three : ¬ Contradicted chainSame chainDistinct 3 := by
  rintro ⟨u, v, ⟨rfl, -⟩ | ⟨rfl, -⟩, -, h3u⟩ <;>
    exact absurd (eq_of_generated_of_invariant chainClass chainClass_respects h3u) (by decide)

-- The commitments are inconsistent.
theorem not_consistent_chain : ¬ Consistent chainSame chainDistinct := fun hc =>
  consistent_iff_forall_not_contradicted.1 hc 0 contradicted_chain_zero

-- Inside the contradicted class, the closure both identifies and separates `1` and `2`.
example : Generated chainSame 1 2 ∧ TransferredDistinct chainSame chainDistinct 1 2 :=
  generated_and_transferredDistinct_iff.2
    ⟨Generated.rel (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      contradicted_chain_zero.of_generated (Generated.rel (Or.inl ⟨rfl, rfl⟩))⟩

-- Across classes, `1 ≠ 4` is a plain transferred distinction: separated, not identified.
example : TransferredDistinct chainSame chainDistinct 1 4 ∧ ¬ Generated chainSame 1 4 :=
  ⟨⟨0, 3, Or.inr ⟨rfl, rfl⟩,
      Or.inl ⟨Generated.symm (Generated.rel (Or.inl ⟨rfl, rfl⟩)), generated_chain_three_four⟩⟩,
    fun h => absurd (eq_of_generated_of_invariant chainClass chainClass_respects h) (by decide)⟩

/-! ### Global `Forbidden` versus local contradiction

In the unaffected class, `3 ~ 4` is required and the closure does not separate
the pair. The global `Forbidden` still holds for it, because the commitments are
inconsistent elsewhere. -/

theorem not_transferredDistinct_chain_three_four :
    ¬ TransferredDistinct chainSame chainDistinct 3 4 := by
  rintro ⟨u, v, hD, ⟨h3u, -⟩ | ⟨h4u, -⟩⟩ <;>
    rcases hD with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact absurd (eq_of_generated_of_invariant chainClass chainClass_respects h3u) (by decide)
  · exact absurd (eq_of_generated_of_invariant chainClass chainClass_respects h3u) (by decide)
  · exact absurd (eq_of_generated_of_invariant chainClass chainClass_respects h4u) (by decide)
  · exact absurd (eq_of_generated_of_invariant chainClass chainClass_respects h4u) (by decide)

example :
    Required chainSame 3 4 ∧ Forbidden chainSame chainDistinct 3 4 ∧
      ¬ Contradicted chainSame chainDistinct 3 ∧
      ¬ TransferredDistinct chainSame chainDistinct 3 4 :=
  ⟨generated_chain_three_four, forbidden_of_not_consistent not_consistent_chain 3 4,
    not_contradicted_chain_three, not_transferredDistinct_chain_three_four⟩

/-! ### An extra class constraint

With `0 ≠ 1` and `1 ≠ 2` and no same-commitments, the closure leaves `0` and `2`
open; with at most two classes they are forced identical. -/

example :
    ¬ Generated noSame 0 2 ∧ ¬ TransferredDistinct noSame pathDistinct 0 2 ∧
      ForcedSame (AtMostClasses 2) noSame pathDistinct 0 2 :=
  pathDistinct_open_by_closure

end SETest.Persistence
