/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.Persistence.Commitment.Addition
import all SETest.Persistence.Closure

set_option autoImplicit false

/-!
# Added Commitment Checks

The carrier of `SETest.Persistence.Commitment`: `0 ~ 1` asserted same and
`1 ≠ 2` asserted distinct, on four states, with `(2, 3)` undetermined. One added
commitment settles it each way:

- `2 ~ 3` requires it;
- `2 ≠ 3` forbids it;
- `0 ~ 3` also forbids it: the known distinction `1 ≠ 2` is carried to `3`.
-/

namespace SETest.Persistence

open SE.Persistence

theorem undetermined_two_three : Undetermined sameZeroOne distinctOneTwo 2 3 :=
  ⟨fun h => absurd (eq_of_generated_of_invariant mergeZeroOne mergeZeroOne_respects h)
      (by decide),
    fun h => not_transferredDistinct_two_three
      ((forbidden_iff_transferredDistinct_of_consistent
        consistent_sameZeroOne_distinctOneTwo).1 h)⟩

-- Asserting the pair itself requires it.
example : Required (Extend sameZeroOne 2 3) 2 3 :=
  required_extend_iff.2 (Or.inr (Or.inl ⟨Generated.refl 2, Generated.refl 3⟩))

-- Asserting it distinct forbids it.
example : Forbidden sameZeroOne (Extend distinctOneTwo 2 3) 2 3 :=
  forbidden_of_distinct (Or.inr ⟨rfl, rfl⟩)

/-- Identifies `0`, `1` and `3`, and keeps `2` apart. -/
def mergeAllButTwo (i : Fin 4) : Bool :=
  if i = 2 then true else false

theorem consistent_with_zero_three : Consistent (Extend sameZeroOne 0 3) distinctOneTwo := by
  rintro x y ⟨rfl, rfl⟩ h
  refine absurd (eq_of_generated_of_invariant mergeAllButTwo ?_ h) (by decide)
  rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

-- Learning `0 ~ 3` establishes that `2` and `3` are distinct.
example : Forbidden (Extend sameZeroOne 0 3) distinctOneTwo 2 3 :=
  (forbidden_extend_same_iff consistent_with_zero_three).2 (Or.inr
    (Or.inr (Or.inr (Or.inr ⟨Generated.refl 3, transferredDistinct_zero_two⟩))))

-- The link settles the pair although it does not join its classes.
example : ¬ Undetermined (Extend sameZeroOne 0 3) distinctOneTwo 2 3 :=
  (not_undetermined_extend_same_iff undetermined_two_three consistent_with_zero_three).2
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨Generated.refl 3, transferredDistinct_zero_two⟩))))

end SETest.Persistence
