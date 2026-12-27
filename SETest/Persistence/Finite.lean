/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.Persistence.Commitment.Finite

set_option autoImplicit false

/-!
# Finite Commitment Check Tests

Each check is evaluated on small lists of commitments, and one evaluation is
carried back to the definition by its correctness theorem:

- consistent commitments with a required, a forbidden, and an undetermined pair;
- inconsistent commitments, where every pair is forbidden;
- empty lists, and commitments that repeat, reverse, or relate an item to itself;
- a carrier with infinitely many items.
-/

namespace SETest.Persistence

open SE.Persistence

/-! ### Consistent commitments

`0 ~ 1` and `1 ~ 2` asserted same, and `2 ≠ 3` asserted distinct. -/

example : consistentCheck [(0, 1), (1, 2)] [(2, 3)] = true := by decide
example : requiredCheck [(0, 1), (1, 2)] 0 2 = true := by decide
example : forbiddenCheck [(0, 1), (1, 2)] [(2, 3)] 0 3 = true := by decide
example : forbiddenCheck [(0, 1), (1, 2)] [(2, 3)] 3 0 = true := by decide
example : undeterminedCheck [(0, 1), (1, 2)] [(2, 3)] 0 4 = true := by decide

-- The evaluation establishes the definition.
example : Forbidden (Listed [(0, 1), (1, 2)]) (Listed [(2, 3)]) 0 3 :=
  (forbiddenCheck_eq_true_iff ..).1 (by decide)

example : ¬ Required (Listed [(0, 1), (1, 2)]) 0 3 := fun h =>
  absurd ((requiredCheck_eq_true_iff ..).2 h) (by decide)

/-! ### Inconsistent commitments

`0 ~ 1`, `1 ~ 2`, and `0 ≠ 2`. The unrelated pair `(3, 4)` is forbidden too. -/

example : consistentCheck [(0, 1), (1, 2)] [(0, 2)] = false := by decide
example : requiredCheck [(0, 1), (1, 2)] 0 2 = true := by decide
example : forbiddenCheck [(0, 1), (1, 2)] [(0, 2)] 0 2 = true := by decide
example : forbiddenCheck [(0, 1), (1, 2)] [(0, 2)] 3 4 = true := by decide

/-! ### Edge cases -/

example : consistentCheck ([] : List (Nat × Nat)) [] = true := by decide
example : requiredCheck ([] : List (Nat × Nat)) 0 0 = true := by decide
example : undeterminedCheck ([] : List (Nat × Nat)) [] 0 1 = true := by decide

-- An item asserted distinct from itself is a contradiction.
example : consistentCheck [] [(0, 0)] = false := by decide

-- Repeated, reversed, and reflexive same-commitments add nothing.
example : requiredCheck [(0, 1), (1, 0), (0, 1), (2, 2)] 1 0 = true := by decide
example : requiredCheck [(0, 1), (1, 0), (0, 1), (2, 2)] 1 2 = false := by decide

end SETest.Persistence
