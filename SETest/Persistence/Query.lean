/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.Persistence.Commitment.Query
import all SETest.Persistence.Addition
import all SETest.Persistence.Closure

set_option autoImplicit false

/-!
# Query Checks

- With `0 ~ 1` and `1 ≠ 2` asserted on four states, asking `(3, 2)` guarantees
  settlement of `2 ~ 3`, and asking every pair that avoids `2` and `3` together
  does not.
- With at most two individuals, the indirect queries `(0, 2)` and `(2, 1)`
  guarantee settlement of `0 ~ 1`; without a limit they do not.
-/

namespace SETest.Persistence

open SE.Persistence

-- The claim itself, asked in the other direction.
example : GuaranteesSettlement (Admissible sameZeroOne distinctOneTwo)
    (fun u v => u = 3 ∧ v = 2) 2 3 :=
  (guaranteesSettlement_iff_exists_joins undetermined_two_three).2
    ⟨3, 2, ⟨rfl, rfl⟩, Or.inr ⟨Generated.refl 3, Generated.refl 2⟩⟩

-- Every other query together: no guarantee.
example : ¬ GuaranteesSettlement (Admissible sameZeroOne distinctOneTwo)
    (fun u v => ¬ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))) 2 3 := by
  rw [guaranteesSettlement_iff_exists_joins undetermined_two_three]
  have hm : ∀ a b : Fin 4, mergeZeroOne a = mergeZeroOne b → (a = 2 ↔ b = 2) ∧ (a = 3 ↔ b = 3) := by
    decide
  have hG : ∀ {a b : Fin 4}, Generated sameZeroOne a b → (a = 2 ↔ b = 2) ∧ (a = 3 ↔ b = 3) :=
    fun h => hm _ _ (eq_of_generated_of_invariant mergeZeroOne mergeZeroOne_respects h)
  rintro ⟨u, v, hS, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact hS (Or.inl ⟨(hG h1).1.1 rfl, (hG h2).2.2 rfl⟩)
  · exact hS (Or.inr ⟨(hG h1).2.1 rfl, (hG h2).1.2 rfl⟩)

-- With at most two individuals the indirect queries suffice.
example : GuaranteesSettlement
    (AdmissibleUnder (AtMostClasses 2) (fun _ _ => False) (fun _ _ => False))
    throughTwo 0 1 :=
  (guaranteesSettlement_twoClasses_iff ⟨fun _ _ => True,
      ⟨⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
        fun _ _ _ => trivial, fun _ _ h => h.elim⟩,
      fun _ => 0, fun _ _ => ⟨fun _ => rfl, fun _ => trivial⟩⟩).2
    (Generated.trans (Generated.rel (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      (Generated.rel (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))

-- With no admissible relation a guarantee holds vacuously and nothing may be settled.
example : GuaranteesSettlement (fun _ : Fin 2 → Fin 2 → Prop => False) (fun _ _ => False) 0 1 ∧
    ¬ MaySettle (fun _ : Fin 2 → Fin 2 → Prop => False) (fun _ _ => False) 0 1 :=
  ⟨fun _ h => h.elim, fun ⟨_, h, _⟩ => h⟩

end SETest.Persistence
