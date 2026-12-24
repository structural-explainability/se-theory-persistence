/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.Persistence.Commitment.Closure

set_option autoImplicit false

/-!
# Adding One Commitment

SE.Persistence.Commitment.Addition

How one further commitment settles an undetermined pair `(x, y)`.

- Adding `u ~ v` requires `x ~ y` exactly when `(u, v)` joins the classes of
  `x` and `y` (`required_extend_iff`).
- Adding `u ≠ v` forbids `x ~ y` exactly when `(u, v)` joins those classes
  (`forbidden_extend_distinct_iff`).
- Adding `u ~ v` can also forbid `x ~ y`: the link carries a distinction already
  present on one side to the other (`forbidden_extend_same_iff`). Learning that
  two states are the same can therefore establish that two others are distinct
  (`exists_same_commitment_forbids`).

Adding `u ≠ v` never makes a pair required, because `Required` does not depend
on the distinct-commitments. An extra constraint on identity relations changes
this (`pathDistinct_forcedSame`).

The characterizations of `Forbidden` assume the commitments remain consistent
after the addition. Otherwise every pair is forbidden
(`forbidden_of_not_consistent`), and the judgment is uninformative.
-/

namespace SE.Persistence

@[expose] public section

variable {C : Type}

-- RR.DEFINES: PS.DEF.JOINS
/--
The pair `(u, v)` joins the classes of `x` and `y`: one of `u`, `v` is
generated-identical to `x` and the other to `y`.
-/
def Joins (P : C → C → Prop) (x y u v : C) : Prop :=
  (Generated P x u ∧ Generated P v y) ∨ (Generated P y u ∧ Generated P v x)

-- RR.DEFINES: PS.DEF.CARRIES_DISTINCTION
/--
The link `(u, v)` carries a distinction between `x` and `y`: one endpoint of the
link is generated-identical to one of `x`, `y`, and the other endpoint is a
transferred distinction from the other.
-/
def CarriesDistinction (P D : C → C → Prop) (x y u v : C) : Prop :=
  (Generated P x u ∧ TransferredDistinct P D v y) ∨
  (Generated P x v ∧ TransferredDistinct P D u y) ∨
  (Generated P y u ∧ TransferredDistinct P D v x) ∨
  (Generated P y v ∧ TransferredDistinct P D u x)

/-- A transferred distinction is symmetric. -/
theorem TransferredDistinct.symm {P D : C → C → Prop} {x y : C}
    (h : TransferredDistinct P D x y) : TransferredDistinct P D y x :=
  let ⟨u, v, hD, hj⟩ := h
  ⟨u, v, hD, hj.symm⟩

/-- A transferred distinction moves along generated identity on its left side. -/
theorem TransferredDistinct.of_generated_left {P D : C → C → Prop} {x x' y : C}
    (hx : Generated P x x') (h : TransferredDistinct P D x' y) :
    TransferredDistinct P D x y := by
  obtain ⟨u, v, hD, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨u, v, hD, Or.inl ⟨Generated.trans hx h1, h2⟩⟩
  · exact ⟨u, v, hD, Or.inr ⟨h1, Generated.trans h2 (Generated.symm hx)⟩⟩

/-- Adding a same-commitment keeps every transferred distinction. -/
theorem TransferredDistinct.extend_same {P D : C → C → Prop} {x y : C} (u v : C)
    (h : TransferredDistinct P D x y) : TransferredDistinct (Extend P u v) D x y := by
  obtain ⟨a, b, hD, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨a, b, hD,
      Or.inl ⟨generated_extend_of_generated h1, generated_extend_of_generated h2⟩⟩
  · exact ⟨a, b, hD,
      Or.inr ⟨generated_extend_of_generated h1, generated_extend_of_generated h2⟩⟩

-- RR.DEFINES: PS.THM.REQUIRED_EXTEND_IFF
/--
R4.4a: after adding `u ~ v`, a pair is required exactly when it was required
before or the link joins its classes. No hypothesis on the commitments.
-/
theorem required_extend_iff {P : C → C → Prop} {x y u v : C} :
    Required (Extend P u v) x y ↔ Required P x y ∨ Joins P x y u v := by
  unfold Required Joins
  rw [generated_extend_iff]
  constructor
  · rintro (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨Generated.symm h2, Generated.symm h1⟩)
  · rintro (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨Generated.symm h2, Generated.symm h1⟩)

-- RR.DEFINES: PS.THM.TRANSFERRED_DISTINCT_EXTEND_DISTINCT_IFF
/--
After adding `u ≠ v`, a pair is a transferred distinction exactly when it was
one before or the new pair joins its classes. No hypothesis on the commitments.
-/
theorem transferredDistinct_extend_distinct_iff {P D : C → C → Prop} {x y u v : C} :
    TransferredDistinct P (Extend D u v) x y ↔
      TransferredDistinct P D x y ∨ Joins P x y u v := by
  constructor
  · rintro ⟨a, b, hD | ⟨rfl, rfl⟩, h⟩
    · exact Or.inl ⟨a, b, hD, h⟩
    · exact Or.inr h
  · rintro (⟨a, b, hD, h⟩ | h)
    · exact ⟨a, b, Or.inl hD, h⟩
    · exact ⟨u, v, Or.inr ⟨rfl, rfl⟩, h⟩

-- RR.DEFINES: PS.THM.FORBIDDEN_EXTEND_DISTINCT_IFF
/--
R4.4b: when the commitments remain consistent after adding `u ≠ v`, a pair is
forbidden exactly when it was forbidden before or the new pair joins its classes.
-/
theorem forbidden_extend_distinct_iff {P D : C → C → Prop} {x y u v : C}
    (hc : Consistent P (Extend D u v)) :
    Forbidden P (Extend D u v) x y ↔ Forbidden P D x y ∨ Joins P x y u v := by
  have hc₀ : Consistent P D := hc.mono (fun _ _ h => h) (fun _ _ h => Or.inl h)
  rw [forbidden_iff_transferredDistinct_of_consistent hc,
    forbidden_iff_transferredDistinct_of_consistent hc₀,
    transferredDistinct_extend_distinct_iff]

-- RR.DEFINES: PS.THM.FORBIDDEN_EXTEND_SAME_IFF
/--
R4.4c: when the commitments remain consistent after adding `u ~ v`, a pair is
forbidden exactly when it was forbidden before or the link carries a distinction
between its members.
-/
theorem forbidden_extend_same_iff {P D : C → C → Prop} {x y u v : C}
    (hc : Consistent (Extend P u v) D) :
    Forbidden (Extend P u v) D x y ↔
      Forbidden P D x y ∨ CarriesDistinction P D x y u v := by
  have hc₀ : Consistent P D := hc.mono (fun _ _ h => Or.inl h) (fun _ _ h => h)
  rw [forbidden_iff_transferredDistinct_of_consistent hc,
    forbidden_iff_transferredDistinct_of_consistent hc₀]
  constructor
  · -- Reduce to one orientation of the asserted distinction.
    have key : ∀ {s t a b : C}, D a b → Generated (Extend P u v) s a →
        Generated (Extend P u v) b t →
        TransferredDistinct P D s t ∨
          (Generated P s u ∧ TransferredDistinct P D v t) ∨
          (Generated P s v ∧ TransferredDistinct P D u t) ∨
          (Generated P t u ∧ TransferredDistinct P D v s) ∨
          (Generated P t v ∧ TransferredDistinct P D u s) := by
      intro s t a b hD hsa hbt
      have link : Generated (Extend P u v) u v := generated_extend_self P u v
      rcases generated_extend_iff.1 hsa with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases generated_extend_iff.1 hbt with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact Or.inl ⟨a, b, hD, Or.inl ⟨h, k⟩⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨Generated.symm k2, a, b, hD, Or.inr ⟨h, k1⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨Generated.symm k2, a, b, hD, Or.inr ⟨h, k1⟩⟩)))
      · exact Or.inr (Or.inl ⟨h1, a, b, hD, Or.inl ⟨h2, k⟩⟩)
      · -- The distinction would join the two ends of the new link.
        exact absurd (Generated.trans (generated_extend_of_generated (Generated.symm h2))
          (Generated.trans (Generated.symm link)
            (generated_extend_of_generated (Generated.symm k1)))) (hc a b hD)
      · exact absurd (Generated.trans (Generated.symm h2) (Generated.symm k1)) (hc₀ a b hD)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, a, b, hD, Or.inl ⟨h2, k⟩⟩))
      · exact absurd (Generated.trans (Generated.symm h2) (Generated.symm k1)) (hc₀ a b hD)
      · exact absurd (Generated.trans (generated_extend_of_generated (Generated.symm h2))
          (Generated.trans link
            (generated_extend_of_generated (Generated.symm k1)))) (hc a b hD)
    rintro ⟨a, b, hD, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rcases key hD h1 h2 with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rcases key hD h1 h2 with h | h | h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  · have link : Generated (Extend P u v) u v := generated_extend_self P u v
    have carry : ∀ {s t p q : C}, Generated (Extend P u v) p q → Generated P s p →
        TransferredDistinct P D q t → TransferredDistinct (Extend P u v) D s t :=
      fun hpq hs ht => (ht.extend_same u v).of_generated_left
        (Generated.trans (generated_extend_of_generated hs) hpq)
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.extend_same u v
    · exact carry link h1 h2
    · exact carry (Generated.symm link) h1 h2
    · exact (carry link h1 h2).symm
    · exact (carry (Generated.symm link) h1 h2).symm

-- RR.DEFINES: PS.THM.NOT_UNDETERMINED_EXTEND_SAME_IFF
/--
R4.4 corrected: when the commitments remain consistent, adding `u ~ v` settles an
undetermined pair exactly when the link joins its classes, which requires it, or
carries a distinction between its members, which forbids it.
-/
theorem not_undetermined_extend_same_iff {P D : C → C → Prop} {x y u v : C}
    (hu : Undetermined P D x y) (hc : Consistent (Extend P u v) D) :
    ¬ Undetermined (Extend P u v) D x y ↔
      Joins P x y u v ∨ CarriesDistinction P D x y u v := by
  have hr : Required (Extend P u v) x y ↔ Joins P x y u v :=
    required_extend_iff.trans ⟨fun h => h.resolve_left hu.1, Or.inr⟩
  have hf : Forbidden (Extend P u v) D x y ↔ CarriesDistinction P D x y u v :=
    (forbidden_extend_same_iff hc).trans ⟨fun h => h.resolve_left hu.2, Or.inr⟩
  unfold Undetermined
  rw [hr, hf]
  constructor
  · intro h
    exact Classical.byContradiction fun hn => h ⟨fun h1 => hn (Or.inl h1), fun h2 => hn (Or.inr h2)⟩
  · rintro (h | h) ⟨h1, h2⟩
    · exact h1 h
    · exact h2 h

-- RR.DEFINES: PS.THM.NOT_UNDETERMINED_EXTEND_DISTINCT_IFF
/--
When the commitments remain consistent, adding `u ≠ v` settles an undetermined
pair exactly when the new pair joins its classes, which forbids it. It never
makes the pair required.
-/
theorem not_undetermined_extend_distinct_iff {P D : C → C → Prop} {x y u v : C}
    (hu : Undetermined P D x y) (hc : Consistent P (Extend D u v)) :
    ¬ Undetermined P (Extend D u v) x y ↔ Joins P x y u v := by
  have hf : Forbidden P (Extend D u v) x y ↔ Joins P x y u v :=
    (forbidden_extend_distinct_iff hc).trans ⟨fun h => h.resolve_left hu.2, Or.inr⟩
  unfold Undetermined
  rw [hf]
  constructor
  · intro h
    exact Classical.byContradiction fun hn => h ⟨hu.1, hn⟩
  · rintro h ⟨_, h2⟩
    exact h2 h

-- RR.DEFINES: PS.THM.EXISTS_SAME_COMMITMENT_FORBIDS
/--
Learning that two states are the same can establish that two others are
distinct. On three states with `1 ≠ 2` asserted, `(0, 1)` is undetermined;
adding `0 ~ 2` keeps the commitments consistent and forbids it. The case omitted
from R4.4 as first stated.
-/
theorem exists_same_commitment_forbids :
    ∃ (P D : Fin 3 → Fin 3 → Prop) (x y u v : Fin 3),
      Undetermined P D x y ∧ Consistent (Extend P u v) D ∧
        Forbidden (Extend P u v) D x y ∧ ¬ Joins P x y u v := by
  have hG : ∀ {a b : Fin 3}, Generated noSame a b → a = b := generated_noSame_eq
  have hc₀ : Consistent noSame (fun a b : Fin 3 => a = 1 ∧ b = 2) := by
    rintro a b ⟨rfl, rfl⟩ h
    exact absurd (hG h) (by decide)
  have hc : Consistent (Extend noSame 0 2) (fun a b : Fin 3 => a = 1 ∧ b = 2) := by
    rintro a b ⟨rfl, rfl⟩ h
    rcases generated_extend_iff.1 h with h | ⟨h, _⟩ | ⟨h, _⟩ <;>
      exact absurd (hG h) (by decide)
  refine ⟨noSame, fun a b => a = 1 ∧ b = 2, 0, 1, 0, 2, ⟨?_, ?_⟩, hc, ?_, ?_⟩
  · intro h
    exact absurd (hG h) (by decide)
  · intro h
    obtain ⟨a, b, ⟨rfl, rfl⟩, ⟨h, _⟩ | ⟨_, h⟩⟩ :=
      (forbidden_iff_transferredDistinct_of_consistent hc₀).1 h
    · exact absurd (hG h) (by decide)
    · exact absurd (hG h) (by decide)
  · exact (forbidden_extend_same_iff hc).2 (Or.inr (Or.inl
      ⟨Generated.refl 0, 1, 2, ⟨rfl, rfl⟩, Or.inr ⟨Generated.refl 1, Generated.refl 2⟩⟩))
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact absurd (hG h) (by decide)
    · exact absurd (hG h) (by decide)

end

end SE.Persistence
