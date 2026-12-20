/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.Persistence.Commitment.Interpretation

set_option autoImplicit false

/-!
# Commitment Closure

SE.Persistence.Commitment.Closure

The closure of commitments `(P, D)` under the equivalence laws, and where a
contradiction among them lies.

The closure has two parts:

- what must be identical: `Generated P`;
- what must be distinct: `TransferredDistinct P D`, a distinction asserted
  between `u` and `v` and carried along generated identity to `x` and `y`.

`Forbidden` is defined by asking whether adding a pair would generate a pair
asserted distinct. Adding one pair merges at most two generated classes
(`generated_extend_iff`), so `Forbidden` splits into two cases
(`forbidden_iff_contradiction_or_transferredDistinct`):

- the commitments already contain a contradiction, and then every pair is
  forbidden (`forbidden_of_contradiction`);
- the pair is a transferred distinction (`forbidden_of_transferredDistinct`).

Under consistent commitments only the second case remains, so the closure
decides exactly the forbidden pairs
(`forbidden_iff_transferredDistinct_of_consistent`).

A contradiction is local. `Contradicted P D x` says the generated class of `x`
contains a pair asserted distinct. It is a property of the class
(`Contradicted.of_generated`); the commitments are consistent exactly when no
class is contradicted (`consistent_iff_forall_not_contradicted`); and the pairs
the closure both identifies and separates are exactly the pairs inside
contradicted classes (`generated_and_transferredDistinct_iff`). Pairs in other
classes keep their ordinary statuses in the closure, although the global
`Forbidden` holds for them once any class is contradicted.

The closure uses the equivalence laws only. An extra constraint on identity
relations can force identities the closure leaves open
(`pathDistinct_open_by_closure`; see `SE.Persistence.Commitment.Interpretation`).

These definitions are independent of any solver or propagation implementation.
-/

namespace SE.Persistence

@[expose] public section

variable {C : Type}

-- RR.DEFINES: PS.DEF.TRANSFERRED_DISTINCT
/--
`x` and `y` are a transferred distinction: some pair `(u, v)` is asserted
distinct, and `x` is generated-identical to one of `u`, `v` while `y` is
generated-identical to the other.
-/
def TransferredDistinct (P D : C → C → Prop) (x y : C) : Prop :=
  ∃ u v, D u v ∧
    ((Generated P x u ∧ Generated P v y) ∨ (Generated P y u ∧ Generated P v x))

-- RR.DEFINES: PS.DEF.CONTRADICTED
/--
The generated class of `x` is contradicted: it contains a pair `(u, v)` that
is asserted distinct.
-/
def Contradicted (P D : C → C → Prop) (x : C) : Prop :=
  ∃ u v, D u v ∧ Generated P u v ∧ Generated P x u

-- RR.DEFINES: PS.THM.GENERATED_EXTEND_IFF
/--
Adding one asserted pair `(a, b)` merges at most two generated classes:
`u` and `v` are generated-identical after the addition exactly when they were
before, or one is identical to `a` and the other to `b`.
-/
theorem generated_extend_iff {P : C → C → Prop} {a b u v : C} :
    Generated (Extend P a b) u v ↔
      Generated P u v ∨
        (Generated P u a ∧ Generated P b v) ∨
        (Generated P u b ∧ Generated P a v) := by
  constructor
  · intro h
    let R : C → C → Prop := fun s t =>
      Generated P s t ∨
        (Generated P s a ∧ Generated P b t) ∨
        (Generated P s b ∧ Generated P a t)
    have hR : Equivalence R := by
      refine ⟨fun s => Or.inl (Generated.refl s), ?_, ?_⟩
      · rintro s t (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl (Generated.symm h)
        · exact Or.inr (Or.inr ⟨Generated.symm h2, Generated.symm h1⟩)
        · exact Or.inr (Or.inl ⟨Generated.symm h2, Generated.symm h1⟩)
      · rintro s t w (h | ⟨h1, h2⟩ | ⟨h1, h2⟩) (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
        · exact Or.inl (Generated.trans h k)
        · exact Or.inr (Or.inl ⟨Generated.trans h k1, k2⟩)
        · exact Or.inr (Or.inr ⟨Generated.trans h k1, k2⟩)
        · exact Or.inr (Or.inl ⟨h1, Generated.trans h2 k⟩)
        · exact Or.inr (Or.inl ⟨h1, k2⟩)
        · exact Or.inl (Generated.trans h1 k2)
        · exact Or.inr (Or.inr ⟨h1, Generated.trans h2 k⟩)
        · exact Or.inl (Generated.trans h1 k2)
        · exact Or.inr (Or.inr ⟨h1, k2⟩)
    refine Generated.le_of_equivalence hR ?_ h
    rintro s t (hp | ⟨rfl, rfl⟩)
    · exact Or.inl (Generated.rel hp)
    · exact Or.inr (Or.inl ⟨Generated.refl _, Generated.refl _⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact generated_extend_of_generated h
    · exact Generated.trans (generated_extend_of_generated h1)
        (Generated.trans (generated_extend_self P a b) (generated_extend_of_generated h2))
    · exact Generated.trans (generated_extend_of_generated h1)
        (Generated.trans (Generated.symm (generated_extend_self P a b))
          (generated_extend_of_generated h2))

-- RR.DEFINES: PS.THM.NOT_CONSISTENT_IFF_CONTRADICTION
/-- The commitments are inconsistent exactly when some pair asserted distinct is generated-identical. -/
theorem not_consistent_iff_contradiction {P D : C → C → Prop} :
    ¬ Consistent P D ↔ ∃ u v, D u v ∧ Generated P u v := by
  constructor
  · intro h
    refine Classical.byContradiction fun hno => h ?_
    intro u v hD hg
    exact hno ⟨u, v, hD, hg⟩
  · rintro ⟨u, v, hD, hg⟩ hc
    exact hc u v hD hg

-- RR.DEFINES: PS.THM.FORBIDDEN_IFF_CONTRADICTION_OR_TRANSFERRED_DISTINCT
/--
A pair is forbidden exactly when the commitments already contain a
contradiction or the pair is a transferred distinction.
-/
theorem forbidden_iff_contradiction_or_transferredDistinct {P D : C → C → Prop} {x y : C} :
    Forbidden P D x y ↔
      (∃ u v, D u v ∧ Generated P u v) ∨ TransferredDistinct P D x y := by
  constructor
  · rintro ⟨u, v, hD, hg⟩
    rcases generated_extend_iff.1 hg with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨u, v, hD, h⟩
    · exact Or.inr ⟨u, v, hD, Or.inl ⟨Generated.symm h1, Generated.symm h2⟩⟩
    · exact Or.inr ⟨u, v, hD, Or.inr ⟨Generated.symm h1, Generated.symm h2⟩⟩
  · rintro (⟨u, v, hD, h⟩ | ⟨u, v, hD, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact ⟨u, v, hD, generated_extend_iff.2 (Or.inl h)⟩
    · exact ⟨u, v, hD,
        generated_extend_iff.2 (Or.inr (Or.inl ⟨Generated.symm h1, Generated.symm h2⟩))⟩
    · exact ⟨u, v, hD,
        generated_extend_iff.2 (Or.inr (Or.inr ⟨Generated.symm h1, Generated.symm h2⟩))⟩

-- RR.DEFINES: PS.THM.FORBIDDEN_IFF_NOT_CONSISTENT_OR_TRANSFERRED_DISTINCT
/--
A pair is forbidden exactly when the commitments are inconsistent or the pair
is a transferred distinction.
-/
theorem forbidden_iff_not_consistent_or_transferredDistinct {P D : C → C → Prop} {x y : C} :
    Forbidden P D x y ↔ ¬ Consistent P D ∨ TransferredDistinct P D x y := by
  rw [forbidden_iff_contradiction_or_transferredDistinct, not_consistent_iff_contradiction]

-- RR.DEFINES: PS.THM.FORBIDDEN_OF_TRANSFERRED_DISTINCT
/-- A transferred distinction is forbidden, with no hypothesis on the commitments. -/
theorem forbidden_of_transferredDistinct {P D : C → C → Prop} {x y : C}
    (h : TransferredDistinct P D x y) : Forbidden P D x y :=
  forbidden_iff_contradiction_or_transferredDistinct.2 (Or.inr h)

-- RR.DEFINES: PS.THM.FORBIDDEN_IFF_TRANSFERRED_DISTINCT_OF_CONSISTENT
/--
Under consistent commitments, a pair is forbidden exactly when it is a
transferred distinction: the closure decides every forbidden pair.
-/
theorem forbidden_iff_transferredDistinct_of_consistent {P D : C → C → Prop}
    (hc : Consistent P D) {x y : C} :
    Forbidden P D x y ↔ TransferredDistinct P D x y := by
  rw [forbidden_iff_contradiction_or_transferredDistinct]
  constructor
  · rintro (⟨u, v, hD, hg⟩ | h)
    · exact absurd hg (hc u v hD)
    · exact h
  · exact Or.inr

-- RR.DEFINES: PS.THM.FORBIDDEN_OF_CONTRADICTION
/-- When some pair asserted distinct is generated-identical, every pair is forbidden. -/
theorem forbidden_of_contradiction {P D : C → C → Prop}
    (h : ∃ u v, D u v ∧ Generated P u v) (x y : C) : Forbidden P D x y :=
  forbidden_iff_contradiction_or_transferredDistinct.2 (Or.inl h)

-- RR.DEFINES: PS.THM.FORBIDDEN_OF_NOT_CONSISTENT
/-- Under inconsistent commitments, every pair is forbidden. -/
theorem forbidden_of_not_consistent {P D : C → C → Prop}
    (h : ¬ Consistent P D) (x y : C) : Forbidden P D x y :=
  forbidden_of_contradiction (not_consistent_iff_contradiction.1 h) x y

-- RR.DEFINES: PS.THM.CONTRADICTED_OF_GENERATED
/-- Being contradicted is a property of a generated class. -/
theorem Contradicted.of_generated {P D : C → C → Prop} {x y : C}
    (h : Contradicted P D x) (hxy : Generated P x y) : Contradicted P D y := by
  obtain ⟨u, v, hD, huv, hxu⟩ := h
  exact ⟨u, v, hD, huv, Generated.trans (Generated.symm hxy) hxu⟩

-- RR.DEFINES: PS.THM.CONSISTENT_IFF_FORALL_NOT_CONTRADICTED
/-- The commitments are consistent exactly when no generated class is contradicted. -/
theorem consistent_iff_forall_not_contradicted {P D : C → C → Prop} :
    Consistent P D ↔ ∀ x, ¬ Contradicted P D x := by
  constructor
  · rintro hc x ⟨u, v, hD, huv, -⟩
    exact hc u v hD huv
  · intro h u v hD huv
    exact h u ⟨u, v, hD, huv, Generated.refl u⟩

-- RR.DEFINES: PS.THM.GENERATED_AND_TRANSFERRED_DISTINCT_IFF
/--
Localization of contradiction. A generated-identical pair is also a
transferred distinction exactly when its class is contradicted. The pairs the
closure both identifies and separates are the pairs inside contradicted
classes, and no others.
-/
theorem generated_and_transferredDistinct_iff {P D : C → C → Prop} {x y : C} :
    Generated P x y ∧ TransferredDistinct P D x y ↔
      Generated P x y ∧ Contradicted P D x := by
  constructor
  · rintro ⟨hxy, u, v, hD, ⟨hxu, hvy⟩ | ⟨hyu, hvx⟩⟩
    · exact ⟨hxy, u, v, hD,
        Generated.trans (Generated.symm hxu) (Generated.trans hxy (Generated.symm hvy)), hxu⟩
    · exact ⟨hxy, u, v, hD,
        Generated.trans (Generated.symm hyu)
          (Generated.trans (Generated.symm hxy) (Generated.symm hvx)),
        Generated.trans hxy hyu⟩
  · rintro ⟨hxy, u, v, hD, huv, hxu⟩
    exact ⟨hxy, u, v, hD,
      Or.inl ⟨hxu, Generated.trans (Generated.symm huv) (Generated.trans (Generated.symm hxu) hxy)⟩⟩

/-- With no same-commitments on three states, generated identity is equality. -/
theorem generated_noSame_eq {x y : Fin 3} (h : Generated noSame x y) : x = y :=
  Generated.le_of_equivalence (s := fun a b : Fin 3 => a = b)
    ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ (fun _ _ hf => hf.elim) h

-- RR.DEFINES: PS.THM.PATH_DISTINCT_OPEN_BY_CLOSURE
/--
The closure can leave open what an extra constraint forces. With `0 ≠ 1` and
`1 ≠ 2` asserted and no same-commitments, the closure neither identifies nor
separates `0` and `2`, yet with at most two classes they are forced identical.
-/
theorem pathDistinct_open_by_closure :
    ¬ Generated noSame 0 2 ∧ ¬ TransferredDistinct noSame pathDistinct 0 2 ∧
      ForcedSame (AtMostClasses 2) noSame pathDistinct 0 2 := by
  refine ⟨pathDistinct_not_required, ?_, pathDistinct_forcedSame⟩
  rintro ⟨u, v, hD, ⟨h0u, hv2⟩ | ⟨h2u, hv0⟩⟩
  · have e1 := generated_noSame_eq h0u
    have e2 := generated_noSame_eq hv2
    subst e1
    subst e2
    rcases hD with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · have e1 := generated_noSame_eq h2u
    have e2 := generated_noSame_eq hv0
    subst e1
    subst e2
    rcases hD with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)

end

end SE.Persistence
