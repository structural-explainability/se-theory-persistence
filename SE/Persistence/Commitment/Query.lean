/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.Persistence.Commitment.Addition

set_option autoImplicit false

/-!
# Settling a Pair by Queries

SE.Persistence.Commitment.Query

A query asks whether two states are the same individual. A set `S` of queries is
asked about one unknown identity relation `E`, which is taken from a set `Adm` of
admissible relations. Two questions are kept apart for a claim `x ~ y`:

- `MaySettle`: the answers of some admissible relation settle the claim;
- `GuaranteesSettlement`: the answers of every admissible relation settle it.

Assumptions of the setting:

- **Queries.** Any pairs may be asked. They are fixed in advance, and all of them
  are answered. Strategies that choose a query after seeing earlier answers are
  not modeled.
- **Answers.** Answers are truthful: they are the answers of the admissible
  relation being asked about. Mistaken or missing answers are not modeled.
- **Individuals.** `Adm := Admissible P D` places no limit on the number of
  individuals. A limit is a constraint, `Adm := AdmissibleUnder (AtMostClasses k) P D`.

Results:

- answers are commitments: a claim is settled by the answers of `E` exactly when
  it is required or forbidden once those answers are added
  (`settledByAnswers_iff`);
- with no limit on individuals, a set guarantees settlement of an undetermined
  claim exactly when it asks some pair joining the classes of `x` and `y`
  (`guaranteesSettlement_iff_exists_joins`). No combination of other queries
  guarantees it, however many are asked;
- a set may settle a claim without guaranteeing it
  (`exists_maySettle_not_guarantees`);
- with at most two individuals, a set guarantees settlement exactly when `P`, `D`
  and the queried pairs connect `x` to `y`
  (`guaranteesSettlement_twoClasses_iff`), so indirect queries can suffice.

Open: a characterization for a limit of three or more. Neither rule is exact for
three (`threeClasses_connected_not_guarantees`,
`threeClasses_guarantees_not_joins`).
-/

namespace SE.Persistence

@[expose] public section

variable {C : Type}

-- RR.DEFINES: PS.DEF.SAME_ANSWERS
/-- `E` and `E'` answer every query of `S` the same way. -/
def SameAnswers (S E E' : C → C → Prop) : Prop :=
  ∀ u v, S u v → (E u v ↔ E' u v)

-- RR.DEFINES: PS.DEF.SETTLED_BY_ANSWERS
/--
The answers of `E` to the queries `S` settle whether `x ~ y`: every admissible
relation giving the same answers agrees with `E` on the pair.
-/
def SettledByAnswers (Adm : (C → C → Prop) → Prop) (S E : C → C → Prop) (x y : C) : Prop :=
  ∀ E', Adm E' → SameAnswers S E E' → (E x y ↔ E' x y)

-- RR.DEFINES: PS.DEF.MAY_SETTLE
/-- The queries `S` may settle whether `x ~ y`: the answers of some admissible relation do. -/
def MaySettle (Adm : (C → C → Prop) → Prop) (S : C → C → Prop) (x y : C) : Prop :=
  ∃ E, Adm E ∧ SettledByAnswers Adm S E x y

-- RR.DEFINES: PS.DEF.GUARANTEES_SETTLEMENT
/--
The queries `S` guarantee settlement of whether `x ~ y`: the answers of every
admissible relation settle it. This holds vacuously when no relation is
admissible.
-/
def GuaranteesSettlement (Adm : (C → C → Prop) → Prop) (S : C → C → Prop) (x y : C) : Prop :=
  ∀ E, Adm E → SettledByAnswers Adm S E x y

-- RR.DEFINES: PS.THM.MAY_SETTLE_OF_GUARANTEES
/-- When some relation is admissible, a guarantee of settlement gives a possibility of it. -/
theorem GuaranteesSettlement.maySettle {Adm : (C → C → Prop) → Prop} {S : C → C → Prop}
    {x y : C} (hA : ∃ E, Adm E) (h : GuaranteesSettlement Adm S x y) :
    MaySettle Adm S x y :=
  let ⟨E, hE⟩ := hA
  ⟨E, hE, h E hE⟩

-- RR.DEFINES: PS.THM.GUARANTEES_SETTLEMENT_MONO
/-- Asking more queries, or having fewer admissible relations, keeps a guarantee. -/
theorem GuaranteesSettlement.mono {Adm Adm' : (C → C → Prop) → Prop} {S S' : C → C → Prop}
    {x y : C} (hA : ∀ E, Adm' E → Adm E) (hS : ∀ u v, S u v → S' u v)
    (h : GuaranteesSettlement Adm S x y) : GuaranteesSettlement Adm' S' x y :=
  fun E hE E' hE' hs => h E (hA E hE) E' (hA E' hE') fun u v hq => hs u v (hS u v hq)

/-! ### Answers are commitments -/

-- RR.DEFINES: PS.DEF.ANSWERED_SAME
/-- `P` together with the queries `E` answers "same". -/
def AnsweredSame (P S E : C → C → Prop) : C → C → Prop :=
  fun u v => P u v ∨ (S u v ∧ E u v)

-- RR.DEFINES: PS.DEF.ANSWERED_DISTINCT
/-- `D` together with the queries `E` answers "distinct". -/
def AnsweredDistinct (D S E : C → C → Prop) : C → C → Prop :=
  fun u v => D u v ∨ (S u v ∧ ¬ E u v)

-- RR.DEFINES: PS.THM.ADMISSIBLE_ANSWERED_IFF
/--
The admissible relations giving the same answers as `E` are exactly those
admissible once the answers of `E` are added as commitments.
-/
theorem admissible_answered_iff {P D S E E' : C → C → Prop} :
    Admissible (AnsweredSame P S E) (AnsweredDistinct D S E) E' ↔
      Admissible P D E' ∧ SameAnswers S E E' := by
  constructor
  · rintro ⟨he, hP, hD⟩
    refine ⟨⟨he, fun u v h => hP u v (Or.inl h), fun u v h => hD u v (Or.inl h)⟩, ?_⟩
    intro u v hS
    exact ⟨fun h => hP u v (Or.inr ⟨hS, h⟩),
      fun h' => Classical.byContradiction fun h => hD u v (Or.inr ⟨hS, h⟩) h'⟩
  · rintro ⟨⟨he, hP, hD⟩, hs⟩
    refine ⟨he, ?_, ?_⟩
    · rintro u v (h | ⟨hS, h⟩)
      · exact hP u v h
      · exact (hs u v hS).1 h
    · rintro u v (h | ⟨hS, h⟩) h'
      · exact hD u v h h'
      · exact h ((hs u v hS).2 h')

-- RR.DEFINES: PS.THM.SETTLED_BY_ANSWERS_IFF
/--
The answers of an admissible `E` settle whether `x ~ y` exactly when, with those
answers added as commitments, the pair is required or forbidden.
-/
theorem settledByAnswers_iff {P D S E : C → C → Prop} (hE : Admissible P D E) {x y : C} :
    SettledByAnswers (Admissible P D) S E x y ↔
      Required (AnsweredSame P S E) x y ∨
        Forbidden (AnsweredSame P S E) (AnsweredDistinct D S E) x y := by
  have hself : Admissible (AnsweredSame P S E) (AnsweredDistinct D S E) E :=
    admissible_answered_iff.2 ⟨hE, fun _ _ _ => Iff.rfl⟩
  have hc := consistent_of_admissible hself
  rw [required_iff_forall_admissible hc, forbidden_iff_forall_admissible]
  constructor
  · intro h
    by_cases hxy : E x y
    · exact Or.inl fun E' hE' =>
        let ⟨h1, h2⟩ := admissible_answered_iff.1 hE'
        (h E' h1 h2).1 hxy
    · exact Or.inr fun E' hE' hxy' =>
        let ⟨h1, h2⟩ := admissible_answered_iff.1 hE'
        hxy ((h E' h1 h2).2 hxy')
  · rintro (h | h) E' hE' hs
    · exact ⟨fun _ => h E' (admissible_answered_iff.2 ⟨hE', hs⟩), fun _ => h E hself⟩
    · exact ⟨fun hxy => absurd hxy (h E hself),
        fun hxy => absurd hxy (h E' (admissible_answered_iff.2 ⟨hE', hs⟩))⟩

/-! ### No limit on the number of individuals -/

-- RR.DEFINES: PS.THM.GUARANTEES_SETTLEMENT_IFF_EXISTS_JOINS
/--
R4.7a: with no limit on the number of individuals, a set of queries guarantees
settlement of an undetermined claim `x ~ y` exactly when it asks some pair that
joins the classes of `x` and `y`: the claim itself, up to what is already
required.

The two relations that show necessity are the identity `P` generates and the one
generated after adding `x ~ y`. They differ only on pairs joining the two classes.
-/
theorem guaranteesSettlement_iff_exists_joins {P D S : C → C → Prop} {x y : C}
    (hu : Undetermined P D x y) :
    GuaranteesSettlement (Admissible P D) S x y ↔ ∃ u v, S u v ∧ Joins P x y u v := by
  constructor
  · intro h
    refine Classical.byContradiction fun hno => ?_
    have hc' : Consistent (Extend P x y) D := fun u v hD hg => hu.2 ⟨u, v, hD, hg⟩
    have hc : Consistent P D := hc'.mono (fun _ _ h => Or.inl h) (fun _ _ h => h)
    have hE' : Admissible P D (Generated (Extend P x y)) :=
      ⟨Generated.equivalence _, fun _ _ hp => Generated.rel (Or.inl hp), hc'⟩
    refine hu.1 ((h _ (admissible_generated_of_consistent hc) _ hE' ?_).2
      (generated_extend_self P x y))
    intro u v hS
    refine ⟨generated_extend_of_generated, fun hg => ?_⟩
    rcases generated_extend_iff.1 hg with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exact absurd ⟨u, v, hS, Or.inl ⟨Generated.symm h1, Generated.symm h2⟩⟩ hno
    · exact absurd ⟨u, v, hS, Or.inr ⟨Generated.symm h1, Generated.symm h2⟩⟩ hno
  · rintro ⟨u, v, hS, hj⟩ E hE E' hE' hs
    have key : ∀ F, Admissible P D F → (F x y ↔ F u v) := by
      intro F hF
      have le : ∀ {a b}, Generated P a b → F a b :=
        fun hg => Generated.le_of_equivalence hF.1 hF.2.1 hg
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun h => hF.1.trans (hF.1.symm (le h1)) (hF.1.trans h (hF.1.symm (le h2))),
          fun h => hF.1.trans (le h1) (hF.1.trans h (le h2))⟩
      · exact ⟨fun h => hF.1.trans (hF.1.symm (le h1))
            (hF.1.trans (hF.1.symm h) (hF.1.symm (le h2))),
          fun h => hF.1.symm (hF.1.trans (le h1) (hF.1.trans h (le h2)))⟩
    exact (key E hE).trans ((hs u v hS).trans (key E' hE').symm)

/-- With no same-commitments, generated identity is equality. -/
theorem eq_of_generated_of_none {P : C → C → Prop} (hP : ∀ a b, ¬ P a b) {x y : C}
    (h : Generated P x y) : x = y :=
  Generated.le_of_equivalence (s := fun a b : C => a = b)
    ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    (fun a b hab => absurd hab (hP a b)) h

-- RR.DEFINES: PS.DEF.THROUGH_TWO
/-- The two queries `(0, 2)` and `(2, 1)` on three states: the pair `(0, 1)` asked indirectly. -/
def throughTwo : Fin 3 → Fin 3 → Prop :=
  fun u v => (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

/-- Identifies `0` with `1` and keeps `2` apart. -/
private def mergeOne (i : Fin 3) : Fin 3 :=
  if i = 1 then 0 else i

/-- Three separate states and `{0, 1}, {2}` answer the indirect queries the same way. -/
private theorem throughTwo_sameAnswers :
    SameAnswers throughTwo (fun a b => a = b) (fun a b => mergeOne a = mergeOne b) := by
  rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

private theorem admissible_none_of_map {β : Type} (f : C → β) :
    Admissible (fun _ _ : C => False) (fun _ _ => False) (fun a b => f a = f b) :=
  ⟨⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩,
    fun _ _ h => h.elim, fun _ _ h => h.elim⟩

-- RR.DEFINES: PS.THM.EXISTS_MAY_SETTLE_NOT_GUARANTEES
/--
R4.7b: queries may settle a claim without guaranteeing it. Asking `(0, 2)` and
`(2, 1)` settles `0 ~ 1` when both answers are "same", and leaves it open when
both are "distinct".
-/
theorem exists_maySettle_not_guarantees :
    MaySettle (Admissible (fun _ _ => False) (fun _ _ => False)) throughTwo 0 1 ∧
      ¬ GuaranteesSettlement (Admissible (fun _ _ => False) (fun _ _ => False))
        throughTwo 0 1 := by
  constructor
  · refine ⟨fun a b => (fun _ : Fin 3 => ()) a = (fun _ => ()) b,
      admissible_none_of_map _, ?_⟩
    intro E' hE' hs
    exact ⟨fun _ => hE'.1.trans ((hs 0 2 (Or.inl ⟨rfl, rfl⟩)).1 rfl)
      ((hs 2 1 (Or.inr ⟨rfl, rfl⟩)).1 rfl), fun _ => rfl⟩
  · intro h
    exact absurd ((h _ (admissible_none_of_map fun a : Fin 3 => a) _
      (admissible_none_of_map mergeOne) throughTwo_sameAnswers).2 (by decide)) (by decide)

/-! ### A limit on the number of individuals -/

-- RR.DEFINES: PS.THM.GUARANTEES_SETTLEMENT_TWO_CLASSES_IFF
/--
R4.7c: with at most two individuals, a set of queries guarantees settlement of
`x ~ y` exactly when the same-commitments, the distinct-commitments and the
queried pairs together connect `x` to `y`. Some interpretation is assumed to
exist; otherwise the guarantee holds vacuously.
-/
theorem guaranteesSettlement_twoClasses_iff {P D S : C → C → Prop} {x y : C}
    (hA : ∃ E, AdmissibleUnder (AtMostClasses 2) P D E) :
    GuaranteesSettlement (AdmissibleUnder (AtMostClasses 2) P D) S x y ↔
      Generated (fun u v => P u v ∨ D u v ∨ S u v) x y := by
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨E, hE, f, hf⟩ := hA
    -- Exchange the two classes on everything connected to `x`.
    let L : C → C → Prop := fun u v => P u v ∨ D u v ∨ S u v
    let swap : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
    have swap_eq : ∀ i j : Fin 2, (swap i = swap j ↔ i = j) := by decide
    have swap_ne : ∀ i j : Fin 2, ¬ ((i = j) ↔ (swap i = j)) := by decide
    classical
    let f' : C → Fin 2 := fun a => if Generated L x a then swap (f a) else f a
    have link : ∀ u v, L u v → (f u = f v ↔ f' u = f' v) := by
      intro u v hl
      have hiff : Generated L x u ↔ Generated L x v :=
        ⟨fun h => Generated.trans h (Generated.rel hl),
          fun h => Generated.trans h (Generated.symm (Generated.rel hl))⟩
      by_cases hu : Generated L x u
      · have hv := hiff.1 hu
        simp only [f', hu, hv, ite_true]
        exact (swap_eq _ _).symm
      · have hv : ¬ Generated L x v := fun hv => hu (hiff.2 hv)
        simp only [f', hu, hv, ite_false]
    have hE' : AdmissibleUnder (AtMostClasses 2) P D (fun a b => f' a = f' b) := by
      refine ⟨⟨⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩, ?_, ?_⟩,
        f', fun _ _ => Iff.rfl⟩
      · intro u v hp
        exact (link u v (Or.inl hp)).1 ((hf u v).1 (hE.2.1 u v hp))
      · intro u v hd he
        exact hE.2.2 u v hd ((hf u v).2 ((link u v (Or.inr (Or.inl hd))).2 he))
    have hs : SameAnswers S E (fun a b => f' a = f' b) :=
      fun u v hq => (hf u v).trans (link u v (Or.inr (Or.inr hq)))
    have hxy := (hf x y).symm.trans (h E ⟨hE, f, hf⟩ _ hE' hs)
    have hx : f' x = swap (f x) := ite_eq_left (Generated.refl x)
    have hy : f' y = f y := ite_eq_right hn
    rw [hx, hy] at hxy
    exact swap_ne _ _ hxy
  · rintro hg E ⟨hE, f, hf⟩ E' ⟨hE', f', hf'⟩ hs
    have two : ∀ a b c a' b' c' : Fin 2, (a = b ↔ a' = b') → (b = c ↔ b' = c') →
        (a = c ↔ a' = c') := by decide
    have key : f x = f y ↔ f' x = f' y := by
      refine Generated.le_of_equivalence (s := fun a b => (f a = f b ↔ f' a = f' b))
        ⟨fun _ => ⟨fun _ => rfl, fun _ => rfl⟩,
          fun h => ⟨fun e => (h.1 e.symm).symm, fun e => (h.2 e.symm).symm⟩,
          fun h1 h2 => two _ _ _ _ _ _ h1 h2⟩ ?_ hg
      rintro u v (hp | hd | hq)
      · exact ⟨fun _ => (hf' u v).1 (hE'.2.1 u v hp), fun _ => (hf u v).1 (hE.2.1 u v hp)⟩
      · exact ⟨fun e => absurd ((hf u v).2 e) (hE.2.2 u v hd),
          fun e => absurd ((hf' u v).2 e) (hE'.2.2 u v hd)⟩
      · exact (hf u v).symm.trans ((hs u v hq).trans (hf' u v))
    exact (hf x y).trans (key.trans (hf' x y).symm)

-- RR.DEFINES: PS.THM.THREE_CLASSES_CONNECTED_NOT_GUARANTEES
/--
R4.7d, first half: with at most three individuals, connecting `x` to `y` by
queries does not guarantee settlement. Both indirect answers may be "distinct".
-/
theorem threeClasses_connected_not_guarantees :
    Generated throughTwo 0 1 ∧
      ¬ GuaranteesSettlement
        (AdmissibleUnder (AtMostClasses 3) (fun _ _ => False) (fun _ _ => False))
        throughTwo 0 1 := by
  refine ⟨Generated.trans (Generated.rel (Or.inl ⟨rfl, rfl⟩))
    (Generated.rel (Or.inr ⟨rfl, rfl⟩)), fun h => ?_⟩
  exact absurd ((h _ ⟨admissible_none_of_map fun a : Fin 3 => a, fun a => a, fun _ _ => Iff.rfl⟩
    _ ⟨admissible_none_of_map mergeOne, mergeOne, fun _ _ => Iff.rfl⟩
    throughTwo_sameAnswers).2 (by decide)) (by decide)

-- RR.DEFINES: PS.THM.THREE_CLASSES_GUARANTEES_NOT_JOINS
/--
R4.7d, second half: with at most three individuals, queries can guarantee
settlement of an open claim without asking it directly. On four states, `2`, and
only `2`, is asserted distinct from each other state, so `0`, `1` and `3` fall
into two classes, and asking `(0, 3)` and `(1, 3)` decides `0 ~ 1`.
-/
theorem threeClasses_guarantees_not_joins :
    ∃ (P D S : Fin 4 → Fin 4 → Prop),
      OpenUnder (AtMostClasses 3) P D 0 1 ∧
      GuaranteesSettlement (AdmissibleUnder (AtMostClasses 3) P D) S 0 1 ∧
      ¬ ∃ u v, S u v ∧ Joins P 0 1 u v := by
  let D : Fin 4 → Fin 4 → Prop := fun u v => v = 2 ∧ u ≠ 2
  let S : Fin 4 → Fin 4 → Prop := fun u v => (u = 0 ∨ u = 1) ∧ v = 3
  have adm : ∀ f : Fin 4 → Fin 3, (∀ u, u ≠ 2 → f u ≠ f 2) →
      AdmissibleUnder (AtMostClasses 3) (fun _ _ => False) D (fun a b => f a = f b) := by
    intro f hf
    refine ⟨⟨⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩,
      fun _ _ h => h.elim, ?_⟩, f, fun _ _ => Iff.rfl⟩
    rintro u v ⟨rfl, hu⟩
    exact hf u hu
  refine ⟨fun _ _ => False, D, S, ⟨⟨_, adm (fun a => if a = 2 then 1 else 0) (by decide), by decide⟩,
    ⟨_, adm (fun a => if a = 2 then 1 else if a = 1 then 2 else 0) (by decide), by decide⟩⟩, ?_, ?_⟩
  · rintro E ⟨hE, f, hf⟩ E' ⟨hE', f', hf'⟩ hs
    -- With one value taken by state 2, the other three states use two values.
    have two : ∀ a b c z : Fin 3, a ≠ z → b ≠ z → c ≠ z → (a = b ↔ (a = c ↔ b = c)) := by decide
    have key : ∀ (F : Fin 4 → Fin 4 → Prop) (g : Fin 4 → Fin 3), Admissible (fun _ _ => False) D F →
        (∀ a b, F a b ↔ g a = g b) → (F 0 1 ↔ (F 0 3 ↔ F 1 3)) := by
      intro F g hF hg
      have ne : ∀ u, u ≠ 2 → g u ≠ g 2 := fun u hu he => hF.2.2 u 2 ⟨rfl, hu⟩ ((hg u 2).2 he)
      rw [hg 0 1, hg 0 3, hg 1 3]
      exact two _ _ _ _ (ne 0 (by decide)) (ne 1 (by decide)) (ne 3 (by decide))
    rw [key E f hE hf, key E' f' hE' hf', hs 0 3 ⟨Or.inl rfl, rfl⟩, hs 1 3 ⟨Or.inr rfl, rfl⟩]
  · rintro ⟨u, v, ⟨_, rfl⟩, ⟨_, h⟩ | ⟨_, h⟩⟩ <;>
      exact absurd (eq_of_generated_of_none (fun _ _ h => h) h) (by decide)

end

end SE.Persistence
