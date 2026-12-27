/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.Persistence.Commitment.Closure

set_option autoImplicit false

/-!
# Finite Commitment Checks

SE.Persistence.Commitment.Finite

When commitments are given as finite lists of pairs, consistency and the
required, forbidden, and undetermined statuses are computed, and each check is
proved to agree with its definition.

Each same-commitment `(a, b)` relabels the class of `a` with the label of the
class of `b`. `mergeLabels` collects those relabelings and `classLabel` applies
them, so two items have the same label exactly when they are
generated-identical (`classLabel_eq_iff`).

The checks need decidable equality on the carrier. They need no list of its
items, and the carrier may be infinite: only the lists of commitments are
finite. They hold for every pair of lists, including inconsistent commitments
and commitments with repeated or reflexive pairs. As with `Forbidden`, every
pair passes `forbiddenCheck` when the commitments are inconsistent.

The theorems say what is computed from the lists. They do not say that the
lists record the right judgments.
-/

namespace SE.Persistence

@[expose] public section

variable {C : Type}

-- RR.DEFINES: PS.DEF.LISTED
/-- The relation that holds of exactly the pairs in a list. -/
def Listed (pairs : List (C × C)) : C → C → Prop :=
  fun x y => (x, y) ∈ pairs

/-- Listing one more pair extends the listed relation by that pair. -/
theorem listed_cons_iff {pairs : List (C × C)} {a b x y : C} :
    Listed ((a, b) :: pairs) x y ↔ Extend (Listed pairs) a b x y := by
  simp only [Listed, Extend, List.mem_cons, Prod.mk.injEq]
  exact Or.comm

/-- Relations with the same pairs generate the same identities. -/
theorem generated_congr {r s : C → C → Prop} (h : ∀ x y, r x y ↔ s x y) {x y : C} :
    Generated r x y ↔ Generated s x y :=
  ⟨Generated.mono fun a b => (h a b).1, Generated.mono fun a b => (h a b).2⟩

variable [DecidableEq C]

-- RR.DEFINES: PS.DEF.CLASS_LABEL
/--
The label of `x` after a list of relabelings, applied from the end of the list
to the front. A relabeling `(s, t)` replaces the label `s` by `t`.
-/
def classLabel : List (C × C) → C → C
  | [], x => x
  | (s, t) :: merges, x =>
    let label := classLabel merges x
    if label = s then t else label

-- RR.DEFINES: PS.DEF.MERGE_LABELS
/--
The relabelings that merge the classes joined by a list of same-commitments.
-/
def mergeLabels : List (C × C) → List (C × C)
  | [] => []
  | (a, b) :: same =>
    let merges := mergeLabels same
    (classLabel merges a, classLabel merges b) :: merges

-- RR.DEFINES: PS.THM.CLASS_LABEL_EQ_IFF
/--
Two items have the same class label exactly when the listed same-commitments
make them generated-identical.
-/
theorem classLabel_eq_iff (same : List (C × C)) (x y : C) :
    classLabel (mergeLabels same) x = classLabel (mergeLabels same) y ↔
      Generated (Listed same) x y := by
  induction same generalizing x y with
  | nil =>
    constructor
    · intro h
      have hxy : x = y := h
      exact hxy ▸ Generated.refl x
    · intro h
      have hxy : x = y := Generated.le_of_equivalence
        (s := fun a b => a = b) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
        (fun _ _ hab => absurd hab List.not_mem_nil) h
      exact congrArg _ hxy
  | cons p same ih =>
    obtain ⟨a, b⟩ := p
    rw [generated_congr (fun _ _ => listed_cons_iff), generated_extend_iff,
      ← ih x y, ← ih x a, ← ih b y, ← ih x b, ← ih a y]
    simp only [mergeLabels, classLabel]
    grind

-- RR.DEFINES: PS.DEF.REQUIRED_CHECK
/-- Check whether listed same-commitments require `x` and `y` to be identical. -/
def requiredCheck (same : List (C × C)) (x y : C) : Bool :=
  let merges := mergeLabels same
  decide (classLabel merges x = classLabel merges y)

-- RR.DEFINES: PS.DEF.CONSISTENT_CHECK
/-- Check whether no listed distinct-commitment lies inside a generated class. -/
def consistentCheck (same distinct : List (C × C)) : Bool :=
  let merges := mergeLabels same
  distinct.all fun p => !decide (classLabel merges p.1 = classLabel merges p.2)

-- RR.DEFINES: PS.DEF.FORBIDDEN_CHECK
/--
Check whether listed commitments forbid `x` and `y` to be identical: some listed
distinct-commitment lies inside a generated class, or joins the classes of `x`
and `y`.
-/
def forbiddenCheck (same distinct : List (C × C)) (x y : C) : Bool :=
  let merges := mergeLabels same
  let labelX := classLabel merges x
  let labelY := classLabel merges y
  distinct.any fun p =>
    let labelU := classLabel merges p.1
    let labelV := classLabel merges p.2
    decide (labelU = labelV ∨ (labelX = labelU ∧ labelV = labelY) ∨
      (labelY = labelU ∧ labelV = labelX))

-- RR.DEFINES: PS.DEF.UNDETERMINED_CHECK
/-- Check whether listed commitments neither require nor forbid `x` and `y`. -/
def undeterminedCheck (same distinct : List (C × C)) (x y : C) : Bool :=
  !requiredCheck same x y && !forbiddenCheck same distinct x y

-- RR.DEFINES: PS.THM.REQUIRED_CHECK_EQ_TRUE_IFF
/-- The required check succeeds exactly when the pair is required. -/
theorem requiredCheck_eq_true_iff (same : List (C × C)) (x y : C) :
    requiredCheck same x y = true ↔ Required (Listed same) x y := by
  simp only [requiredCheck, decide_eq_true_eq]
  exact classLabel_eq_iff same x y

-- RR.DEFINES: PS.THM.CONSISTENT_CHECK_EQ_TRUE_IFF
/-- The consistency check succeeds exactly when the commitments are consistent. -/
theorem consistentCheck_eq_true_iff (same distinct : List (C × C)) :
    consistentCheck same distinct = true ↔ Consistent (Listed same) (Listed distinct) := by
  simp only [consistentCheck, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    classLabel_eq_iff]
  exact ⟨fun h x y hd => h (x, y) hd, fun h p hp => h p.1 p.2 hp⟩

-- RR.DEFINES: PS.THM.FORBIDDEN_CHECK_EQ_TRUE_IFF
/--
The forbidden check succeeds exactly when the pair is forbidden. Consistency is
not assumed.
-/
theorem forbiddenCheck_eq_true_iff (same distinct : List (C × C)) (x y : C) :
    forbiddenCheck same distinct x y = true ↔
      Forbidden (Listed same) (Listed distinct) x y := by
  rw [forbidden_iff_contradiction_or_transferredDistinct]
  simp only [forbiddenCheck, List.any_eq_true, decide_eq_true_eq, classLabel_eq_iff]
  constructor
  · rintro ⟨⟨u, v⟩, hd, h | h⟩
    · exact Or.inl ⟨u, v, hd, h⟩
    · exact Or.inr ⟨u, v, hd, h⟩
  · rintro (⟨u, v, hd, h⟩ | ⟨u, v, hd, h⟩)
    · exact ⟨(u, v), hd, Or.inl h⟩
    · exact ⟨(u, v), hd, Or.inr h⟩

-- RR.DEFINES: PS.THM.UNDETERMINED_CHECK_EQ_TRUE_IFF
/-- The undetermined check succeeds exactly when the pair is undetermined. -/
theorem undeterminedCheck_eq_true_iff (same distinct : List (C × C)) (x y : C) :
    undeterminedCheck same distinct x y = true ↔
      Undetermined (Listed same) (Listed distinct) x y := by
  simp only [undeterminedCheck, Undetermined, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, requiredCheck_eq_true_iff, forbiddenCheck_eq_true_iff]

end

end SE.Persistence
