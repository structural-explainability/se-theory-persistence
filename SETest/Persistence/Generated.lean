/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.Persistence.Commitment.Consistency

set_option autoImplicit false

/-!
# Generated Relation Checks

Checks that `Reach`, `Generated`, and `SymmStep` are the closures of
`MathlibMini.Relation`, and that Persistence's names for their rules still take
the same arguments and still work in dot notation.
-/

namespace SETest.Persistence

open SE.Persistence

variable {C : Type} {r : C → C → Prop} {x y z : C}

/-! ### The definitions -/

example : Reach r x = MathlibMini.Relation.ReflTransGen r x := rfl
example : Generated r = MathlibMini.Relation.EqvGen r := rfl
example : SymmStep r = MathlibMini.Relation.SymmGen r := rfl
example : SymmStep r x y ↔ r x y ∨ r y x := Iff.rfl

/-! ### The rules, with their arguments -/

example : Reach r x x := Reach.refl
example (h : Reach r x y) (hr : r y z) : Reach r x z := Reach.tail h hr
example (h : r x y) : Generated r x y := Generated.rel h
example (x : C) : Generated r x x := Generated.refl x
example (h : Generated r x y) : Generated r y x := Generated.symm h
example (h1 : Generated r x y) (h2 : Generated r y z) : Generated r x z :=
  Generated.trans h1 h2

/-! ### Dot notation -/

example (h : Reach r x y) (hr : r y z) : Reach r x z := h.tail hr
example (h1 : Reach r x y) (h2 : Reach r y z) : Reach r x z := h1.trans h2
example (h : Reach r x y) : Generated r x y := h.toGenerated
example (h : Generated r x y) : Generated r y x := h.symm
example (h1 : Generated r x y) (h2 : Generated r y z) : Generated r x z := h1.trans h2

/-! ### Induction

The cases of `Generated` name the related elements first, as in Mathlib. -/

example (hs : ∀ a b, r a b → r b a) (h : Reach r x y) : Reach r y x := by
  induction h with
  | refl => exact .refl
  | tail _ hr ih => exact Reach.trans (Reach.single (hs _ _ hr)) ih

example {p : C → Prop} (hp : ∀ a b, r a b → (p a ↔ p b)) (h : Generated r x y) :
    p x ↔ p y := by
  induction h with
  | rel a b hab => exact hp a b hab
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

end SETest.Persistence
