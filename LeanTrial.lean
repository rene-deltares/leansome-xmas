-- This module serves as the root of the `LeanTrial` library.
-- Import modules here that should be built as part of the library.
import LeanTrial.Basic

set_option linter.unusedVariables false

#check And

theorem t1 (p q : Prop) (hp : p) (hq : q) : p := hp

variable (p q r s : Prop)

#check t1 p q
#check t1 r s
#check t1 (r → s) (s → r)

variable (h : r → s)

#check t1 (r → s) (s → r) h

theorem t2 (h₁ : q → r) (h₂ : p → q) : p → r :=
  λ h₃ : p =>
  show r from h₁ (h₂ h₃)

#print t2

#check p → q → p ∧ q
#check ¬p → p ↔ False
#check p ∨ q → q ∨ p

variable (p q : Prop)


example (hp : p) (hq : q) : p ∧ q := And.intro hp hq

#check fun (hp : p) (hq : q) => And.intro hp hq

example (h : p ∧ q) : p := And.left h
example (h : p ∧ q) : q := And.right h

variable (p q : Prop)

example (h : p ∧ q) : q ∧ p :=
  And.intro (And.right h) (And.left h)

example (h : p ∧ q) : q ∧ p :=
  ⟨h.right, h.left⟩

variable (hp : p) (hq : q)
#check (⟨hp, hq⟩ : p ∧ q)

variable (xs : List Nat)
#check List.length xs
#check xs.length

variable (p q : Prop)
example (hp : p) : p ∨ q := Or.intro_left q hp
example (hq : q) : p ∨ q := Or.intro_right p hq

example (h : p ∧ q) : q ∧ p :=
  ⟨ And.right h, And.left h ⟩

example (h : p ∧ q) : q ∧ p := ⟨ h.right, h.left ⟩


example (hp : p) : p ∨ q := Or.intro_left q hp
example (hq : q) : p ∨ q := Or.intro_right p hq

example (h : p ∨ q) : q ∨ p :=
  Or.elim h
    (λ hp : p => show q ∨ p from Or.intro_right q hp)
    (λ hq : q => show q ∨ p from Or.intro_left p hq)

example (h : p ∨ q) : q ∨ p :=
  Or.elim h (λ hp : p => Or.inr hp) (λ hq : q => Or.inl hq)

example (h : p ∨ q) : q ∨ p :=
  h.elim
    (λ hp => show q ∨ p from Or.inr hp)
    (λ hq => show q ∨ p from Or.inl hq)

example (hpq : p → q) (hnq : ¬q) : ¬p :=
  λ hp : p => show False from hnq (hpq hp)

example (hp : p) (hnp : ¬p) : False := hnp hp

example (hp : p) (hnp : ¬p) : q := absurd hp hnp

example (hnp: ¬p) (hq : q) (hqp : q → p) : r :=
  absurd (hqp hq) hnp

theorem and_swap : p ∧ q ↔ q ∧ p :=
  Iff.intro
    (λ hpq : p ∧ q => show q ∧ p from ⟨ And.right hpq, And.left hpq ⟩ )
    (λ hqp : q ∧ p => show p ∧ q from ⟨ And.right hqp, And.left hqp ⟩ )


example (h : p ∧ q) : q ∧ p :=
  have hp : p := h.left
  have hq : q := h.right
  show q ∧ p from And.intro hq hp
