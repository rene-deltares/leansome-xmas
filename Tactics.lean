namespace Test
  theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
    apply And.intro
    exact hp
    apply And.intro
    exact hq
    exact hp

  #print test
end Test

namespace Test'
  theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
    apply And.intro hp; exact And.intro hq hp

  #print test

  example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
    apply Iff.intro
    case mp =>
      intro (hand : p ∧ (q ∨ r))
      have hp := hand.left
      apply Or.elim (hand.right)
      case left =>
        intro hq
        exact Or.inl ⟨hp, hq⟩
      case right =>
        intro hr
        exact Or.inr ⟨hp, hr⟩
    case mpr =>
      intro (hor : (p ∧ q) ∨ (p ∧ r))
      apply Or.elim hor
      case left =>
        intro (hand : p ∧ q)
        exact ⟨hand.left, Or.inl hand.right⟩
      case right =>
        intro (hand : p ∧ r)
        exact ⟨hand.left, Or.inr hand.right⟩

  example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
    apply Iff.intro
    · intro (hand : p ∧ (q ∨ r))
      show (p ∧ q) ∨ (p ∧ r)
      have hp := hand.left
      apply Or.elim (hand.right)
      · intro hq
        exact Or.inl ⟨hp, hq⟩
      · intro hr
        exact Or.inr ⟨hp, hr⟩
    · intro (hor : (p ∧ q) ∨ (p ∧ r))
      show p ∧ (q ∨ r)
      apply Or.elim hor
      · intro (hand : p ∧ q)
        exact ⟨hand.left, Or.inl hand.right⟩
      · intro (hand : p ∧ r)
        exact ⟨hand.left, Or.inr hand.right⟩


  example (x y z w : Nat) (h1 : x = y) (h2 : y = z) (h3 : z = w) : x = w := by
    apply Eq.trans h1
    apply Eq.trans h2
    assumption

  example : ∀ a b c : Nat, a = b → a = c → c = b := by
    intros
    apply Eq.trans
    apply Eq.symm
    repeat assumption



end Test'

section Ex5
  open Classical
  set_option linter.unusedVariables false

  variable (α : Type) (p q : α → Prop)
  variable (r : Prop)

  example : (∃ x : α, r) → r := by
    intro ⟨(w : α), (hr : r)⟩
    exact hr

  example (a : α) : r → (∃ x : α, r) := by
    intro (hr : r)
    exact ⟨a, hr⟩

  example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r := by
    apply Iff.intro
    · intro ⟨(w : α), (hpw : p w), (hpr : r)⟩
      exact ⟨⟨w, hpw⟩, hpr⟩
    · intro ⟨⟨(w : α), (hpw : p w)⟩, (hr : r)⟩
      exact ⟨w, hpw, hr⟩

  example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) := by
    apply Iff.intro
    · intro ⟨(w : α), (h : p w ∨ q w)⟩
      show (∃ x, p x) ∨ (∃ x, q x)
      apply Or.elim h
      · intro hpw
        exact Or.inl ⟨w, hpw⟩
      · intro hqw
        exact Or.inr ⟨w, hqw⟩
    · intro (h : (∃ x, p x) ∨ (∃ x, q x))
      show ∃ x, p x ∨ q x
      apply Or.elim h
      · intro ⟨(w : α), (hpw : p w)⟩
        exact ⟨w, Or.inl hpw⟩
      · intro ⟨(w : α), (hqw : q w)⟩
        exact ⟨w, Or.inr hqw⟩

  example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) := by
    apply Iff.intro
    · intro (h : ∀ x, p x) ⟨(w : α), (hnpw : ¬ p w)⟩
      exact absurd (h w) hnpw
    · intro (h : ¬ (∃ x, ¬ p x)) (w : α)
      show p w
      apply byContradiction
      intro (hnpw : ¬ p w)
      apply h ⟨w, hnpw⟩


  example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) := by
    apply Iff.intro
    · intro ⟨(w : α), (hpw : p w)⟩ (hc : ∀ x, ¬ p x)
      exact absurd hpw (hc w)
    · intro (h : ¬ (∀ x, ¬ p x))
      sorry

  example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) := sorry

  example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) := sorry

  example : (∀ x, p x → r) ↔ (∃ x, p x) → r := sorry

  example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r := sorry

  example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) := sorry
end Ex5
