section Ex1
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
    constructor
    · intro ⟨(w : α), (hpw : p w), (hpr : r)⟩
      exact ⟨⟨w, hpw⟩, hpr⟩
    · intro ⟨⟨(w : α), (hpw : p w)⟩, (hr : r)⟩
      exact ⟨w, hpw, hr⟩

  example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) := by
    constructor
    · intro ⟨(w : α), (h : p w ∨ q w)⟩
      match h with
      | Or.inl hpw =>
        exact Or.inl ⟨w, hpw⟩
      | Or.inr hqw =>
        exact Or.inr ⟨w, hqw⟩
    · intro
      | Or.inl ⟨w, hpw⟩ =>
        exact ⟨w, Or.inl hpw⟩
      | Or.inr ⟨w, hqw⟩ =>
        exact ⟨w, Or.inr hqw⟩

  example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) := by
    constructor
    · intro (h : ∀ x, p x) ⟨(w : α), (hnpw : ¬ p w)⟩
      exact absurd (h w) hnpw
    · intro (h : ¬ (∃ x, ¬ p x)) (w : α)
      show p w
      apply byContradiction
      intro (hnpw : ¬ p w)
      apply h ⟨w, hnpw⟩


  example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) := by
    constructor
    · intro ⟨(w : α), (hpw : p w)⟩ (hc : ∀ x, ¬ p x)
      exact absurd hpw (hc w)
    · intro (h : ¬ ∀ x, ¬ p x)
      show ∃ x, p x
      apply byContradiction
      intro (hc : ¬ ∃ x, p x)
      have : ∀ x, ¬ p x := by
        intro (x : α) (hpx : p x)
        exact hc ⟨x, hpx⟩
      apply h this

  example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) := by
    constructor
    · intro (h : ¬ ∃ x, p x) (x : α) (hpx : p x)
      exact h ⟨x, hpx⟩
    · intro (h : ∀ x, ¬ p x) ⟨(x : α), (hpx : p x)⟩
      exact absurd hpx (h x)

  example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) := by
    constructor
    · intro (h : ¬ ∀ x, p x)
      apply byContradiction
      intro (hc : ¬ ∃ x, ¬ p x)
      have : ∀ x, p x := by
        intro (x : α)
        show p x
        apply byContradiction
        intro (hnpx : ¬ p x)
        exact absurd ⟨x, hnpx⟩ hc
      exact absurd this h
    · intro ⟨(x : α), (hnpx : ¬ p x)⟩ (hc : ∀ x, p x)
      exact absurd (hc x) hnpx

  example : (∀ x, p x → r) ↔ (∃ x, p x) → r := by
    constructor
    · intro (h : ∀ x, p x → r)  ⟨x, (hpx: p x)⟩
      exact h x hpx
    · intro (h : (∃ x, p x) → r) x (hpx : p x)
      exact h ⟨x, hpx⟩

  example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r := by
    constructor
    · intro ⟨x, (h1 : p x → r)⟩ (h2 : ∀ x, p x)
      show r
      exact h1 (h2 x)
    · intro (h : (∀ x, p x) → r)
      show ∃ x, p x → r
      apply byCases
      · intro (h_all : ∀ x, p x)
        exact ⟨a, λ _ => h h_all⟩
      · intro (h_not_all : ¬ ∀ x, p x)
        apply byContradiction
        intro (hnex : ¬ ∃ x, p x → r)
        have : ∀ x, p x := by
          intro x
          apply byContradiction
          intro (hnpx : ¬ p x)
          have : ∃ x, p x → r := by
            exact ⟨x, λ hpx : p x => absurd hpx hnpx⟩
          exact absurd this hnex
        exact absurd this h_not_all

  example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) := by
    constructor
    · intro ⟨x, (h : r → p x)⟩ (hr : r)
      exact ⟨x, h hr⟩
    · intro (h : r → ∃ x, p x)
      show ∃ x, r → p x
      apply byCases
      · intro (hr : r)
        let ⟨w, (hpw : p w)⟩ := h hr
        exact ⟨w, λ _ => hpw⟩
      · intro (hnr : ¬ r)
        exact ⟨a, λ hr : r => absurd hr hnr⟩
end Ex1

section Ex2
  example (p q r : Prop) (hp : p) : (p ∨ q ∨ r) ∧ (q ∨ p ∨ r) ∧ (q ∨ r ∨ p) := by
    (repeat (any_goals apply And.intro)) <;> (repeat (first | apply Or.inl ; assumption | apply Or.inr | assumption))
end Ex2
