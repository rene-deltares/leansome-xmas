section Ex1
  variable (α : Type) (p q : α → Prop)

  example : (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) :=
    have hltr : (∀ x, p x ∧ q x) → (∀ x, p x) ∧ (∀ x, q x) :=
      (λ h : ∀ x, p x ∧ q x =>
        have hleft : ∀ x, p x := (λ (x : α) => show p x from (h x).left)
        have hright : ∀ x, q x := (λ (x : α) => show q x from (h x).right)
        ⟨hleft, hright⟩
      )
    have hrtl : (∀ x, p x) ∧ (∀ x, q x) → (∀ x, p x ∧ q x) :=
      (λ (h : (∀ x, p x) ∧ (∀ x, q x)) (x : α) => ⟨h.left x, h.right x⟩)
    ⟨hltr, hrtl⟩

  example : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) :=
    (λ (h1 : ∀ x, p x → q x) (h2 : ∀ x, p x) (x : α) => show q x from
      have : p x → q x := h1 x
      this (h2 x)
    )

  example : (∀ x, p x) ∨ (∀ x, q x) → ∀ x, p x ∨ q x :=
    (λ (h : (∀ x, p x) ∨ (∀ x, q x)) (x : α) =>
      Or.elim h
        (λ hl : ∀ x, p x => show p x ∨ q x from Or.inl (hl x))
        (λ hr : ∀ x, q x => show p x ∨ q x from Or.inr (hr x))
    )
end Ex1

section Ex2
  variable (α : Type) (p q : α → Prop)
  variable (r : Prop)

  example : α → ((∀ x : α, r) ↔ r) := sorry
  example : (∀ x, p x ∨ r) ↔ (∀ x, p x) ∨ r := sorry
  example : (∀ x, r → p x) ↔ (r → ∀ x, p x) := sorry
end Ex2

section Ex3
  variable (men : Type) (barber : men)
  variable (shaves : men → men → Prop)

  example (h : ∀ x : men, shaves barber x ↔ ¬ shaves x x) : False :=
    sorry
end Ex3

section Ex4
  def even (n : Nat) : Prop := sorry

  def prime (n : Nat) : Prop := sorry

  def infinitely_many_primes : Prop := sorry

  def Fermat_prime (n : Nat) : Prop := sorry

  def infinitely_many_Fermat_primes : Prop := sorry

  def goldbach_conjecture : Prop := sorry

  def Goldbach's_weak_conjecture : Prop := sorry

  def Fermat's_last_theorem : Prop := sorry
end Ex4

section Ex5
  open Classical

  variable (α : Type) (p q : α → Prop)
  variable (r : Prop)

  example : (∃ x : α, r) → r := sorry
  example (a : α) : r → (∃ x : α, r) := sorry
  example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r := sorry
  example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) := sorry

  example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) := sorry
  example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) := sorry
  example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) := sorry
  example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) := sorry

  example : (∀ x, p x → r) ↔ (∃ x, p x) → r := sorry
  example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r := sorry
  example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) := sorry
end Ex5
