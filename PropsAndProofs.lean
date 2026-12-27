import LeanTrial.Basic

variable (p q r : Prop)

-- commutativity of ∧ and ∨
example : p ∧ q ↔ q ∧ p :=
  Iff.intro
    (λ h : p ∧ q => show q ∧ p from ⟨h.right, h.left⟩)
    (λ h : q ∧ p => show p ∧ q from ⟨h.right, h.left⟩)

example : p ∨ q ↔ q ∨ p :=
  Iff.intro
    (λ h : p ∨ q => show q ∨ p from
      Or.elim h
        (λ hp : p => show q ∨ p from Or.inr hp)
        (λ hq : q => show q ∨ p from Or.inl hq)
    )
    (λ h : q ∨ p => show p ∨ q from
      Or.elim h
        (λ hq : q => show p ∨ q from Or.inr hq)
        (λ hp : p => show p ∨ q from Or.inl hp)
    )

-- associativity of ∧ and ∨
example : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) :=
  Iff.intro
    (λ h : (p ∧ q) ∧ r => show p ∧ (q ∧ r) from
      ⟨ h.left.left, ⟨ h.left.right, h.right ⟩ ⟩
    )
    (λ h : p ∧ (q ∧ r) => show (p ∧ q) ∧ r from
      ⟨ ⟨ h.left, h.right.left ⟩ , h.right.right ⟩
    )

example : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) :=
  Iff.intro
    (λ h : (p ∨ q) ∨ r => show p ∨ (q ∨ r) from
      Or.elim h
        (λ hpq : p ∨ q =>
          Or.elim hpq
            (λ hp : p => Or.inl hp)
            (λ hq : q => Or.inr (Or.inl hq))
        )
        (λ hr : r => Or.inr (Or.inr hr))
    )
    (λ h : p ∨ (q ∨ r) => show (p ∨ q) ∨ r from
      Or.elim h
        (λ hp : p => Or.inl (Or.inl hp))
        (λ hqr : q ∨ r =>
          Or.elim hqr
            (λ hq : q => Or.inl (Or.inr hq))
            (λ hr : r => Or.inr hr)
        )
    )

-- distributivity
example : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
  Iff.intro
    (λ h : p ∧ (q ∨ r) => show (p ∧ q) ∨ (p ∧ r) from
      have hp : p := h.left
      Or.elim h.right
        (λ hq : q => Or.inl (And.intro hp hq))
        (λ hr : r => Or.inr (And.intro hp hr))
    )
    (λ h : (p ∧ q) ∨ (p ∧ r) => show p ∧ (q ∨ r) from
      Or.elim h
        (λ hpq : p ∧ q => And.intro hpq.left (Or.inl hpq.right))
        (λ hpr : p ∧ r => And.intro hpr.left (Or.inr hpr.right))
    )

example : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) :=
  Iff.intro
    (λ h : p ∨ (q ∧ r) => show (p ∨ q) ∧ (p ∨ r) from
      Or.elim h
      (λ hp : p => And.intro (Or.inl hp) (Or.inl hp))
      (λ hqr : q ∧ r => And.intro (Or.inr hqr.left) (Or.inr hqr.right))
    )
    (λ h : (p ∨ q) ∧ (p ∨ r) => show p ∨ (q ∧ r) from
      have hporq : p ∨ q := h.left
      have hporr : p ∨ r := h.right
      Or.elim hporq
        (λ hp : p => Or.inl hp)
        (λ hq : q =>
          Or.elim hporr
            (λ hp : p => Or.inl hp)
            (λ hr : r => Or.inr (And.intro hq hr))
        )
    )

-- other properties
example : (p → (q → r)) ↔ (p ∧ q → r) :=
  Iff.intro
    (λ h : p → (q → r) => show p ∧ q → r from
      (λ hpq : p ∧ q => h hpq.left hpq.right)
    )
    (λ h : p ∧ q → r => show p → (q → r) from
      (λ (hp : p) (hq : q) => h (And.intro hp hq))
    )

example : ((p ∨ q) → r) ↔ (p → r) ∧ (q → r) :=
  Iff.intro
    (λ h : (p ∨ q) → r => show (p → r) ∧ (q → r) from
      And.intro
        (λ hp : p => h (Or.inl hp))
        (λ hq : q => h (Or.inr hq))
    )
    (λ h : (p → r) ∧ (q → r) => show (p ∨ q) → r from
      (λ hporq : p ∨ q =>
        Or.elim hporq
          (λ hp : p => h.left hp)
          (λ hq : q => h.right hq)
      )
    )

example : ¬(p ∨ q) ↔ ¬p ∧ ¬q :=
  Iff.intro
    (λ h : ¬(p ∨ q) => show ¬p ∧ ¬q from
      And.intro
        (λ hp : p => show False from h (Or.inl hp))
        (λ hq : q => show False from h (Or.inr hq))
    )
    (λ h : ¬p ∧ ¬q => show ¬(p ∨ q) from
      (λ hporq : p ∨ q => show False from
        Or.elim hporq
          (λ hp : p => h.left hp)
          (λ hq : q => h.right hq)
      )
    )

example : ¬p ∨ ¬q → ¬(p ∧ q) :=
  (λ h_not_p_or_not_q : ¬p ∨ ¬q => show ¬(p ∧ q) from
    (λ h_p_and_q : p ∧ q => show False from
      have hp : p := h_p_and_q.left
      have hq : q := h_p_and_q.right
      Or.elim h_not_p_or_not_q
        (λ h : ¬p => h hp)
        (λ h : ¬q => h hq)
    )
  )

example : ¬(p ∧ ¬p) :=
  (λ h : p ∧ ¬p => show False from h.right h.left)

example : p ∧ ¬q → ¬(p → q) :=
  (λ h_p_and_not_q : p ∧ ¬q => show ¬(p → q) from
    have hp : p := h_p_and_not_q.left
    have hnotq : ¬q := h_p_and_not_q.right
    (λ h : p → q => show False from
      have hq : q := h hp
      hnotq hq
    )
  )

example : ¬p → (p → q) :=
  (λ (h_not_p : ¬p) (hp : p) =>
    show q from absurd hp h_not_p
  )

example : (¬p ∨ q) → (p → q) :=
  (λ (h_not_p_or_q : ¬p ∨ q) (hp : p) => show q from
    Or.elim h_not_p_or_q
      (λ hnop : ¬p => absurd hp hnop)
      (λ hq : q => hq)
  )

example : p ∨ False ↔ p :=
  Iff.intro
    (λ h : p ∨ False => show p from
      Or.elim h
        (λ hp : p => hp)
        (λ hfalse : False => hfalse.elim)
    )
    (λ hp : p => Or.inl hp)

example : p ∧ False ↔ False :=
  Iff.intro
    (λ h : p ∧ False => h.right)
    (λ h : False => h.elim)

example : (p → q) → (¬q → ¬p) :=
  (λ (h_p_imp_q : p → q) (h_not_q : ¬q) => show ¬p from
    (λ hp : p =>
      have hq : q := h_p_imp_q hp
      absurd hq h_not_q
    )
  )

example : ¬(p ↔ ¬p) :=
  (λ h : p ↔ ¬p => show False from
    have hnp : ¬p := (λ hp : p => h.mp hp hp)
    have hp := h.mpr hnp
    hnp hp
  )

open Classical

variable (p q r : Prop)

example : (p → q ∨ r) → ((p → q) ∨ (p → r)) :=
  (λ h : p → q ∨ r => show (p → q) ∨ (p → r) from
    Or.elim (em p)
    (λ hp : p =>
      Or.elim (h hp)
        (λ hq : q => Or.inl (λ _ : p => hq))
        (λ hr : r => Or.inr (λ _ : p => hr))
    )
    (λ hnp : ¬p =>
      Or.inl (λ hp : p => show q from absurd hp hnp)
    )
  )

example : ¬(p ∧ q) → ¬p ∨ ¬q :=
  (λ h : ¬(p ∧ q) => show ¬p ∨ ¬q from
    Or.elim (em p)
      (λ hp : p =>
        Or.elim (em q)
          (λ hq : q => absurd (And.intro hp hq) h)
          (λ hnq : ¬q => Or.inr hnq)
      )
      (λ hnp : ¬p => Or.inl hnp)
  )

example : ¬(p → q) → p ∧ ¬q :=
  (λ h_not_p_imp_q : ¬(p → q) => show p ∧ ¬q from
    Or.elim (em p)
      (λ hp : p =>
        Or.elim (em q)
          (λ hq : q => absurd (λ _ : p => hq) h_not_p_imp_q)
          (λ hnq : ¬q => And.intro hp hnq)
      )
      (λ hnp : ¬p =>
        Or.elim (em q)
          (λ hq : q =>
            have h_p_imp_q : p → q := (λ _ : p => hq)
            absurd h_p_imp_q h_not_p_imp_q
          )
          (λ _ : ¬q =>
            have h_p_imp_q : p → q := (λ hp : p => absurd hp hnp)
            absurd h_p_imp_q h_not_p_imp_q
          )
      )
  )

example : (p → q) → (¬p ∨ q) :=
  (λ h : p → q => show ¬p ∨ q from
    Or.elim (em p)
      (λ hp : p => Or.inr (h hp))
      (λ hnp : ¬p => Or.inl hnp)
  )

example : (¬q → ¬p) → (p → q) :=
  (λ (h : ¬q → ¬p) (hp : p) => show q from
    Or.elim (em q)
      (λ hq : q => hq)
      (λ hnq : ¬q => absurd hp (h hnq))
  )

example : p ∨ ¬p := em p

example : (((p → q) → p) → p) :=
  (λ h : (p → q) → p => show p from
    Or.elim (em q)
      (λ hq : q => h (λ _ : p => hq))
      (λ _ : ¬q =>
        Or.elim (em p)
          (λ hp : p => hp)
          (λ hnp : ¬p =>
            have h_p_imp_q : p → q := (λ hp : p => absurd hp hnp)
            h h_p_imp_q
          )
      )
  )
