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

  example : α → ((∀ _ : α, r) ↔ r) :=
    (λ (a : α) =>
      have hltr : (∀ _ : α, r) → r :=
        (λ (h : ∀ _ : α, r) => h a)
      have hrtl : r → (∀ _ : α, r) :=
        (λ (hr : r) (_ : α) => hr)
      ⟨hltr, hrtl⟩
    )

  open Classical

  example : (∀ x, p x ∨ r) ↔ (∀ x, p x) ∨ r := -- One direction requires classical logic.
    have hltr : (∀ x, p x ∨ r) → (∀ x, p x) ∨ r :=
      (λ h : ∀ x, p x ∨ r => show (∀ x, p x) ∨ r from
        Or.elim (em r)
          (λ hr : r => Or.inr hr)
          (λ hnr : ¬r =>
            Or.inl (
              λ x : α => show p x from
                have : p x ∨ r := h x
                Or.elim this
                  (λ hpx : p x => hpx)
                  (λ hr : r => absurd hr hnr)
            )
          )
      )
    have hrtl : (∀ x, p x) ∨ r → (∀ x, p x ∨ r) :=
      (λ (h : (∀ x, p x) ∨ r) (x : α) => show p x ∨ r from
        Or.elim h
          (λ (hl : ∀ x, p x) => Or.inl (hl x))
          (λ (hr : r) => Or.inr hr)
      )
    ⟨hltr, hrtl⟩

  example : (∀ x, r → p x) ↔ (r → ∀ x, p x) :=
    have hltr :=
      (λ (h : ∀ x, r → p x) (hr : r) (x : α) => show p x from (h x) hr)
    have hrtl :=
      (λ (h : r → ∀ x, p x) (x : α) (hr : r) => show p x from h hr x)
    ⟨hltr, hrtl⟩
end Ex2

section Ex3
  open Classical
  variable (men : Type) (barber : men)
  variable (shaves : men → men → Prop)

  example (h : ∀ x : men, shaves barber x ↔ ¬ shaves x x) : False :=
    have h_no_selfshaving: ¬shaves barber barber := (
      λ h_selfshaving : shaves barber barber =>
        have h_no_self_shaving : ¬shaves barber barber := (h barber).mp h_selfshaving
        absurd h_selfshaving h_no_self_shaving
    )
    have h_self_shaving : shaves barber barber := (h barber).mpr h_no_selfshaving
    absurd h_self_shaving h_no_selfshaving
end Ex3

section Ex4
  def even (n : Nat) : Prop :=
    ∃ (h : Nat), 2 * h = n

  def prime (n : Nat) : Prop :=
    let divides (x y : Nat) : Prop := ∃ k, k * x = y
    n > 1 ∧ ∀ d : Nat, divides d n → d = 1 ∨ d = n

  def infinitely_many_primes : Prop :=
    ∀ n : Nat, ∃ p : Nat, prime p ∧ p > n

  def Fermat_prime (n : Nat) : Prop :=
    prime n ∧ ∃ k, 2^2^k + 1 = n

  example : 2^2^5 + 1 = 641 * 6700417 := rfl

  def infinitely_many_Fermat_primes : Prop :=
    ∀ n : Nat, ∃ p : Nat, Fermat_prime p ∧ p > n

  def goldbach_conjecture : Prop :=
    ∀ n : Nat, (n > 2 ∧ even n) → ∃ (p q : Nat), prime p ∧ prime q ∧ n = p + q

  def Goldbach's_weak_conjecture : Prop :=
    ∀ n : Nat, (n > 5 ∧ ¬even n) → ∃ (p q r : Nat), prime p ∧ prime q ∧ prime r ∧ n = p + q + r

  def Fermat's_last_theorem : Prop :=
    ∀ x y z n : Nat, (x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0) → x^n = y^n + z^n → n < 3
end Ex4

section Ex5
  open Classical
  set_option linter.unusedVariables false

  variable (α : Type) (p q : α → Prop)
  variable (r : Prop)

  example : (∃ x : α, r) → r :=
    λ h : ∃ x : α, r =>
      Exists.elim h (λ (x : α) (hr : r) => hr)

  example (a : α) : r → (∃ x : α, r) :=
    λ hr : r => Exists.intro a hr

  example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r :=
    ⟨
      λ h : ∃ x, p x ∧ r => show (∃ x, p x) ∧ r from
        Exists.elim h
          λ (x : α) (hand : p x ∧ r) =>
            ⟨Exists.intro x hand.left, hand.right⟩,
      λ h : (∃ x, p x) ∧ r => show ∃ x, p x ∧ r from
        Exists.elim h.left
          λ (x : α) (hpx : p x) => Exists.intro x ⟨hpx, h.right⟩
    ⟩

  example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) :=
    ⟨
      λ h : ∃ x, p x ∨ q x => show (∃ x, p x) ∨ (∃ x, q x) from
      Exists.elim h
        λ (x : α) (hor : p x ∨ q x) =>
          Or.elim hor
            (λ hpx : p x => Or.inl (Exists.intro x hpx))
            (λ hqx : q x => Or.inr (Exists.intro x hqx)),
      λ h : (∃ x, p x) ∨ (∃ x, q x) => show ∃ x, p x ∨ q x from
        Or.elim h
          (λ hleft : ∃ x, p x => Exists.elim hleft
            λ (x : α) (hpx : p x) => Exists.intro x (Or.inl hpx)
          )
          (λ hright : ∃ x, q x => Exists.elim hright
            λ (x : α) (hqx : q x) => Exists.intro x (Or.inr hqx)
          )
    ⟩

  example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) :=
    ⟨
      λ h : ∀ x, p x => show ¬ (∃ x, ¬ p x) from
        λ hex : ∃ x, ¬ p x => show False from
          Exists.elim hex
            λ (x : α) (hnpx : ¬ p x) => absurd (h x) hnpx,
      λ (h : ¬ (∃ x, ¬ p x)) (x : α) => show p x from
        byContradiction
          λ hc : ¬ p x =>
            have : ∃ x, ¬ p x := Exists.intro x hc
            absurd this h
    ⟩


  example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) :=
    ⟨
      λ (h1 : ∃ x, p x) (h2 : ∀ x, ¬ p x) => show False from
        Exists.elim h1
          (λ (x : α) (hpx : p x) =>
            have : ¬ p x := h2 x
            absurd hpx this
          ),
      λ h : ¬ (∀ x, ¬ p x) => show ∃ x, p x from
        byContradiction
          λ hc : ¬ ∃ x, p x =>
            h (λ (x : α) (hpx : p x) => show False from
              have : ∃ x, p x := Exists.intro x hpx
              absurd this hc
            )
    ⟩

  example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) :=
    ⟨
      λ (h : ¬ ∃ x, p x) (x : α) (hpx : p x) => show False from
        absurd (Exists.intro x hpx) h,
      λ (hall : ∀ x, ¬ p x) (hex : ∃ x, p x) => show False from
        Exists.elim hex
          λ (x : α) (hpx : p x) => absurd hpx (hall x)
    ⟩

  example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) :=
    ⟨
      λ h : ¬ ∀ x, p x => show ∃ x, ¬ p x from
        byContradiction
          λ hc : ¬ ∃ x, ¬ p x => show False from
            h (λ x : α => show p x from
              byContradiction
                λ hnpx : ¬ p x => absurd (Exists.intro x hnpx) hc
            ),
      λ (hex : ∃ x, ¬ p x) (hall : ∀ x, p x) => show False from
        Exists.elim hex
          λ (x : α) (hnpx : ¬ p x) => absurd (hall x) hnpx
    ⟩

  example : (∀ x, p x → r) ↔ (∃ x, p x) → r :=
    ⟨
      λ (hall : ∀ x, p x → r) (hex : ∃ x, p x) => show r from
        Exists.elim hex
          λ (x : α) (hpx : p x) => (hall x) hpx,
      λ (himp : (∃ x, p x) → r) (x : α) (hpx : p x) => show r from
        himp (Exists.intro x hpx)
    ⟩

  example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r :=
    ⟨
      λ (hex : ∃ x, p x → r) (hall : ∀ x, p x) => show r from
        Exists.elim hex λ (x : α) (h : p x → r) => h (hall x),
      λ h : (∀ x, p x) → r => show ∃ x, p x → r from -- Very difficult :O
        byCases
          (λ h_all : ∀ x, p x => Exists.intro a (λ _ : p a => h h_all))
          (λ h_not_all : ¬ ∀ x, p x =>
            byContradiction λ hnex : ¬ ∃ x, p x → r => show False from
              have : ∀ x, p x := λ (x : α) => show p x from
                byContradiction λ hnpx : ¬ p x => show False from
                  have : ∃ x, p x → r :=
                    Exists.intro x (λ hpx : p x => show r from absurd hpx hnpx)
                  absurd this hnex
              absurd this h_not_all
          )
    ⟩

  example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) :=
    ⟨
      λ h : ∃ x, r → p x => show r → ∃ x, p x from
        let ⟨(w : α), (hw : r → p w)⟩ := h
        λ hr : r => ⟨w, hw hr⟩,
      λ h : r → ∃ x, p x => show ∃ x, r → p x from
        byCases
          (λ hr : r =>
            let ⟨(w : α), (hpw : p w)⟩ := h hr
            ⟨w, (λ hr : r => hpw)⟩
          )
          (λ hnr : ¬r => ⟨a, λ hr : r => show p a from absurd hr hnr⟩)
    ⟩
end Ex5
