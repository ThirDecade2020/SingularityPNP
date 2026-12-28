def eliminate (F : Bool → Prop) : Prop :=
  F false ∨ F true

theorem SL0001 (F : Bool → Prop) :
    eliminate F ↔ ∃ x : Bool, F x := by
  constructor
  · intro h
    rcases h with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · intro h
    rcases h with ⟨x, hx⟩
    cases x with
    | false => exact Or.inl hx
    | true => exact Or.inr hx

#print axioms SL0001

def Assignment : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Assignment n

def eliminateAll : (n : Nat) → (Assignment n → Prop) → Prop
  | 0, F => F ()
  | n + 1, F =>
      eliminateAll n (fun xs =>
        F (false, xs) ∨ F (true, xs))

theorem SL0001_repeated (n : Nat) (F : Assignment n → Prop) :
    eliminateAll n F ↔ ∃ xs : Assignment n, F xs := by
  induction n with
  | zero =>
      constructor
      · intro h
        exact ⟨(), h⟩
      · rintro ⟨xs, hx⟩
        cases xs
        exact hx
  | succ n ih =>
      constructor
      · intro h
        obtain ⟨xs, hx⟩ :=
          (ih (fun xs => F (false, xs) ∨ F (true, xs))).mp h
        cases hx with
        | inl hf => exact ⟨(false, xs), hf⟩
        | inr ht => exact ⟨(true, xs), ht⟩
      · rintro ⟨⟨x, xs⟩, hx⟩
        apply (ih (fun xs => F (false, xs) ∨ F (true, xs))).mpr
        cases x with
        | false => exact ⟨xs, Or.inl hx⟩
        | true => exact ⟨xs, Or.inr hx⟩

#print axioms SL0001_repeated
