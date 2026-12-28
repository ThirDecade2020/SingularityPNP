import SL0001

theorem SL0002 (A : Bool → Prop) (B : Prop) :
    eliminate (fun x => A x ∧ B) ↔
    eliminate A ∧ B := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ :=
      (SL0001 (fun x => A x ∧ B)).mp h
    exact ⟨(SL0001 A).mpr ⟨x, hx.1⟩, hx.2⟩
  · intro ⟨ha, hb⟩
    obtain ⟨x, hx⟩ := (SL0001 A).mp ha
    exact (SL0001 (fun x => A x ∧ B)).mpr
      ⟨x, hx, hb⟩

#print axioms SL0002
