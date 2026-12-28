theorem implication_identity (P : Prop) : P → P := by
  intro h
  exact h

#print axioms implication_identity
