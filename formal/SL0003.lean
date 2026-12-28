import DAG

theorem SL0003 (S : Nat → Nat)
    (h : ∀ k : Nat, S (k + 1) ≤ 2 * S k + 1)
    (k : Nat) :
    S k + 1 ≤ 2 ^ k * (S 0 + 1) := by
  induction k with
  | zero =>
      have e : 2 ^ 0 * (S 0 + 1) = S 0 + 1 :=
        congrArg (fun a : Nat => a * (S 0 + 1))
          (Nat.pow_zero 2) |>.trans (Nat.one_mul _)
      exact e.symm ▸ Nat.le_refl (S 0 + 1)
  | succ k ih =>
      calc
        S (k + 1) + 1 ≤ (2 * S k + 1) + 1 :=
          Nat.add_le_add_right (h k) 1
        _ = 2 * (S k + 1) :=
          (Nat.mul_succ 2 (S k)).symm
        _ ≤ 2 * (2 ^ k * (S 0 + 1)) :=
          Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) * (S 0 + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2,
              Nat.mul_assoc]

#print axioms SL0003


theorem SL0003_baseline
    (D : Nat → BooleanDAG)
    (r : Nat → Nat)
    (f g : Nat → Nat → Nat)
    (hv : ∀ k, ValidDAG (D k))
    (hr : ∀ k, r k < (D k).size)
    (hf : ∀ k,
      BaselineRestriction (D k) (D (k + 1)) (f k))
    (hg : ∀ k,
      BaselineRestriction (D k) (D (k + 1)) (g k))
    (hc : ∀ k,
      BaselineGateResult (D (k + 1))
        (f k (r k)) (g k (r k)) (r (k + 1)))
    (k : Nat) :
    letI := Classical.propDecidable
    reachableCount (D k) (r k) + 1 ≤
      2 ^ k * (reachableCount (D 0) (r 0) + 1) := by
  classical
  apply SL0003
    (fun j => reachableCount (D j) (r j))
  intro j
  exact baseline_elimination_reachable_count
    (D j) (D (j + 1))
    (hv j) (hv (j + 1))
    (r j) (r (j + 1))
    (f j) (g j)
    (hr j) (hf j) (hg j) (hc j)

#print axioms SL0003_baseline
