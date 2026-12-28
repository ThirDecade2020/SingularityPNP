inductive BooleanExpr where
  | constant : Bool → BooleanExpr
  | literal : Nat → Bool → BooleanExpr
  | conjunction : BooleanExpr → BooleanExpr → BooleanExpr
  | disjunction : BooleanExpr → BooleanExpr → BooleanExpr

def unfoldedSize : BooleanExpr → Nat
  | .constant _ => 1
  | .literal _ _ => 1
  | .conjunction a b => 1 + unfoldedSize a + unfoldedSize b
  | .disjunction a b => 1 + unfoldedSize a + unfoldedSize b

theorem unfoldedSize_positive (e : BooleanExpr) :
    0 < unfoldedSize e := by
  cases e <;> simp [unfoldedSize] <;> omega

theorem factorization_inner_decreases
    (c u v : Nat) :
    1 + u + v < 3 + 2 * c + u + v := by
  omega

theorem factorization_outer_decreases
    (c u v r : Nat)
    (hr : r ≤ 1 + u + v) :
    1 + c + r < 3 + 2 * c + u + v := by
  omega

#print axioms unfoldedSize_positive
#print axioms factorization_inner_decreases
#print axioms factorization_outer_decreases

theorem constant_folding_bound
    (a b : BooleanExpr) :
    unfoldedSize (.constant true) ≤
      1 + unfoldedSize a + unfoldedSize b := by
  simp [unfoldedSize] <;> omega

theorem left_operand_bound
    (a b : BooleanExpr) :
    unfoldedSize a ≤
      1 + unfoldedSize a + unfoldedSize b := by
  omega

theorem right_operand_bound
    (a b : BooleanExpr) :
    unfoldedSize b ≤
      1 + unfoldedSize a + unfoldedSize b := by
  omega

theorem conjunction_size_bound
    (a b : BooleanExpr) :
    unfoldedSize (.conjunction a b) ≤
      1 + unfoldedSize a + unfoldedSize b := by
  exact Nat.le_refl _

theorem disjunction_size_bound
    (a b : BooleanExpr) :
    unfoldedSize (.disjunction a b) ≤
      1 + unfoldedSize a + unfoldedSize b := by
  exact Nat.le_refl _

#print axioms constant_folding_bound
#print axioms left_operand_bound
#print axioms right_operand_bound
#print axioms conjunction_size_bound
#print axioms disjunction_size_bound

theorem factorization_output_bound
    (c u v r s : Nat)
    (hr : r ≤ 1 + u + v)
    (hs : s ≤ 1 + c + r) :
    s ≤ 3 + 2 * c + u + v := by
  omega

theorem factorization_recursive_bounds
    (c u v r s : Nat)
    (hr : r ≤ 1 + u + v)
    (hs : s ≤ 1 + c + r) :
    (1 + u + v < 3 + 2 * c + u + v) ∧
    (1 + c + r < 3 + 2 * c + u + v) ∧
    (s ≤ 3 + 2 * c + u + v) := by
  exact ⟨
    factorization_inner_decreases c u v,
    factorization_outer_decreases c u v r hr,
    factorization_output_bound c u v r s hr hs
  ⟩

#print axioms factorization_output_bound
#print axioms factorization_recursive_bounds

inductive RewriteStep : Nat → Type where
  | terminal (m s : Nat) (h : s ≤ m) :
      RewriteStep m
  | factorization (c u v : Nat) :
      RewriteStep (3 + 2 * c + u + v)

theorem SL0004_termination
    (select : (m : Nat) → RewriteStep m)
    (m : Nat) :
    ∃ s : Nat, s ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases select m with
    | terminal m s h =>
      exact ⟨s, h⟩
    | factorization c u v =>
      obtain ⟨r, hr⟩ :=
        ih (1 + u + v)
          (factorization_inner_decreases c u v)
      obtain ⟨s, hs⟩ :=
        ih (1 + c + r)
          (factorization_outer_decreases c u v r hr)
      exact ⟨s, factorization_output_bound c u v r s hr hs⟩

#print axioms SL0004_termination

inductive RewriteEvaluation
    (select : (m : Nat) → RewriteStep m) :
    Nat → Nat → Prop where
  | terminal (m s : Nat) (h : s ≤ m)
      (hs : select m = RewriteStep.terminal m s h) :
      RewriteEvaluation select m s
  | factorization (c u v r s : Nat)
      (hs : select (3 + 2 * c + u + v) =
        RewriteStep.factorization c u v)
      (inner : RewriteEvaluation select (1 + u + v) r)
      (outer : RewriteEvaluation select (1 + c + r) s) :
      RewriteEvaluation select (3 + 2 * c + u + v) s

theorem rewrite_evaluation_size_bound
    (select : (m : Nat) → RewriteStep m)
    {m s : Nat}
    (h : RewriteEvaluation select m s) :
    s ≤ m := by
  induction h with
  | terminal m s h hs =>
      exact h
  | factorization c u v r s hs inner outer ih₁ ih₂ =>
      exact factorization_output_bound c u v r s ih₁ ih₂

#print axioms rewrite_evaluation_size_bound

theorem rewrite_evaluation_total
    (select : (m : Nat) → RewriteStep m)
    (m : Nat) :
    ∃ s : Nat, RewriteEvaluation select m s := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases h : select m with
    | terminal m s hs =>
      exact ⟨s, RewriteEvaluation.terminal m s hs h⟩
    | factorization c u v =>
      obtain ⟨r, inner⟩ :=
        ih (1 + u + v)
          (factorization_inner_decreases c u v)
      have hr := rewrite_evaluation_size_bound select inner
      obtain ⟨s, outer⟩ :=
        ih (1 + c + r)
          (factorization_outer_decreases c u v r hr)
      exact ⟨s, RewriteEvaluation.factorization
        c u v r s h inner outer⟩

theorem SL0004
    (select : (m : Nat) → RewriteStep m)
    (m : Nat) :
    ∃ s : Nat, RewriteEvaluation select m s ∧ s ≤ m := by
  obtain ⟨s, hs⟩ := rewrite_evaluation_total select m
  exact ⟨s, hs, rewrite_evaluation_size_bound select hs⟩

#print axioms rewrite_evaluation_total
#print axioms SL0004
