import SL0008

namespace SL0009

open SL0007 SL0008

def depends (x : Nat) : BooleanExpr → Bool
  | .constant _ => false
  | .literal y _ => decide (y = x)
  | .conjunction a b => depends x a || depends x b
  | .disjunction a b => depends x a || depends x b

theorem independent_substitution
    (x : Nat) (b : Bool)
    (e : BooleanExpr) (σ : Assignment)
    (h : depends x e = false) :
    evaluate (substitute σ x b) e =
      evaluate σ e := by
  induction e with
  | constant v =>
      rfl
  | literal y p =>
      have hy : y ≠ x := by
        simpa [depends] using h
      exact literal_other_substitution σ x y b p hy
  | conjunction a c ih₁ ih₂ =>
      have hc : depends x a = false ∧
          depends x c = false := by
        simpa [depends] using h
      simp only [evaluate]
      rw [ih₁ hc.1, ih₂ hc.2]
  | disjunction a c ih₁ ih₂ =>
      have hc : depends x a = false ∧
          depends x c = false := by
        simpa [depends] using h
      simp only [evaluate]
      rw [ih₁ hc.1, ih₂ hc.2]

theorem independent_restriction
    (x : Nat) (b : Bool)
    (e : BooleanExpr)
    (h : depends x e = false) :
    Equivalent (restrictExpr x b e) e := by
  intro σ
  exact (restrict_expr_correct x b e σ).trans
    (independent_substitution x b e σ h)

#print axioms independent_substitution
#print axioms independent_restriction

end SL0009

namespace SL0009

open SL0007 SL0008

def existentialValue
    (x : Nat) (e : BooleanExpr)
    (σ : Assignment) : Bool :=
  evaluate (substitute σ x false) e ||
  evaluate (substitute σ x true) e

theorem existential_semantics
    (x : Nat) (e : BooleanExpr)
    (σ : Assignment) :
    existentialValue x e σ = true ↔
      ∃ b : Bool, evaluate (substitute σ x b) e = true := by
  constructor
  · intro h
    cases hf : evaluate (substitute σ x false) e with
    | false =>
        have ht : evaluate (substitute σ x true) e = true := by
          simpa [existentialValue, hf] using h
        exact ⟨true, ht⟩
    | true =>
        exact ⟨false, hf⟩
  · intro h
    obtain ⟨b, hb⟩ := h
    cases b with
    | false =>
        simp [existentialValue, hb]
    | true =>
        simp [existentialValue, hb]

theorem independent_existential
    (x : Nat) (e : BooleanExpr)
    (σ : Assignment)
    (h : depends x e = false) :
    existentialValue x e σ = evaluate σ e := by
  unfold existentialValue
  rw [independent_substitution x false e σ h,
      independent_substitution x true e σ h]
  cases evaluate σ e <;> rfl

#print axioms existential_semantics
#print axioms independent_existential

end SL0009

namespace SL0009

open SL0007 SL0008

theorem independent_left_factorization
    (x : Nat) (a b : BooleanExpr)
    (σ : Assignment)
    (h : depends x a = false) :
    existentialValue x (.conjunction a b) σ =
      (evaluate σ a && existentialValue x b σ) := by
  simp only [existentialValue, evaluate]
  rw [independent_substitution x false a σ h,
      independent_substitution x true a σ h]
  cases evaluate σ a <;> rfl

theorem independent_right_factorization
    (x : Nat) (a b : BooleanExpr)
    (σ : Assignment)
    (h : depends x b = false) :
    existentialValue x (.conjunction a b) σ =
      (existentialValue x a σ && evaluate σ b) := by
  simp only [existentialValue, evaluate]
  rw [independent_substitution x false b σ h,
      independent_substitution x true b σ h]
  cases evaluate σ b <;>
    cases evaluate (substitute σ x false) a <;>
    cases evaluate (substitute σ x true) a <;> rfl

#print axioms independent_left_factorization
#print axioms independent_right_factorization

end SL0009

namespace SL0009

open SL0007 SL0008

inductive BaselineElimination (x : Nat) :
    BooleanExpr → BooleanExpr → Prop where
  | eliminate (e rf rt r : BooleanExpr)
      (hf : RestrictionEvaluation x false e rf)
      (ht : RestrictionEvaluation x true e rt)
      (hg : GateEvaluation .or rf rt r) :
      BaselineElimination x e r

theorem baseline_elimination_correct
    (x : Nat)
    {e r : BooleanExpr}
    (h : BaselineElimination x e r)
    (σ : Assignment) :
    evaluate σ r = existentialValue x e σ := by
  cases h with
  | eliminate rf rt r hf ht hg =>
      have hs := recursive_rewrite_correct hg σ
      change evaluate σ r =
        (evaluate σ rf || evaluate σ rt) at hs
      rw [hs,
          restriction_evaluation_correct x false hf σ,
          restriction_evaluation_correct x true ht σ]
      rfl

theorem baseline_existential_correct
    (x : Nat)
    {e r : BooleanExpr}
    (h : BaselineElimination x e r)
    (σ : Assignment) :
    evaluate σ r = true ↔
      ∃ b : Bool,
        evaluate (substitute σ x b) e = true := by
  rw [baseline_elimination_correct x h σ]
  exact existential_semantics x e σ

#print axioms baseline_elimination_correct
#print axioms baseline_existential_correct

end SL0009

namespace SL0009

open SL0007 SL0008

inductive LocalElimination (x : Nat) :
    BooleanExpr → BooleanExpr → Prop where
  | independent (e : BooleanExpr)
      (h : depends x e = false) :
      LocalElimination x e e
  | leftIndependent (a b rb r : BooleanExpr)
      (ha : depends x a = false)
      (hb : LocalElimination x b rb)
      (hg : GateEvaluation .and a rb r) :
      LocalElimination x (.conjunction a b) r
  | rightIndependent (a b ra r : BooleanExpr)
      (hb : depends x b = false)
      (ha : LocalElimination x a ra)
      (hg : GateEvaluation .and ra b r) :
      LocalElimination x (.conjunction a b) r
  | baseline (e r : BooleanExpr)
      (h : BaselineElimination x e r) :
      LocalElimination x e r

theorem local_elimination_correct
    (x : Nat)
    {e r : BooleanExpr}
    (h : LocalElimination x e r)
    (σ : Assignment) :
    evaluate σ r = existentialValue x e σ := by
  induction h with
  | independent e hi =>
      exact (independent_existential x e σ hi).symm
  | leftIndependent a b rb r ha hb hg ih =>
      have hs := recursive_rewrite_correct hg σ
      change evaluate σ r =
        (evaluate σ a && evaluate σ rb) at hs
      rw [hs, ih, independent_left_factorization x a b σ ha]
  | rightIndependent a b ra r hb ha hg ih =>
      have hs := recursive_rewrite_correct hg σ
      change evaluate σ r =
        (evaluate σ ra && evaluate σ b) at hs
      rw [hs, ih, independent_right_factorization x a b σ hb]
  | baseline e r he =>
      exact baseline_elimination_correct x he σ

#print axioms local_elimination_correct

end SL0009

namespace SL0009

open SL0007 SL0008

theorem local_left_decreases
    (a b : BooleanExpr) :
    unfoldedSize a <
      unfoldedSize (.conjunction a b) := by
  simp only [unfoldedSize]
  omega

theorem local_right_decreases
    (a b : BooleanExpr) :
    unfoldedSize b <
      unfoldedSize (.conjunction a b) := by
  simp only [unfoldedSize]
  omega

def localEliminate (x : Nat) (e : BooleanExpr) :
    BooleanExpr :=
  if depends x e = false then e
  else
    match e with
    | .conjunction a b =>
        if depends x a = false then
          .conjunction a (localEliminate x b)
        else if depends x b = false then
          .conjunction (localEliminate x a) b
        else
          .disjunction (restrictExpr x false e)
                       (restrictExpr x true e)
    | _ =>
        .disjunction (restrictExpr x false e)
                     (restrictExpr x true e)
termination_by unfoldedSize e
decreasing_by
  all_goals simp_wf
  all_goals simp only [unfoldedSize]
  all_goals omega

theorem SL0009
    (x : Nat)
    {e r : BooleanExpr}
    (h : LocalElimination x e r)
    (σ : Assignment) :
    evaluate σ r = true ↔
      ∃ b : Bool,
        evaluate (substitute σ x b) e = true := by
  rw [local_elimination_correct x h σ]
  exact existential_semantics x e σ

#print axioms local_left_decreases
#print axioms local_right_decreases
#print axioms localEliminate
#print axioms SL0009

end SL0009

namespace SL0009

open SL0007 SL0008

theorem restrict_expr_evaluation
    (x : Nat) (b : Bool)
    (e : BooleanExpr) :
    RestrictionEvaluation x b e (restrictExpr x b e) := by
  induction e with
  | constant v =>
      exact RestrictionEvaluation.constant v
  | literal y p =>
      exact RestrictionEvaluation.literal y p
  | conjunction a c ih₁ ih₂ =>
      exact RestrictionEvaluation.conjunction
        a c (restrictExpr x b a) (restrictExpr x b c)
        (.conjunction (restrictExpr x b a) (restrictExpr x b c))
        ih₁ ih₂
        (GateEvaluation.localRule .and _ _
          _ (LocalRewrite.fallback .and _ _))
  | disjunction a c ih₁ ih₂ =>
      exact RestrictionEvaluation.disjunction
        a c (restrictExpr x b a) (restrictExpr x b c)
        (.disjunction (restrictExpr x b a) (restrictExpr x b c))
        ih₁ ih₂
        (GateEvaluation.localRule .or _ _
          _ (LocalRewrite.fallback .or _ _))

theorem baseline_expression_evaluation
    (x : Nat) (e : BooleanExpr) :
    BaselineElimination x e
      (.disjunction (restrictExpr x false e)
                    (restrictExpr x true e)) := by
  exact BaselineElimination.eliminate
    e (restrictExpr x false e) (restrictExpr x true e)
    (.disjunction (restrictExpr x false e)
                  (restrictExpr x true e))
    (restrict_expr_evaluation x false e)
    (restrict_expr_evaluation x true e)
    (GateEvaluation.localRule .or _ _
      _ (LocalRewrite.fallback .or _ _))

#print axioms restrict_expr_evaluation
#print axioms baseline_expression_evaluation

end SL0009

namespace SL0009

open SL0007 SL0008

theorem local_expression_evaluation
    (x : Nat) (e : BooleanExpr) :
    LocalElimination x e (localEliminate x e) := by
  induction e with
  | constant v =>
      rw [localEliminate] <;> try simp
      exact LocalElimination.independent _ rfl
  | literal y p =>
      rw [localEliminate] <;> try simp
      split
      · rename_i h
        exact LocalElimination.independent _ h
      · exact LocalElimination.baseline _ _
          (baseline_expression_evaluation x _)
  | conjunction a b ih₁ ih₂ =>
      rw [localEliminate] <;> try simp
      split
      · rename_i h
        exact LocalElimination.independent _ h
      · split
        · rename_i ha
          exact LocalElimination.leftIndependent
            a b (localEliminate x b)
            (.conjunction a (localEliminate x b))
            ha ih₂
            (GateEvaluation.localRule .and _ _
              _ (LocalRewrite.fallback .and _ _))
        · split
          · rename_i hb
            exact LocalElimination.rightIndependent
              a b (localEliminate x a)
              (.conjunction (localEliminate x a) b)
              hb ih₁
              (GateEvaluation.localRule .and _ _
                _ (LocalRewrite.fallback .and _ _))
          · exact LocalElimination.baseline _ _
              (baseline_expression_evaluation x _)
  | disjunction a b ih₁ ih₂ =>
      rw [localEliminate] <;> try simp
      split
      · rename_i h
        exact LocalElimination.independent _ h
      · exact LocalElimination.baseline _ _
          (baseline_expression_evaluation x _)

theorem SL0009_executable
    (x : Nat) (e : BooleanExpr)
    (σ : Assignment) :
    evaluate σ (localEliminate x e) = true ↔
      ∃ b : Bool,
        evaluate (substitute σ x b) e = true := by
  exact SL0009 x (local_expression_evaluation x e) σ

#print axioms local_expression_evaluation
#print axioms SL0009_executable

end SL0009
