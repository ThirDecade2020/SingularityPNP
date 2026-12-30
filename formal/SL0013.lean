import SL0009

namespace SL0013

open SL0007 SL0008 SL0009

def replaceLiteral (x y : Nat) (q : Bool) :
    BooleanExpr → BooleanExpr
  | .constant b => .constant b
  | .literal z p =>
      if z = x then .literal y (if p then q else !q)
      else .literal z p
  | .conjunction a b =>
      .conjunction (replaceLiteral x y q a)
                   (replaceLiteral x y q b)
  | .disjunction a b =>
      .disjunction (replaceLiteral x y q a)
                   (replaceLiteral x y q b)

theorem replace_literal_correct
    (x y : Nat) (q : Bool)
    (e : BooleanExpr) (σ : Assignment) :
    evaluate σ (replaceLiteral x y q e) =
      evaluate
        (substitute σ x (evaluate σ (.literal y q))) e := by
  induction e with
  | constant b => rfl
  | literal z p =>
      by_cases h : z = x
      · subst z
        cases p <;> cases q <;>
          simp [replaceLiteral, evaluate, substitute]
      · simp [replaceLiteral, evaluate, substitute, h]
  | conjunction a b ih₁ ih₂ =>
      simp only [replaceLiteral, evaluate]
      rw [ih₁, ih₂] <;> rfl
  | disjunction a b ih₁ ih₂ =>
      simp only [replaceLiteral, evaluate]
      rw [ih₁, ih₂] <;> rfl

theorem replacement_removes_variable
    (x y : Nat) (q : Bool) (e : BooleanExpr)
    (h : y ≠ x) :
    depends x (replaceLiteral x y q e) = false := by
  induction e with
  | constant b => rfl
  | literal z p =>
      by_cases hz : z = x
      · simp [replaceLiteral, depends, hz, h]
      · simp [replaceLiteral, depends, hz]
  | conjunction a b ih₁ ih₂ =>
      simp [replaceLiteral, depends, ih₁, ih₂]
  | disjunction a b ih₁ ih₂ =>
      simp [replaceLiteral, depends, ih₁, ih₂]

theorem replacement_preserves_size
    (x y : Nat) (q : Bool) (e : BooleanExpr) :
    unfoldedSize (replaceLiteral x y q e) =
      unfoldedSize e := by
  induction e with
  | constant b => rfl
  | literal z p =>
      by_cases h : z = x <;>
        simp [replaceLiteral, unfoldedSize, h]
  | conjunction a b ih₁ ih₂ =>
      simp [replaceLiteral, unfoldedSize, ih₁, ih₂]
  | disjunction a b ih₁ ih₂ =>
      simp [replaceLiteral, unfoldedSize, ih₁, ih₂]

theorem existential_disjunction
    (x : Nat) (a b : BooleanExpr)
    (σ : Assignment) :
    existentialValue x (.disjunction a b) σ =
      (existentialValue x a σ ||
       existentialValue x b σ) := by
  simp only [existentialValue, evaluate]
  cases evaluate (substitute σ x false) a <;>
    cases evaluate (substitute σ x false) b <;>
    cases evaluate (substitute σ x true) a <;>
    cases evaluate (substitute σ x true) b <;> rfl

def equalityGuard (x y : Nat) (q : Bool) :
    BooleanExpr :=
  .conjunction
    (.disjunction (.literal x false) (.literal y q))
    (.disjunction (.literal x true) (.literal y (!q)))

theorem guard_correct
    (x y : Nat) (q b : Bool)
    (σ : Assignment) (h : y ≠ x) :
    evaluate (substitute σ x b) (equalityGuard x y q) =
      (if b then evaluate σ (.literal y q)
       else !(evaluate σ (.literal y q))) := by
  cases b <;> cases q <;> cases hs : σ y <;>
    simp [equalityGuard, evaluate, substitute, h, hs]

theorem equality_elimination_correct
    (x y : Nat) (q : Bool)
    (e : BooleanExpr) (σ : Assignment)
    (h : y ≠ x) :
    existentialValue x (.conjunction (equalityGuard x y q) e) σ =
      evaluate σ (replaceLiteral x y q e) := by
  change
    ((evaluate (substitute σ x false) (equalityGuard x y q) &&
      evaluate (substitute σ x false) e) ||
     (evaluate (substitute σ x true) (equalityGuard x y q) &&
      evaluate (substitute σ x true) e)) = _
  rw [guard_correct x y q false σ h,
      guard_correct x y q true σ h,
      replace_literal_correct]
  cases evaluate σ (.literal y q) <;> simp

#print axioms replace_literal_correct
#print axioms replacement_removes_variable
#print axioms replacement_preserves_size
#print axioms existential_disjunction
#print axioms guard_correct
#print axioms equality_elimination_correct

end SL0013
