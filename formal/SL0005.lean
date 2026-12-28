import SL0004

theorem factorization_event_bound
    (c u v r s f₁ f₂ : Nat)
    (hc : 1 ≤ c)
    (h₁ : 2 * f₁ + r ≤ 1 + u + v)
    (h₂ : 2 * f₂ + s ≤ 1 + c + r) :
    2 * (1 + f₁ + f₂) + s ≤
      3 + 2 * c + u + v := by
  omega

theorem factorization_division_bound
    (m s f : Nat)
    (h : 2 * f + s ≤ m) :
    f ≤ (m - s) / 2 := by
  omega

theorem invocation_count_bound
    (m s f : Nat)
    (hs : 1 ≤ s)
    (hf : 2 * f + s ≤ m) :
    2 * f + 1 ≤ m := by
  omega

#print axioms factorization_event_bound
#print axioms factorization_division_bound
#print axioms invocation_count_bound

inductive CountedEvaluation
    (select : (m : Nat) → RewriteStep m) :
    Nat → Nat → Nat → Nat → Prop where
  | terminal (m s : Nat) (h : s ≤ m)
      (hs : select m = RewriteStep.terminal m s h) :
      CountedEvaluation select m s 0 1
  | factorization
      (c u v r s f₁ f₂ t₁ t₂ : Nat)
      (hs : select (3 + 2 * c + u + v) =
        RewriteStep.factorization c u v)
      (inner : CountedEvaluation select
        (1 + u + v) r f₁ t₁)
      (outer : CountedEvaluation select
        (1 + c + r) s f₂ t₂) :
      CountedEvaluation select
        (3 + 2 * c + u + v) s
        (1 + f₁ + f₂) (1 + t₁ + t₂)

theorem counted_invocation_identity
    (select : (m : Nat) → RewriteStep m)
    {m s f t : Nat}
    (h : CountedEvaluation select m s f t) :
    t = 2 * f + 1 := by
  induction h with
  | terminal m s h hs =>
      omega
  | factorization c u v r s f₁ f₂ t₁ t₂
      hs inner outer ih₁ ih₂ =>
      omega

#print axioms counted_invocation_identity

def PositiveFactorization
    (select : (m : Nat) → RewriteStep m) : Prop :=
  ∀ c u v : Nat,
    select (3 + 2 * c + u + v) =
      RewriteStep.factorization c u v →
    1 ≤ c

theorem counted_factorization_bound
    (select : (m : Nat) → RewriteStep m)
    (hp : PositiveFactorization select)
    {m s f t : Nat}
    (h : CountedEvaluation select m s f t) :
    2 * f + s ≤ m := by
  induction h with
  | terminal m s h hs =>
      omega
  | factorization c u v r s f₁ f₂ t₁ t₂
      hs inner outer ih₁ ih₂ =>
      exact factorization_event_bound
        c u v r s f₁ f₂
        (hp c u v hs) ih₁ ih₂

#print axioms counted_factorization_bound

def PositiveTerminal
    (select : (m : Nat) → RewriteStep m) : Prop :=
  ∀ (m s : Nat) (h : s ≤ m),
    1 ≤ m →
    select m = RewriteStep.terminal m s h →
    1 ≤ s

theorem counted_output_positive
    (select : (m : Nat) → RewriteStep m)
    (hp : PositiveTerminal select)
    {m s f t : Nat}
    (h : CountedEvaluation select m s f t) :
    1 ≤ m → 1 ≤ s := by
  induction h with
  | terminal m s h hs =>
      intro hm
      exact hp m s h hm hs
  | factorization c u v r s f₁ f₂ t₁ t₂
      hs inner outer ih₁ ih₂ =>
      intro hm
      exact ih₂ (by omega)

theorem SL0005
    (select : (m : Nat) → RewriteStep m)
    (hf : PositiveFactorization select)
    (hp : PositiveTerminal select)
    {m s f t : Nat}
    (hm : 1 ≤ m)
    (h : CountedEvaluation select m s f t) :
    f ≤ (m - s) / 2 ∧
    t = 2 * f + 1 ∧
    t ≤ m - s + 1 ∧
    t ≤ m := by
  have hb := counted_factorization_bound select hf h
  have hi := counted_invocation_identity select h
  have hs := counted_output_positive select hp h hm
  exact ⟨factorization_division_bound m s f hb,
    hi, by omega, by omega⟩

#print axioms counted_output_positive
#print axioms SL0005

theorem counted_evaluation_exists
    (select : (m : Nat) → RewriteStep m)
    {m s : Nat}
    (h : RewriteEvaluation select m s) :
    ∃ f t : Nat, CountedEvaluation select m s f t := by
  induction h with
  | terminal m s h hs =>
      exact ⟨0, 1, CountedEvaluation.terminal m s h hs⟩
  | factorization c u v r s hs inner outer ih₁ ih₂ =>
      obtain ⟨f₁, t₁, h₁⟩ := ih₁
      obtain ⟨f₂, t₂, h₂⟩ := ih₂
      exact ⟨1 + f₁ + f₂, 1 + t₁ + t₂,
        CountedEvaluation.factorization
          c u v r s f₁ f₂ t₁ t₂ hs h₁ h₂⟩

theorem counted_evaluation_total
    (select : (m : Nat) → RewriteStep m)
    (m : Nat) :
    ∃ s f t : Nat, CountedEvaluation select m s f t := by
  obtain ⟨s, hs⟩ := rewrite_evaluation_total select m
  obtain ⟨f, t, ht⟩ := counted_evaluation_exists select hs
  exact ⟨s, f, t, ht⟩

#print axioms counted_evaluation_exists
#print axioms counted_evaluation_total

def terminalSelector (m : Nat) : RewriteStep m :=
  RewriteStep.terminal m m (Nat.le_refl m)

theorem positivity_assumptions_satisfiable :
    ∃ select : (m : Nat) → RewriteStep m,
      PositiveFactorization select ∧
      PositiveTerminal select := by
  refine ⟨terminalSelector, ?_, ?_⟩
  · intro c u v h
    simp [terminalSelector] at h
  · intro m s h hm hs
    have he : m = s := by
      simpa [terminalSelector] using hs
    omega

theorem SL0005_total
    (select : (m : Nat) → RewriteStep m)
    (hf : PositiveFactorization select)
    (hp : PositiveTerminal select)
    (m : Nat)
    (hm : 1 ≤ m) :
    ∃ s f t : Nat,
      CountedEvaluation select m s f t ∧
      f ≤ (m - s) / 2 ∧
      t = 2 * f + 1 ∧
      t ≤ m - s + 1 ∧
      t ≤ m := by
  obtain ⟨s, f, t, h⟩ :=
    counted_evaluation_total select m
  exact ⟨s, f, t, h, SL0005 select hf hp hm h⟩

#print axioms positivity_assumptions_satisfiable
#print axioms SL0005_total
