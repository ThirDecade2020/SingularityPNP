import SL0007

namespace SL0008

open SL0007

def substitute
    (σ : Assignment) (x : Nat) (b : Bool) :
    Assignment :=
  fun y => if y = x then b else σ y

theorem substitute_target
    (σ : Assignment) (x : Nat) (b : Bool) :
    substitute σ x b x = b := by
  simp [substitute]

theorem substitute_other
    (σ : Assignment) (x y : Nat) (b : Bool)
    (h : y ≠ x) :
    substitute σ x b y = σ y := by
  simp [substitute, h]

theorem constant_substitution
    (σ : Assignment) (x : Nat) (b v : Bool) :
    evaluate (substitute σ x b) (.constant v) =
      evaluate σ (.constant v) := by
  rfl

theorem literal_target_substitution
    (σ : Assignment) (x : Nat) (b p : Bool) :
    evaluate (substitute σ x b) (.literal x p) =
      (if p then b else !b) := by
  simp [evaluate, substitute]

theorem literal_other_substitution
    (σ : Assignment) (x y : Nat) (b p : Bool)
    (h : y ≠ x) :
    evaluate (substitute σ x b) (.literal y p) =
      evaluate σ (.literal y p) := by
  simp [evaluate, substitute, h]

#print axioms substitute_target
#print axioms substitute_other
#print axioms constant_substitution
#print axioms literal_target_substitution
#print axioms literal_other_substitution

end SL0008

namespace SL0008

open SL0007

def restrictExpr (x : Nat) (b : Bool) :
    BooleanExpr → BooleanExpr
  | .constant v => .constant v
  | .literal y p =>
      if y = x then
        .constant (if p then b else !b)
      else
        .literal y p
  | .conjunction a c =>
      .conjunction (restrictExpr x b a) (restrictExpr x b c)
  | .disjunction a c =>
      .disjunction (restrictExpr x b a) (restrictExpr x b c)

theorem restrict_constant
    (x : Nat) (b v : Bool) :
    restrictExpr x b (.constant v) = .constant v := by
  rfl

theorem restrict_literal_target
    (x : Nat) (b p : Bool) :
    restrictExpr x b (.literal x p) =
      .constant (if p then b else !b) := by
  simp [restrictExpr]

theorem restrict_literal_other
    (x y : Nat) (b p : Bool)
    (h : y ≠ x) :
    restrictExpr x b (.literal y p) =
      .literal y p := by
  simp [restrictExpr, h]

theorem restrict_expr_correct
    (x : Nat) (b : Bool)
    (e : BooleanExpr) (σ : Assignment) :
    evaluate σ (restrictExpr x b e) =
      evaluate (substitute σ x b) e := by
  induction e with
  | constant v =>
      rfl
  | literal y p =>
      by_cases h : y = x
      · subst y
        rw [restrict_literal_target]
        exact (literal_target_substitution σ x b p).symm
      · rw [restrict_literal_other x y b p h]
        exact (literal_other_substitution σ x y b p h).symm
  | conjunction a c ih₁ ih₂ =>
      simp only [restrictExpr, evaluate]
      rw [ih₁, ih₂]
  | disjunction a c ih₁ ih₂ =>
      simp only [restrictExpr, evaluate]
      rw [ih₁, ih₂]

#print axioms restrict_constant
#print axioms restrict_literal_target
#print axioms restrict_literal_other
#print axioms restrict_expr_correct

end SL0008

namespace SL0008

open SL0007

inductive RestrictionEvaluation (x : Nat) (b : Bool) :
    BooleanExpr → BooleanExpr → Prop where
  | constant (v : Bool) :
      RestrictionEvaluation x b
        (.constant v) (.constant v)
  | literal (y : Nat) (p : Bool) :
      RestrictionEvaluation x b
        (.literal y p) (restrictExpr x b (.literal y p))
  | conjunction (a c ra rc r : BooleanExpr)
      (ha : RestrictionEvaluation x b a ra)
      (hc : RestrictionEvaluation x b c rc)
      (hg : GateEvaluation .and ra rc r) :
      RestrictionEvaluation x b (.conjunction a c) r
  | disjunction (a c ra rc r : BooleanExpr)
      (ha : RestrictionEvaluation x b a ra)
      (hc : RestrictionEvaluation x b c rc)
      (hg : GateEvaluation .or ra rc r) :
      RestrictionEvaluation x b (.disjunction a c) r

theorem restriction_evaluation_correct
    (x : Nat) (b : Bool)
    {e r : BooleanExpr}
    (h : RestrictionEvaluation x b e r)
    (σ : Assignment) :
    evaluate σ r = evaluate (substitute σ x b) e := by
  induction h with
  | constant v =>
      rfl
  | literal y p =>
      exact restrict_expr_correct x b (.literal y p) σ
  | conjunction a c ra rc r ha hc hg ih₁ ih₂ =>
      have hs := recursive_rewrite_correct hg σ
      change evaluate σ r =
        (evaluate σ ra && evaluate σ rc) at hs
      change evaluate σ r =
        (evaluate (substitute σ x b) a &&
         evaluate (substitute σ x b) c)
      rw [hs, ih₁, ih₂]
  | disjunction a c ra rc r ha hc hg ih₁ ih₂ =>
      have hs := recursive_rewrite_correct hg σ
      change evaluate σ r =
        (evaluate σ ra || evaluate σ rc) at hs
      change evaluate σ r =
        (evaluate (substitute σ x b) a ||
         evaluate (substitute σ x b) c)
      rw [hs, ih₁, ih₂]

theorem optimized_restriction_equivalent
    (x : Nat) (b : Bool)
    {e r : BooleanExpr}
    (h : RestrictionEvaluation x b e r) :
    Equivalent r (restrictExpr x b e) := by
  intro σ
  exact (restriction_evaluation_correct x b h σ).trans
    (restrict_expr_correct x b e σ).symm

#print axioms restriction_evaluation_correct
#print axioms optimized_restriction_equivalent

end SL0008

namespace SL0008

open SL0007

structure RestrictionEntry where
  source : Nat
  result : Nat

def ValidRestrictionEntry
    (registry : Registry)
    (x : Nat) (b : Bool)
    (entry : RestrictionEntry) : Prop :=
  ∃ e r : BooleanExpr,
    RegistryDenotes registry entry.source e ∧
    RegistryDenotes registry entry.result r ∧
    Equivalent r (restrictExpr x b e)

def ValidRestrictionMap
    (registry : Registry)
    (x : Nat) (b : Bool)
    (entries : List RestrictionEntry) : Prop :=
  ∀ entry ∈ entries,
    ValidRestrictionEntry registry x b entry

theorem empty_restriction_map_valid
    (registry : Registry) (x : Nat) (b : Bool) :
    ValidRestrictionMap registry x b [] := by
  intro entry h
  simp at h

theorem restriction_entry_from_evaluation
    (registry : Registry)
    (x : Nat) (b : Bool)
    (entry : RestrictionEntry)
    (e r : BooleanExpr)
    (he : RegistryDenotes registry entry.source e)
    (hr : RegistryDenotes registry entry.result r)
    (hv : RestrictionEvaluation x b e r) :
    ValidRestrictionEntry registry x b entry := by
  exact ⟨e, r, he, hr,
    optimized_restriction_equivalent x b hv⟩

theorem restriction_map_insert_valid
    (registry : Registry)
    (x : Nat) (b : Bool)
    (entries : List RestrictionEntry)
    (entry : RestrictionEntry)
    (hm : ValidRestrictionMap registry x b entries)
    (he : ValidRestrictionEntry registry x b entry) :
    ValidRestrictionMap registry x b (entry :: entries) := by
  intro item h
  rcases List.mem_cons.mp h with h | h
  · subst item
    exact he
  · exact hm item h

theorem restriction_map_lookup_correct
    (registry : Registry)
    (x : Nat) (b : Bool)
    (entries : List RestrictionEntry)
    (entry : RestrictionEntry)
    (hm : ValidRestrictionMap registry x b entries)
    (he : entry ∈ entries) :
    ValidRestrictionEntry registry x b entry := by
  exact hm entry he

theorem restriction_map_append_preserves
    (registry : Registry)
    (x : Nat) (b : Bool)
    (entries : List RestrictionEntry)
    (node : BooleanExpr)
    (hm : ValidRestrictionMap registry x b entries) :
    ValidRestrictionMap (registry.push node) x b entries := by
  intro entry h
  obtain ⟨e, r, he, hr, hv⟩ := hm entry h
  exact ⟨e, r,
    registry_append_preserves registry node e entry.source he,
    registry_append_preserves registry node r entry.result hr,
    hv⟩

#print axioms empty_restriction_map_valid
#print axioms restriction_entry_from_evaluation
#print axioms restriction_map_insert_valid
#print axioms restriction_map_lookup_correct
#print axioms restriction_map_append_preserves

end SL0008

namespace SL0008

open SL0007

inductive RegisteredRestriction
    (registry : Registry)
    (x : Nat) (b : Bool)
    (entries : List RestrictionEntry) :
    Nat → Nat → Prop where
  | computed (i j : Nat)
      (e r : BooleanExpr)
      (he : RegistryDenotes registry i e)
      (hr : RegistryDenotes registry j r)
      (hv : RestrictionEvaluation x b e r) :
      RegisteredRestriction registry x b entries i j
  | cached (entry : RestrictionEntry)
      (hm : entry ∈ entries) :
      RegisteredRestriction registry x b entries
        entry.source entry.result

theorem registered_restriction_correct
    (registry : Registry)
    (x : Nat) (b : Bool)
    (entries : List RestrictionEntry)
    (hm : ValidRestrictionMap registry x b entries)
    {i j : Nat}
    (h : RegisteredRestriction registry x b entries i j) :
    ValidRestrictionEntry registry x b
      { source := i, result := j } := by
  cases h with
  | computed i j e r he hr hv =>
      exact ⟨e, r, he, hr,
        optimized_restriction_equivalent x b hv⟩
  | cached entry hc =>
      cases entry
      exact hm _ hc

theorem SL0008
    (registry : Registry)
    (x : Nat) (b : Bool)
    (entries : List RestrictionEntry)
    (hm : ValidRestrictionMap registry x b entries)
    {i j : Nat}
    (h : RegisteredRestriction registry x b entries i j) :
    ∃ (hi : i < registry.size)
      (hj : j < registry.size),
      ∀ σ : Assignment,
        evaluate σ (registry[j]'hj) =
          evaluate (substitute σ x b) (registry[i]'hi) := by
  obtain ⟨e, r, he, hr, hv⟩ :=
    registered_restriction_correct registry x b entries hm h
  obtain ⟨hi, hei⟩ := he
  obtain ⟨hj, hrj⟩ := hr
  refine ⟨hi, hj, ?_⟩
  intro σ
  rw [hei, hrj]
  exact (hv σ).trans (restrict_expr_correct x b e σ)

#print axioms registered_restriction_correct
#print axioms SL0008

end SL0008
