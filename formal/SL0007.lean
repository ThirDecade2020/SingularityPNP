import SL0004

namespace SL0007

theorem and_false (a : Bool) :
    (a && false) = false := by cases a <;> rfl

theorem and_true (a : Bool) :
    (a && true) = a := by cases a <;> rfl

theorem or_true (a : Bool) :
    (a || true) = true := by cases a <;> rfl

theorem or_false (a : Bool) :
    (a || false) = a := by cases a <;> rfl

theorem and_idempotent (a : Bool) :
    (a && a) = a := by cases a <;> rfl

theorem or_idempotent (a : Bool) :
    (a || a) = a := by cases a <;> rfl

theorem and_absorption (a b : Bool) :
    (a && (a || b)) = a := by
  cases a <;> cases b <;> rfl

theorem or_absorption (a b : Bool) :
    (a || (a && b)) = a := by
  cases a <;> cases b <;> rfl

theorem and_complement (a : Bool) :
    (a && !a) = false := by cases a <;> rfl

theorem or_complement (a : Bool) :
    (a || !a) = true := by cases a <;> rfl

theorem and_commutative (a b : Bool) :
    (a && b) = (b && a) := by
  cases a <;> cases b <;> rfl

theorem or_commutative (a b : Bool) :
    (a || b) = (b || a) := by
  cases a <;> cases b <;> rfl

theorem and_factorization (c u v : Bool) :
    ((c || u) && (c || v)) =
    (c || (u && v)) := by
  cases c <;> cases u <;> cases v <;> rfl

theorem or_factorization (c u v : Bool) :
    ((c && u) || (c && v)) =
    (c && (u || v)) := by
  cases c <;> cases u <;> cases v <;> rfl

#print axioms and_false
#print axioms and_true
#print axioms or_true
#print axioms or_false
#print axioms and_idempotent
#print axioms or_idempotent
#print axioms and_absorption
#print axioms or_absorption
#print axioms and_complement
#print axioms or_complement
#print axioms and_commutative
#print axioms or_commutative
#print axioms and_factorization
#print axioms or_factorization

end SL0007

namespace SL0007

abbrev Assignment := Nat → Bool

def evaluate (σ : Assignment) : BooleanExpr → Bool
  | .constant v => v
  | .literal x polarity =>
      if polarity then σ x else !(σ x)
  | .conjunction a b =>
      evaluate σ a && evaluate σ b
  | .disjunction a b =>
      evaluate σ a || evaluate σ b

inductive Operator where
  | and
  | or
  deriving DecidableEq

def applyOperator : Operator → Bool → Bool → Bool
  | .and => fun a b => a && b
  | .or => fun a b => a || b

def makeGate : Operator → BooleanExpr → BooleanExpr → BooleanExpr
  | .and => BooleanExpr.conjunction
  | .or => BooleanExpr.disjunction

def Equivalent (a b : BooleanExpr) : Prop :=
  ∀ σ : Assignment, evaluate σ a = evaluate σ b

theorem gate_semantics
    (op : Operator) (a b : BooleanExpr)
    (σ : Assignment) :
    evaluate σ (makeGate op a b) =
      applyOperator op (evaluate σ a) (evaluate σ b) := by
  cases op <;> rfl

theorem equivalent_refl (a : BooleanExpr) :
    Equivalent a a := by
  intro σ
  rfl

theorem equivalent_symm (a b : BooleanExpr)
    (h : Equivalent a b) :
    Equivalent b a := by
  intro σ
  exact (h σ).symm

theorem equivalent_trans (a b c : BooleanExpr)
    (hab : Equivalent a b)
    (hbc : Equivalent b c) :
    Equivalent a c := by
  intro σ
  exact (hab σ).trans (hbc σ)

theorem gate_congruence
    (op : Operator)
    (a b c d : BooleanExpr)
    (ha : Equivalent a c)
    (hb : Equivalent b d) :
    Equivalent (makeGate op a b) (makeGate op c d) := by
  intro σ
  rw [gate_semantics, gate_semantics, ha σ, hb σ]

#print axioms gate_semantics
#print axioms equivalent_refl
#print axioms equivalent_symm
#print axioms equivalent_trans
#print axioms gate_congruence

end SL0007

namespace SL0007

abbrev Registry := Array BooleanExpr

def RegistryDenotes
    (registry : Registry)
    (i : Nat)
    (e : BooleanExpr) : Prop :=
  ∃ h : i < registry.size, registry[i]'h = e

theorem interning_semantics
    (registry : Registry)
    (i : Nat)
    (e : BooleanExpr)
    (h : RegistryDenotes registry i e) :
    ∃ hi : i < registry.size,
      Equivalent (registry[i]'hi) e := by
  obtain ⟨hi, he⟩ := h
  exact ⟨hi, fun σ => congrArg (evaluate σ) he⟩

theorem registry_append_preserves
    (registry : Registry)
    (node e : BooleanExpr)
    (i : Nat)
    (h : RegistryDenotes registry i e) :
    RegistryDenotes (registry.push node) i e := by
  obtain ⟨hi, he⟩ := h
  have hj : i < (registry.push node).size := by
    simp only [Array.size_push]
    omega
  exact ⟨hj, by simpa [Array.getElem_push, hi] using he⟩

theorem registry_append_denotes
    (registry : Registry)
    (e : BooleanExpr) :
    RegistryDenotes (registry.push e) registry.size e := by
  have h : registry.size < (registry.push e).size := by
    simp
  exact ⟨h, by simp [Array.getElem_push]⟩

#print axioms interning_semantics
#print axioms registry_append_preserves
#print axioms registry_append_denotes

end SL0007

namespace SL0007

inductive LocalRewrite :
    Operator → BooleanExpr → BooleanExpr → BooleanExpr → Prop where
  | andFalse (a : BooleanExpr) :
      LocalRewrite .and a (.constant false) (.constant false)
  | andTrue (a : BooleanExpr) :
      LocalRewrite .and a (.constant true) a
  | orTrue (a : BooleanExpr) :
      LocalRewrite .or a (.constant true) (.constant true)
  | orFalse (a : BooleanExpr) :
      LocalRewrite .or a (.constant false) a
  | idempotent (op : Operator) (a : BooleanExpr) :
      LocalRewrite op a a a
  | andAbsorption (a b : BooleanExpr) :
      LocalRewrite .and a (.disjunction a b) a
  | orAbsorption (a b : BooleanExpr) :
      LocalRewrite .or a (.conjunction a b) a
  | andComplement (x : Nat) :
      LocalRewrite .and (.literal x true)
        (.literal x false) (.constant false)
  | orComplement (x : Nat) :
      LocalRewrite .or (.literal x true)
        (.literal x false) (.constant true)
  | fallback (op : Operator) (a b : BooleanExpr) :
      LocalRewrite op a b (makeGate op a b)
  | swap (op : Operator) (a b r : BooleanExpr)
      (h : LocalRewrite op a b r) :
      LocalRewrite op b a r

theorem local_rewrite_correct
    {op : Operator} {a b r : BooleanExpr}
    (h : LocalRewrite op a b r) :
    Equivalent r (makeGate op a b) := by
  intro σ
  induction h with
  | andFalse a =>
      exact (and_false (evaluate σ a)).symm
  | andTrue a =>
      exact (and_true (evaluate σ a)).symm
  | orTrue a =>
      exact (or_true (evaluate σ a)).symm
  | orFalse a =>
      exact (or_false (evaluate σ a)).symm
  | idempotent op a =>
      cases op
      · exact (and_idempotent (evaluate σ a)).symm
      · exact (or_idempotent (evaluate σ a)).symm
  | andAbsorption a b =>
      exact (and_absorption
        (evaluate σ a) (evaluate σ b)).symm
  | orAbsorption a b =>
      exact (or_absorption
        (evaluate σ a) (evaluate σ b)).symm
  | andComplement x =>
      exact (and_complement (σ x)).symm
  | orComplement x =>
      exact (or_complement (σ x)).symm
  | fallback op a b =>
      rfl
  | swap op a b r h ih =>
      rw [ih]
      cases op
      · exact and_commutative (evaluate σ a) (evaluate σ b)
      · exact or_commutative (evaluate σ a) (evaluate σ b)

#print axioms local_rewrite_correct

end SL0007

namespace SL0007

inductive GateEvaluation :
    Operator → BooleanExpr → BooleanExpr → BooleanExpr → Prop where
  | localRule (op : Operator) (a b r : BooleanExpr)
      (h : LocalRewrite op a b r) :
      GateEvaluation op a b r
  | andFactor (c u v r s : BooleanExpr)
      (inner : GateEvaluation .and u v r)
      (outer : GateEvaluation .or c r s) :
      GateEvaluation .and
        (.disjunction c u) (.disjunction c v) s
  | orFactor (c u v r s : BooleanExpr)
      (inner : GateEvaluation .or u v r)
      (outer : GateEvaluation .and c r s) :
      GateEvaluation .or
        (.conjunction c u) (.conjunction c v) s

theorem recursive_rewrite_correct
    {op : Operator} {a b r : BooleanExpr}
    (h : GateEvaluation op a b r) :
    Equivalent r (makeGate op a b) := by
  intro σ
  induction h with
  | localRule op a b r h =>
      exact local_rewrite_correct h σ
  | andFactor c u v r s inner outer ih₁ ih₂ =>
      change evaluate σ r =
        (evaluate σ u && evaluate σ v) at ih₁
      change evaluate σ s =
        (evaluate σ c || evaluate σ r) at ih₂
      change evaluate σ s =
        ((evaluate σ c || evaluate σ u) &&
         (evaluate σ c || evaluate σ v))
      rw [ih₂, ih₁]
      exact (and_factorization
        (evaluate σ c) (evaluate σ u) (evaluate σ v)).symm
  | orFactor c u v r s inner outer ih₁ ih₂ =>
      change evaluate σ r =
        (evaluate σ u || evaluate σ v) at ih₁
      change evaluate σ s =
        (evaluate σ c && evaluate σ r) at ih₂
      change evaluate σ s =
        ((evaluate σ c && evaluate σ u) ||
         (evaluate σ c && evaluate σ v))
      rw [ih₂, ih₁]
      exact (or_factorization
        (evaluate σ c) (evaluate σ u) (evaluate σ v)).symm

#print axioms recursive_rewrite_correct

end SL0007

namespace SL0007

structure CacheEntry where
  op : Operator
  left : Nat
  right : Nat
  result : Nat

def ValidCacheEntry
    (registry : Registry)
    (entry : CacheEntry) : Prop :=
  ∃ a b r : BooleanExpr,
    RegistryDenotes registry entry.left a ∧
    RegistryDenotes registry entry.right b ∧
    RegistryDenotes registry entry.result r ∧
    Equivalent r (makeGate entry.op a b)

def ValidCache
    (registry : Registry)
    (cache : List CacheEntry) : Prop :=
  ∀ entry ∈ cache, ValidCacheEntry registry entry

theorem empty_cache_valid (registry : Registry) :
    ValidCache registry [] := by
  intro entry h
  simp at h

theorem cache_insert_valid
    (registry : Registry)
    (cache : List CacheEntry)
    (entry : CacheEntry)
    (hc : ValidCache registry cache)
    (he : ValidCacheEntry registry entry) :
    ValidCache registry (entry :: cache) := by
  intro e h
  rcases List.mem_cons.mp h with h | h
  · subst e
    exact he
  · exact hc e h

theorem cache_entry_from_evaluation
    (registry : Registry)
    (entry : CacheEntry)
    (a b r : BooleanExpr)
    (ha : RegistryDenotes registry entry.left a)
    (hb : RegistryDenotes registry entry.right b)
    (hr : RegistryDenotes registry entry.result r)
    (he : GateEvaluation entry.op a b r) :
    ValidCacheEntry registry entry := by
  exact ⟨a, b, r, ha, hb, hr,
    recursive_rewrite_correct he⟩

theorem cache_lookup_correct
    (registry : Registry)
    (cache : List CacheEntry)
    (entry : CacheEntry)
    (hc : ValidCache registry cache)
    (hm : entry ∈ cache) :
    ValidCacheEntry registry entry := by
  exact hc entry hm

theorem cache_append_preserves
    (registry : Registry)
    (cache : List CacheEntry)
    (node : BooleanExpr)
    (hc : ValidCache registry cache) :
    ValidCache (registry.push node) cache := by
  intro entry hm
  obtain ⟨a, b, r, ha, hb, hr, he⟩ := hc entry hm
  exact ⟨a, b, r,
    registry_append_preserves registry node a entry.left ha,
    registry_append_preserves registry node b entry.right hb,
    registry_append_preserves registry node r entry.result hr,
    he⟩

theorem cache_reset_valid
    (newRegistry : Registry) :
    ValidCache newRegistry [] := by
  exact empty_cache_valid newRegistry

#print axioms empty_cache_valid
#print axioms cache_insert_valid
#print axioms cache_entry_from_evaluation
#print axioms cache_lookup_correct
#print axioms cache_append_preserves
#print axioms cache_reset_valid

end SL0007

namespace SL0007

inductive RegisteredGateEvaluation
    (registry : Registry)
    (cache : List CacheEntry) :
    Operator → Nat → Nat → Nat → Prop where
  | computed (op : Operator) (i j k : Nat)
      (a b r : BooleanExpr)
      (ha : RegistryDenotes registry i a)
      (hb : RegistryDenotes registry j b)
      (hr : RegistryDenotes registry k r)
      (he : GateEvaluation op a b r) :
      RegisteredGateEvaluation registry cache op i j k
  | cached (entry : CacheEntry)
      (hm : entry ∈ cache) :
      RegisteredGateEvaluation registry cache
        entry.op entry.left entry.right entry.result

theorem registered_gate_correct
    (registry : Registry)
    (cache : List CacheEntry)
    (hc : ValidCache registry cache)
    {op : Operator} {i j k : Nat}
    (h : RegisteredGateEvaluation registry cache op i j k) :
    ValidCacheEntry registry
      { op := op, left := i, right := j, result := k } := by
  cases h with
  | computed op i j k a b r ha hb hr he =>
      exact ⟨a, b, r, ha, hb, hr,
        recursive_rewrite_correct he⟩
  | cached entry hm =>
      cases entry
      exact hc _ hm

theorem SL0007
    (registry : Registry)
    (cache : List CacheEntry)
    (hc : ValidCache registry cache)
    {op : Operator} {i j k : Nat}
    (h : RegisteredGateEvaluation registry cache op i j k) :
    ∃ (hi : i < registry.size)
      (hj : j < registry.size)
      (hk : k < registry.size),
      ∀ σ : Assignment,
        evaluate σ (registry[k]'hk) =
          applyOperator op
            (evaluate σ (registry[i]'hi))
            (evaluate σ (registry[j]'hj)) := by
  obtain ⟨a, b, r, ha, hb, hr, he⟩ :=
    registered_gate_correct registry cache hc h
  obtain ⟨hi, hai⟩ := ha
  obtain ⟨hj, hbj⟩ := hb
  obtain ⟨hk, hrk⟩ := hr
  refine ⟨hi, hj, hk, ?_⟩
  intro σ
  rw [hai, hbj, hrk]
  exact (he σ).trans (gate_semantics op a b σ)

#print axioms registered_gate_correct
#print axioms SL0007

end SL0007
