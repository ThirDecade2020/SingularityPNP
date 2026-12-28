import SL0007

namespace SL0010

open SL0007

inductive CompactionEvaluation :
    BooleanExpr → BooleanExpr → Prop where
  | constant (v : Bool) :
      CompactionEvaluation (.constant v) (.constant v)
  | literal (x : Nat) (p : Bool) :
      CompactionEvaluation (.literal x p) (.literal x p)
  | conjunction (a b ra rb r : BooleanExpr)
      (ha : CompactionEvaluation a ra)
      (hb : CompactionEvaluation b rb)
      (hg : GateEvaluation .and ra rb r) :
      CompactionEvaluation (.conjunction a b) r
  | disjunction (a b ra rb r : BooleanExpr)
      (ha : CompactionEvaluation a ra)
      (hb : CompactionEvaluation b rb)
      (hg : GateEvaluation .or ra rb r) :
      CompactionEvaluation (.disjunction a b) r

theorem compaction_constant_correct
    (v : Bool) :
    Equivalent (.constant v) (.constant v) := by
  intro σ
  rfl

theorem compaction_literal_correct
    (x : Nat) (p : Bool) :
    Equivalent (.literal x p) (.literal x p) := by
  intro σ
  rfl

theorem compaction_evaluation_correct
    {e r : BooleanExpr}
    (h : CompactionEvaluation e r) :
    Equivalent r e := by
  intro σ
  induction h with
  | constant v =>
      rfl
  | literal x p =>
      rfl
  | conjunction a b ra rb r ha hb hg ih₁ ih₂ =>
      have hs := recursive_rewrite_correct hg σ
      change evaluate σ r =
        (evaluate σ ra && evaluate σ rb) at hs
      change evaluate σ r =
        (evaluate σ a && evaluate σ b)
      rw [hs, ih₁, ih₂]
  | disjunction a b ra rb r ha hb hg ih₁ ih₂ =>
      have hs := recursive_rewrite_correct hg σ
      change evaluate σ r =
        (evaluate σ ra || evaluate σ rb) at hs
      change evaluate σ r =
        (evaluate σ a || evaluate σ b)
      rw [hs, ih₁, ih₂]

#print axioms compaction_constant_correct
#print axioms compaction_literal_correct
#print axioms compaction_evaluation_correct

end SL0010

namespace SL0010

open SL0007

def initialRegistry : Registry :=
  #[.constant false, .constant true]

def falseId : Nat := 0

def trueId : Nat := 1

theorem initial_registry_size :
    initialRegistry.size = 2 := by
  rfl

theorem constant_identifiers_distinct :
    falseId ≠ trueId := by
  decide

theorem false_identifier_correct :
    RegistryDenotes initialRegistry falseId
      (.constant false) := by
  exact ⟨by decide, rfl⟩

theorem true_identifier_correct :
    RegistryDenotes initialRegistry trueId
      (.constant true) := by
  exact ⟨by decide, rfl⟩

theorem reset_cache_valid :
    ValidCache initialRegistry [] := by
  exact empty_cache_valid initialRegistry

theorem constant_identifiers_preserved
    (registry : Registry)
    (node : BooleanExpr)
    (hf : RegistryDenotes registry falseId
      (.constant false))
    (ht : RegistryDenotes registry trueId
      (.constant true)) :
    RegistryDenotes (registry.push node) falseId
      (.constant false) ∧
    RegistryDenotes (registry.push node) trueId
      (.constant true) := by
  exact ⟨
    registry_append_preserves registry node _ falseId hf,
    registry_append_preserves registry node _ trueId ht
  ⟩

#print axioms initial_registry_size
#print axioms constant_identifiers_distinct
#print axioms false_identifier_correct
#print axioms true_identifier_correct
#print axioms reset_cache_valid
#print axioms constant_identifiers_preserved

end SL0010

namespace SL0010

open SL0007

structure CompactionEntry where
  source : Nat
  target : Nat

def ValidCompactionEntry
    (original rebuilt : Registry)
    (entry : CompactionEntry) : Prop :=
  ∃ e r : BooleanExpr,
    RegistryDenotes original entry.source e ∧
    RegistryDenotes rebuilt entry.target r ∧
    Equivalent r e

def ValidCompactionMap
    (original rebuilt : Registry)
    (entries : List CompactionEntry) : Prop :=
  ∀ entry ∈ entries,
    ValidCompactionEntry original rebuilt entry

theorem empty_compaction_map_valid
    (original rebuilt : Registry) :
    ValidCompactionMap original rebuilt [] := by
  intro entry h
  simp at h

theorem compaction_entry_from_evaluation
    (original rebuilt : Registry)
    (entry : CompactionEntry)
    (e r : BooleanExpr)
    (he : RegistryDenotes original entry.source e)
    (hr : RegistryDenotes rebuilt entry.target r)
    (hv : CompactionEvaluation e r) :
    ValidCompactionEntry original rebuilt entry := by
  exact ⟨e, r, he, hr,
    compaction_evaluation_correct hv⟩

theorem compaction_entry_semantics
    (original rebuilt : Registry)
    (entry : CompactionEntry)
    (h : ValidCompactionEntry original rebuilt entry) :
    ∃ (hi : entry.source < original.size)
      (hj : entry.target < rebuilt.size),
      ∀ σ : Assignment,
        evaluate σ (rebuilt[entry.target]'hj) =
          evaluate σ (original[entry.source]'hi) := by
  obtain ⟨e, r, he, hr, hv⟩ := h
  obtain ⟨hi, hei⟩ := he
  obtain ⟨hj, hrj⟩ := hr
  refine ⟨hi, hj, ?_⟩
  intro σ
  rw [hei, hrj]
  exact hv σ

#print axioms empty_compaction_map_valid
#print axioms compaction_entry_from_evaluation
#print axioms compaction_entry_semantics

end SL0010

namespace SL0010

open SL0007

theorem compaction_map_insert_valid
    (original rebuilt : Registry)
    (entries : List CompactionEntry)
    (entry : CompactionEntry)
    (hm : ValidCompactionMap original rebuilt entries)
    (he : ValidCompactionEntry original rebuilt entry) :
    ValidCompactionMap original rebuilt (entry :: entries) := by
  intro item h
  rcases List.mem_cons.mp h with h | h
  · subst item
    exact he
  · exact hm item h

theorem compaction_map_lookup_correct
    (original rebuilt : Registry)
    (entries : List CompactionEntry)
    (entry : CompactionEntry)
    (hm : ValidCompactionMap original rebuilt entries)
    (he : entry ∈ entries) :
    ValidCompactionEntry original rebuilt entry := by
  exact hm entry he

theorem compaction_map_append_preserves
    (original rebuilt : Registry)
    (entries : List CompactionEntry)
    (node : BooleanExpr)
    (hm : ValidCompactionMap original rebuilt entries) :
    ValidCompactionMap original (rebuilt.push node) entries := by
  intro entry h
  obtain ⟨e, r, he, hr, hv⟩ := hm entry h
  exact ⟨e, r, he,
    registry_append_preserves rebuilt node r entry.target hr,
    hv⟩

theorem compaction_memoized_semantics
    (original rebuilt : Registry)
    (entries : List CompactionEntry)
    (entry : CompactionEntry)
    (hm : ValidCompactionMap original rebuilt entries)
    (he : entry ∈ entries) :
    ∃ (hi : entry.source < original.size)
      (hj : entry.target < rebuilt.size),
      ∀ σ : Assignment,
        evaluate σ (rebuilt[entry.target]'hj) =
          evaluate σ (original[entry.source]'hi) := by
  exact compaction_entry_semantics original rebuilt entry
    (compaction_map_lookup_correct original rebuilt entries
      entry hm he)

theorem compaction_cache_append_preserves
    (rebuilt : Registry)
    (cache : List CacheEntry)
    (node : BooleanExpr)
    (hc : ValidCache rebuilt cache) :
    ValidCache (rebuilt.push node) cache := by
  exact cache_append_preserves rebuilt cache node hc

#print axioms compaction_map_insert_valid
#print axioms compaction_map_lookup_correct
#print axioms compaction_map_append_preserves
#print axioms compaction_memoized_semantics
#print axioms compaction_cache_append_preserves

end SL0010

namespace SL0010

open SL0007

def rebuildExpr : BooleanExpr → BooleanExpr
  | .constant v => .constant v
  | .literal x p => .literal x p
  | .conjunction a b =>
      .conjunction (rebuildExpr a) (rebuildExpr b)
  | .disjunction a b =>
      .disjunction (rebuildExpr a) (rebuildExpr b)

theorem rebuild_expression_evaluation
    (e : BooleanExpr) :
    CompactionEvaluation e (rebuildExpr e) := by
  induction e with
  | constant v =>
      exact CompactionEvaluation.constant v
  | literal x p =>
      exact CompactionEvaluation.literal x p
  | conjunction a b ih₁ ih₂ =>
      exact CompactionEvaluation.conjunction
        a b (rebuildExpr a) (rebuildExpr b)
        (.conjunction (rebuildExpr a) (rebuildExpr b))
        ih₁ ih₂
        (GateEvaluation.localRule .and _ _
          _ (LocalRewrite.fallback .and _ _))
  | disjunction a b ih₁ ih₂ =>
      exact CompactionEvaluation.disjunction
        a b (rebuildExpr a) (rebuildExpr b)
        (.disjunction (rebuildExpr a) (rebuildExpr b))
        ih₁ ih₂
        (GateEvaluation.localRule .or _ _
          _ (LocalRewrite.fallback .or _ _))

theorem rebuild_expression_correct
    (e : BooleanExpr) :
    Equivalent (rebuildExpr e) e := by
  exact compaction_evaluation_correct
    (rebuild_expression_evaluation e)

theorem compaction_evaluation_total
    (e : BooleanExpr) :
    ∃ r : BooleanExpr,
      CompactionEvaluation e r ∧ Equivalent r e := by
  exact ⟨rebuildExpr e,
    rebuild_expression_evaluation e,
    rebuild_expression_correct e⟩

#print axioms rebuildExpr
#print axioms rebuild_expression_evaluation
#print axioms rebuild_expression_correct
#print axioms compaction_evaluation_total

end SL0010

namespace SL0010

open SL0007

inductive RegisteredCompaction
    (original rebuilt : Registry) :
    Nat → Nat → Prop where
  | computed (i j : Nat) (e r : BooleanExpr)
      (he : RegistryDenotes original i e)
      (hr : RegistryDenotes rebuilt j r)
      (hv : CompactionEvaluation e r) :
      RegisteredCompaction original rebuilt i j
  | cached (entry : CompactionEntry)
      (entries : List CompactionEntry)
      (hm : ValidCompactionMap original rebuilt entries)
      (he : entry ∈ entries) :
      RegisteredCompaction original rebuilt
        entry.source entry.target

theorem registered_compaction_correct
    (original rebuilt : Registry)
    (i j : Nat)
    (h : RegisteredCompaction original rebuilt i j) :
    ValidCompactionEntry original rebuilt ⟨i, j⟩ := by
  cases h with
  | computed i j e r he hr hv =>
      exact ⟨e, r, he, hr,
        compaction_evaluation_correct hv⟩
  | cached entry entries hm he =>
      exact hm entry he

theorem SL0010
    (original rebuilt : Registry)
    (i j : Nat)
    (h : RegisteredCompaction original rebuilt i j) :
    ∃ (hi : i < original.size)
      (hj : j < rebuilt.size),
      ∀ σ : Assignment,
        evaluate σ (rebuilt[j]'hj) =
          evaluate σ (original[i]'hi) := by
  exact compaction_entry_semantics original rebuilt
    ⟨i, j⟩
    (registered_compaction_correct original rebuilt i j h)

#print axioms registered_compaction_correct
#print axioms SL0010

end SL0010
