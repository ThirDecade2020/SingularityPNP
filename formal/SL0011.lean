import DAG

namespace SL0011

abbrev RestrictionKey := Nat × Bool

def restrictionKeys (nodes : List Nat) : List RestrictionKey :=
  (nodes.map fun i => (i, false)) ++
  (nodes.map fun i => (i, true))

theorem restrictionKeys_length (nodes : List Nat) :
    (restrictionKeys nodes).length = 2 * nodes.length := by
  simp only [restrictionKeys, List.length_append, List.length_map]
  omega

theorem restrictionKeys_membership
    (nodes : List Nat) (i : Nat) (b : Bool)
    (h : i ∈ nodes) :
    (i, b) ∈ restrictionKeys nodes := by
  unfold restrictionKeys
  apply List.mem_append.mpr
  cases b
  · exact Or.inl (List.mem_map.mpr ⟨i, h, rfl⟩)
  · exact Or.inr (List.mem_map.mpr ⟨i, h, rfl⟩)

theorem memoized_restriction_bound
    (nodes : List Nat)
    (computations : List RestrictionKey)
    (unique : computations.Nodup)
    (reachable : ∀ p ∈ computations, p.1 ∈ nodes) :
    computations.length ≤ 2 * nodes.length := by
  have hs : computations ⊆ restrictionKeys nodes := by
    intro p hp
    exact restrictionKeys_membership nodes p.1 p.2
      (reachable p hp)
  calc
    computations.length ≤ (restrictionKeys nodes).length :=
      List.Nodup.length_le_of_subset unique hs
    _ = 2 * nodes.length := restrictionKeys_length nodes

inductive StepBounds : List Nat → List Nat → Prop where
  | nil : StepBounds [] []
  | cons {s r : Nat} {ss rs : List Nat} :
      r ≤ 2 * s →
      StepBounds ss rs →
      StepBounds (s :: ss) (r :: rs)

theorem cumulative_restriction_bound
    (sizes work : List Nat)
    (h : StepBounds sizes work) :
    work.sum ≤ 2 * sizes.sum := by
  induction h with
  | nil => simp
  | cons hstep hrest ih =>
      simp only [List.sum_cons]
      omega

theorem cumulative_size_bound
    (sizes : List Nat) (Smax : Nat)
    (h : ∀ s ∈ sizes, s ≤ Smax) :
    sizes.sum ≤ sizes.length * Smax := by
  induction sizes with
  | nil => simp
  | cons s rest ih =>
      have hs : s ≤ Smax := h s (by simp)
      have hr : ∀ t ∈ rest, t ≤ Smax := by
        intro t ht
        exact h t (List.mem_cons.mpr (Or.inr ht))
      have hb := ih hr
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

theorem total_memoized_restriction_bound
    (sizes work : List Nat) (Smax : Nat)
    (hstep : StepBounds sizes work)
    (hmax : ∀ s ∈ sizes, s ≤ Smax) :
    work.sum ≤ 2 * sizes.length * Smax := by
  calc
    work.sum ≤ 2 * sizes.sum :=
      cumulative_restriction_bound sizes work hstep
    _ ≤ 2 * (sizes.length * Smax) :=
      Nat.mul_le_mul_left 2
        (cumulative_size_bound sizes Smax hmax)
    _ = 2 * sizes.length * Smax := by
      rw [Nat.mul_assoc]

theorem reachable_memoized_bound
    (d : BooleanDAG)
    (hv : ValidDAG d)
    (r : Nat)
    [DecidablePred (Reachable d r)]
    (computations : List RestrictionKey)
    (hu : computations.Nodup)
    (hr : ∀ p ∈ computations, Reachable d r p.1) :
    computations.length ≤ 2 * reachableCount d r := by
  unfold reachableCount
  apply memoized_restriction_bound _ computations hu
  intro p hp
  exact (mem_reachableNodes d hv r p.1).mpr (hr p hp)

def recordComputation
    (cache : List RestrictionKey)
    (key : RestrictionKey) : List RestrictionKey :=
  if key ∈ cache then cache else key :: cache

theorem record_preserves_uniqueness
    (cache : List RestrictionKey)
    (key : RestrictionKey)
    (h : cache.Nodup) :
    (recordComputation cache key).Nodup := by
  unfold recordComputation
  split
  · exact h
  · rename_i absent
    exact List.nodup_cons.mpr ⟨absent, h⟩

theorem cache_hit_preserves_count
    (cache : List RestrictionKey)
    (key : RestrictionKey)
    (h : key ∈ cache) :
    (recordComputation cache key).length = cache.length := by
  simp [recordComputation, h]

theorem cache_miss_increments_count
    (cache : List RestrictionKey)
    (key : RestrictionKey)
    (h : key ∉ cache) :
    (recordComputation cache key).length = cache.length + 1 := by
  simp [recordComputation, h]

def processRequests
    (cache requests : List RestrictionKey) :
    List RestrictionKey :=
  match requests with
  | [] => cache
  | key :: rest =>
      processRequests (recordComputation cache key) rest

theorem process_preserves_uniqueness
    (requests cache : List RestrictionKey)
    (h : cache.Nodup) :
    (processRequests cache requests).Nodup := by
  induction requests generalizing cache with
  | nil => exact h
  | cons key rest ih =>
      apply ih
      exact record_preserves_uniqueness cache key h

theorem empty_cache_unique
    (requests : List RestrictionKey) :
    (processRequests [] requests).Nodup := by
  exact process_preserves_uniqueness requests [] (by simp)

theorem process_preserves_membership
    (requests cache : List RestrictionKey)
    (P : RestrictionKey → Prop)
    (hc : ∀ k ∈ cache, P k)
    (hr : ∀ k ∈ requests, P k) :
    ∀ k ∈ processRequests cache requests, P k := by
  induction requests generalizing cache with
  | nil => exact hc
  | cons key rest ih =>
      apply ih
      · intro k hk
        unfold recordComputation at hk
        split at hk
        · exact hc k hk
        · rcases List.mem_cons.mp hk with e | hm
          · subst k
            exact hr key (by simp)
          · exact hc k hm
      · intro k hk
        exact hr k (List.mem_cons.mpr (Or.inr hk))

inductive RestrictionVisit (d : BooleanDAG) (r : Nat) :
    Nat → Prop where
  | start (h : r < d.size) :
      RestrictionVisit d r r
  | descend {i c : Nat}
      (visit : RestrictionVisit d r i)
      (hi : i < d.size)
      (hc : c ∈ (d[i]'hi).children) :
      RestrictionVisit d r c

theorem restriction_visit_reachable
    (d : BooleanDAG) (r i : Nat)
    (h : RestrictionVisit d r i) :
    Reachable d r i := by
  induction h with
  | start hr => exact Reachable.root r hr
  | descend visit hi hc ih =>
      exact Reachable.child ih hi hc

theorem restriction_visit_in_bounds
    (d : BooleanDAG)
    (hv : ValidDAG d)
    (r i : Nat)
    (h : RestrictionVisit d r i) :
    i < d.size := by
  exact reachable_in_bounds d hv
    (restriction_visit_reachable d r i h)

theorem verified_cache_bound
    (d : BooleanDAG)
    (hv : ValidDAG d)
    (r : Nat)
    [DecidablePred (Reachable d r)]
    (requests : List RestrictionKey)
    (hr : ∀ p ∈ requests, RestrictionVisit d r p.1) :
    (processRequests [] requests).length ≤
      2 * reachableCount d r := by
  apply reachable_memoized_bound d hv r
  · exact empty_cache_unique requests
  · intro p hp
    have hm := process_preserves_membership requests []
      (fun k => RestrictionVisit d r k.1) (by simp) hr
    exact restriction_visit_reachable d r p.1 (hm p hp)

end SL0011

#print axioms SL0011.restrictionKeys_length

#print axioms SL0011.restrictionKeys_membership

#print axioms SL0011.memoized_restriction_bound

#print axioms SL0011.cumulative_restriction_bound

#print axioms SL0011.cumulative_size_bound

#print axioms SL0011.total_memoized_restriction_bound

#print axioms SL0011.reachable_memoized_bound

#print axioms SL0011.record_preserves_uniqueness

#print axioms SL0011.cache_hit_preserves_count

#print axioms SL0011.cache_miss_increments_count

#print axioms SL0011.process_preserves_uniqueness

#print axioms SL0011.empty_cache_unique

#print axioms SL0011.process_preserves_membership

#print axioms SL0011.restriction_visit_reachable

#print axioms SL0011.restriction_visit_in_bounds

#print axioms SL0011.verified_cache_bound
