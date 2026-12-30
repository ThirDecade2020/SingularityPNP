import Std

namespace SL0015

def flip (b v : Bool) : Bool :=
  if b then !v else v

theorem flip_involutive (b v : Bool) :
    flip b (flip b v) = v := by
  cases b <;> cases v <;> rfl

theorem map_flip_involutive
    (b : Bool) (xs : List Bool) :
    (xs.map (flip b)).map (flip b) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [flip_involutive, ih]

def signature (b : Bool) (xs : List Bool) : List Bool :=
  b :: xs.map (flip b)

theorem signature_injective
    (b c : Bool) (xs ys : List Bool)
    (h : signature b xs = signature c ys) :
    b = c ∧ xs = ys := by
  unfold signature at h
  injection h with hb ht
  subst c
  constructor
  · rfl
  · have hh := congrArg (List.map (flip b)) ht
    exact (map_flip_involutive b xs).symm.trans
      (hh.trans (map_flip_involutive b ys))

theorem opposite_signatures_distinct
    (xs ys : List Bool) :
    signature false xs ≠ signature true ys := by
  intro h
  have hb := (signature_injective false true xs ys h).1
  cases hb

def decisionNodes : Nat → Nat
  | 0 => 0
  | k+1 => 3 + 2 * decisionNodes k

theorem decision_node_count (k : Nat) :
    decisionNodes k + 3 = 3 * 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [decisionNodes, Nat.pow_succ]
      omega

def completeEdges : Nat → Nat
  | 0 => 0
  | n+1 => completeEdges n + n

theorem complete_edge_count (n : Nat) :
    2 * completeEdges n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [completeEdges, Nat.mul_succ, Nat.succ_mul]
      omega

theorem complete_edges_monotone
    (n k : Nat) (h : k ≤ n) :
    completeEdges k ≤ completeEdges n := by
  induction n generalizing k with
  | zero =>
      have he : k = 0 := by omega
      subst k
      exact Nat.le_refl _
  | succ n ih =>
      by_cases he : k = n+1
      · subst k
        exact Nat.le_refl _
      · have hk : k ≤ n := by omega
        exact Nat.le_trans (ih k hk) (by simp [completeEdges])

def countedNodes (n k : Nat) : Nat :=
  2*(n-k+completeEdges n) +
  4*(completeEdges n-completeEdges k) +
  decisionNodes k +
  (if k+1<n then 1 else 0)

theorem stage_count
    (n k : Nat) (h : k<n) :
    countedNodes n k + 2*(k*k) + n + 2 +
      (if k+1=n then 1 else 0) =
    3*(n*n) + 3*2^k := by
  have hn := complete_edge_count n
  have hk := complete_edge_count k
  have hd := decision_node_count k
  have hm := complete_edges_monotone n k (by omega)
  by_cases ht : k+1<n
  · have he : k+1≠n := by omega
    simp only [countedNodes, ht, he, ite_true, ite_false]
    omega
  · have he : k+1=n := by omega
    simp only [countedNodes, he, Nat.lt_irrefl, ite_false, ite_true]
    omega

theorem decision_lower_bound (n k : Nat) :
    decisionNodes k ≤ countedNodes n k := by
  unfold countedNodes
  omega

#print axioms flip_involutive
#print axioms map_flip_involutive
#print axioms signature_injective
#print axioms opposite_signatures_distinct
#print axioms decision_node_count
#print axioms complete_edge_count
#print axioms complete_edges_monotone
#print axioms stage_count
#print axioms decision_lower_bound


theorem flip_cancellation (a b c : Bool) :
    flip (flip a b) (flip a c) = flip b c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem clique_projection_equivalent
    (n : Nat) (edge : Nat → Nat → Bool) :
    (∃ h : Nat → Bool,
      ∀ i j : Nat, i < j → j < n →
        edge i j = flip (h i) (h j)) ↔
    (∀ i j : Nat, 0 < i → i < j → j < n →
      edge i j = flip (edge 0 i) (edge 0 j)) := by
  constructor
  · intro hex i j hi hij hj
    obtain ⟨h, hh⟩ := hex
    rw [hh i j hij hj,
        hh 0 i hi (by omega),
        hh 0 j (by omega) hj,
        flip_cancellation]
  · intro ht
    refine ⟨fun i => if i = 0 then false else edge 0 i, ?_⟩
    intro i j hij hj
    by_cases hi : i = 0
    · subst i
      have hj0 : j ≠ 0 := by omega
      simp [flip, hj0]
    · have hj0 : j ≠ 0 := by omega
      simp only [hi, hj0, ite_false]
      exact ht i j (by omega) hij hj

#print axioms flip_cancellation
#print axioms clique_projection_equivalent

end SL0015

