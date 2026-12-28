import DAG

def registrySize : Nat → Nat
  | 0 => 4
  | k + 1 => registrySize k + 2

def unfoldedGrowth : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + 2 * unfoldedGrowth k

theorem registrySize_closed (k : Nat) :
    registrySize k = 2 * k + 4 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [registrySize, ih]
      omega

theorem unfoldedGrowth_shifted (k : Nat) :
    unfoldedGrowth k + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [unfoldedGrowth, Nat.pow_succ]
      omega

theorem unfoldedGrowth_closed (k : Nat) :
    unfoldedGrowth k = 2 ^ (k + 1) - 1 := by
  have h := unfoldedGrowth_shifted k
  omega

#print axioms registrySize_closed
#print axioms unfoldedGrowth_shifted
#print axioms unfoldedGrowth_closed

def separationDAG : Nat → BooleanDAG
  | 0 => #[
      .constant false,
      .constant true,
      .literal 0 true,
      .literal 1 true
    ]
  | k + 1 =>
      let d := separationDAG k
      let a := 2 * k + 2
      let b := 2 * k + 3
      (d.push (.conjunction a b)).push
        (.disjunction a b)

def separationRootA (k : Nat) : Nat := 2 * k + 2

def separationRootB (k : Nat) : Nat := 2 * k + 3

theorem separationDAG_size (k : Nat) :
    (separationDAG k).size = registrySize k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [separationDAG, registrySize, ih]

theorem separationDAG_size_closed (k : Nat) :
    (separationDAG k).size = 2 * k + 4 := by
  rw [separationDAG_size, registrySize_closed]

theorem separation_roots_in_bounds (k : Nat) :
    separationRootA k < (separationDAG k).size ∧
    separationRootB k < (separationDAG k).size := by
  rw [separationDAG_size_closed]
  unfold separationRootA separationRootB
  omega

#print axioms separationDAG_size
#print axioms separationDAG_size_closed
#print axioms separation_roots_in_bounds

theorem separation_push_valid
    (d : BooleanDAG)
    (hv : ValidDAG d)
    (node : DAGNode)
    (hn : ∀ c ∈ node.children, c < d.size) :
    ValidDAG (d.push node) := by
  intro i hi c hc
  by_cases h : i < d.size
  · have he : (d.push node)[i]'hi = d[i]'h := by
      simp [Array.getElem_push, h]
    rw [he] at hc
    exact hv i h c hc
  · have he : i = d.size := by
      simp only [Array.size_push] at hi
      omega
    subst i
    have hg : (d.push node)[d.size]'hi = node := by
      simp [Array.getElem_push]
    rw [hg] at hc
    exact hn c hc

theorem separationDAG_valid (k : Nat) :
    ValidDAG (separationDAG k) := by
  induction k with
  | zero =>
      intro i hi c hc
      change i < 4 at hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
        omega
      rcases h with h | h | h | h <;>
        subst i <;>
        simp [separationDAG, DAGNode.children] at hc
  | succ k ih =>
      have hs := separationDAG_size_closed k
      unfold separationDAG
      apply separation_push_valid
      · apply separation_push_valid
        · exact ih
        · intro c hc
          simp [DAGNode.children] at hc
          rcases hc with h | h <;> omega
      · intro c hc
        simp [DAGNode.children] at hc
        simp only [Array.size_push]
        rcases hc with h | h <;> omega

#print axioms separation_push_valid
#print axioms separationDAG_valid

theorem separation_rootA_node (k : Nat) :
    (separationDAG (k + 1))[separationRootA (k + 1)]'(
      separation_roots_in_bounds (k + 1)).1 =
    DAGNode.conjunction (separationRootA k)
      (separationRootB k) := by
  have hs := separationDAG_size_closed k
  have h₁ : 2 * (k + 1) < 2 * k + 3 := by omega
  have h₂ : ¬ (2 * (k + 1) < 2 * k + 2) := by omega
  simp [separationDAG, separationRootA,
    separationRootB, Array.getElem_push, hs, h₁, h₂]

theorem separation_rootB_node (k : Nat) :
    (separationDAG (k + 1))[separationRootB (k + 1)]'(
      separation_roots_in_bounds (k + 1)).2 =
    DAGNode.disjunction (separationRootA k)
      (separationRootB k) := by
  have hs := separationDAG_size_closed k
  simp [separationDAG, separationRootA,
    separationRootB, Array.getElem_push, hs] <;> split <;> omega

#print axioms separation_rootA_node
#print axioms separation_rootB_node

inductive DAGUnfoldedSize (d : BooleanDAG) :
    Nat → Nat → Prop where
  | constant (i : Nat) (v : Bool)
      (hi : i < d.size)
      (hn : d[i]'hi = DAGNode.constant v) :
      DAGUnfoldedSize d i 1
  | literal (i x : Nat) (v : Bool)
      (hi : i < d.size)
      (hn : d[i]'hi = DAGNode.literal x v) :
      DAGUnfoldedSize d i 1
  | conjunction (i a b wa wb : Nat)
      (hi : i < d.size)
      (hn : d[i]'hi = DAGNode.conjunction a b)
      (ha : DAGUnfoldedSize d a wa)
      (hb : DAGUnfoldedSize d b wb) :
      DAGUnfoldedSize d i (1 + wa + wb)
  | disjunction (i a b wa wb : Nat)
      (hi : i < d.size)
      (hn : d[i]'hi = DAGNode.disjunction a b)
      (ha : DAGUnfoldedSize d a wa)
      (hb : DAGUnfoldedSize d b wb) :
      DAGUnfoldedSize d i (1 + wa + wb)

theorem dag_unfolded_size_positive
    (d : BooleanDAG)
    {i w : Nat}
    (h : DAGUnfoldedSize d i w) :
    1 ≤ w := by
  cases h <;> omega

#print axioms dag_unfolded_size_positive

theorem separation_push_preserves_node
    (d : BooleanDAG) (node : DAGNode)
    (i : Nat) (hi : i < d.size) :
    ∃ hj : i < (d.push node).size,
      (d.push node)[i]'hj = d[i]'hi := by
  have hj : i < (d.push node).size := by
    simp only [Array.size_push]
    omega
  exact ⟨hj, by simp [Array.getElem_push, hi]⟩

theorem dag_unfolded_size_push
    (d : BooleanDAG) (node : DAGNode)
    {i w : Nat}
    (h : DAGUnfoldedSize d i w) :
    DAGUnfoldedSize (d.push node) i w := by
  induction h with
  | constant i v hi hn =>
      obtain ⟨hj, he⟩ :=
        separation_push_preserves_node d node i hi
      exact DAGUnfoldedSize.constant i v hj (he.trans hn)
  | literal i x v hi hn =>
      obtain ⟨hj, he⟩ :=
        separation_push_preserves_node d node i hi
      exact DAGUnfoldedSize.literal i x v hj (he.trans hn)
  | conjunction i a b wa wb hi hn ha hb ih₁ ih₂ =>
      obtain ⟨hj, he⟩ :=
        separation_push_preserves_node d node i hi
      exact DAGUnfoldedSize.conjunction
        i a b wa wb hj (he.trans hn) ih₁ ih₂
  | disjunction i a b wa wb hi hn ha hb ih₁ ih₂ =>
      obtain ⟨hj, he⟩ :=
        separation_push_preserves_node d node i hi
      exact DAGUnfoldedSize.disjunction
        i a b wa wb hj (he.trans hn) ih₁ ih₂

#print axioms separation_push_preserves_node
#print axioms dag_unfolded_size_push

theorem separation_unfolded_growth (k : Nat) :
    DAGUnfoldedSize (separationDAG k)
      (separationRootA k) (unfoldedGrowth k) ∧
    DAGUnfoldedSize (separationDAG k)
      (separationRootB k) (unfoldedGrowth k) := by
  induction k with
  | zero =>
      constructor
      · exact DAGUnfoldedSize.literal 2 0 true
          (by decide) rfl
      · exact DAGUnfoldedSize.literal 3 1 true
          (by decide) rfl
  | succ k ih =>
      let a := DAGNode.conjunction
        (separationRootA k) (separationRootB k)
      let b := DAGNode.disjunction
        (separationRootA k) (separationRootB k)
      have ha := dag_unfolded_size_push
        ((separationDAG k).push a) b
        (dag_unfolded_size_push (separationDAG k) a ih.1)
      have hb := dag_unfolded_size_push
        ((separationDAG k).push a) b
        (dag_unfolded_size_push (separationDAG k) a ih.2)
      have he : unfoldedGrowth (k + 1) =
          1 + unfoldedGrowth k + unfoldedGrowth k := by
        simp only [unfoldedGrowth]
        omega
      rw [he]
      constructor
      · exact DAGUnfoldedSize.conjunction
          (separationRootA (k + 1))
          (separationRootA k) (separationRootB k)
          (unfoldedGrowth k) (unfoldedGrowth k)
          (separation_roots_in_bounds (k + 1)).1
          (separation_rootA_node k) ha hb
      · exact DAGUnfoldedSize.disjunction
          (separationRootB (k + 1))
          (separationRootA k) (separationRootB k)
          (unfoldedGrowth k) (unfoldedGrowth k)
          (separation_roots_in_bounds (k + 1)).2
          (separation_rootB_node k) ha hb

#print axioms separation_unfolded_growth

theorem dag_unfolded_size_unique
    (d : BooleanDAG)
    {i w₁ w₂ : Nat}
    (h₁ : DAGUnfoldedSize d i w₁)
    (h₂ : DAGUnfoldedSize d i w₂) :
    w₁ = w₂ := by
  induction h₁ generalizing w₂ <;>
    cases h₂ <;>
    simp_all <;>
    congr 1 <;>
    first | solve_by_elim | omega

#print axioms dag_unfolded_size_unique

theorem SL0006 (k : Nat) :
    ValidDAG (separationDAG k) ∧
    (separationDAG k).size = 2 * k + 4 ∧
    DAGUnfoldedSize (separationDAG k)
      (separationRootA k) (2 ^ (k + 1) - 1) ∧
    DAGUnfoldedSize (separationDAG k)
      (separationRootB k) (2 ^ (k + 1) - 1) ∧
    (∀ w, DAGUnfoldedSize (separationDAG k)
      (separationRootA k) w → w = 2 ^ (k + 1) - 1) ∧
    (∀ w, DAGUnfoldedSize (separationDAG k)
      (separationRootB k) w → w = 2 ^ (k + 1) - 1) := by
  obtain ⟨ha, hb⟩ := separation_unfolded_growth k
  rw [unfoldedGrowth_closed k] at ha hb
  exact ⟨separationDAG_valid k,
    separationDAG_size_closed k,
    ha, hb,
    fun w hw => dag_unfolded_size_unique _ hw ha,
    fun w hw => dag_unfolded_size_unique _ hw hb⟩

#print axioms SL0006
