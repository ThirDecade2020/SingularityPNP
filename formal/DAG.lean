inductive DAGNode where
  | constant : Bool → DAGNode
  | literal : Nat → Bool → DAGNode
  | conjunction : Nat → Nat → DAGNode
  | disjunction : Nat → Nat → DAGNode
  deriving DecidableEq, Repr

def DAGNode.children : DAGNode → List Nat
  | .constant _ => []
  | .literal _ _ => []
  | .conjunction a b => [a, b]
  | .disjunction a b => [a, b]

abbrev BooleanDAG := Array DAGNode

def ValidDAG (d : BooleanDAG) : Prop :=
  ∀ (i : Nat) (h : i < d.size),
    ∀ c ∈ (d[i]'h).children, c < i

inductive Reachable (d : BooleanDAG) : Nat → Nat → Prop where
  | root (r : Nat) (h : r < d.size) :
      Reachable d r r
  | child {r i c : Nat}
      (hr : Reachable d r i)
      (hi : i < d.size)
      (hc : c ∈ (d[i]'hi).children) :
      Reachable d r c

theorem reachable_in_bounds
    (d : BooleanDAG) (hv : ValidDAG d)
    {r i : Nat} (hr : Reachable d r i) :
    i < d.size := by
  induction hr with
  | root h => exact h
  | child hr hi hc ih =>
      exact Nat.lt_trans (hv _ hi _ hc) hi

#print axioms reachable_in_bounds

theorem reachable_le_root
    (d : BooleanDAG) (hv : ValidDAG d)
    {r i : Nat} (hr : Reachable d r i) :
    i ≤ r := by
  induction hr with
  | root h =>
      exact Nat.le_refl _
  | child hr hi hc ih =>
      exact Nat.le_trans
        (Nat.le_of_lt (hv _ hi _ hc)) ih

#print axioms reachable_le_root

theorem reachable_mem_range
    (d : BooleanDAG) (hv : ValidDAG d)
    {r i : Nat} (hr : Reachable d r i) :
    i ∈ List.range (r + 1) := by
  exact List.mem_range.mpr
    (Nat.lt_succ_of_le (reachable_le_root d hv hr))

#print axioms reachable_mem_range

def reachableNodes (d : BooleanDAG) (r : Nat)
    [DecidablePred (Reachable d r)] : List Nat :=
  (List.range (r + 1)).filter
    (fun i => decide (Reachable d r i))

def reachableCount (d : BooleanDAG) (r : Nat)
    [DecidablePred (Reachable d r)] : Nat :=
  (reachableNodes d r).length

theorem mem_reachableNodes
    (d : BooleanDAG) (hv : ValidDAG d)
    (r i : Nat) [DecidablePred (Reachable d r)] :
    i ∈ reachableNodes d r ↔ Reachable d r i := by
  unfold reachableNodes
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    exact List.mem_filter.mpr
      ⟨reachable_mem_range d hv h, decide_eq_true h⟩

#print axioms mem_reachableNodes

theorem reachableNodes_nodup
    (d : BooleanDAG) (r : Nat)
    [DecidablePred (Reachable d r)] :
    (reachableNodes d r).Nodup := by
  unfold reachableNodes
  exact (List.nodup_range).filter _

#print axioms reachableNodes_nodup

theorem reachableCount_le_size
    (d : BooleanDAG) (r : Nat)
    (hr : r < d.size)
    [DecidablePred (Reachable d r)] :
    reachableCount d r ≤ d.size := by
  unfold reachableCount reachableNodes
  calc
    _ ≤ (List.range (r + 1)).length :=
      List.length_filter_le ..
    _ = r + 1 := List.length_range
    _ ≤ d.size := hr

#print axioms reachableCount_le_size

theorem reachableCount_positive
    (d : BooleanDAG) (hv : ValidDAG d)
    (r : Nat) (hr : r < d.size)
    [DecidablePred (Reachable d r)] :
    0 < reachableCount d r := by
  have hm : r ∈ reachableNodes d r :=
    (mem_reachableNodes d hv r r).mpr
      (Reachable.root r hr)
  unfold reachableCount
  exact List.length_pos_of_mem hm

#print axioms reachableCount_positive

theorem baseline_combination_bound
    (left right output : List Nat)
    (h : output.length ≤ (left ++ right).length + 1) :
    output.length ≤ left.length + right.length + 1 := by
  rw [List.length_append] at h
  exact h

#print axioms baseline_combination_bound

theorem dedup_length_bound (xs : List Nat) :
    xs.eraseDups.length ≤ xs.length := by
  match xs with
  | [] => simp
  | a :: as =>
      rw [List.eraseDups_cons]
      have hf := List.length_filter_le
        (fun b : Nat => !b == a) as
      have hd := dedup_length_bound
        (as.filter fun b => !b == a)
      simp only [List.length_cons]
      exact Nat.succ_le_succ (Nat.le_trans hd hf)
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le
    (List.length_filter_le _ _)

theorem baseline_restriction_bound
    (original : List Nat)
    (restrictId : Nat → Nat) :
    ((original.map restrictId).eraseDups).length ≤
      original.length := by
  calc
    _ ≤ (original.map restrictId).length :=
      dedup_length_bound _
    _ = original.length := List.length_map restrictId

#print axioms dedup_length_bound
#print axioms baseline_restriction_bound

theorem restriction_image_membership
    (original : List Nat)
    (restrictId : Nat → Nat)
    (i : Nat) :
    i ∈ (original.map restrictId).eraseDups ↔
      ∃ j ∈ original, restrictId j = i := by
  rw [List.mem_eraseDups, List.mem_map]

#print axioms restriction_image_membership

theorem restriction_count_of_subset
    (original output : List Nat)
    (restrictId : Nat → Nat)
    (hn : output.Nodup)
    (hs : output ⊆ (original.map restrictId).eraseDups) :
    output.length ≤ original.length := by
  exact Nat.le_trans
    (List.Nodup.length_le_of_subset hn hs)
    (baseline_restriction_bound original restrictId)

#print axioms restriction_count_of_subset

theorem combination_count_of_subset
    (left right output : List Nat)
    (root : Nat)
    (hn : output.Nodup)
    (hs : output ⊆ root :: (left ++ right)) :
    output.length ≤ left.length + right.length + 1 := by
  have h := List.Nodup.length_le_of_subset hn hs
  simpa only [List.length_cons, List.length_append] using h

#print axioms combination_count_of_subset

theorem baseline_elimination_recurrence
    (original left right output : Nat)
    (hl : left ≤ original)
    (hr : right ≤ original)
    (hc : output ≤ left + right + 1) :
    output ≤ 2 * original + 1 := by
  omega

#print axioms baseline_elimination_recurrence

def RestrictionImageClosed
    (source target : BooleanDAG)
    (r : Nat) (f : Nat → Nat) : Prop :=
  ∀ i, Reachable source r i →
    ∀ (h : f i < target.size),
      ∀ c ∈ (target[f i]'h).children,
        ∃ j, Reachable source r j ∧ f j = c

theorem restriction_reachable_image
    (source target : BooleanDAG)
    (r : Nat) (f : Nat → Nat)
    (hr : r < source.size)
    (hc : RestrictionImageClosed source target r f)
    {i : Nat}
    (hi : Reachable target (f r) i) :
    ∃ j, Reachable source r j ∧ f j = i := by
  induction hi with
  | root h =>
      exact ⟨r, Reachable.root r hr, rfl⟩
  | child hp hb hm ih =>
      obtain ⟨j, hj, he⟩ := ih
      subst_vars
      exact hc j hj hb _ hm

#print axioms restriction_reachable_image

theorem restriction_reachable_count
    (source target : BooleanDAG)
    (hs : ValidDAG source)
    (ht : ValidDAG target)
    (r : Nat) (f : Nat → Nat)
    (hr : r < source.size)
    (hc : RestrictionImageClosed source target r f)
    [DecidablePred (Reachable source r)]
    [DecidablePred (Reachable target (f r))] :
    reachableCount target (f r) ≤
      reachableCount source r := by
  unfold reachableCount
  apply restriction_count_of_subset
    (restrictId := f)
  · exact reachableNodes_nodup target (f r)
  · intro i hi
    have hreach :=
      (mem_reachableNodes target ht (f r) i).mp hi
    obtain ⟨j, hj, he⟩ :=
      restriction_reachable_image source target r f hr hc hreach
    exact (restriction_image_membership
      (reachableNodes source r) f i).mpr
      ⟨j, (mem_reachableNodes source hs r j).mpr hj, he⟩

#print axioms restriction_reachable_count

def BaselineGateResult
    (d : BooleanDAG)
    (a b out : Nat) : Prop :=
  out = a ∨ out = b ∨
  ∃ h : out < d.size,
    (d[out]'h).children = [] ∨
    (d[out]'h).children = [a, b] ∨
    (d[out]'h).children = [b, a]

theorem baseline_gate_children
    (d : BooleanDAG)
    (a b out : Nat)
    (hg : BaselineGateResult d a b out)
    (ha : out ≠ a)
    (hb : out ≠ b)
    (h : out < d.size)
    (c : Nat)
    (hc : c ∈ (d[out]'h).children) :
    c = a ∨ c = b := by
  rcases hg with e | e | ⟨hv, he⟩
  · exact False.elim (ha e)
  · exact False.elim (hb e)
  · rcases he with e | e | e
    · rw [e] at hc
      simp at hc
    · rw [e] at hc
      simpa using hc
    · rw [e] at hc
      exact Or.symm (by simpa using hc : c = b ∨ c = a)

#print axioms baseline_gate_children

theorem baseline_gate_preserves_closure
    (d : BooleanDAG)
    (a b out : Nat)
    (P : Nat → Prop)
    (hg : BaselineGateResult d a b out)
    (pa : P a)
    (pb : P b)
    (ca : ∀ (h : a < d.size),
      ∀ c ∈ (d[a]'h).children, P c)
    (cb : ∀ (h : b < d.size),
      ∀ c ∈ (d[b]'h).children, P c)
    (h : out < d.size)
    (c : Nat)
    (hc : c ∈ (d[out]'h).children) :
    P c := by
  by_cases ha : out = a
  · subst out
    exact ca h c hc
  by_cases hb : out = b
  · subst out
    exact cb h c hc
  rcases baseline_gate_children d a b out
    hg ha hb h c hc with e | e
  · exact e.symm ▸ pa
  · exact e.symm ▸ pb

#print axioms baseline_gate_preserves_closure

def BaselineRestriction
    (source target : BooleanDAG)
    (f : Nat → Nat) : Prop :=
  ∀ (i : Nat) (hi : i < source.size),
    ∃ ht : f i < target.size,
      match source[i]'hi with
      | .constant _ =>
          (target[f i]'ht).children = []
      | .literal _ _ =>
          (target[f i]'ht).children = []
      | .conjunction a b =>
          BaselineGateResult target (f a) (f b) (f i)
      | .disjunction a b =>
          BaselineGateResult target (f a) (f b) (f i)

theorem baseline_restriction_image_closed
    (source target : BooleanDAG)
    (hs : ValidDAG source)
    (r : Nat) (f : Nat → Nat)
    (hb : BaselineRestriction source target f) :
    RestrictionImageClosed source target r f := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi ht c hc
    have hv := reachable_in_bounds source hs hi
    obtain ⟨hf, hspec⟩ := hb i hv
    cases he : source[i]'hv with
    | constant v =>
      rw [he] at hspec
      rw [hspec] at hc
      simp at hc
    | literal x v =>
      rw [he] at hspec
      rw [hspec] at hc
      simp at hc
    | conjunction a b =>
      rw [he] at hspec
      have ha : a ∈ (source[i]'hv).children := by
        rw [he]
        simp [DAGNode.children]
      have hb' : b ∈ (source[i]'hv).children := by
        rw [he]
        simp [DAGNode.children]
      have ra := Reachable.child hi hv ha
      have rb := Reachable.child hi hv hb'
      exact baseline_gate_preserves_closure
        target (f a) (f b) (f i)
        (fun n => ∃ j, Reachable source r j ∧ f j = n)
        hspec ⟨a, ra, rfl⟩ ⟨b, rb, rfl⟩
        (ih a (hs i hv a ha) ra)
        (ih b (hs i hv b hb') rb)
        ht c hc
    | disjunction a b =>
      rw [he] at hspec
      have ha : a ∈ (source[i]'hv).children := by
        rw [he]
        simp [DAGNode.children]
      have hb' : b ∈ (source[i]'hv).children := by
        rw [he]
        simp [DAGNode.children]
      have ra := Reachable.child hi hv ha
      have rb := Reachable.child hi hv hb'
      exact baseline_gate_preserves_closure
        target (f a) (f b) (f i)
        (fun n => ∃ j, Reachable source r j ∧ f j = n)
        hspec ⟨a, ra, rfl⟩ ⟨b, rb, rfl⟩
        (ih a (hs i hv a ha) ra)
        (ih b (hs i hv b hb') rb)
        ht c hc

#print axioms baseline_restriction_image_closed

theorem baseline_restriction_reachable_count
    (source target : BooleanDAG)
    (hs : ValidDAG source)
    (ht : ValidDAG target)
    (r : Nat) (f : Nat → Nat)
    (hr : r < source.size)
    (hb : BaselineRestriction source target f)
    [DecidablePred (Reachable source r)]
    [DecidablePred (Reachable target (f r))] :
    reachableCount target (f r) ≤
      reachableCount source r := by
  exact restriction_reachable_count
    source target hs ht r f hr
    (baseline_restriction_image_closed
      source target hs r f hb)

#print axioms baseline_restriction_reachable_count

theorem baseline_combination_reachable
    (d : BooleanDAG)
    (hv : ValidDAG d)
    (a b out : Nat)
    (hg : BaselineGateResult d a b out)
    {i : Nat}
    (hi : Reachable d out i) :
    i = out ∨ Reachable d a i ∨ Reachable d b i := by
  induction hi with
  | root h =>
      exact Or.inl rfl
  | child hp hb hm ih =>
      rcases ih with e | ra | rb
      · cases e
        by_cases ha : out = a
        · subst a
          exact Or.inr (Or.inl
            (Reachable.child hp hb hm))
        by_cases hc : out = b
        · subst b
          exact Or.inr (Or.inr
            (Reachable.child hp hb hm))
        rcases baseline_gate_children d a b out
          hg ha hc hb _ hm with ea | eb
        · subst_vars
          exact Or.inr (Or.inl
            (Reachable.root _
              (Nat.lt_trans (hv _ hb _ hm) hb)))
        · subst_vars
          exact Or.inr (Or.inr
            (Reachable.root _
              (Nat.lt_trans (hv _ hb _ hm) hb)))
      · exact Or.inr (Or.inl (Reachable.child ra hb hm))
      · exact Or.inr (Or.inr (Reachable.child rb hb hm))

#print axioms baseline_combination_reachable

theorem baseline_combination_reachable_count
    (d : BooleanDAG)
    (hv : ValidDAG d)
    (a b out : Nat)
    (hg : BaselineGateResult d a b out)
    [DecidablePred (Reachable d a)]
    [DecidablePred (Reachable d b)]
    [DecidablePred (Reachable d out)] :
    reachableCount d out ≤
      reachableCount d a + reachableCount d b + 1 := by
  unfold reachableCount
  apply combination_count_of_subset
    (root := out)
  · exact reachableNodes_nodup d out
  · intro i hi
    have hr := (mem_reachableNodes d hv out i).mp hi
    rcases baseline_combination_reachable
      d hv a b out hg hr with e | ha | hb
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons.mpr (Or.inr
        (List.mem_append.mpr (Or.inl
          ((mem_reachableNodes d hv a i).mpr ha))))
    · exact List.mem_cons.mpr (Or.inr
        (List.mem_append.mpr (Or.inr
          ((mem_reachableNodes d hv b i).mpr hb))))

#print axioms baseline_combination_reachable_count

theorem baseline_elimination_reachable_count
    (source target : BooleanDAG)
    (hs : ValidDAG source)
    (ht : ValidDAG target)
    (r out : Nat)
    (f g : Nat → Nat)
    (hr : r < source.size)
    (hf : BaselineRestriction source target f)
    (hg : BaselineRestriction source target g)
    (hc : BaselineGateResult target (f r) (g r) out)
    [DecidablePred (Reachable source r)]
    [DecidablePred (Reachable target (f r))]
    [DecidablePred (Reachable target (g r))]
    [DecidablePred (Reachable target out)] :
    reachableCount target out ≤
      2 * reachableCount source r + 1 := by
  exact baseline_elimination_recurrence
    (reachableCount source r)
    (reachableCount target (f r))
    (reachableCount target (g r))
    (reachableCount target out)
    (baseline_restriction_reachable_count
      source target hs ht r f hr hf)
    (baseline_restriction_reachable_count
      source target hs ht r g hr hg)
    (baseline_combination_reachable_count
      target ht (f r) (g r) out hc)

#print axioms baseline_elimination_reachable_count
