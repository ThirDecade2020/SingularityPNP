import Lean

namespace SL0012

inductive Variable where
  | x : Nat → Variable
  | y : Nat → Variable
  deriving DecidableEq

abbrev Literal := Variable × Bool
abbrev Clause := List Literal

def restrictClause (v : Variable) (b : Bool)
    (c : Clause) : Option Clause :=
  if (v, b) ∈ c then none
  else some (c.filter fun l => decide (l.1 ≠ v))

def restrictConj (v : Variable) (b : Bool)
    (cs : List Clause) : List Clause :=
  cs.filterMap (restrictClause v b)

def pairClauses (i : Nat) : List Clause :=
  [[(.x i, false), (.y i, true)],
   [(.x i, true), (.y i, false)]]

theorem restrict_append (v : Variable) (b : Bool)
    (a c : List Clause) :
    restrictConj v b (a ++ c) =
    restrictConj v b a ++ restrictConj v b c := by
  simp [restrictConj]

theorem restrict_pair (i : Nat) (b : Bool) :
    restrictConj (.x i) b (pairClauses i) =
    [[(.y i, b)]] := by
  cases b <;>
    simp [restrictConj, restrictClause, pairClauses]

theorem restrict_other_pair (i j : Nat) (b : Bool)
    (h : j ≠ i) :
    restrictConj (.x i) b (pairClauses j) =
    pairClauses j := by
  cases b <;>
    simp [restrictConj, restrictClause, pairClauses,
      h, Ne.symm h]

theorem restrict_y_literal (i j : Nat) (b c : Bool) :
    restrictConj (.x i) b [[(.y j, c)]] =
    [[(.y j, c)]] := by
  simp [restrictConj, restrictClause]

def prefixClauses (ps : List (Nat × Bool)) : List Clause :=
  ps.map fun p => [(.y p.1, p.2)]

def pairTail (js : List Nat) : List Clause :=
  js.flatMap pairClauses

theorem restrict_prefix (i : Nat) (b : Bool)
    (ps : List (Nat × Bool)) :
    restrictConj (.x i) b (prefixClauses ps) =
    prefixClauses ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨j, c⟩ := p
    change restrictConj (.x i) b
      ([[ (.y j, c) ]] ++ prefixClauses ps) =
      [[ (.y j, c) ]] ++ prefixClauses ps
    rw [restrict_append, restrict_y_literal, ih]

theorem restrict_tail (i : Nat) (b : Bool)
    (js : List Nat) (h : ∀ j ∈ js, j ≠ i) :
    restrictConj (.x i) b (pairTail js) =
    pairTail js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have hj := h j (by simp)
    have ht : ∀ t ∈ js, t ≠ i := by
      intro t hm
      exact h t (List.mem_cons.mpr (Or.inr hm))
    change restrictConj (.x i) b
      (pairClauses j ++ pairTail js) =
      pairClauses j ++ pairTail js
    rw [restrict_append, restrict_other_pair i j b hj,
      ih ht]

theorem restrict_branch (i : Nat) (b : Bool)
    (ps : List (Nat × Bool)) (js : List Nat)
    (h : ∀ j ∈ js, j ≠ i) :
    restrictConj (.x i) b
      (prefixClauses ps ++ pairTail (i :: js)) =
    prefixClauses (ps ++ [(i, b)]) ++ pairTail js := by
  change restrictConj (.x i) b
    (prefixClauses ps ++ (pairClauses i ++ pairTail js)) =
    prefixClauses (ps ++ [(i, b)]) ++ pairTail js
  rw [restrict_append, restrict_prefix, restrict_append,
    restrict_pair, restrict_tail i b js h]
  simp [prefixClauses, List.append_assoc]

abbrev Profile := List (Nat × Bool)
abbrev DNF := List (List Clause)

def normalBranches (ps : List Profile)
    (js : List Nat) : DNF :=
  ps.map fun p => prefixClauses p ++ pairTail js

def extend (i : Nat) (ps : List Profile) : List Profile :=
  (ps.map fun p => p ++ [(i, false)]) ++
  (ps.map fun p => p ++ [(i, true)])

def expand (i : Nat) (ds : DNF) : DNF :=
  ds.map (restrictConj (.x i) false) ++
  ds.map (restrictConj (.x i) true)

theorem restrict_all (i : Nat) (b : Bool)
    (ps : List Profile) (js : List Nat)
    (h : ∀ j ∈ js, j ≠ i) :
    (normalBranches ps (i :: js)).map
      (restrictConj (.x i) b) =
    normalBranches
      (ps.map fun p => p ++ [(i, b)]) js := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [normalBranches, List.map_cons] at *
    rw [restrict_branch i b p js h, ih]

theorem expand_normal (i : Nat) (ps : List Profile)
    (js : List Nat) (h : ∀ j ∈ js, j ≠ i) :
    expand i (normalBranches ps (i :: js)) =
    normalBranches (extend i ps) js := by
  unfold expand extend
  rw [restrict_all i false ps js h,
      restrict_all i true ps js h]
  simp [normalBranches]

def run : List Nat → DNF → DNF
  | [], ds => ds
  | i :: js, ds => run js (expand i ds)

def extendRun : List Nat → List Profile → List Profile
  | [], ps => ps
  | i :: js, ps => extendRun js (extend i ps)

theorem run_normal (js : List Nat)
    (ps : List Profile) (h : js.Nodup) :
    run js (normalBranches ps js) =
    normalBranches (extendRun js ps) [] := by
  induction js generalizing ps with
  | nil => rfl
  | cons i js ih =>
    have hn := List.nodup_cons.mp h
    have ht : ∀ j ∈ js, j ≠ i := by
      intro j hj he
      exact hn.1 (he ▸ hj)
    simp only [run, extendRun]
    rw [expand_normal i ps js ht]
    exact ih _ hn.2

theorem extend_length (i : Nat) (ps : List Profile) :
    (extend i ps).length = 2 * ps.length := by
  simp [extend]
  omega

theorem extendRun_length (js : List Nat)
    (ps : List Profile) :
    (extendRun js ps).length = 2 ^ js.length * ps.length := by
  induction js generalizing ps with
  | nil => simp [extendRun]
  | cons i js ih =>
    rw [extendRun, ih, extend_length]
    simp [Nat.pow_succ, Nat.mul_assoc]

theorem block_run_length (js : List Nat) (h : js.Nodup) :
    (run js [pairTail js]).length = 2 ^ js.length := by
  have hr := run_normal js [[]] h
  change run js [pairTail js] =
    normalBranches (extendRun js [[]]) [] at hr
  rw [hr]
  simp [normalBranches, extendRun_length]

#print axioms restrict_all
#print axioms expand_normal
#print axioms run_normal
#print axioms extend_length
#print axioms extendRun_length
#print axioms block_run_length

end SL0012

namespace SL0012

def DifferentSets (p q : Profile) : Prop :=
  ¬ ∀ t : Nat × Bool, t ∈ p ↔ t ∈ q

def Separated (ps : List Profile) : Prop :=
  ps.Pairwise DifferentSets

theorem different_after_append
    (p q : Profile) (a : Nat × Bool)
    (hp : a ∉ p) (hq : a ∉ q)
    (h : DifferentSets p q) :
    DifferentSets (p ++ [a]) (q ++ [a]) := by
  intro hs
  apply h
  intro t
  by_cases he : t = a
  · subst t
    simp [hp, hq]
  · simpa [List.mem_append, he] using hs t

theorem separated_append_map
    (ps : List Profile) (a : Nat × Bool)
    (h : Separated ps)
    (fresh : ∀ p ∈ ps, a ∉ p) :
    Separated (ps.map fun p => p ++ [a]) := by
  induction ps with
  | nil => simp [Separated]
  | cons p ps ih =>
    have hp := List.pairwise_cons.mp h
    change List.Pairwise DifferentSets
      ((p ++ [a]) :: (ps.map fun q => q ++ [a]))
    apply List.pairwise_cons.mpr
    constructor
    · intro q hq
      obtain ⟨r, hr, he⟩ := List.mem_map.mp hq
      rw [← he]
      exact different_after_append p r a
        (fresh p (by simp))
        (fresh r (List.mem_cons.mpr (Or.inr hr)))
        (hp.1 r hr)
    · exact ih hp.2 (by
        intro r hr
        exact fresh r (List.mem_cons.mpr (Or.inr hr)))

theorem extend_separated (i : Nat) (ps : List Profile)
    (h : Separated ps)
    (fresh : ∀ p ∈ ps, ∀ b : Bool, (i, b) ∉ p) :
    Separated (extend i ps) := by
  unfold Separated extend
  apply List.pairwise_append.mpr
  refine ⟨separated_append_map ps (i, false) h
    (fun p hp => fresh p hp false),
    separated_append_map ps (i, true) h
    (fun p hp => fresh p hp true), ?_⟩
  intro p hp q hq
  obtain ⟨a, ha, ea⟩ := List.mem_map.mp hp
  obtain ⟨b, hb, eb⟩ := List.mem_map.mp hq
  rw [← ea, ← eb]
  intro hs
  have hm := (hs (i, false)).mp (by simp)
  simp [List.mem_append, fresh b hb false] at hm

def Fresh (js : List Nat) (ps : List Profile) : Prop :=
  ∀ i ∈ js, ∀ p ∈ ps, ∀ b : Bool, (i, b) ∉ p

theorem fresh_extend (i : Nat) (js : List Nat)
    (ps : List Profile) (hn : i ∉ js)
    (h : Fresh (i :: js) ps) :
    Fresh js (extend i ps) := by
  intro j hj p hp b hm
  have hji : j ≠ i := by
    intro he
    exact hn (he ▸ hj)
  unfold extend at hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rcases List.mem_append.mp hm with hm | hm
    · exact h j (List.mem_cons.mpr (Or.inr hj)) q hq b hm
    · exact hji (congrArg Prod.fst (List.mem_singleton.mp hm))
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rcases List.mem_append.mp hm with hm | hm
    · exact h j (List.mem_cons.mpr (Or.inr hj)) q hq b hm
    · exact hji (congrArg Prod.fst (List.mem_singleton.mp hm))

theorem extendRun_separated (js : List Nat)
    (ps : List Profile) (hn : js.Nodup)
    (hs : Separated ps) (hf : Fresh js ps) :
    Separated (extendRun js ps) := by
  induction js generalizing ps with
  | nil => exact hs
  | cons i js ih =>
    have hh := List.nodup_cons.mp hn
    change Separated (extendRun js (extend i ps))
    exact ih _ hh.2
      (extend_separated i ps hs (hf i (by simp)))
      (fresh_extend i js ps hh.1 hf)

theorem block_profiles_separated (js : List Nat)
    (h : js.Nodup) :
    Separated (extendRun js [[]]) := by
  apply extendRun_separated js [[]] h
  · simp [Separated]
  · intro i hi p hp b
    have he : p = [] := by simpa using hp
    subst p
    simp

#print axioms different_after_append
#print axioms separated_append_map
#print axioms extend_separated
#print axioms fresh_extend
#print axioms extendRun_separated
#print axioms block_profiles_separated

end SL0012

namespace SL0012

def DifferentClauseSets (p q : List Clause) : Prop :=
  ¬ ∀ c : Clause, c ∈ p ↔ c ∈ q

theorem prefix_clause_mem (p : Profile)
    (t : Nat × Bool) :
    [(Variable.y t.1, t.2)] ∈ prefixClauses p ↔ t ∈ p := by
  unfold prefixClauses
  constructor
  · intro hm
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
    have eq : u = t := by
      rcases u with ⟨i, b⟩
      rcases t with ⟨j, c⟩
      simp at he
      exact Prod.ext he.1 he.2
    exact eq ▸ hu
  · intro hm
    exact List.mem_map.mpr ⟨t, hm, rfl⟩

theorem profile_to_clause_distinct (p q : Profile)
    (h : DifferentSets p q) :
    DifferentClauseSets (prefixClauses p)
      (prefixClauses q) := by
  intro hs
  apply h
  intro t
  exact (prefix_clause_mem p t).symm.trans
    ((hs [(Variable.y t.1, t.2)]).trans
      (prefix_clause_mem q t))

theorem separated_clause_sets (ps : List Profile)
    (h : Separated ps) :
    (ps.map prefixClauses).Pairwise DifferentClauseSets := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hh := List.pairwise_cons.mp h
    simp only [List.map_cons]
    apply List.pairwise_cons.mpr
    constructor
    · intro q hq
      obtain ⟨r, hr, he⟩ := List.mem_map.mp hq
      rw [← he]
      exact profile_to_clause_distinct p r (hh.1 r hr)
    · exact ih hh.2

theorem block_final_normal (js : List Nat) (h : js.Nodup) :
    run js [pairTail js] =
      (extendRun js [[]]).map prefixClauses := by
  have hr := run_normal js [[]] h
  change run js [pairTail js] =
    normalBranches (extendRun js [[]]) [] at hr
  simpa [normalBranches, pairTail] using hr

theorem block_run_distinct_exponential
    (js : List Nat) (h : js.Nodup) :
    (run js [pairTail js]).length = 2 ^ js.length ∧
    (run js [pairTail js]).Pairwise DifferentClauseSets := by
  constructor
  · exact block_run_length js h
  · rw [block_final_normal js h]
    exact separated_clause_sets _
      (block_profiles_separated js h)

#print axioms prefix_clause_mem
#print axioms profile_to_clause_distinct
#print axioms separated_clause_sets
#print axioms block_final_normal
#print axioms block_run_distinct_exponential

end SL0012
