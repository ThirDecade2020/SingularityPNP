import Std

namespace SingularityDiscovery

abbrev Arrangement (n q : Nat) : Type :=
  Fin n → Fin q

end SingularityDiscovery

namespace SingularityDiscovery

def enumerate (q : Nat) : (n : Nat) → List (Arrangement n q)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (List.finRange q).flatMap fun a =>
      (enumerate q n).map fun s =>
        Fin.cases a s

#eval (enumerate 2 3).length
#eval (enumerate 3 2).length
#eval (enumerate 2 0).length

end SingularityDiscovery

namespace SingularityDiscovery

theorem constant_sum (xs : List α) (k : Nat) :
    (xs.map (fun _ => k)).sum = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons,
      List.length_cons, ih, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem enumerate_length (q n : Nat) :
    (enumerate q n).length = q ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [enumerate, List.length_flatMap]
    have h : (fun a : Fin q =>
        ((enumerate q n).map (fun s =>
          (Fin.cases a s : Arrangement (n + 1) q))).length) =
        (fun _ : Fin q => q ^ n) := by
      funext a
      rw [List.length_map, ih]
    rw [h, constant_sum, List.length_finRange, Nat.pow_succ]
    exact Nat.mul_comm _ _

#print axioms enumerate_length

end SingularityDiscovery

namespace SingularityDiscovery

theorem enumerate_complete (q n : Nat)
    (s : Arrangement n q) :
    s ∈ enumerate q n := by
  induction n with
  | zero =>
    rw [enumerate]
    apply List.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [enumerate, List.mem_flatMap]
    refine ⟨s 0, by simp, ?_⟩
    apply List.mem_map.mpr
    refine ⟨fun i => s i.succ, ih _, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl

#print axioms enumerate_complete

end SingularityDiscovery

namespace SingularityDiscovery

theorem enumerate_unique (q n : Nat) :
    (enumerate q n).Nodup := by
  induction n with
  | zero =>
    simp [enumerate]
  | succ n ih =>
    rw [enumerate, List.nodup_iff_pairwise_ne,
      List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      apply (List.nodup_iff_pairwise_ne.mp ih).imp
      intro s t h heq
      apply h
      funext i
      exact congrFun heq i.succ
    · apply (List.nodup_iff_pairwise_ne.mp
        (List.nodup_finRange q)).imp
      intro a b hab x hx y hy heq
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
      apply hab
      exact congrFun heq 0

#print axioms enumerate_unique

end SingularityDiscovery
