import Std

namespace SL0014

def xor (a b : Bool) : Bool :=
  if a then !b else b

def eqCNF (a b : Bool) : Bool :=
  (!a || b) && (a || !b)

def xorCNF (a b c : Bool) : Bool :=
  (a || b || !c) &&
  (a || !b || c) &&
  (!a || b || c) &&
  (!a || !b || !c)

theorem eqCNF_correct (a b : Bool) :
    eqCNF a b = (a == b) := by
  cases a <;> cases b <;> rfl

theorem xorCNF_correct (a b c : Bool) :
    xorCNF a b c = (xor a b == c) := by
  cases a <;> cases b <;> cases c <;> rfl

def parity (s : Bool) : List Bool → Bool
  | [] => s
  | y :: ys => xor (parity s ys) y

def profile (s : Bool) : List Bool → Bool → Bool
  | [], b => s == b
  | y :: ys, b =>
      (profile s ys false && (y == b)) ||
      (profile s ys true && (!y == b))

theorem profile_correct
    (s : Bool) (ys : List Bool) (b : Bool) :
    profile s ys b = (parity s ys == b) := by
  induction ys generalizing b with
  | nil => rfl
  | cons y ys ih =>
      simp only [profile, parity, ih]
      cases parity s ys <;> cases y <;> cases b <;> rfl

def prefixEval (s : Bool) (ys : List Bool)
    (y out : Bool) : Bool :=
  (profile s ys false && eqCNF y out) ||
  (profile s ys true && eqCNF y (!out))

theorem prefix_correct
    (s y out : Bool) (ys : List Bool) :
    prefixEval s ys y out =
      (xor (parity s ys) y == out) := by
  simp only [prefixEval, profile_correct, eqCNF_correct]
  cases parity s ys <;> cases y <;> cases out <;> rfl

theorem merge_next
    (s y z out : Bool) (ys : List Bool) :
    ((prefixEval s ys y false && xorCNF false z out) ||
     (prefixEval s ys y true && xorCNF true z out)) =
      prefixEval s (y :: ys) z out := by
  simp only [prefix_correct, xorCNF_correct, parity]
  cases parity s ys <;> cases y <;>
    cases z <;> cases out <;> rfl

def prefixNodes (k : Nat) : Nat :=
  (2*k+4) + 8 + 6*(k-2) + 3

theorem prefix_node_count
    (k : Nat) (h : 2 ≤ k) :
    prefixNodes k = 8*k+3 := by
  unfold prefixNodes
  omega

theorem initial_node_count (m : Nat) :
    4*m + 2*(2*m+1) + 1 = 8*m+3 := by
  omega

theorem stage_node_count
    (m k : Nat) (hk : 2 ≤ k) (hm : k ≤ m) :
    prefixNodes k + 8*(m-k) +
      (if k < m then 1 else 0) =
    8*m + (if k < m then 4 else 3) := by
  rw [prefix_node_count k hk]
  by_cases h : k < m <;> simp [h] <;> omega

#print axioms eqCNF_correct
#print axioms xorCNF_correct
#print axioms profile_correct
#print axioms prefix_correct
#print axioms merge_next
#print axioms prefix_node_count
#print axioms initial_node_count
#print axioms stage_node_count

end SL0014
