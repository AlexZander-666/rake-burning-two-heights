import Rake.Model

namespace Rake.Narrow

def bit (T : Tree) (i : Nat) :=
  if hi : i < T.n then (T.eps ⟨i,hi⟩).toNat else 0

structure Layout (T : Tree) (v η : Nat) (A : Nat → Nat) : Prop where
  bound : ∀ i, i < v → A i < v
  inj : ∀ i j, i < v → j < v → A i = A j → i = j
  gaps : ∀ i, i+1 < v → v < 2*A i+1 ∨ v < 2*A (i+1)+1
  support : ∀ i, i < v → 2*A i+1 ≤ v → ∃ j, j < v ∧ (i+1=j ∨ j+1=i) ∧
    v < 2*A j+1 ∧ ((A i = 0 ∧ A j+1 = v ∧ bit T i + bit T j ≤ T.c+η) ∨
      (0 < A i ∧ A i+A j=v))
  four : ∀ i, i < v → v = 4 → T.a = 1 → A i = 0 → bit T i = 0

end Rake.Narrow
