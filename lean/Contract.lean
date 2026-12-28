import Rake

/-! Exact target type checks. All hypotheses are part of the stated problem. -/
namespace Rake

def AllBudgets : Prop := ∀ k : Nat, Trim.P k

example : AllBudgets := all_budgets
example : Target := original
example : GraphTarget := graph_original

example (a b c n m : Nat) (eps : Fin n → Bool) (hab : a ≤ b) (hbc : b ≤ c)
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hN : a+b+(n-1)*c+n*m+(List.ofFn fun i ↦ (eps i).toNat).sum ≤ (10^87-1)^2) :
    let T : Tree := ⟨a,b,c,m,n,eps⟩
    ∃ z : Fin (budget T.order) → Point, (∀ r, T.vertex (z r)) ∧
      ∀ x, T.vertex x → ∃ (r : Fin (budget T.order)) (l : Nat), l ≤ r.val ∧ Walk T (z r) x l :=
  graph_original ⟨a,b,c,m,n,eps⟩ ⟨hab,hbc,hn,hm⟩ hN

end Rake
