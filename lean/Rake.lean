import Rake.Combine
import Rake.Narrow

/-! End-to-end theorems for closed balls on ordered two-height rakes. -/
namespace Rake

/-- One centre per radius below k for any legal rake of order at most k². -/
theorem all_budgets (k : Nat) : Trim.P k := by
  apply reduction
  · intro U b t A; exact Narrow.front
  · intro U b t A; exact Narrow.borrow
  · exact Narrow.three

/-- The restricted statement in the original coordinate metric. -/
theorem original : Target := by
  intro T ht _
  exact all_budgets _ T ht ((budget_spec (Trim.order_pos ht) _).mp (Nat.le_refl _))

/-- The same conclusion on walks of the underlying graph. -/
def GraphTarget : Prop :=
  ∀ T : Tree, T.legal → T.order ≤ (10^87-1)^2 → GraphCover T (budget T.order)

theorem graph_original : GraphTarget := by
  intro T ht h
  exact (cover_iff_graph ..).mp (original T ht h)

#print axioms original
#print axioms graph_original
#print axioms all_budgets

end Rake
