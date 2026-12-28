import Rake.Direct
import Rake.EndCut
import Rake.Mixed

/-! Combining the budget induction. When the first tooth cannot be cut, the
weaker lower bound on a suffices on both sides because a ≤ b in the input. -/
namespace Rake

theorem middle (after : EndCut.After8) : Trim.MiddlePRule := by
  intro k ih T ht hN hm hu
  have hn := ht.2.2.1
  by_cases h : T.a+T.m+(T.eps ⟨0,hn⟩).toNat ≤ 2*k-1
  · exact EndCut.left after (Join.loose ht) hm hu hN h ih
  have := Bool.toNat_le (T.eps ⟨0,hn⟩)
  exact Direct.cover T k ht hN hm hu (by omega)

theorem reduction (fr : Narrow.FrontRule) (br : Narrow.BorrowRule)
    (thr : Narrow.ThreeRule) (k : Nat) : Trim.P k := by
  apply Trim.all_P Strip.height_two
  apply middle
  intro T b v h hn hm hN hv hvk hq he ih
  exact Narrow.mixed fr br thr h hn hm hN hv hvk hq he ih

end Rake
