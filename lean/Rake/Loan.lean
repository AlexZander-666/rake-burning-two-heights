import Rake.Order
import Rake.NoGap

/-! A borrowed radius zero is kept separate from both contiguous bands. -/
namespace Rake.Narrow
open Join
variable {T : Tree} {k v : Nat}

def longs (T : Tree) (v : Nat) := ((bits T).take v).sum

theorem longs_eq (hv : v ≤ T.n) : longs T v = Radius.ones (bit T) v := by
  induction v with
  | zero => simp [longs, Radius.ones]
  | succ v ih =>
    have hl : v < (bits T).length := by simp [bits]; omega
    rw [longs, List.take_succ_eq_append_getElem hl, List.sum_append, List.sum_singleton,
      Radius.ones, ← ih (by omega)]
    simp [longs,bits,bit,Nat.lt_of_succ_le hv]

theorem order_loan (ht : Loose T) (hv : 2 ≤ v) (hn : v ≤ T.n) (hc : T.c = 0)
    (hq : T.m+T.c = 2*k-v) :
    v*(2*k-v)+longs T v ≤ T.order := by
  have e : debit T v 0 = v*(2*k-v)+longs T v := by
    rw [debit_zero ht hc (by omega), show T.m = 2*k-v by omega]; rfl
  rw [← e]
  rcases Nat.eq_or_lt_of_le hn with rfl | hs
  · have := end_order T 0; omega
  have := back_order (show 1 ≤ v by omega) hs (Nat.zero_le T.c)
  omega

def Borrowed (T : Tree) (k v : Nat) : Prop :=
  ∃ f : Nat → Point, (∀ r, T.vertex (f r)) ∧
    ∀ p, Block T v 0 p → ∃ r, (r = 0 ∨ (k-v ≤ r ∧ r < k)) ∧ dist (f r) p ≤ r

theorem loan_close (ht : Loose T) (hv : 2 ≤ v) (hn : v ≤ T.n) (hvk : v ≤ k)
    (hc : T.c = 0) (hq : T.m+T.c = 2*k-v) (hN : T.order ≤ k*k)
    (he : v/2 ≤ longs T v) (hf : Borrowed T k v) : Covers T k := by
  have hshort : Trim.ShortRule := Strip.height_two
  have hrear : Rear T v 0 1 (k-v) := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hs
    · have hx := end_spine ht 0
      have := ht.2.1
      refine ⟨fun _ ↦ (0,0), fun _ _ _ ↦ ⟨by dsimp; unfold Tree.spine; have := ht.2.2.1; omega,
        Or.inl rfl⟩, ?_⟩
      rintro p ⟨hp,hx'⟩
      have := hp.1
      omega
    have hd := back_order (show 1 ≤ v by omega) hs (Nat.zero_le T.c)
    rw [debit_zero ht hc (by omega), show T.m = 2*k-v by omega] at hd
    obtain ⟨_,hm,ho,_⟩ := Radius.borrow_budget (N:=(back T v 0).order) hv hvk he
      (by unfold longs; omega)
    have hb := back_loose ht hs 0
    have hb' : (back T v 0).legal :=
      ⟨show T.c-0 ≤ T.b by omega, hb.2⟩
    apply rear_back (by omega) hs (Nat.zero_le _)
    exact Trim.after_loan hshort (fun u _ ↦ all_Q u) hb' hc hv he
      (show T.m = 2*(k-v)+v by omega) ho
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hrear
  refine ⟨fun r ↦ if 1 ≤ r.val ∧ r.val < k-v then g r.val else f r.val, ?_, ?_⟩
  · intro r
    dsimp only
    split
    · exact hg _ (by omega) (by omega)
    · exact hf _
  intro p hp
  by_cases h : p.1 < off T v 0
  · obtain ⟨r,hr,hd⟩ := hf' p ⟨hp,h⟩
    exact ⟨⟨r,by omega⟩, by simpa only [if_neg (show ¬(1 ≤ r ∧ r < k-v) by omega)] using hd⟩
  obtain ⟨r,hl,hu,hd⟩ := hg' p ⟨hp,by omega⟩
  exact ⟨⟨r,by omega⟩, by simpa only [if_pos (And.intro hl hu)] using hd⟩

theorem loan_room (ht : Loose T) (hv : 2 ≤ v) (hn : v ≤ T.n) (hvk : v ≤ k)
    (hc : T.c = 0) (hq : T.m+T.c = 2*k-v) (hN : T.order ≤ k*k)
    (he : v/2 ≤ longs T v) : v < k := by
  have := order_loan ht hv hn hc hq
  have := Radius.borrow_budget (N:=0) hv hvk he (by omega)
  omega

end Rake.Narrow
