import Rake.Loan
import Rake.Wide

/-! Interface between the ordered narrow layout, padding and the induction. -/
namespace Rake.Narrow
open Join
variable {T : Tree} {k v : Nat}

def FrontRule : Prop :=
  ∀ {U : Tree} {b t : Nat} {A : Nat → Nat}, Loose U → 3 ≤ U.m → 2 ≤ t → t ≤ U.n →
    t ≤ b → U.m+U.c = 2*b-t → U.c ≤ 1 → (U.a = 0 ∨ 4 ≤ t) →
    Layout U t 0 A → Front U t 0 b t

def BorrowRule : Prop :=
  ∀ {U : Tree} {b t : Nat} {A : Nat → Nat}, Loose U → 3 ≤ U.m → 2 ≤ t → t ≤ U.n →
    t < b → U.m+U.c = 2*b-t → U.c = 0 → Layout U t 1 A → Borrowed U b t

def ThreeRule : Prop :=
  ∀ (U : Tree) (b : Nat), Loose U → 2 ≤ U.n → 3 ≤ U.m → U.order ≤ b*b →
    3 ≤ b → U.m + U.c = 2*b - 3 → U.c=1 → U.a=1 → bit U 0 = 0 →
    (∀ u, u < b → Trim.P u) → Covers U b

theorem has_long (hn : v ≤ T.n) (hs : ¬ (∀ i : Fin T.n, i.val < v → T.eps i = false)) :
    1 ≤ longs T v := by
  rw [longs_eq hn]
  apply Classical.byContradiction
  intro h
  apply hs
  intro i hi
  have e := Radius.all_short (e:=bit T) (n:=v) (by omega) hi
  simpa [bit,i.isLt] using e

theorem has_short (hv : 2 ≤ v)
    (hl : ¬ (v-1 ≤ T.n ∧ ∀ i : Fin T.n, i.val < v-1 → T.eps i = true)) :
    ∃ i, i < v ∧ bit T i = 0 := by
  apply Classical.byContradiction
  intro e
  apply hl
  constructor
  · by_cases h : T.n < v
    · exact (e ⟨T.n,h,by simp [bit]⟩).elim
    omega
  intro i hi
  cases he : T.eps i
  · exact (e ⟨i,by omega,by simp [bit,i.isLt,he]⟩).elim
  rfl

theorem padded (fr : FrontRule) (ht : Loose T) (hm : 3 ≤ T.m)
    (hv : 2 ≤ v) (hvk : v ≤ k) (hq : T.m+T.c = 2*k-v) (hc : T.c = 1)
    (ha : T.a = 0 ∨ 4 ≤ v) (sh : ∃ i, i < v ∧ bit T i = 0) :
    Front T v 0 k v := by
  obtain ⟨i,hi,hs⟩ := sh
  have hu : Loose (Wide.extend T v) := ⟨ht.1, Nat.le_refl _, by show 1 ≤ v; omega, ht.2.2.2⟩
  have he : bit (Wide.extend T v) i = 0 := by
    simpa [bit, Wide.extend, hi] using hs
  obtain ⟨A,hA⟩ := one_short _ 0 hv hi he (show 1 ≤ T.c+0 by omega)
  have hf := fr hu hm hv (Nat.le_refl _) hvk hq (show T.c ≤ 1 by omega) ha hA
  exact Wide.transfer ht hf (Wide.extend_inc (by omega) (Nat.zero_le T.c))

theorem no_loan (ht : Loose T) (hv : 2 ≤ v) (hvk : v ≤ k)
    (hq : T.m+T.c = 2*k-v) (hc : T.c ≤ 1) (ho : T.order ≤ k*k)
    (hs : ¬ (∀ i : Fin T.n, i.val < v → T.eps i = false))
    (ih : ∀ u, u < k → Trim.P u) (hf : Front T v 0 k v) : Covers T k := by
  refine join_P ht (by omega) (by omega) hvk ho hf ?_ (ih _ (by omega))
  intro hx
  have hn : v ≤ T.n := by
    apply Classical.byContradiction
    intro hn
    have := past ht (w:=0) (s:=v) (Or.inl (by omega))
    omega
  have he := has_long hn hs
  have paid := debit_uniform ht (s:=v) (by omega)
  rw [hq] at paid
  unfold debit at paid ⊢
  unfold longs at he
  omega

theorem mixed (fr : FrontRule) (br : BorrowRule) (thr : ThreeRule)
    (ht : Loose T) (hn : 2 ≤ T.n) (hm : 3 ≤ T.m) (ho : T.order ≤ k*k)
    (hv : 2 ≤ v) (hvk : v ≤ k) (hq : T.m+T.c = 2*k-v)
    (he : T.a + (T.eps ⟨0, by omega⟩).toNat ≤ v-2)
    (ih : ∀ u, u < k → Trim.P u) : Covers T k := by
  apply Wide.dispatch T k v ht hn hm ho hv hvk hq he ih
  intro hc enough hl hs
  have sh := has_short hv hl
  by_cases zero : T.c = 0
  · have hn' := enough zero
    have ha := ht.1
    by_cases two : ∃ i, i+1 < v ∧ bit T i + bit T (i+1) = 0
    · obtain ⟨i,hi,h⟩ := two
      obtain ⟨A,hA⟩ := consecutive T hi h
      exact no_loan ht hv hvk hq hc ho hs ih (fr ht hm hv hn' hvk hq hc (by omega) hA)
    obtain ⟨i,hi,h⟩ := sh
    obtain ⟨A,hA⟩ := one_short T 1 hv hi h (by omega)
    have e : v/2 ≤ longs T v := by
      rw [longs_eq hn']
      exact Radius.nonadjacent _ _ (fun j hj ↦ Nat.lt_of_not_ge fun eq ↦ two ⟨j,hj,by omega⟩)
    have room := loan_room ht hv hn' hvk zero hq ho e
    exact loan_close ht hv hn' hvk zero hq ho e (br ht hm hv hn' room hq zero hA)
  have ha := ht.1
  by_cases h : T.a = 0 ∨ 4 ≤ v
  · exact no_loan ht hv hvk hq hc ho hs ih (padded fr ht hm hv hvk hq (by omega) h sh)
  have e : v = 3 := by omega
  subst v
  apply thr T k ht hn hm ho hvk hq (by omega) (by omega) _ ih
  rw [bit,dif_pos (show 0 < T.n by omega)]
  omega

end Rake.Narrow
