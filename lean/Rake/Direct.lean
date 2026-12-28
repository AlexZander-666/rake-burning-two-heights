import Rake.DirectOne
import Rake.DirectTwo

namespace Rake.Direct

theorem room (T : Tree) (k : Nat) (ht : T.legal) (ho : T.order ≤ k*k)
    (hk : 2 ≤ k) (ha : 2*k ≤ T.a + (T.m+1)) : 2*T.n ≤ k := by
  have h1 := Nat.mul_le_mul_left T.n (show 2*k-1 ≤ T.m+T.a by omega)
  rw [Nat.mul_add T.n T.m] at h1
  have h2 := Nat.mul_le_mul_left (T.n-1) (Nat.le_trans ht.1 ht.2.1)
  have h3 : T.n*T.a = (T.n-1)*T.a + T.a := by
    conv => lhs; lhs; rw [← Nat.sub_add_cancel ht.2.2.1]
    rw [Nat.succ_mul]
  unfold Tree.order at ho
  have bound : T.n*(2*k-1) ≤ k*k := by omega
  apply Classical.byContradiction
  intro h
  have base := Nat.mul_le_mul_right (2*k-1) (show k+1 ≤ 2*T.n by omega)
  rw [Nat.succ_mul, Nat.mul_assoc] at base
  have e : k*(2*k-1) + k = 2*(k*k) := by
    calc
      _ = k * (2*k-1+1) := (Nat.mul_succ ..).symm
      _ = k * (2*k) := by rw [Nat.sub_add_cancel (show 1 ≤ 2*k by omega)]
      _ = 2*(k*k) := by rw [Nat.mul_left_comm]
  omega

theorem cover (T : Tree) (k : Nat) (ht : T.legal) (ho : T.order ≤ k*k)
    (hm : 3 ≤ T.m) (hu : T.m ≤ 2*k) (ha : 2*k ≤ T.a + (T.m+1)) : Covers T k := by
  have hn := room T k ht ho (by omega) ha
  by_cases h : 2*(k-T.n) ≤ T.m
  · exact DirectTwo.cover T k ht ho hn h hu
  have eq : k-T.n+T.n = k := by omega
  have d : Setup T (k-T.n) := ⟨ht,by rwa [eq],by omega,by omega,
    by omega, by have := ht.1; omega⟩
  simpa only [eq] using d.cover

#print axioms cover
end Rake.Direct
