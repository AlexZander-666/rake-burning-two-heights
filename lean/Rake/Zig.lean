import Rake.Slide
import Rake.Bridge

/-! Zig-zag radius permutation and free-capacity accounting. -/
namespace Rake.Direct
open Strip Slide
variable {n p m : Nat}

def zig (n i : Nat) := if i%2 = 0 then n-1-i/2 else i/2

theorem zig_lt {i : Nat} (hi : i < n) : zig n i < n := by unfold zig; split <;> omega

theorem zig_inj {i j : Nat} (hi : i < n) (hj : j < n) (h : zig n i = zig n j) :
    i = j := by
  unfold zig at h
  split at h <;> split at h <;> omega

theorem zig_onto {j : Nat} (h : j < n) : ∃ i : Fin n, zig n i = j := by
  by_cases e : 2*j+1 < n
  · exact ⟨⟨2*j+1,e⟩, by unfold zig; dsimp; split <;> omega⟩
  · refine ⟨⟨2*(n-1-j),by omega⟩, ?_⟩
    unfold zig; dsimp; split <;> omega

theorem total_zig (n : Nat) (f : Nat → Nat) :
    total (fun i : Fin n ↦ f (zig n i)) = total (fun i : Fin n ↦ f i) := by
  let a := fun i j : Fin n ↦ if zig n i = j.val then f j else 0
  have row (i : Fin n) : total (a i) = f (zig n i) := by
    rw [total_single (a i) ⟨zig n i, zig_lt i.isLt⟩ (by
      intro j hj; exact if_neg fun h ↦ hj (Fin.ext h.symm))]
    simp [a]
  have col (j : Fin n) : total (fun i ↦ a i j) = f j := by
    obtain ⟨k,hk⟩ := zig_onto j.isLt
    rw [total_single (fun i ↦ a i j) k (by
      intro i hi; exact if_neg fun he ↦ hi (Fin.ext (zig_inj i.isLt k.isLt (he.trans hk.symm))))]
    simp [a,hk]
  have := total_comm a
  simpa only [row,col] using this

theorem acc_shift (f : Nat → Nat) (i n : Nat) :
    acc f (i+n) = acc f i + acc (fun j ↦ f (i+j)) n := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [← Nat.add_assoc, acc, ih, acc, Nat.add_assoc]

theorem acc_total (f : Nat → Nat) (n : Nat) :
    acc f n = total (fun i : Fin n ↦ f i) := by
  induction n generalizing f with
  | zero => simp [acc,total]
  | succ n ih =>
    rw [total_succ]
    have h := acc_shift f 1 n
    rw [Nat.add_comm 1 n, ih] at h
    simpa [acc,Nat.add_comm] using h

theorem sum_zig (n : Nat) (f : Nat → Nat) :
    acc (fun i ↦ f (zig n i)) n = acc f n := by
  rw [acc_total, acc_total, total_zig]

theorem acc_add (f g : Nat → Nat) (n : Nat) :
    acc (fun i ↦ f i + g i) n = acc f n + acc g n := by
  rw [acc_total, acc_total f, acc_total g, total_add (fun i : Fin n ↦ f i) (fun i ↦ g i)]

theorem acc_eq {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) : acc f n = acc g n :=
  Nat.le_antisymm (acc_mono fun i hi ↦ Nat.le_of_eq (h i hi))
    (acc_mono fun i hi ↦ Nat.le_of_eq (h i hi).symm)

theorem cap_sum (n : Nat) : acc Radius.cap n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [acc, ih, Radius.cap, Nat.succ_mul n, Nat.mul_succ n n]
    omega

theorem gate_cost (p n : Nat) :
    p*p + acc (fun i ↦ Radius.cap (p+zig n i)) n = (p+n)*(p+n) := by
  rw [sum_zig n (fun i ↦ Radius.cap (p+i)), ← cap_sum p, ← acc_shift, cap_sum]

theorem payment (hm : m < 2*n) (hp : n ≤ p) :
    p*p ≤ acc (Layout.pay (2*p-(m+1))) p +
      acc (fun i ↦ min (m-1) (2*zig n i+1)) n := by
  rw [sum_zig n (fun j ↦ min (m-1) (2*j+1))]
  let a := p-n
  let f := Layout.pay (2*p-(m+1))
  have e : a+n = p := by unfold a; omega
  have lo : acc Radius.cap a ≤ acc f a := by
    apply acc_mono; intro i hi; unfold f Layout.pay Radius.cap; omega
  have hi : acc (fun j ↦ Radius.cap (a+j)) n ≤
      acc (fun j ↦ f (a+j)) n + acc (fun j ↦ min (m-1) (2*j+1)) n := by
    rw [← acc_add]
    apply acc_mono
    intro j hj
    unfold f Layout.pay Radius.cap
    omega
  have h := acc_shift Radius.cap a n
  have g := acc_shift f a n
  rw [e, cap_sum] at h
  rw [e] at g
  change _ ≤ acc f p + _
  omega

end Rake.Direct
