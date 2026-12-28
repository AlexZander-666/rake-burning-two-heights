import Std

/-!
Arithmetic for the two-column allocation of radii in §§3.1, 3.3 and 7.3.
All intervals are half-open. The initial lower endpoint z is 0 in P and 1 in Q.
-/
namespace Rake.Radius

def K (k n : Nat) := k - 2*n
def j (k n m : Nat) := min (K k n) ((m-1)/2-k)
def L (k n m : Nat) := 2*(k+j k n m)
def cap (r : Nat) := 2*r+1
def cost (rs : List Nat) := (rs.map cap).sum
def interval (a b : Nat) := List.range' a (b-a)
def lo (s i : Nat) := s+i
def hi (k i : Nat) := k-1-i
def rem (z k n s : Nat) := interval z s ++ interval (s+n) (k-n)
def Used (k n s r : Nat) := ∃ i, i < n ∧ (r = lo s i ∨ r = hi k i)

variable {a b r k n s z i t m N : Nat}

theorem mem_interval : r ∈ interval a b ↔ a ≤ r ∧ r < b := by
  simp only [interval, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨ha, hb⟩
    exact ⟨r-a, by omega, by omega⟩

theorem cost_append (rs ts : List Nat) : cost (rs ++ ts) = cost rs + cost ts := by
  simp [cost, List.sum_append]

theorem cost_range (a len : Nat) :
    cost (List.range' a len) + a*a = (a+len)*(a+len) := by
  induction len with
  | zero => simp [cost]
  | succ len ih =>
    rw [List.range'_1_concat, cost_append]
    have he : cost [a+len] = 2*(a+len)+1 := by simp [cost, cap]
    rw [he]
    have aux : (a+len.succ)*(a+len.succ) =
        (a+len)*(a+len) + (2*(a+len)+1) := by grind
    rw [aux, ← ih]
    omega

theorem cost_interval (hab : a ≤ b) : cost (interval a b) + a*a = b*b := by
  simpa only [interval, Nat.add_sub_of_le hab] using cost_range a (b-a)

/-- Pair the n increasing radii from s with the n decreasing radii from k-1. -/
structure Fits (z k n s : Nat) : Prop where
  left : z ≤ s
  room : s + 2*n ≤ k

namespace Fits

theorem bounds (h : Fits z k n s) (hi' : i < n) :
    z ≤ lo s i ∧ lo s i < s+n ∧ s+n ≤ k-n ∧ k-n ≤ hi k i ∧ hi k i < k := by
  obtain ⟨_, _⟩ := h
  unfold lo hi
  omega

theorem lower_inj (e : lo s i = lo s t) : i = t := by exact Nat.add_left_cancel e

theorem upper_inj (h : Fits z k n s) (hi' : i < n) (ht : t < n)
    (e : hi k i = hi k t) : i = t := by
  have := h.room
  unfold hi at e
  omega

theorem separate (h : Fits z k n s) (hi' : i < n) (ht : t < n) :
    lo s i < hi k t := by
  have := h.bounds hi'
  have := h.bounds ht
  omega

theorem pair_cap (h : Fits z k n s) (hi' : i < n) :
    cap (lo s i) + cap (hi k i) = 2*(k+s) := by
  have := h.room
  unfold cap lo hi
  omega

theorem used_iff (h : Fits z k n s) :
    Used k n s r ↔ (s ≤ r ∧ r < s+n) ∨ (k-n ≤ r ∧ r < k) := by
  have := h.room
  unfold Used lo hi
  constructor
  · rintro ⟨i, hi', rfl | rfl⟩ <;> omega
  · rintro (he | he)
    · exact ⟨r-s, by omega, Or.inl (by omega)⟩
    · exact ⟨k-1-r, by omega, Or.inr (by omega)⟩

theorem rem_iff (h : Fits z k n s) :
    r ∈ rem z k n s ↔ r ∈ interval z k ∧ ¬ Used k n s r := by
  obtain ⟨h₁, h₂⟩ := h
  simp only [rem, List.mem_append, mem_interval, (Fits.mk h₁ h₂).used_iff]
  omega

theorem nodup_rem (z k n s : Nat) : (rem z k n s).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_range', List.nodup_range', ?_⟩
  intro a ha b hb
  change a ∈ interval z s at ha
  change b ∈ interval (s+n) (k-n) at hb
  rw [mem_interval] at ha hb
  omega

theorem length_rem (h : Fits z k n s) :
    (rem z k n s).length + 2*n + z = k := by
  obtain ⟨_, _⟩ := h
  simp only [rem, interval, List.length_append, List.length_range']
  omega

theorem cost_rem (h : Fits z k n s) :
    cost (rem z k n s) + n*(2*(k+s)) + z*z = k*k := by
  have h₁ := cost_interval h.left
  have hr := h.room
  have h₂ := cost_interval (show s+n ≤ k-n by omega)
  have h₃ : (k-n)*(k-n) + n*(2*(k+s)) + s*s = k*k + (s+n)*(s+n) := by
    have he : k = (k-n)+n := by omega
    generalize k-n = w at he ⊢
    rw [he]
    grind
  rw [rem, cost_append]
  omega

theorem at_K (k n z : Nat) : rem z k n (K k n) = interval z (K k n) := by
  have hs : k-n-(K k n+n) = 0 := by unfold K; omega
  simp [rem, interval, hs]

end Fits

/-- Paying for a suffix of t radii. -/
theorem suffix_cost (ht : t ≤ k) :
    k*k = (k-t)*(k-t) + t*(2*k-t) := by
  have h : k = k-t+t := by omega
  have e : 2*k-t = 2*(k-t)+t := by omega
  rw [e]
  generalize k-t = w at h ⊢
  rw [h]
  grind

theorem suffix_budget {H : Nat} (ht : t ≤ k) (hN : N ≤ k*k)
    (hH : t*(2*k-t) ≤ H) : N-H ≤ (k-t)*(k-t) := by
  have := suffix_cost ht
  omega

theorem room_of_order (hn : 0 < n) (hm : 2*k < m) (hN : n*m ≤ k*k) :
    2*n < k := by
  have h : (2*n)*k = n*(2*k) := by grind
  have := Nat.mul_lt_mul_of_pos_left hm hn
  exact Nat.lt_of_mul_lt_mul_right (show (2*n)*k < k*k by omega)

theorem j_le (k n m : Nat) : j k n m ≤ K k n := by unfold j; omega

theorem j_shift (k n v : Nat) (hv : 1 ≤ v) :
    j k n (2*k+v) = min (K k n) ((v-1)/2) := by
  unfold j
  omega

theorem trim_fits (hr : 2*n < k) (hz : z ≤ 1) (hm : 2*k+2*z < m) :
    Fits z k n (j k n m) := by
  constructor <;> unfold j K <;> omega

theorem trim_lt (hm : 2*k < m) (n : Nat) : L k n m < m := by
  unfold L j
  omega

theorem trim_tooth (hm : 2*k < m) (n e : Nat) :
    (m-L k n m) + e ≥ 1 ∧
    m+e = (m-L k n m)+e + L k n m ∧
    (m+e-1) = ((m-L k n m)+e-1) + L k n m := by
  have := trim_lt hm n
  omega

theorem trim_count (hm : 2*k < m) (n X : Nat) :
    n*m+X = (n*(m-L k n m)+X) + n*L k n m := by
  have he : m-L k n m+L k n m = m := by have := trim_lt hm n; omega
  have := congrArg (n * ·) he
  rw [Nat.mul_add] at this
  omega

theorem trim_small (hm : 2*k < m) (hj : j k n m < K k n) :
    m-L k n m = 1 ∨ m-L k n m = 2 := by
  unfold L j
  unfold j at hj
  omega

theorem trim_height {e : Nat} (he : e ≤ 1) (hm : 2*k < m) (hj : j k n m < K k n) :
    (m-L k n m)+e-1 ≤ 2 := by
  have := trim_small hm hj
  omega

theorem trim_budget (hf : Fits z k n (j k n m)) (hN : N+z*z ≤ k*k) :
    N-n*L k n m ≤ cost (rem z k n (j k n m)) := by
  have := hf.cost_rem
  unfold L
  omega

theorem full_payment (hr : 2*n ≤ k) :
    n*(2*(k+K k n)) + K k n*K k n = k*k := by
  have h : k = K k n + 2*n := by unfold K; omega
  generalize K k n = w at h ⊢
  rw [h]
  grind

theorem trim_exact (hr : 2*n ≤ k) (hj : j k n m = K k n) :
    n*L k n m = k*k - K k n*K k n := by
  have := full_payment hr
  rw [L, hj]
  omega

theorem q_eq (k : Nat) : k*(k-1) = k*k-k := by rw [Nat.mul_sub, Nat.mul_one]

theorem q_add (k : Nat) : k*(k-1)+k = k*k := by
  cases k with
  | zero => rfl
  | succ k => simp only [Nat.succ_sub_one]; grind

theorem trim_recur {E : Nat} (hr : 2*n ≤ k) (hj : j k n m = K k n)
    (hN : N+E ≤ k*k) (hmin : n*m ≤ N) (hm : 2*k < m) :
    N-n*L k n m+E ≤ K k n*K k n := by
  have he := trim_exact hr hj
  have hp := Nat.mul_le_mul_left n (Nat.le_of_lt (trim_lt hm n))
  have := full_payment hr
  rw [L, hj] at he hp ⊢
  omega

theorem trim_recur_Q {E : Nat} (hr : 2*n ≤ k) (hj : j k n m = K k n)
    (hN : N+E ≤ k*k) (hmin : n*m ≤ N) (hm : 2*k < m) (hE : K k n ≤ E) :
    N-n*L k n m ≤ K k n*(K k n-1) := by
  have := trim_recur hr hj hN hmin hm
  rw [q_eq]
  omega

/-- Both recursive cases strictly decrease the budget. -/
theorem K_bounds (hn : 0 < n) (hr : 2*n < k) : 0 < K k n ∧ K k n < k := by
  unfold K
  omega

/-- §3.1 with all lower radii available. -/
theorem trim_P (hn : 0 < n) (hm : 2*k < m) (hmin : n*m ≤ N) (hN : N ≤ k*k) :
    Fits 0 k n (j k n m) ∧ 0 < K k n ∧ K k n < k ∧ L k n m < m ∧
    ((j k n m < K k n ∧ m-L k n m ≤ 2 ∧
      N-n*L k n m ≤ cost (rem 0 k n (j k n m))) ∨
    (j k n m = K k n ∧ rem 0 k n (j k n m) = interval 0 (K k n) ∧
      N-n*L k n m ≤ K k n*K k n)) := by
  have hr := room_of_order hn hm (Nat.le_trans hmin hN)
  obtain ⟨hp, hd⟩ := K_bounds hn hr
  have hf := trim_fits (z := 0) (m := m) hr (by decide) (by omega)
  refine ⟨hf, hp, hd, trim_lt hm n, ?_⟩
  rcases Nat.lt_or_eq_of_le (j_le k n m) with hj | hj
  · have := trim_small hm hj
    exact Or.inl ⟨hj, by omega, trim_budget hf hN⟩
  · exact Or.inr ⟨hj, by rw [hj, Fits.at_K], trim_recur (E := 0) (by omega) hj hN hmin hm⟩

/-- A common result type for long teeth in Q and after lending radius zero. -/
def ReducedQ (k n m N : Nat) : Prop :=
  Fits 1 k n (j k n m) ∧ 0 < K k n ∧ K k n < k ∧ L k n m < m ∧
    ((j k n m < K k n ∧ m-L k n m ≤ 2 ∧
      N-n*L k n m ≤ cost (rem 1 k n (j k n m))) ∨
    (j k n m = K k n ∧ rem 1 k n (j k n m) = interval 1 (K k n) ∧
      N-n*L k n m ≤ K k n*(K k n-1)))

theorem trim_reserved {E : Nat} (hn : 0 < n) (hm : 2*k+2 < m)
    (hmin : n*m ≤ N) (hN : N+E ≤ k*k) (hE : 1 ≤ E) (hjE : j k n m ≤ E) :
    ReducedQ k n m N := by
  have hr := room_of_order hn (show 2*k < m by omega) (show n*m ≤ k*k by omega)
  obtain ⟨hp, hd⟩ := K_bounds hn hr
  have hf := trim_fits (z := 1) (m := m) hr (by decide) (by omega)
  have hm' : 2*k < m := by omega
  refine ⟨hf, hp, hd, trim_lt hm' n, ?_⟩
  rcases Nat.lt_or_eq_of_le (j_le k n m) with hj | hj
  · have := trim_small hm' hj
    exact Or.inl ⟨hj, by omega, trim_budget hf (by omega)⟩
  · exact Or.inr ⟨hj, by rw [hj, Fits.at_K],
      trim_recur_Q (by omega) hj hN hmin hm' (by omega)⟩

theorem trim_Q (hn : 0 < n) (hm : 2*k+2 < m) (hmin : n*m ≤ N)
    (hN : N ≤ k*(k-1)) : ReducedQ k n m N := by
  have he := q_add k
  have hr := room_of_order hn (show 2*k < m by omega) (show n*m ≤ k*k by omega)
  have hd := (K_bounds hn hr).2
  exact trim_reserved (E := k) hn hm hmin (by omega) (by omega)
    (Nat.le_trans (j_le k n m) (Nat.le_of_lt hd))

/-- The farthest n pairs use exactly the 2n largest radii. -/
theorem top_pairs (hr : 2*n < k) :
    Fits 1 k n (K k n) ∧
    (∀ r, Used k n (K k n) r ↔ r ∈ interval (K k n) k) ∧
    (∀ i, i < n → cap (lo (K k n) i) + cap (hi k i) = 4*(k-n)) := by
  have hf : Fits 1 k n (K k n) := by constructor <;> unfold K <;> omega
  refine ⟨hf, ?_, ?_⟩
  · intro r
    rw [hf.used_iff, mem_interval]
    unfold K
    omega
  · intro i hi'
    rw [hf.pair_cap hi']
    unfold K
    omega

theorem tight_count (hk : K k n = 1) : n*(2*k+2)+1 = k*k := by
  have he : k = 2*n+1 := by unfold K at hk; omega
  rw [he]
  grind

/-- §7.3. The lower bound on E is also valid for an odd prefix. -/
theorem prefix_surplus {v E : Nat} (hv : 2 ≤ v) (hE : v/2 ≤ E) :
    1 ≤ E ∧ (v-1)/2 ≤ E := by omega

theorem borrow_budget {v E : Nat} (hv : 2 ≤ v) (hv' : v ≤ k) (hE : v/2 ≤ E)
    (hN : v*(2*k-v)+E+N ≤ k*k) :
    1 ≤ k-v ∧ 2*k-v = 2*(k-v)+v ∧ N+E ≤ (k-v)*(k-v) ∧
    (∀ r, r ∈ interval 1 (k-v) ↔ r ∈ interval 0 k ∧ r ≠ 0 ∧
      r ∉ interval (k-v) k) := by
  have := suffix_cost hv'
  have hpos : 1 ≤ k-v := by
    apply Classical.byContradiction
    intro he
    have hz : k-v = 0 := by omega
    rw [hz] at this
    omega
  refine ⟨hpos, by omega, by omega, ?_⟩
  intro r
  simp only [mem_interval]
  omega

/-- For v = 2, d is the actual number of long teeth in the suffix. -/
theorem borrow_two {d E : Nat} (hn : 0 < n) (hE : 1 ≤ E)
    (hN : n*(2*k+2)+d+E ≤ k*k) :
    0 < K k n ∧ Fits 1 k n (K k n) ∧
    ((K k n = 1 ∧ d = 0 ∧ 4*(k-n) = 2*k+2) ∨
    (2 ≤ K k n ∧ 2*k+3 ≤ 4*(k-n))) := by
  have hr := room_of_order (k := k) (m := 2*k+2) hn (by omega) (by omega)
  have hp := (K_bounds hn hr).1
  refine ⟨hp, (top_pairs hr).1, ?_⟩
  by_cases he : K k n = 1
  · have := tight_count he
    exact Or.inl ⟨he, by omega, by unfold K at he; omega⟩
  · exact Or.inr ⟨by omega, by unfold K at he hp; omega⟩

theorem borrow_many {v E : Nat} (hn : 0 < n) (hv : 3 ≤ v) (hE : v/2 ≤ E)
    (hmin : n*(2*k+v) ≤ N) (hN : N+E ≤ k*k) :
    j k n (2*k+v) = min (K k n) ((v-1)/2) ∧ ReducedQ k n (2*k+v) N := by
  have hj := j_shift k n v (by omega)
  exact ⟨hj, trim_reserved hn (by omega) hmin hN (by omega) (by omega)⟩

/-- Number of long teeth in a prefix, with bits supplied as a function. -/
def ones (e : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ones e i + e i

theorem nonadjacent (e : Nat → Nat) (v : Nat)
    (ha : ∀ i, i+1 < v → 1 ≤ e i + e (i+1)) : v/2 ≤ ones e v := by
  match v with
  | 0 => simp
  | 1 => simp
  | v+2 =>
    have hlast := ha v (by omega)
    have hprefix := nonadjacent e v (fun i hi' ↦ ha i (by omega))
    rw [ones, ones]
    omega

theorem all_short {e : Nat → Nat} (h : ones e n = 0) (hi' : i < n) : e i = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ones] at h
    by_cases he : i = n
    · subst i; omega
    · exact ih (by omega) (by omega)

/-- Actual order of teeth 0 through n-1 with no horizontal gaps or tails. -/
def teeth (m : Nat) (e : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => teeth m e i + (m+e i)

theorem teeth_count (m n : Nat) (e : Nat → Nat) :
    teeth m e n = n*m + ones e n := by
  induction n with
  | zero => simp [teeth, ones]
  | succ n ih => rw [teeth, ones, ih, Nat.succ_mul]; omega

theorem actual_trim (hm : 2*k < m) (n X : Nat) (e : Nat → Nat) :
    teeth m e n + X = teeth (m-L k n m) e n + X + n*L k n m := by
  rw [teeth_count, teeth_count, Nat.add_assoc, Nat.add_assoc (n*(m-L k n m))]
  exact trim_count hm n (ones e n+X)

theorem teeth_split (v : Nat) (m n : Nat) (e : Nat → Nat) :
    teeth m e (v+n) = teeth m e v + teeth m (fun i ↦ e (v+i)) n := by
  induction n with
  | zero => simp [teeth]
  | succ n ih => rw [← Nat.add_assoc, teeth, ih]; simp only [teeth, Nat.add_assoc]

theorem borrow_prefix (e : Nat → Nat) {v : Nat} (hv : 2 ≤ v) (hv' : v ≤ k)
    (ha : ∀ i, i+1 < v → 1 ≤ e i+e (i+1))
    (hN : teeth (2*k-v) e (v+n) ≤ k*k) :
    1 ≤ k-v ∧ v/2 ≤ ones e v ∧
    teeth (2*(k-v)+v) (fun i ↦ e (v+i)) n + ones e v ≤ (k-v)*(k-v) := by
  rw [teeth_split v, teeth_count (2*k-v) v] at hN
  have he := nonadjacent e v ha
  obtain ⟨hp, hm, hb, _⟩ := borrow_budget hv hv' he hN
  rw [hm] at hb
  exact ⟨hp, he, hb⟩

theorem borrow_two_each {e : Nat → Nat} {E : Nat} (hn : 0 < n)
    (hE : 1 ≤ E) (hN : teeth (2*k+2) e n+E ≤ k*k) (hi' : i < n) (he : e i ≤ 1) :
    2*k+2+e i ≤ cap (lo (K k n) i) + cap (hi k i) := by
  rw [teeth_count] at hN
  obtain ⟨hp, hf, hd⟩ := borrow_two hn hE hN
  rw [hf.pair_cap hi']
  rcases hd with ⟨_, hz, _⟩ | ⟨_, _⟩
  · have := all_short hz hi'
    omega
  · omega

/-! Further budget checks in §3.3. -/

theorem q_base (hk : k ≤ 1) (hN : N ≤ k*(k-1)) : N = 0 := by
  rw [show k-1 = 0 by omega, Nat.mul_zero] at hN
  omega

theorem q_capacity (hk : 1 ≤ k) (hN : N ≤ k*(k-1)) :
    N ≤ cost (interval 1 k) := by
  have := cost_interval hk
  have := q_add k
  omega

theorem q_room (hk : 1 ≤ k) (hm : 2*k-1 ≤ m) (hN : n*m ≤ k*(k-1)) :
    2*n < k := by
  have hc : 2*(k*(k-1))+k = k*(2*k-1) := by
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.succ_sub_one, show 2*k.succ-1 = 2*k+1 by omega]
      grind
  have h₁ := Nat.mul_le_mul_left n hm
  have h₂ : (2*n)*(2*k-1) = 2*(n*(2*k-1)) := by rw [Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_right (show (2*n)*(2*k-1) < k*(2*k-1) by omega)

theorem q_pairs (hk : 2 ≤ k) (hm : 2*k-1 ≤ m) (hm' : m ≤ 2*k+2)
    (hN : n*m ≤ k*(k-1)) :
    Fits 1 k n (K k n) ∧ m+1 ≤ 4*(k-n) := by
  have hr := q_room (by omega) hm hN
  refine ⟨(top_pairs hr).1, ?_⟩
  by_cases h : m = 2*k+2
  · by_cases h' : K k n = 1
    · have := tight_count h'
      have := q_add k
      rw [h] at hN
      omega
    · unfold K at h'
      omega
  · omega

theorem q_charge (ht : t < k) :
    (k-t)*(k-t-1)+t*(2*k-t-1) = k*(k-1) := by
  have h := suffix_cost (Nat.le_of_lt ht)
  have h₁ := q_add (k-t)
  have h₂ := q_add k
  have h₃ : t*(2*k-t-1) + t = t*(2*k-t) := by
    rw [← Nat.mul_succ, show (2*k-t-1).succ = 2*k-t by omega]
  omega

theorem q_middle (hm : k ≤ m) (hm' : m ≤ 2*k-2) (hk : 2 ≤ k)
    (ht : t = 2*k-m-1) (hN : N ≤ k*(k-1)) :
    1 ≤ t ∧ t < k ∧ 1 ≤ k-t ∧ k-t < k ∧
    m+1 = 2*k-t ∧ N-t*m ≤ (k-t)*(k-t-1) := by
  have hp : t < k := by omega
  have h := q_charge hp
  rw [show 2*k-t-1 = m by omega] at h
  exact ⟨by omega, hp, by omega, by omega, by omega, by omega⟩

theorem q_single {H : Nat} (hk : 2 ≤ k) (hN : N ≤ k*(k-1)) (hH : 2*k-2 ≤ H) :
    N-H ≤ (k-1)*(k-2) := by
  have h := q_charge (k := k) (t := 1) (by omega)
  rw [Nat.one_mul, Nat.sub_sub, Nat.sub_sub, show 1+1 = 2 by rfl] at h
  omega

/-- A shortest prefix reaching 2k-2 has this size bound. -/
theorem q_prefix_size {H x : Nat} (hl : H < 2*k-2) (hx : x ≤ m+1) :
    H+x ≤ 2*k+m-2 ∧ H+x-(m-1) ≤ 2*k-1 := by omega

/-- Two teeth overshooting the largest single ball force the padding case. -/
theorem q_two {e₀ e₁ : Nat} (hm : m ≤ k-1) (he₀ : e₀ ≤ 1) (he₁ : e₁ ≤ 1)
    (hk : 2 ≤ k) (hbig : 2*k-1 < (m+e₀)+(m+e₁))
    (hN : n*m+e₀+e₁ ≤ k*(k-1)) :
    m = k-1 ∧ e₀ = 1 ∧ e₁ = 1 ∧ n ≤ k-1 ∧
    (k-1)*(k+1) = cost (interval 1 k) := by
  have he : m = k-1 := by omega
  rw [he] at hN
  have hn := Nat.lt_of_mul_lt_mul_right (show n*(k-1) < k*(k-1) by omega)
  have hc := cost_interval (show 1 ≤ k by omega)
  have h : (k-1)*(k+1)+1 = k*k := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.succ_sub_one]; grind
  omega

/-- Complete arithmetic split in §7.3. The remaining teeth retain their original bit order. -/
theorem borrowed (e : Nat → Nat) {v : Nat} (hv : 2 ≤ v) (hv' : v ≤ k)
    (ha : ∀ i, i+1 < v → 1 ≤ e i+e (i+1))
    (he : ∀ i, i < v+n → e i ≤ 1) (hN : teeth (2*k-v) e (v+n) ≤ k*k) :
    let h := k-v
    let f := fun i ↦ e (v+i)
    let M := teeth (2*h+v) f n
    1 ≤ h ∧ M+ones e v ≤ h*h ∧
    (n = 0 ∨
      (v = 2 ∧ Fits 1 h n (K h n) ∧
        ∀ i, i < n → 2*h+v+f i ≤ cap (lo (K h n) i) + cap (hi h i)) ∨
      (3 ≤ v ∧ ReducedQ h n (2*h+v) M)) := by
  dsimp only
  obtain ⟨hp, hE, hb⟩ := borrow_prefix e hv hv' ha hN
  refine ⟨hp, hb, ?_⟩
  by_cases hn : n = 0
  · exact Or.inl hn
  have hn' : 0 < n := by omega
  by_cases hv₂ : v = 2
  · subst v
    have hc := hb
    rw [teeth_count] at hc
    have hE' : 1 ≤ ones e 2 := by omega
    refine Or.inr (Or.inl ⟨rfl, (borrow_two hn' hE' hc).2.1, ?_⟩)
    intro i hi'
    exact borrow_two_each hn' hE' hb hi' (he (2+i) (by omega))
  · have hv₃ : 3 ≤ v := by omega
    refine Or.inr (Or.inr ⟨hv₃, (borrow_many hn' hv₃ hE ?_ hb).2⟩)
    rw [teeth_count]
    omega


/-- A ball centered at base+r+1 covers depths base+1 through base+2r+1. -/
theorem slice {base d r : Nat} (hd : base < d) (hu : d ≤ base+cap r) :
    d ≤ base+r+1+r ∧ base+r+1 ≤ d+r := by
  unfold cap at hu
  omega

/-- Exact discrete distance on one tooth. -/
def dist (a b : Nat) := (a-b)+(b-a)

/-- Two consecutive slices have centers inside the removed part of the same tooth.
The first (smaller) radius is assigned the tip. -/
theorem trim_centers {e : Nat} (hf : Fits z k n (j k n m)) (hm : 2*k < m)
    (hi' : i < n) :
    let a := lo (j k n m) i
    let b := hi k i
    let H := m+e-1
    let B := (m-L k n m)+e-1
    ∃ ca cb, B < ca ∧ ca ≤ H ∧ B < cb ∧ cb ≤ H ∧
      (∀ d, B < d → d ≤ H → dist d ca ≤ a ∨ dist d cb ≤ b) ∧
      ca+a = H ∧ cb+b = B+cap b ∧ cb+b+1 = ca-a := by
  dsimp only
  have ht := (trim_tooth hm n e).2.2
  have hpair := hf.pair_cap hi'
  change cap (lo (j k n m) i) + cap (hi k i) = L k n m at hpair
  let B := (m-L k n m)+e-1
  let a := lo (j k n m) i
  let b := hi k i
  have he : m+e-1 = B+cap b+cap a := by unfold B a b; omega
  refine ⟨B+cap b+a+1, B+b+1, ?_⟩
  change B < B+cap b+a+1 ∧ B+cap b+a+1 ≤ m+e-1 ∧ B < B+b+1 ∧ B+b+1 ≤ m+e-1 ∧
    (∀ d, B < d → d ≤ m+e-1 → dist d (B+cap b+a+1) ≤ a ∨ dist d (B+b+1) ≤ b) ∧
    B+cap b+a+1+a = m+e-1 ∧ B+b+1+b = B+cap b ∧ B+b+1+b+1 = B+cap b+a+1-a
  unfold cap at he ⊢
  refine ⟨by omega, by omega, by omega, by omega, ?_, by omega, by omega, by omega⟩
  intro d hd hu
  unfold dist
  omega

end Rake.Radius

/- Trust audit for every exported theorem. -/
#print axioms Rake.Radius.mem_interval
#print axioms Rake.Radius.cost_append
#print axioms Rake.Radius.cost_range
#print axioms Rake.Radius.cost_interval
#print axioms Rake.Radius.Fits.bounds
#print axioms Rake.Radius.Fits.lower_inj
#print axioms Rake.Radius.Fits.upper_inj
#print axioms Rake.Radius.Fits.separate
#print axioms Rake.Radius.Fits.pair_cap
#print axioms Rake.Radius.Fits.used_iff
#print axioms Rake.Radius.Fits.rem_iff
#print axioms Rake.Radius.Fits.nodup_rem
#print axioms Rake.Radius.Fits.length_rem
#print axioms Rake.Radius.Fits.cost_rem
#print axioms Rake.Radius.Fits.at_K
#print axioms Rake.Radius.suffix_cost
#print axioms Rake.Radius.suffix_budget
#print axioms Rake.Radius.room_of_order
#print axioms Rake.Radius.j_le
#print axioms Rake.Radius.j_shift
#print axioms Rake.Radius.trim_fits
#print axioms Rake.Radius.trim_lt
#print axioms Rake.Radius.trim_tooth
#print axioms Rake.Radius.trim_count
#print axioms Rake.Radius.trim_small
#print axioms Rake.Radius.trim_height
#print axioms Rake.Radius.trim_budget
#print axioms Rake.Radius.full_payment
#print axioms Rake.Radius.trim_exact
#print axioms Rake.Radius.q_eq
#print axioms Rake.Radius.q_add
#print axioms Rake.Radius.trim_recur
#print axioms Rake.Radius.trim_recur_Q
#print axioms Rake.Radius.K_bounds
#print axioms Rake.Radius.trim_P
#print axioms Rake.Radius.trim_reserved
#print axioms Rake.Radius.trim_Q
#print axioms Rake.Radius.top_pairs
#print axioms Rake.Radius.tight_count
#print axioms Rake.Radius.prefix_surplus
#print axioms Rake.Radius.borrow_budget
#print axioms Rake.Radius.borrow_two
#print axioms Rake.Radius.borrow_many
#print axioms Rake.Radius.nonadjacent
#print axioms Rake.Radius.all_short
#print axioms Rake.Radius.teeth_count
#print axioms Rake.Radius.actual_trim
#print axioms Rake.Radius.teeth_split
#print axioms Rake.Radius.borrow_prefix
#print axioms Rake.Radius.borrow_two_each
#print axioms Rake.Radius.q_base
#print axioms Rake.Radius.q_capacity
#print axioms Rake.Radius.q_room
#print axioms Rake.Radius.q_pairs
#print axioms Rake.Radius.q_charge
#print axioms Rake.Radius.q_middle
#print axioms Rake.Radius.q_single
#print axioms Rake.Radius.q_prefix_size
#print axioms Rake.Radius.q_two
#print axioms Rake.Radius.borrowed
#print axioms Rake.Radius.slice
#print axioms Rake.Radius.trim_centers
