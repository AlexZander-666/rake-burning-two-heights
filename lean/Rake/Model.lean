import Std

/-! The ordered two-height rake, in spine/depth coordinates. -/
namespace Rake

abbrev Point := Nat × Nat

structure Tree where
  a : Nat
  b : Nat
  c : Nat
  m : Nat
  n : Nat
  eps : Fin n → Bool

namespace Tree
variable (T : Tree)

def legal : Prop := T.a ≤ T.b ∧ T.b ≤ T.c ∧ 1 ≤ T.n ∧ 1 ≤ T.m

def gate (i : Fin T.n) := T.a + i.val * (T.c + 1)
def height (i : Fin T.n) := T.m - 1 + (T.eps i).toNat
def spine := T.a + T.b + T.n + (T.n - 1) * T.c
def order := T.a + T.b + (T.n - 1) * T.c + T.n * T.m +
  (List.ofFn fun i ↦ (T.eps i).toNat).sum

def vertex (p : Point) : Prop :=
  p.1 < T.spine ∧ (p.2 = 0 ∨ ∃ i, T.gate i = p.1 ∧ p.2 ≤ T.height i)

theorem gate_inside (i : Fin T.n) : T.gate i < T.spine := by
  have h := Nat.mul_le_mul_right T.c (show i.val ≤ T.n - 1 by omega)
  unfold gate spine
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem gate_unique {i j : Fin T.n} (h : T.gate i = T.gate j) : i = j := by
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos T.c) (Nat.add_left_cancel h))

theorem nonempty (h : T.legal) : T.vertex (0,0) := by
  exact ⟨by have := h.2.2.1; change 0 < T.spine; unfold spine; omega, Or.inl rfl⟩

theorem down {p : Point} (hp : T.vertex p) {d : Nat} (hd : d ≤ p.2) :
    T.vertex (p.1,d) := by
  refine ⟨hp.1, ?_⟩
  rcases hp.2 with h | ⟨i, hi, h⟩
  · exact Or.inl (Nat.eq_zero_of_le_zero (h ▸ hd))
  · exact Or.inr ⟨i, hi, Nat.le_trans hd h⟩

end Tree

def gap (x y : Nat) := x - y + (y - x)
def dist (p q : Point) :=
  if p.1 = q.1 then gap p.2 q.2 else p.2 + gap p.1 q.1 + q.2

def edge (p q : Point) : Prop :=
  (p.1 = q.1 ∧ gap p.2 q.2 = 1) ∨ (p.2 = 0 ∧ q.2 = 0 ∧ gap p.1 q.1 = 1)

theorem edge_iff (p q : Point) : edge p q ↔ dist p q = 1 := by
  unfold edge dist gap
  split <;> omega

theorem dist_triangle (p q z : Point) : dist p z ≤ dist p q + dist q z := by
  unfold dist gap
  split <;> split <;> split <;> omega

inductive Walk (T : Tree) : Point → Point → Nat → Prop
  | stop {x} : T.vertex x → Walk T x x 0
  | step {x y z l} : T.vertex x → edge x y → Walk T y z l → Walk T x z (l+1)

theorem walk_lb {T : Tree} {p q : Point} {l} (hw : Walk T p q l) : dist p q ≤ l := by
  induction hw with
  | stop => simp [dist, gap]
  | @step x y z d _ h _ ih =>
    have := dist_triangle x y z
    have := (edge_iff x y).mp h
    omega

theorem next_step {T : Tree} {p q : Point} (hp : T.vertex p) (hq : T.vertex q)
    (hne : p ≠ q) : ∃ z, T.vertex z ∧ edge p z ∧ dist p q = dist z q + 1 := by
  rcases p with ⟨x,u⟩
  rcases q with ⟨y,v⟩
  have hne' : ¬(x = y ∧ u = v) := fun h ↦ hne (Prod.ext h.1 h.2)
  by_cases e : x = y
  · subst y
    by_cases d : u < v
    · refine ⟨(x,u+1), T.down hq d, ?_⟩
      simp [edge, dist, gap] <;> omega
    · refine ⟨(x,u-1), T.down hp (Nat.sub_le ..), ?_⟩
      simp [edge, dist, gap] <;> omega
  by_cases h : u = 0
  · subst u
    have hx : x < T.spine := hp.1
    have hy : y < T.spine := hq.1
    by_cases d : x < y
    · refine ⟨(x+1,0), ⟨show x+1 < T.spine by omega, Or.inl rfl⟩, ?_⟩
      simp [edge, dist, gap, e] <;> split <;> omega
    · refine ⟨(x-1,0), ⟨show x-1 < T.spine by omega, Or.inl rfl⟩, ?_⟩
      simp [edge, dist, gap, e] <;> split <;> omega
  · refine ⟨(x,u-1), T.down hp (Nat.sub_le ..), ?_⟩
    simp [edge, dist, gap, e] <;> omega

theorem shortest {T : Tree} {p q : Point} (hp : T.vertex p) (hq : T.vertex q) :
    Walk T p q (dist p q) := by
  by_cases e : p = q
  · subst q; simpa [dist, gap] using Walk.stop hp
  obtain ⟨z, hz, he, hd⟩ := next_step hp hq e
  rw [hd]
  exact Walk.step hp he (shortest hz hq)
termination_by dist p q
decreasing_by omega

def budget (N : Nat) := (N - 1).sqrt + 1

theorem budget_spec {N : Nat} (h : 0 < N) (k : Nat) :
    budget N ≤ k ↔ N ≤ k * k := by
  have lo := Nat.sqrt_le (N-1)
  have hi := Nat.lt_succ_sqrt (N-1)
  change N - 1 < ((N - 1).sqrt + 1) * ((N - 1).sqrt + 1) at hi
  unfold budget
  constructor
  · intro e
    have := Nat.mul_le_mul e e
    omega
  · intro e
    apply Classical.byContradiction; intro he
    have hk : k ≤ (N-1).sqrt := by omega
    have := Nat.mul_le_mul hk hk
    omega

def Covers (T : Tree) (k : Nat) : Prop :=
  ∃ z : Fin k → Point, (∀ r, T.vertex (z r)) ∧
    ∀ p, T.vertex p → ∃ r, dist (z r) p ≤ r.val

def Target : Prop :=
  ∀ T : Tree, T.legal → T.order ≤ (10^87-1)^2 → Covers T (budget T.order)

end Rake
