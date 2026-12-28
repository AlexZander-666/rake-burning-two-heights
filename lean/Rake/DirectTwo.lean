import Rake.Bridge

/-! Section 4.1. Two balls per tooth and a decreasing supply of free radii. -/
namespace Rake.DirectTwo
open Radius

variable {T : Tree} {k i z f : Nat}

structure Data (T : Tree) (k : Nat) : Prop where
  legal : T.legal
  budget : T.order ≤ k*k
  room : 2*T.n ≤ k
  lower : 2*(k-T.n) ≤ T.m
  upper : T.m ≤ 2*k

def width (T : Tree) (k : Nat) (j : Fin T.n) :=
  2*(k + K k T.n) - T.height j

def supply (T : Tree) (k i : Nat) :=
  ((List.ofFn (width T k)).drop i).sum

def gate (T : Tree) (i : Nat) := T.a + i*(T.c+1)

theorem gate_step (T : Tree) (i : Nat) :
    gate T (i+1) = gate T i + T.c + 1 := by simp [gate, Nat.succ_mul, Nat.add_assoc]

theorem payment (d : Data T k) (j : Fin T.n) :
    2*K k T.n ≤ width T k j ∧
    width T k j + T.height j = 2*(k + K k T.n) := by
  have hu := d.upper
  have hm := d.legal.2.2.2
  have he := Bool.toNat_le (T.eps j)
  unfold width Tree.height
  omega

theorem pos (d : Data T k) (j : Fin T.n) : 0 < width T k j := by
  have hp := payment d j
  by_cases e : K k T.n = 0
  · have eq : k = 2*T.n := by have := d.room; unfold K at e; omega
    have h := d.budget
    have pe := Trim.eps_le T j
    have b := Bool.toNat_le (T.eps j)
    have hu := d.upper
    have hm := d.legal.2.2.2
    unfold Tree.height at hp
    unfold Tree.order at h
    by_cases m : T.m = 2*k
    · rw [m, ← Nat.mul_assoc, Nat.mul_comm T.n 2, ← eq] at h
      omega
    omega
  omega

theorem close (d : Data T k) (j t : Fin T.n) :
    width T k j ≤ width T k t + 1 := by
  have h := payment d j
  have h' := payment d t
  have e := Bool.toNat_le (T.eps t)
  unfold Tree.height at h h'
  omega

theorem supply_zero (d : Data T k) :
    T.spine ≤ K k T.n * K k T.n + supply T k 0 := by
  have h := Strip.total_add (width T k) T.height
  have e : (fun i => width T k i + T.height i) =
      (fun _ : Fin T.n => 2*(k + K k T.n)) := funext (fun i => (payment d i).2)
  rw [e, Strip.total_const] at h
  have a : Strip.total T.height = (Strip.flatten T).sum := by
    rw [Strip.flatten_sum]
    unfold Tree.height
    rw [Strip.total_add (fun _ : Fin T.n => T.m-1) (fun j => (T.eps j).toNat), Strip.total_const]
    rfl
  have o := Strip.flatten_mass d.legal
  rw [Strip.mass, Strip.flatten_length, ← a] at o
  have b := d.budget
  have pay := full_payment d.room
  change T.spine ≤ K k T.n * K k T.n + Strip.total (width T k)
  omega

theorem supply_step (j : Fin T.n) :
    supply T k j.val = width T k j + supply T k (j.val + 1) := by
  have hj : j.val < (List.ofFn (width T k)).length := by simp
  unfold supply
  rw [List.drop_eq_getElem_cons hj, List.sum_cons, List.getElem_ofFn]

theorem supply_end (T : Tree) (k : Nat) : supply T k T.n = 0 := by
  simp [supply, List.drop_eq_nil_of_le]

theorem bound_sum (l : List Nat) (c : Nat) (h : ∀ a ∈ l, a ≤ c) : l.sum ≤ l.length*c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem supply_bound (d : Data T k) (j : Fin T.n) (hc : width T k j ≤ T.c) :
    supply T k (j.val+1) ≤ (T.n-1-j.val)*(T.c+1) := by
  unfold supply
  apply Nat.le_trans (bound_sum _ (T.c+1) ?_)
  · rw [List.length_drop, List.length_ofFn, Nat.sub_sub, Nat.add_comm 1]; exact Nat.le_refl _
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hx)
  exact Nat.le_trans (close d i j) (Nat.add_le_add_right hc 1)

theorem spine_eq (j : Fin T.n) :
    T.spine = gate T j.val + (T.n-1-j.val)*(T.c+1) + T.b + 1 := by
  have he : j.val + (T.n-1-j.val) = T.n-1 := by omega
  unfold gate Tree.spine
  rw [Nat.add_assoc T.a (j.val * _), ← Nat.add_mul, he, Nat.mul_succ]
  omega

theorem gate_end (ht : T.legal) : T.spine ≤ gate T T.n := by
  have hn := ht.2.2.1
  have hb := ht.2.1
  have h := spine_eq (T := T) ⟨T.n-1, by omega⟩
  have g := gate_step T (T.n-1)
  rw [show T.n-1+1 = T.n by omega] at g
  simp only [Nat.sub_self, Nat.zero_mul] at h
  omega

/-- The ordinary state spends full capacities. After crossing a second gate
all remaining widths span a gap, so we can restart at each gate. -/
def State (T : Tree) (k i z f : Nat) : Prop :=
  (gate T i ≤ z + T.c ∧ z ≤ gate T i ∧ T.spine ≤ z + f*f + supply T k i) ∨
  (gate T i ≤ z ∧ ∀ j, T.c + 1 ≤ width T k j)

theorem can_start (d : Data T k) (j : Fin T.n)
    (s : State T k j.val z 0) :
    gate T j.val < min z (gate T j.val) + width T k j := by
  have hp := pos d j
  rcases s with ⟨near, hz, hb⟩ | ⟨hz, _⟩
  · apply Classical.byContradiction
    intro h
    have h₁ := supply_bound d j (by omega)
    have h₂ := spine_eq j
    rw [supply_step j] at hb
    omega
  omega

theorem state_next (d : Data T k) (j : Fin T.n)
    (s : State T k j.val z f)
    (ok : gate T j.val < min z (gate T j.val) + width T k j) :
    State T k (j.val+1) (min z (gate T j.val) + width T k j) f := by
  unfold State
  rw [gate_step]
  rcases s with ⟨_, hz, hb⟩ | ⟨hz, hwide⟩
  · rw [supply_step j] at hb
    by_cases cross : gate T j.val + T.c + 1 < z + width T k j
    · exact Or.inr ⟨by omega, fun t => by have := close d j t; omega⟩
    · exact Or.inl ⟨by omega, by omega, by omega⟩

  exact Or.inr ⟨by have := hwide j; omega, hwide⟩

theorem sq (f : Nat) : (f+1)*(f+1) = f*f + cap f := by
  rw [Nat.succ_mul, Nat.mul_succ, cap]
  omega

theorem state_free (d : Data T k) (j : Fin T.n)
    (s : State T k j.val z (f+1)) (hf : f+1 ≤ K k T.n)
    (bad : ¬ gate T j.val < min z (gate T j.val) + width T k j) :
    State T k j.val (z + cap f) f := by
  have hw := (payment d j).1
  rcases s with ⟨hn, hz, hb⟩ | ⟨hz, _⟩
  · rw [sq] at hb
    have hc : cap f ≤ width T k j := by unfold cap; omega
    exact Or.inl ⟨by omega, by omega, by omega⟩
  omega

theorem state_end (ht : T.legal) (s : State T k T.n z f) : T.spine ≤ z + f*f := by
  rcases s with ⟨_, _, hb⟩ | ⟨hz, _⟩
  · rw [supply_end] at hb
    omega
  have := gate_end ht
  omega


/-- Place a ball on the union of a spine interval and a root at g.
The interval may run past the end of the spine. -/
theorem root {g h w R : Nat} (hv : T.vertex (g,h)) (hz : z ≤ g) (hg : g < z+w)
    (hw : h+w ≤ 2*R+1) :
    ∃ p, T.vertex p ∧ (∀ x, z ≤ x → x < z+w → x < T.spine → dist p (x,0) ≤ R) ∧
      ∀ y, y ≤ h → dist p (g,y) ≤ R := by
  let x := min (T.spine-1) (min (z+R) (max g (z+w-1-R)))
  let y := h-R
  have gs : g < T.spine := hv.1
  have xs : x < T.spine := by unfold x; omega
  have hx : z+w ≤ x+R+1 ∨ x+1 = T.spine := by unfold x; omega
  have hx' : x ≤ z+R := by unfold x; omega
  have ax : y = 0 ∨ x = g := by unfold x y; omega
  have rad : gap x g + h ≤ R + y := by unfold x y gap; omega
  have v : T.vertex (x,y) := by
    rcases ax with e | e
    · exact ⟨xs, Or.inl e⟩
    · rw [e]
      exact T.down hv (Nat.sub_le ..)
  refine ⟨(x,y), v, ?_, ?_⟩
  · intro a ha hb hc
    simp only [dist, gap]
    unfold y at *
    split <;> omega
  intro b hb
  simp only [dist, gap]
  unfold y gap at *
  split <;> omega

/-- The smaller ball is centred r edges below the tip. -/
theorem two (d : Data T k) (j : Fin T.n)
    (hz : z ≤ gate T j.val) (hg : gate T j.val < z + width T k j) :
    ∃ p q, T.vertex p ∧ T.vertex q ∧
      (∀ x, z ≤ x → x < z+width T k j → x < T.spine → dist q (x,0) ≤ hi k j.val) ∧
      ∀ y, y ≤ T.height j →
        dist p (T.gate j,y) ≤ lo (K k T.n) j.val ∨ dist q (T.gate j,y) ≤ hi k j.val := by
  let r := lo (K k T.n) j.val
  let h := T.height j - cap r
  have hl : cap r ≤ T.height j := by
    have hn := d.room
    have hm := d.lower
    unfold r lo K cap Tree.height
    omega
  have hcost : h + width T k j ≤ 2*hi k j.val + 1 := by
    have hn := d.room
    have he := (payment d j).2
    unfold h r hi lo cap at *
    omega
  have v : T.vertex (T.gate j, T.height j) := ⟨T.gate_inside j, Or.inr ⟨j, rfl, Nat.le_refl _⟩⟩
  have v' : T.vertex (T.gate j, h) := T.down v (Nat.sub_le ..)
  obtain ⟨q, hq, axis, vert⟩ := root v' hz hg hcost
  refine ⟨(T.gate j, T.height j - r), q, T.down v (Nat.sub_le ..), hq, axis, ?_⟩
  intro y hy
  by_cases he : y ≤ h
  · exact Or.inr (vert y he)
  left
  change dist _ _ ≤ r
  simp only [dist, gap, if_true]
  unfold h cap at *
  omega

def available (T : Tree) (k i f r : Nat) : Prop :=
  r < f ∨ (K k T.n + i ≤ r ∧ r+i < k)

def hit (T : Tree) (k i f : Nat) (w : Nat → Point) (p : Point) : Prop :=
  ∃ r, available T k i f r ∧ dist (w r) p ≤ r

def Run (T : Tree) (k i z f : Nat) : Prop :=
  ∃ w : Nat → Point, (∀ r, T.vertex (w r)) ∧
    (∀ x, z ≤ x → x < T.spine → hit T k i f w (x,0)) ∧
    ∀ j : Fin T.n, i ≤ j.val → ∀ y, y ≤ T.height j → hit T k i f w (T.gate j,y)

theorem free (hf : f+1 ≤ K k T.n) (tail : Run T k i (z + cap f) f) :
    Run T k i z (f+1) := by
  obtain ⟨w, hv, ha, hb⟩ := tail
  let p : Point := (min (T.spine-1) (z+f), 0)
  let v (r : Nat) := if r = f then p else w r
  have step {u : Point} (h : hit T k i f w u) : hit T k i (f+1) v u := by
    obtain ⟨r, hr, hd⟩ := h
    unfold available at hr
    refine ⟨r, by unfold available; omega, ?_⟩
    simpa only [v, if_neg (show r ≠ f by omega)] using hd
  refine ⟨v, ?_, ?_, fun j hj y hy => step (hb j hj y hy)⟩
  · intro r
    have h : (w r).1 < T.spine := (hv r).1
    unfold v
    split
    · exact ⟨show min (T.spine-1) (z+f) < T.spine by omega, Or.inl rfl⟩
    exact hv r
  intro x hx hs
  by_cases e : z + cap f ≤ x
  · exact step (ha x e hs)
  refine ⟨f, Or.inl (Nat.lt_succ_self _), ?_⟩
  simp only [v, if_true, p, dist, gap]
  unfold cap at e
  split <;> omega

theorem pair (d : Data T k) (j : Fin T.n) (hf : f ≤ K k T.n)
    (ok : gate T j.val < min z (gate T j.val) + width T k j)
    (tail : Run T k (j.val+1) (min z (gate T j.val) + width T k j) f) :
    Run T k j.val z f := by
  let a := lo (K k T.n) j.val
  let b := hi k j.val
  have hab : K k T.n + j.val = a ∧ a < b ∧ b + j.val + 1 = k := by
    have h := d.room
    unfold a b lo hi K
    omega
  obtain ⟨p, q, hp, hq, axis, vert⟩ := two d j (Nat.min_le_right _ _) ok
  obtain ⟨w, hw, ha, hv⟩ := tail
  let v (r : Nat) := if r = a then p else if r = b then q else w r
  have step {u : Point} (h : hit T k (j.val+1) f w u) : hit T k j.val f v u := by
    obtain ⟨r, hr, hd⟩ := h
    unfold available at hr
    refine ⟨r, by unfold available; omega, ?_⟩
    simpa only [v, if_neg (show r ≠ a by omega), if_neg (show r ≠ b by omega)] using hd
  have first {u : Point} (h : dist p u ≤ a) : hit T k j.val f v u :=
    ⟨a, by unfold available; omega, by simpa only [v, if_true] using h⟩
  have last {u : Point} (h : dist q u ≤ b) : hit T k j.val f v u :=
    ⟨b, by unfold available; omega, by simpa only [v, if_neg (show b ≠ a by omega), if_true] using h⟩
  refine ⟨v, ?_, ?_, ?_⟩
  · intro r
    unfold v
    split
    · exact hp
    split
    · exact hq
    exact hw r
  · intro x hx hs
    by_cases he : x < min z (gate T j.val) + width T k j
    · exact last (axis x (by omega) he hs)
    exact step (ha x (by omega) hs)
  intro t ht y hy
  by_cases h : j = t
  · subst t
    exact (vert y hy).elim first last
  exact step (hv t (by omega) y hy)

theorem finish (ht : T.legal) (hf : f ≤ K k T.n) (h : T.spine ≤ z + f*f) :
    Run T k T.n z f := by
  induction f generalizing z with
  | zero => exact ⟨fun _ => (0,0), fun _ => T.nonempty ht, fun x hx hs => by omega,
      fun j hj => by omega⟩
  | succ f ih =>
    rw [sq] at h
    exact free hf (ih (by omega) (by omega))

theorem greedy {i z f : Nat} (d : Data T k) (hi : i ≤ T.n) (hf : f ≤ K k T.n) (s : State T k i z f) :
    Run T k i z f := by
  by_cases h : i = T.n
  · subst i
    exact finish d.legal hf (state_end d.legal s)
  let j : Fin T.n := ⟨i, by omega⟩
  by_cases ok : gate T j.val < min z (gate T j.val) + width T k j
  · exact pair d j hf ok (greedy d j.isLt hf (state_next d j s ok))
  cases f with
  | zero => exact False.elim (ok (can_start d j s))
  | succ f => exact free hf (greedy d hi (by omega) (state_free d j s hf ok))
termination_by T.n - i + f
decreasing_by all_goals omega


theorem cover (T : Tree) (k : Nat) (ht : T.legal) (ho : T.order ≤ k*k)
    (hn : 2*T.n ≤ k) (hm : 2*(k-T.n) ≤ T.m) (hu : T.m ≤ 2*k) : Covers T k := by
  have d : Data T k := ⟨ht, ho, hn, hm, hu⟩
  have s : State T k 0 0 (K k T.n) := by
    have hl := Nat.le_trans ht.1 ht.2.1
    exact Or.inl ⟨by simpa [gate] using hl, Nat.zero_le _, by simpa using supply_zero d⟩
  obtain ⟨w, hv, axis, vert⟩ := greedy d (Nat.zero_le _) (Nat.le_refl _) s
  refine ⟨fun r => w r.val, fun r => hv _, ?_⟩
  rintro ⟨x,y⟩ ⟨hs, hp⟩
  have h : hit T k 0 (K k T.n) w (x,y) := by
    simp only at hp
    rcases hp with rfl | ⟨j, rfl, hj⟩
    · exact axis x (Nat.zero_le _) hs
    exact vert j (Nat.zero_le _) y hj
  obtain ⟨r, hr, hd⟩ := h
  unfold available K at hr
  exact ⟨⟨r, by omega⟩, hd⟩

#print axioms pos
#print axioms root
#print axioms two
#print axioms greedy
#print axioms cover

end Rake.DirectTwo
