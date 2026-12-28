import Rake.Embed
import Rake.Trim

/-! Uniform blocks on the original tree using half-open intervals of actual radii. -/

namespace Rake.Uniform
open Pair.Embed

def Band (T : Tree) (lo hi x y : Nat) : Prop :=
  ∃ f : Nat → Point, (∀ r, lo ≤ r → r < hi → T.vertex (f r)) ∧
    ∀ p, T.vertex p → x ≤ p.1 → p.1 < y → ∃ r, lo ≤ r ∧ r < hi ∧ dist (f r) p ≤ r

variable {T U : Tree} {k t s x y z lo hi : Nat}

/-- Every proposed center, even on a fictitious tooth, has a single projection that
does not increase its distance to any vertex of the real tree. -/
theorem project (ht : T.legal) (q : Point) :
    ∃ z, T.vertex z ∧ ∀ p, T.vertex p → dist z p ≤ dist q p := by
  rcases q with ⟨u,v⟩
  by_cases hu : u < T.spine
  · by_cases hg : ∃ i, T.gate i = u
    · obtain ⟨i, hi⟩ := hg
      refine ⟨(u, min v (T.height i)), ⟨hu, Or.inr ⟨i, hi, Nat.min_le_right _ _⟩⟩, ?_⟩
      rintro ⟨a,b⟩ ⟨_, hb⟩
      by_cases he : u = a
      · subst a
        have h : b ≤ T.height i := by
          rcases hb with hb | ⟨j, hj, hb⟩
          · change b = 0 at hb
            omega
          · have : j = i := T.gate_unique (hj.trans hi.symm)
            subst j
            exact hb
        simp [dist, gap] <;> omega
      · simp [dist, he] <;> omega
    · refine ⟨(u,0), ⟨hu, Or.inl rfl⟩, ?_⟩
      rintro ⟨a,b⟩ ⟨_, hb⟩
      by_cases he : u = a
      · subst a
        have h : b = 0 := hb.resolve_right (fun ⟨i,hi,_⟩ ↦ hg ⟨i,hi⟩)
        simp [dist, h, gap]
      · simp [dist, he] <;> omega
  · have h0 : 0 < T.spine := (T.nonempty ht).1
    refine ⟨(T.spine-1,0), ⟨show T.spine-1 < T.spine by omega, Or.inl rfl⟩, ?_⟩
    rintro ⟨a,b⟩ ⟨ha, _⟩
    change a < T.spine at ha
    simp only [dist, gap]
    split <;> split <;> omega

theorem Band.transfer (h : Band U lo hi x y) (ht : T.legal)
    (inc : ∀ p, T.vertex p → x ≤ p.1 → p.1 < y → U.vertex p) : Band T lo hi x y := by
  obtain ⟨f, _, h⟩ := h
  let g := fun r ↦ Classical.choose (project ht (f r))
  have spec := fun r ↦ Classical.choose_spec (project ht (f r))
  refine ⟨g, fun r _ _ ↦ (spec r).1, ?_⟩
  intro p hp hx hy
  obtain ⟨r, hl, hh, hd⟩ := h p (inc p hp hx hy) hx hy
  exact ⟨r, hl, hh, Nat.le_trans ((spec r).2 p hp) hd⟩

theorem Band.pair (h : Band T (lo+1) hi y z) (hlt : lo < hi)
    (hs : Two T lo hi (Slice T x (y-1))) : Band T lo (hi+1) x z := by
  obtain ⟨u,v,hu,hv,hs⟩ := hs
  obtain ⟨f,hf,h⟩ := h
  let g := fun r ↦ if r = lo then u else if r = hi then v else f r
  refine ⟨g, ?_, ?_⟩
  · intro r hr hr'
    unfold g
    split
    · exact hu
    split
    · exact hv
    · exact hf _ (by omega) (by omega)
  · intro p hp hx hz
    by_cases hy : p.1 < y
    · rcases hs p ⟨hp, hx, by omega⟩ with h' | h'
      · exact ⟨lo, by omega, by omega, by simpa [g] using h'⟩
      · exact ⟨hi, by omega, by omega, by simpa [g, Nat.ne_of_gt hlt] using h'⟩
    · obtain ⟨r, hr, hr', hd⟩ := h p hp (by omega) hz
      exact ⟨r, by omega, by omega, by
        simpa [g, show r ≠ lo by omega, show r ≠ hi by omega] using hd⟩

theorem Band.single (hs : One T lo (Slice T x (y-1))) : Band T lo (lo+1) x y := by
  obtain ⟨u, hu, hs⟩ := hs
  exact ⟨fun _ ↦ u, fun _ _ _ ↦ hu, fun p hp hx hy ↦
    ⟨lo, by omega, by omega, hs p ⟨hp,hx,by omega⟩⟩⟩

theorem left_eq (i : Fin T.n) : T.gate i - T.a = i.val * (T.c+1) := by
  simp [Tree.gate]

theorem right_eq (ha : T.a ≤ T.c) (i : Fin T.n) :
    T.gate i + (T.c-T.a) = (i.val+1)*(T.c+1)-1 := by
  unfold Tree.gate
  rw [Nat.succ_mul]
  omega

theorem inside (ha : T.a ≤ T.c) (hn : T.n*(T.c+1) ≤ T.spine) (i : Fin T.n) :
    T.gate i + (T.c-T.a) < T.spine := by
  have h := Nat.mul_le_mul_right (T.c+1) (show i.val+1 ≤ T.n from i.isLt)
  rw [right_eq ha]
  have : 0 < (i.val+1)*(T.c+1) := Nat.mul_pos (Nat.succ_pos i.val) (Nat.succ_pos T.c)
  omega

/-- A full interval of equal teeth. Strip off the first pair recursively. -/
theorem exact_band (ha : T.a ≤ T.c) (hn : T.n*(T.c+1) ≤ T.spine)
    (hh : ∀ i, T.height i + 1 = x) (hs : s+t ≤ T.n)
    (hkt : t ≤ k) (hq : x+T.c = 2*k-t) :
    Band T (k-t) k (s*(T.c+1)) ((s+t)*(T.c+1)) := by
  induction t using Nat.strongRecOn generalizing k s with
  | ind t ih =>
    match t with
    | 0 =>
      simp only [Nat.add_zero, Nat.sub_zero]
      exact ⟨fun _ ↦ (0,0), fun _ _ _ ↦ by omega, fun p _ _ _ ↦ by omega⟩
    | 1 =>
      let i : Fin T.n := ⟨s, by omega⟩
      have hi := hh i
      have h₁ := one_interval T i (show T.a ≤ T.gate i by unfold Tree.gate; omega)
        (inside ha hn i) ha (Nat.sub_le _ _) (R := k-1) (Pair.gate_small (by omega))
      rw [left_eq, right_eq ha] at h₁
      have h' : Band T (k-1) (k-1+1) (s*(T.c+1)) ((s+1)*(T.c+1)) := Band.single h₁
      rwa [show k-1+1 = k by omega] at h'
    | t+2 =>
      let i : Fin T.n := ⟨s, by omega⟩
      let j : Fin T.n := ⟨s+1, by omega⟩
      have hi := hh i
      have hj := hh j
      have hpair : Pair.Block (T.height i) T.a T.c (T.height j) (T.c-T.a)
          (k-(t+2)) (k-1) := by
        rw [show T.height j = T.height i by omega]
        exact Pair.balanced (q := x+T.c) (by omega) (by omega) (by omega) (by omega)
      have h₂ := two_interval T i j rfl (show T.a ≤ T.gate i by unfold Tree.gate; omega)
        (inside ha hn j) ha (Nat.sub_le _ _) hpair
      rw [left_eq, right_eq ha] at h₂
      have rem := ih t (by omega) (k := k-1) (s := s+2) (by omega) (by omega) (by omega)
      rw [show k-1-t = k-(t+2)+1 by omega, show s+2+t = s+(t+2) by omega] at rem
      have joined := rem.pair (by omega) h₂
      rwa [show k-1+1 = k by omega] at joined

def pad (T : Tree) (n x : Nat) : Tree :=
  ⟨T.a, T.c-T.a, T.c, x, n, fun _ ↦ false⟩

theorem pad_spine (ha : T.a ≤ T.c) (n x : Nat) : n*(T.c+1) ≤ (pad T n x).spine := by
  simp only [Tree.spine, pad]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_add, Nat.mul_one]
    omega

theorem gate_range {i : Fin T.n} (ha : T.a ≤ T.c)
    (hl : s*(T.c+1) ≤ T.gate i) (hr : T.gate i < (s+t)*(T.c+1)) :
    s ≤ i.val ∧ i.val < s+t := by
  unfold Tree.gate at hl hr
  constructor
  · by_cases h : i.val+1 ≤ s
    · have h' := Nat.mul_le_mul_right (T.c+1) h
      rw [Nat.succ_mul] at h'
      omega
    · omega
  · by_cases h : s+t ≤ i.val
    · have h' := Nat.mul_le_mul_right (T.c+1) h
      omega
    · omega

/-- Any real equal-or-shorter block, starting at gate s. It is valid even when
the tree ends before this interval does. Only real vertices incur obligations. -/
theorem band (T : Tree) (ht : T.legal) {s t k x : Nat}
    (hkt : t ≤ k) (hx : 1 ≤ x) (hq : x+T.c = 2*k-t)
    (hh : ∀ i : Fin T.n, s ≤ i.val → i.val < s+t → T.height i + 1 ≤ x) :
    Band T (k-t) k (s*(T.c+1)) ((s+t)*(T.c+1)) := by
  have ha := Nat.le_trans ht.1 ht.2.1
  have hn := pad_spine ha (s+t) x
  have hu : ∀ i, (pad T (s+t) x).height i + 1 = x := by
    intro i
    simp [Tree.height, pad]
    omega
  have h := exact_band (T := pad T (s+t) x) ha hn hu (s := s) (Nat.le_refl _) hkt hq
  refine h.transfer ht ?_
  rintro p ⟨_, hp⟩ hl hr
  refine ⟨Nat.lt_of_lt_of_le hr hn, ?_⟩
  rcases hp with h | ⟨i, hi, hp⟩
  · exact Or.inl h
  rw [← hi] at hl hr
  obtain ⟨hl',hr'⟩ := gate_range ha hl hr
  let j : Fin (pad T (s+t) x).n := ⟨i.val,hr'⟩
  have := hh i hl' hr'
  have := hu j
  exact Or.inr ⟨j, hi, by omega⟩

theorem prefixBand (T : Tree) (ht : T.legal) {k t x : Nat}
    (hkt : t ≤ k) (hx : 1 ≤ x) (hq : x+T.c = 2*k-t)
    (hh : ∀ i : Fin T.n, i.val < t → T.height i + 1 ≤ x) :
    Band T (k-t) k 0 (t*(T.c+1)) := by
  simpa using band T ht (s := 0) hkt hx hq (fun i _ h ↦ hh i (by omega))

/-- If the prefix reaches the real end, unused smaller radii can be placed arbitrarily. -/
theorem Band.finish (h : Band T lo hi 0 y) (ht : T.legal) (hend : T.spine ≤ y)
    (hz : z ≤ lo) : PartialCovers T (fun r ↦ r ∈ Radius.interval z hi) := by
  obtain ⟨f,hf,h⟩ := h
  let g := fun r ↦ if lo ≤ r then f r else (0,0)
  refine ⟨g, ?_, ?_⟩
  · intro r hr
    obtain ⟨_, h'⟩ := Radius.mem_interval.mp hr
    unfold g
    split
    · exact hf r (by omega) h'
    · exact T.nonempty ht
  · intro p hp
    obtain ⟨r,hl,hr,hp'⟩ := h p hp (Nat.zero_le _) (Nat.lt_of_lt_of_le hp.1 hend)
    exact ⟨r, Radius.mem_interval.mpr ⟨by omega,hr⟩, by simpa [g,hl] using hp'⟩

/-- Fewer than t gates always suffice. With exactly t gates, the actual terminal
tail must fit in the specified complementary tail. -/
theorem reaches (ht : T.legal) (h : T.n < t ∨ (T.n = t ∧ T.b ≤ T.c-T.a)) :
    T.spine ≤ t*(T.c+1) := by
  have ha := ht.1
  have hb := ht.2.1
  have hn := ht.2.2.1
  have he : T.n*(T.c+1) = (T.n-1)*T.c + T.c + T.n := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hn]
  unfold Tree.spine
  rcases h with h | ⟨h,h'⟩
  · have h' := Nat.mul_le_mul_right (T.c+1) (show T.n+1 ≤ t from h)
    rw [Nat.succ_mul] at h'
    omega
  · subst t
    omega

theorem complete (T : Tree) (ht : T.legal) {k t x z : Nat}
    (hkt : t ≤ k) (hx : 1 ≤ x) (hq : x+T.c = 2*k-t)
    (hh : ∀ i : Fin T.n, i.val < t → T.height i + 1 ≤ x)
    (hend : T.n < t ∨ (T.n = t ∧ T.b ≤ T.c-T.a)) (hz : z ≤ k-t) :
    PartialCovers T (fun r ↦ r ∈ Radius.interval z k) :=
  (prefixBand T ht hkt hx hq hh).finish ht (reaches ht hend) hz

theorem height_le (ht : T.legal) (i : Fin T.n) : T.height i + 1 ≤ T.m+1 := by
  have := ht.2.2.2
  unfold Tree.height
  cases T.eps i <;> simp <;> omega

/-- §3.3, middle regime. Only the real cost t*m may be charged by a later suffix step.
The conclusion also exposes the actual top-radius map when the suffix is nonempty. -/
theorem q_middle (ht : T.legal) (hc : T.c = 0) (hk : 2 ≤ k)
    (hm : k ≤ T.m) (hm' : T.m ≤ 2*k-2) (hN : T.order ≤ k*(k-1)) :
    let t := 2*k-T.m-1
    1 ≤ t ∧ t < k ∧ 1 ≤ k-t ∧ k-t < k ∧
    Band T (k-t) k 0 t ∧ T.order-t*T.m ≤ (k-t)*(k-t-1) ∧
    (T.n ≤ t → PartialCovers T (fun r ↦ r ∈ Radius.interval 1 k)) := by
  let t := 2*k-T.m-1
  obtain ⟨ht₁,ht₂,hz,hr,he,hn⟩ := Radius.q_middle (t := t) hm hm' hk rfl hN
  have h := prefixBand T ht (t := t) (k := k) (x := T.m+1) (by omega) (by omega)
    (by omega) (fun i _ ↦ height_le ht i)
  have hs : Band T (k-t) k 0 t := by simpa [hc] using h
  refine ⟨ht₁,ht₂,hz,hr,hs,hn,?_⟩
  intro hend
  have h' := ht.1
  have h'' := ht.2.1
  exact hs.finish ht (by unfold Tree.spine; rw [hc,Nat.mul_zero]; omega) hz

/-- §3.3, two long teeth in the low regime. The virtual extra gates are free
only because every actual vertex is covered before this branch returns. -/
theorem q_low (ht : T.legal) (hc : T.c = 0) (hk : 2 ≤ k)
    (hm : T.m ≤ k) (hn : T.n ≤ k-1) :
    PartialCovers T (fun r ↦ r ∈ Radius.interval 1 k) := by
  have := ht.2.1
  apply complete T ht (t := k-1) (x := k+1) (by omega) (by omega) (by omega)
  · intro i _
    have := height_le ht i
    omega
  · omega
  · omega

end Rake.Uniform
#print axioms Rake.Uniform.project
#print axioms Rake.Uniform.Band.transfer
#print axioms Rake.Uniform.Band.pair
#print axioms Rake.Uniform.Band.single
#print axioms Rake.Uniform.left_eq
#print axioms Rake.Uniform.right_eq
#print axioms Rake.Uniform.inside
#print axioms Rake.Uniform.exact_band
#print axioms Rake.Uniform.pad_spine
#print axioms Rake.Uniform.gate_range
#print axioms Rake.Uniform.band
#print axioms Rake.Uniform.prefixBand
#print axioms Rake.Uniform.Band.finish
#print axioms Rake.Uniform.reaches
#print axioms Rake.Uniform.complete
#print axioms Rake.Uniform.height_le
#print axioms Rake.Uniform.q_middle
#print axioms Rake.Uniform.q_low
