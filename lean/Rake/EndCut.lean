import Rake.NoGap

/-! Longest-radius deletions and their boundary regimes. -/
namespace Rake.EndCut
open Join

def After8 : Prop :=
  ∀ (T : Tree) (k v : Nat) (_ : Loose T) (hn : 2 ≤ T.n) (_ : 3 ≤ T.m)
    (_ : T.order ≤ k*k) (_ : 2 ≤ v) (_ : v ≤ k) (_ : T.m+T.c = 2*k-v)
    (_ : T.a + (T.eps ⟨0, by omega⟩).toNat ≤ v-2)
    (_ : ∀ u, u < k → Trim.P u), Covers T k

variable {T : Tree} {k s w x r : Nat}

def atX (T : Tree) (x : Nat) : Point := (min x (T.spine-1),0)

theorem atX_ok (ht : Loose T) (x : Nat) : T.vertex (atX T x) := by
  have := ht.2.2.1
  exact ⟨by simp only [atX,Tree.spine]; omega, Or.inl rfl⟩

theorem atX_hit {p : Point} (hp : T.vertex p)
    (hl : x+p.2 ≤ p.1+r) (hr : p.1+p.2 ≤ x+r) : dist (atX T x) p ≤ r := by
  have := hp.1
  simp only [dist, atX, gap]
  grind

theorem in_block {p : Point} (hp : Block T s w p) (hs : 1 ≤ s) (hw : w ≤ T.c) :
    p.2 = 0 ∨ ∃ i : Fin T.n, i.val < s ∧ p.1 = T.gate i ∧ p.2 ≤ T.height i := by
  rcases hp.1.2 with h | ⟨i, hi, hd⟩
  · exact Or.inl h
  refine Or.inr ⟨i, ?_, hi.symm, hd⟩
  by_cases h : i.val < s
  · exact h
  have hm := Nat.mul_le_mul_right (T.c+1) (show s-1+1 ≤ i.val by omega)
  rw [Nat.succ_mul] at hm
  have hx := hp.2
  unfold off at hx
  unfold Tree.gate at hi
  omega

theorem one (ht : Loose T) (hs : 1 ≤ s) (hw : w ≤ T.c) {u : Nat}
    (hh : ∀ i : Fin T.n, i.val < s → T.height i ≤ u)
    (hd : max T.a u + (s-1)*(T.c+1) + max w u ≤ 2*(k-1)) (hk : 1 ≤ k) :
    Front T s w k 1 := by
  let x := T.a+(k-1)-max T.a u
  refine ⟨fun _ ↦ atX T x, fun _ _ _ ↦ atX_ok ht x, ?_⟩
  intro p hp
  refine ⟨k-1, Nat.le_refl _, by omega, atX_hit hp.1 ?_ ?_⟩
  · unfold x
    rcases in_block hp hs hw with hz | ⟨i, hi, hg, hl⟩
    · omega
    · have := hh i hi
      unfold Tree.gate at hg
      omega
  · unfold x
    rcases in_block hp hs hw with hz | ⟨i, hi, hg, hl⟩
    · have hx := hp.2
      unfold off at hx
      omega
    · have := hh i hi
      have := Nat.mul_le_mul_right (T.c+1) (show i.val ≤ s-1 by omega)
      unfold Tree.gate at hg
      omega

theorem first_debit (hn : 1 ≤ T.n) (w : Nat) :
    debit T 1 w = T.a+T.m+(T.eps ⟨0, hn⟩).toNat+w := by
  have he : 0 < (bits T).length := by simp [bits]; omega
  have hx := List.take_succ_eq_append_getElem he
  have hbit : (bits T)[0] = (T.eps ⟨0, hn⟩).toNat := by
    unfold bits at *
    rw [List.getElem_ofFn]
  rw [hbit] at hx
  simp [debit, hx]

theorem first_front (ht : Loose T) (hw : w ≤ T.c) (hk : 2 ≤ k)
    (h : debit T 1 w ≤ 2*k-1) : Front T 1 w k 1 := by
  let i : Fin T.n := ⟨0,ht.2.2.1⟩
  have hm := ht.2.2.2
  have he : T.a+T.height i+w ≤ 2*(k-1) := by
    rw [first_debit ht.2.2.1] at h
    unfold Tree.height i
    omega
  by_cases hs : T.height i ≤ k-1
  · apply one (u := T.height i) ht (by omega) hw _ _ (by omega)
    · intro j hj
      have hji : j = i := Fin.ext (show j.val = 0 by omega)
      rw [hji]
      exact Nat.le_refl _
    · simp only [Nat.sub_self, Nat.zero_mul]
      omega
  · let d := T.height i-(k-1)
    have hg : T.gate i = T.a := by simp [i, Tree.gate]
    have hv : T.vertex (T.a,d) :=
      ⟨by rw [← hg]; exact T.gate_inside i, Or.inr ⟨i, hg, Nat.sub_le ..⟩⟩
    refine ⟨fun _ ↦ (T.a,d), fun _ _ _ ↦ hv, ?_⟩
    intro p hp
    refine ⟨k-1, Nat.le_refl _, by omega, ?_⟩
    rcases in_block hp (by omega) hw with hz | ⟨j, hj, hh, hd⟩
    · have hx := hp.2
      simp [off] at hx
      simp only [dist, gap, hz, d]
      grind
    · have hji : j = i := Fin.ext (show j.val = 0 by omega)
      rw [hji] at hh hd
      rw [hg] at hh
      simp only [dist, gap, hh, d, ↓reduceIte]
      omega

theorem first (ht : Loose T) (hk : 2 ≤ k) (hN : T.order ≤ k*k)
    (hf : debit T 1 0 ≤ 2*k-1) (he : 2*k-1 ≤ debit T 1 T.c ∨ T.n = 1)
    (ih : ∀ u, u < k → Trim.P u) : Covers T k := by
  let w := min T.c (2*k-1-debit T 1 0)
  have hw : w ≤ T.c := Nat.min_le_left _ _
  have heq : debit T 1 w = debit T 1 0+w := by unfold debit; omega
  apply join_P ht (by decide) hw (by omega) hN
    (first_front ht hw hk (by unfold w at *; omega)) _ (ih _ (by omega))
  intro hx
  have hgap : debit T 1 T.c = debit T 1 0 + T.c := by unfold debit; omega
  have he' : w < T.c ∨ 1 < T.n := by
    have hn := ht.2.2.1
    by_cases hn' : T.n = 1
    · have hsp := end_spine ht w
      rw [hn'] at hsp
      have := ht.2.1
      omega
    · omega
  rw [Nat.one_mul]
  unfold w at *
  omega

theorem height_le (T : Tree) (i : Fin T.n) (hm : 3 ≤ T.m) : T.height i ≤ T.m := by
  have := Bool.toNat_le (T.eps i)
  unfold Tree.height
  omega

/-- Cross the capacity threshold with short teeth, allowing virtual gates after the end. -/
theorem threshold {a q b : Nat} (ha : a+q < b) (hq : 1 ≤ q) :
    ∃ t, 1 ≤ t ∧ a+t*q < b ∧ b ≤ a+(t+1)*q := by
  let t := (b-a-1)/q
  have he := Nat.mod_add_div (b-a-1) q
  have hl := Nat.mod_lt (b-a-1) hq
  rw [Nat.mul_comm q] at he
  have hp : 1 ≤ t := by
    by_cases hz : t = 0
    · change (b-a-1)%q + t*q = _ at he
      rw [hz, Nat.zero_mul] at he
      omega
    · exact Nat.pos_of_ne_zero hz
  refine ⟨t, hp, ?_, ?_⟩
  · unfold t; omega
  · rw [Nat.succ_mul]; unfold t; omega

theorem span_bound {a c m t : Nat} (hm : 3 ≤ m) (ht : 1 ≤ t) (hq : m+c ≤ k-2)
    (ha : a ≤ c) (hl : a+t*(m+c) < 2*k-1) (_hw : w ≤ c)
    (he : w = 0 ∨ a+(t+1)*m+t*c+w ≤ 2*k-1) :
    max a m+t*(c+1)+max w m ≤ 2*(k-1) := by
  rw [Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_add t m c] at hl
  rw [Nat.succ_mul] at he
  have h₁ : m+t ≤ t*m+1 := by
    have hp := Nat.mul_le_mul_right (m-1) ht
    rw [Nat.one_mul] at hp
    have hh : t*(m-1)+t = t*m := by rw [← Nat.mul_succ, show (m-1).succ = m by omega]
    omega
  have h₂ : m+t*c+t+m ≤ 2*(k-1) := by
    by_cases h : t ≤ 2
    · have := Nat.mul_le_mul_right c h
      omega
    · have hp := Nat.mul_le_mul_right (m-1) (show 3 ≤ t by omega)
      have hh : t*(m-1)+t = t*m := by rw [← Nat.mul_succ, show (m-1).succ = m by omega]
      omega
  have h₃ : t = 1 ∨ m+t ≤ t*m := by
    by_cases h : t = 1
    · exact Or.inl h
    · have hp := Nat.mul_le_mul_right (m-1) (show 2 ≤ t by omega)
      have hh : t*(m-1)+t = t*m := by rw [← Nat.mul_succ, show (m-1).succ = m by omega]
      omega
  rcases h₃ with rfl | h
  · rw [Nat.one_mul] at *
    omega
  · omega

theorem regular (ht : Loose T) (hm : 3 ≤ T.m) (hq : T.m+T.c ≤ k-2)
    (hl : T.a+(T.m+T.c) < 2*k-1) (hN : T.order ≤ k*k)
    (ih : ∀ u, u < k → Trim.P u) : Covers T k := by
  obtain ⟨t, hp, hx, hy⟩ := threshold hl (by omega)
  let base := T.a+(t+1)*T.m+t*T.c
  let w := min T.c (2*k-1-base)
  have hw : w ≤ T.c := Nat.min_le_left _ _
  have hs : w = 0 ∨ base+w ≤ 2*k-1 := by unfold w; omega
  have hd := span_bound hm hp hq ht.1 hx hw hs
  have hf : Front T (t+1) w k 1 := by
    apply one (u := T.m) ht (by omega) hw (fun i _ ↦ height_le T i hm) _ (by omega)
    rw [Nat.succ_sub_one]
    exact hd
  apply join_P ht (by omega) hw (by omega) hN hf _ (ih _ (by omega))
  intro _
  rw [Nat.one_mul, debit, Nat.succ_sub_one]
  rw [Nat.mul_add, Nat.succ_mul t T.c] at hy
  unfold w base
  omega

theorem bit_take {i : Fin T.n} (hi : i.val < s) :
    (T.eps i).toNat ≤ ((bits T).take s).sum := by
  have h : i.val < ((bits T).take s).length := by
    rw [List.length_take, show (bits T).length = T.n by simp [bits]]
    omega
  have hx := Strip.count_all h
  rw [List.getElem_take] at hx
  have he : (bits T)[i.val]'(by simp [bits]) = (T.eps i).toNat := by
    unfold bits
    rw [List.getElem_ofFn]
  rw [he] at hx
  omega

theorem four_front (ht : Loose T) (hm : 3 ≤ T.m) (hc : 1 ≤ T.c)
    (hq : T.m+T.c = k-1) (ha : T.a = 0) (hz : ((bits T).take 2).sum = 0) :
    Front T 4 T.c k 2 := by
  have htwo : Front T 2 T.c (k-1) 1 := by
    apply one (u := T.m-1) ht (by omega) (Nat.le_refl _) _ _ (by omega)
    · intro i hi
      have := bit_take (i := i) hi
      unfold Tree.height
      omega
    · simp only [show 2-1 = 1 by rfl, Nat.one_mul]; omega
  obtain ⟨f, hf, cf⟩ := htwo
  let x := 3*T.c+2
  refine ⟨fun r ↦ if r = k-1 then atX T x else f r, ?_, ?_⟩
  · intro r hl hu
    dsimp
    split
    · exact atX_ok ht _
    · exact hf _ (by omega) (by omega)
  · intro p hp
    by_cases he : p.1 < off T 2 T.c
    · obtain ⟨r,hl,hu,hd⟩ := cf p ⟨hp.1, he⟩
      exact ⟨r, by omega, by omega, by simpa only [if_neg (Nat.ne_of_lt hu)] using hd⟩
    · refine ⟨k-1, by omega, by omega, ?_⟩
      simp only [↓reduceIte]
      have hx := hp.2
      simp only [off, show 2-1 = 1 by rfl, Nat.one_mul, show 4-1 = 3 by rfl] at he hx
      apply atX_hit hp.1
      · unfold x
        rcases in_block hp (by omega) (Nat.le_refl _) with hd | ⟨i, _, _, hd⟩
        · omega
        · have := height_le T i hm
          omega
      · unfold x
        rcases in_block hp (by omega) (Nat.le_refl _) with hd | ⟨i, hi, hg, hd⟩
        · omega
        · have := height_le T i hm
          have := Nat.mul_le_mul_right (T.c+1) (show i.val ≤ 3 by omega)
          unfold Tree.gate at hg
          omega

theorem critical_gap (ht : Loose T) (hm : 3 ≤ T.m) (hc : 1 ≤ T.c)
    (hq : T.m+T.c = k-1) (hN : T.order ≤ k*k)
    (ih : ∀ u, u < k → Trim.P u) : Covers T k := by
  have ha := ht.1
  by_cases h : T.a = 0 ∧ ((bits T).take 2).sum = 0
  · apply join_P ht (by omega) (Nat.le_refl _) (by omega) hN
      (four_front ht hm hc hq h.1 h.2) _ (ih _ (by omega))
    intro _
    unfold debit
    simp only [show 4-1 = 3 by rfl]
    omega
  · let w := min T.c (T.c+1-T.a)
    have hw : w ≤ T.c := Nat.min_le_left _ _
    have hf : Front T 2 w k 1 := by
      apply one (u := T.m) ht (by omega) hw (fun i _ ↦ height_le T i hm) _ (by omega)
      simp only [show 2-1 = 1 by rfl, Nat.one_mul]
      unfold w
      omega
    apply join_P ht (by omega) hw (by omega) hN hf _ (ih _ (by omega))
    intro _
    simp only [debit, show 2-1 = 1 by rfl, Nat.one_mul]
    unfold w
    omega

theorem bit_pair {i j : Fin T.n} (h : i.val < j.val) :
    (T.eps i).toNat+(T.eps j).toNat ≤ (bits T).sum := by
  have hx := Strip.count_all (l := bits T) (i := j.val) (by simp [bits])
  have he : (bits T)[j.val]'(by simp [bits]) = (T.eps j).toNat := by
    unfold bits
    rw [List.getElem_ofFn]
  rw [he] at hx
  have := bit_take (T := T) (i := i) h
  omega

theorem three_short (ht : Loose T) (hm : 3 ≤ T.m) (hc : T.c = 0)
    (hq : T.m = k-1) (hN : T.order ≤ k*k)
    (hs : ∀ i : Fin T.n, i.val < 3 → (T.eps i).toNat = 0)
    (ih : ∀ u, u < k → Trim.P u) : Covers T k := by
  have ha := ht.1
  have hf : Front T 3 0 k 1 := by
    apply one (u := T.m-1) ht (by omega) (Nat.zero_le _) _ _ (by omega)
    · intro i hi
      rw [Tree.height, hs i hi]
      omega
    · rw [hc]
      omega
  apply join_P ht (by omega) (Nat.zero_le _) (by omega) hN hf _ (ih _ (by omega))
  intro _
  rw [debit_zero ht hc (by decide), Nat.one_mul]
  omega

theorem no_gap_legal (ht : Loose T) (hc : T.c = 0) : T.legal := by
  have := ht.1
  exact ⟨by omega, ht.2⟩

theorem five (ht : Loose T) (hm : T.m = 3) (hc : T.c = 0) (hn : T.n = 5)
    (hs : ∀ i : Fin T.n, i.val ≠ 2 → (T.eps i).toNat = 0) : Covers T 4 := by
  have ha : T.a = 0 := by have := ht.1; omega
  have hb : T.b = 0 := by have := ht.2.1; omega
  have hsp : T.spine = 5 := by simp [Tree.spine, ha, hb, hc, hn]
  have hv (x : Nat) (hx : x < 5) : T.vertex (x,1) := by
    refine ⟨show x < T.spine by omega, Or.inr ⟨⟨x,by omega⟩, ?_, ?_⟩⟩
    · simp [Tree.gate, ha, hc]
    · simp only [Tree.height, hm]; omega
  let f := fun r : Fin 4 ↦ if r.val = 1 then ((0,1) : Point) else
    if r.val = 2 then (4,1) else (2,0)
  refine ⟨f, ?_, ?_⟩
  · intro r
    unfold f
    split
    · exact hv 0 (by decide)
    split
    · exact hv 4 (by decide)
    · exact ⟨show 2 < T.spine by omega, Or.inl rfl⟩
  · intro p hp
    obtain ⟨i,hg,hd⟩ := Trim.no_gap (no_gap_legal ht hc) hc hp
    simp only [Tree.gate, ha, hc, Nat.zero_add, Nat.mul_one] at hg
    have hht := height_le T i (by omega)
    have hl : i.val = 2 ∨ p.2 ≤ 2 := by
      by_cases he : i.val = 2
      · exact Or.inl he
      · rw [Tree.height, hm, hs i he] at hd
        omega
    by_cases h : i.val = 0
    · refine ⟨⟨1,by decide⟩, ?_⟩
      change dist (0,1) p ≤ 1
      simp only [dist,gap]
      grind
    by_cases h' : i.val = 4
    · refine ⟨⟨2,by decide⟩, ?_⟩
      change dist (4,1) p ≤ 2
      simp only [dist,gap]
      grind
    refine ⟨⟨3,by decide⟩, ?_⟩
    change dist (2,0) p ≤ 3
    simp only [dist,gap]
    have := i.isLt
    grind

theorem critical_zero (ht : Loose T) (hm : 3 ≤ T.m) (hc : T.c = 0)
    (hq : T.m = k-1) (hN : T.order ≤ k*k)
    (ih : ∀ u, u < k → Trim.P u) : Covers T k := by
  have hleg := no_gap_legal ht hc
  have hb := ht.2.1
  by_cases h : T.n ≤ k
  · apply (partial_iff_covers ..).mp
    apply Uniform.complete T hleg (t := k) (x := k) (by omega) (by omega) (by omega)
    · intro i _
      have := height_le T i hm
      omega
    · omega
    · omega
  have hsum : T.n = k+1 ∧ (bits T).sum ≤ 1 := by
    have ho : T.n*T.m+(bits T).sum ≤ k*k := by
      change T.a+T.b+(T.n-1)*T.c+T.n*T.m+(bits T).sum ≤ k*k at hN
      omega
    have he : (k+1)*T.m+1 = k*k := by
      rw [Nat.succ_mul]
      have he := Radius.q_add k
      rw [← hq] at he
      omega
    have hl := Nat.mul_le_mul_right T.m (show k+1 ≤ T.n by omega)
    by_cases hn : T.n = k+1
    · omega
    · have hu := Nat.mul_le_mul_right T.m (show k+1+1 ≤ T.n by omega)
      rw [Nat.succ_mul] at hu
      omega
  by_cases hh : ∃ i : Fin T.n, i.val < 3 ∧ (T.eps i).toNat ≠ 0
  · obtain ⟨i, hi, hei⟩ := hh
    have hunique (j : Fin T.n) (hne : j.val ≠ i.val) : (T.eps j).toNat = 0 := by
      rcases Nat.lt_or_gt_of_ne hne with hji | hij
      · have := bit_pair (T := T) hji
        omega
      · have := bit_pair (T := T) hij
        omega
    by_cases h₀ : i.val+3 < T.n
    · apply (partial_iff_covers ..).mp
      apply flip_cover
      apply (partial_iff_covers ..).mpr
      have htf : Loose (flip T) := ⟨ht.2.1, ht.1, ht.2.2⟩
      apply three_short htf hm hc hq (by rwa [flip_order]) _ ih
      intro j hj
      apply hunique j.rev
      rw [Fin.val_rev]
      change T.n-(j.val+1) ≠ i.val
      omega
    · have hk : k = 4 := by omega
      subst k
      exact five ht (by omega) hc (by omega) (fun j hj ↦ hunique j (by omega))
  · apply three_short ht hm hc hq hN _ ih
    intro i hi
    exact Classical.byContradiction (fun hne ↦ hh ⟨i,hi,hne⟩)

/-- A reachable first end. No ordering of the two tails is required. -/
theorem left (after : After8) (ht : Loose T) (hm : 3 ≤ T.m) (hu : T.m ≤ 2*k)
    (hN : T.order ≤ k*k) (hf : T.a+T.m+(T.eps ⟨0, ht.2.2.1⟩).toNat ≤ 2*k-1)
    (ih : ∀ u, u < k → Trim.P u) : Covers T k := by
  have hk : 2 ≤ k := by omega
  have hn := ht.2.2.1
  by_cases he : 2*k-1 ≤ debit T 1 T.c ∨ T.n = 1
  · apply first ht hk hN _ he ih
    rw [first_debit hn]
    omega
  rw [first_debit hn] at he
  by_cases h : k ≤ T.m+T.c
  · exact after T k (2*k-(T.m+T.c)) ht (by omega) hm hN
      (by omega) (by omega) (by omega) (by omega) ih
  by_cases hq : T.m+T.c = k-1
  · by_cases hc : T.c = 0
    · exact critical_zero ht hm hc (by omega) hN ih
    · exact critical_gap ht hm (by omega) hq hN ih
  exact regular ht hm (by omega) (by omega) hN ih

end Rake.EndCut

/- Trust audit for every exported theorem. -/
#print axioms Rake.EndCut.atX_ok
#print axioms Rake.EndCut.atX_hit
#print axioms Rake.EndCut.in_block
#print axioms Rake.EndCut.one
#print axioms Rake.EndCut.first_debit
#print axioms Rake.EndCut.first_front
#print axioms Rake.EndCut.first
#print axioms Rake.EndCut.height_le
#print axioms Rake.EndCut.threshold
#print axioms Rake.EndCut.span_bound
#print axioms Rake.EndCut.regular
#print axioms Rake.EndCut.bit_take
#print axioms Rake.EndCut.four_front
#print axioms Rake.EndCut.critical_gap
#print axioms Rake.EndCut.bit_pair
#print axioms Rake.EndCut.three_short
#print axioms Rake.EndCut.no_gap_legal
#print axioms Rake.EndCut.five
#print axioms Rake.EndCut.critical_zero
#print axioms Rake.EndCut.left
