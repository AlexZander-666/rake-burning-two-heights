import Rake.Trim
import Rake.Path

/-! Prefix removal and gluing with unchanged radius labels. -/
namespace Rake.Join

variable {T : Tree} {s w k t z : Nat}

def Loose (T : Tree) := T.a ≤ T.c ∧ T.b ≤ T.c ∧ 1 ≤ T.n ∧ 1 ≤ T.m

theorem loose (ht : T.legal) : Loose T :=
  ⟨Nat.le_trans ht.1 ht.2.1, ht.2⟩

def bits (T : Tree) := List.ofFn (fun i ↦ (T.eps i).toNat)

def flip (T : Tree) : Tree :=
  { T with a := T.b, b := T.a, eps := fun i ↦ T.eps i.rev }

def mirror (T : Tree) (p : Point) : Point := (T.spine-1-p.1, p.2)

theorem flip_spine (T : Tree) : (flip T).spine = T.spine := by
  simp only [flip, Tree.spine]
  omega

theorem flip_bits (T : Tree) : bits (flip T) = (bits T).reverse := by
  unfold bits
  apply List.ext_getElem
  · simp [flip]
  · intro i h₁ h₂
    rw [List.getElem_ofFn, List.getElem_reverse, List.getElem_ofFn]
    simp only [flip]
    congr 2
    apply Fin.ext
    rw [Fin.val_rev]
    simp only [List.length_ofFn]
    omega

theorem flip_order (T : Tree) : (flip T).order = T.order := by
  have he := congrArg List.sum (flip_bits T)
  rw [List.sum_reverse] at he
  change (flip T).a + (flip T).b + ((flip T).n-1)*(flip T).c +
    (flip T).n*(flip T).m + (bits (flip T)).sum = _
  rw [he]
  change T.b + T.a + (T.n-1)*T.c + T.n*T.m + (bits T).sum = _
  rw [Nat.add_comm T.b T.a]
  rfl

theorem flip_gate (T : Tree) (i : Fin T.n) :
    (flip T).gate i.rev + T.gate i + 1 = T.spine := by
  have he : i.rev.val + i.val = T.n-1 := by rw [Fin.val_rev]; omega
  have hh := congrArg (· * (T.c+1)) he
  rw [Nat.add_mul, Nat.mul_add (T.n-1), Nat.mul_one] at hh
  change T.b + i.rev.val*(T.c+1) + (T.a + i.val*(T.c+1)) + 1 =
    T.a+T.b+T.n+(T.n-1)*T.c
  omega

theorem flip_vertex {p : Point} (hp : T.vertex p) : (flip T).vertex (mirror T p) := by
  have hx := hp.1
  constructor
  · rw [flip_spine]
    change T.spine-1-p.1 < T.spine
    omega
  · rcases hp.2 with h | ⟨i, hg, hd⟩
    · exact Or.inl h
    · refine Or.inr ⟨i.rev, ?_, ?_⟩
      · change (flip T).gate i.rev = T.spine-1-p.1
        have := flip_gate T i
        omega
      · simpa only [Tree.height, flip, mirror, Fin.rev_rev] using hd

theorem unflip_vertex {p : Point} (hp : (flip T).vertex p) : T.vertex (mirror T p) := by
  have hx := hp.1
  rw [flip_spine] at hx
  constructor
  · change T.spine-1-p.1 < T.spine
    omega
  · rcases hp.2 with h | ⟨i, hg, hd⟩
    · exact Or.inl h
    · refine Or.inr ⟨i.rev, ?_, hd⟩
      change T.gate i.rev = T.spine-1-p.1
      change Fin T.n at i
      have he := flip_gate T i.rev
      have hr : (i.rev : Fin T.n).rev = i := Fin.rev_rev i
      rw [hr] at he
      have he' : p.1 + T.gate i.rev + 1 = T.spine := (congrArg (fun x ↦ x + T.gate i.rev + 1) hg.symm).trans he
      change T.gate i.rev = T.spine-1-p.1
      omega

theorem flip_cover {S : Nat → Prop} (h : PartialCovers (flip T) S) :
    PartialCovers T S := by
  obtain ⟨f, hf, hc⟩ := h
  refine ⟨fun r ↦ mirror T (f r), fun r hr ↦ unflip_vertex (hf r hr), ?_⟩
  intro p hp
  obtain ⟨r, hr, hd⟩ := hc _ (flip_vertex hp)
  refine ⟨r, hr, ?_⟩
  have hx := hp.1
  have hy := (hf r hr).1
  rw [flip_spine] at hy
  simp only [dist, gap, mirror] at hd ⊢
  grind

theorem loose_P (ih : Trim.P k) (ht : Loose T) (hN : T.order ≤ k*k) :
    PartialCovers T (fun r ↦ r ∈ Radius.interval 0 k) := by
  by_cases h : T.a ≤ T.b
  · exact (partial_iff_covers ..).mpr (ih T ⟨h, ht.2⟩ hN)
  · apply flip_cover
    apply (partial_iff_covers ..).mpr
    apply ih (flip T) ⟨show T.b ≤ T.a by omega, ht.1, ht.2.2⟩
    rwa [flip_order]

/-- The coordinate where the remainder begins, even if the proposed block runs past the end. -/
def off (T : Tree) (s w : Nat) := T.a + (s-1)*(T.c+1) + 1 + w

def debit (T : Tree) (s w : Nat) :=
  T.a + s*T.m + ((bits T).take s).sum + (s-1)*T.c + w

def back (T : Tree) (s w : Nat) : Tree :=
  { a := T.c-w, b := T.b, c := T.c, m := T.m, n := T.n-s,
    eps := fun i ↦ T.eps ⟨s+i.val, by omega⟩ }

def shift (d : Nat) (p : Point) : Point := (d+p.1,p.2)

theorem back_bits (T : Tree) (s w : Nat) : bits (back T s w) = (bits T).drop s := by
  unfold bits
  apply List.ext_getElem
  · simp [back]
  · intro i h₁ h₂
    rw [List.getElem_ofFn, List.getElem_drop, List.getElem_ofFn]
    rfl

theorem back_loose (ht : Loose T) (hs : s < T.n) (w : Nat) : Loose (back T s w) :=
  ⟨Nat.sub_le _ _, ht.2.1, show 1 ≤ T.n-s by omega, ht.2.2.2⟩

theorem gap_split (hs : 1 ≤ s) (hs' : s < T.n) :
    (T.n-1)*T.c = (s-1)*T.c + T.c + (T.n-s-1)*T.c := by
  have he : T.n-1 = (s-1)+1+(T.n-s-1) := by omega
  rw [he, Nat.add_mul, Nat.add_mul, Nat.one_mul]

theorem back_order (hs : 1 ≤ s) (hs' : s < T.n) (hw : w ≤ T.c) :
    debit T s w + (back T s w).order = T.order := by
  have he := congrArg List.sum (List.take_append_drop s (bits T))
  rw [List.sum_append, ← back_bits T s w] at he
  have hg := gap_split hs hs'
  have hm : s*T.m + (T.n-s)*T.m = T.n*T.m := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hs')]
  change debit T s w + (T.c-w+T.b+(T.n-s-1)*T.c+(T.n-s)*T.m+(bits (back T s w)).sum) =
    T.a+T.b+(T.n-1)*T.c+T.n*T.m+(bits T).sum
  unfold debit
  omega

theorem back_spine (hs : 1 ≤ s) (hs' : s < T.n) (hw : w ≤ T.c) :
    off T s w + (back T s w).spine = T.spine := by
  have hg := gap_split hs hs'
  simp only [off, Tree.spine, back, Nat.mul_add, Nat.mul_one]
  omega

theorem back_gate (hs : 1 ≤ s) (hw : w ≤ T.c) (i : Fin (T.n-s)) :
    off T s w + (back T s w).gate i = T.gate ⟨s+i.val, by omega⟩ := by
  have he : s*(T.c+1) = (s-1)*(T.c+1)+(T.c+1) := by
    rw [← Nat.succ_mul, show (s-1).succ = s by omega]
  simp only [off, back, Tree.gate, Nat.add_mul]
  omega

theorem back_image (hs : 1 ≤ s) (hs' : s < T.n) (hw : w ≤ T.c) {p : Point}
    (hp : (back T s w).vertex p) : T.vertex (shift (off T s w) p) := by
  have hx := hp.1
  have hsp := back_spine hs hs' hw
  refine ⟨show off T s w+p.1 < T.spine by omega, ?_⟩
  rcases hp.2 with h | ⟨i, hg, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨⟨s+i.val, by have hx' : i.val < T.n-s := i.isLt; omega⟩, ?_, hd⟩
    exact (back_gate hs hw i).symm.trans (congrArg (off T s w + ·) hg)

theorem back_preimage (hs : 1 ≤ s) (hs' : s < T.n) (hw : w ≤ T.c) {p : Point}
    (hp : T.vertex p) (hx : off T s w ≤ p.1) :
    ∃ q, (back T s w).vertex q ∧ shift (off T s w) q = p := by
  have hsp := back_spine hs hs' hw
  have hu := hp.1
  refine ⟨(p.1-off T s w,p.2), ⟨show p.1-off T s w < (back T s w).spine by omega, ?_⟩,
    Prod.ext (Nat.add_sub_of_le hx) rfl⟩
  rcases hp.2 with h | ⟨i, hg, hd⟩
  · exact Or.inl h
  · have hi : s ≤ i.val := by
      by_cases h : i.val ≤ s-1
      · have := Nat.mul_le_mul_right (T.c+1) h
        unfold off at hx
        unfold Tree.gate at hg
        omega
      · omega
    let j : Fin (T.n-s) := ⟨i.val-s, by omega⟩
    have hj : (⟨s+j.val, by omega⟩ : Fin T.n) = i := Fin.ext (Nat.add_sub_of_le hi)
    have hgate := back_gate hs hw j
    rw [hj, hg] at hgate
    refine Or.inr ⟨j, ?_, ?_⟩
    · exact Nat.eq_sub_of_add_eq' hgate
    · change p.2 ≤ T.height ⟨s+j.val, by omega⟩
      rwa [hj]

theorem shift_dist (d : Nat) (p q : Point) : dist (shift d p) (shift d q) = dist p q := by
  simp [dist, shift, gap]
  grind

/-- Prefix and suffix use disjoint intervals of the original radii. -/
def Band (T : Tree) (a b : Nat) (P : Point → Prop) :=
  ∃ f : Nat → Point, (∀ r, a ≤ r → r < b → T.vertex (f r)) ∧
    ∀ p, P p → ∃ r, a ≤ r ∧ r < b ∧ dist (f r) p ≤ r

def Block (T : Tree) (s w : Nat) (p : Point) := T.vertex p ∧ p.1 < off T s w

def Front (T : Tree) (s w k t : Nat) := Band T (k-t) k (Block T s w)

def Rear (T : Tree) (s w z h : Nat) :=
  Band T z h (fun p ↦ T.vertex p ∧ off T s w ≤ p.1)

theorem merge (ht : t ≤ k) (hz : z ≤ k-t)
    (hf : Front T s w k t) (hr : Rear T s w z (k-t)) :
    PartialCovers T (fun r ↦ r ∈ Radius.interval z k) := by
  obtain ⟨f, hf, cf⟩ := hf
  obtain ⟨g, hg, cg⟩ := hr
  refine ⟨fun r ↦ if k-t ≤ r then f r else g r, ?_, ?_⟩
  · intro r h
    obtain ⟨h₁, h₂⟩ := Radius.mem_interval.mp h
    dsimp
    split
    · exact hf r (by omega) h₂
    · exact hg r h₁ (by omega)
  · intro p hp
    by_cases hx : p.1 < off T s w
    · obtain ⟨r, h₁, h₂, hd⟩ := cf p ⟨hp,hx⟩
      refine ⟨r, Radius.mem_interval.mpr ⟨by omega, h₂⟩, ?_⟩
      simpa only [if_pos h₁] using hd
    · obtain ⟨r, h₁, h₂, hd⟩ := cg p ⟨hp,by omega⟩
      refine ⟨r, Radius.mem_interval.mpr ⟨h₁, by omega⟩, ?_⟩
      simpa only [if_neg (Nat.not_le.mpr h₂)] using hd

theorem rear_back (hs : 1 ≤ s) (hs' : s < T.n) (hw : w ≤ T.c)
    (h : PartialCovers (back T s w) (fun r ↦ r ∈ Radius.interval z k)) :
    Rear T s w z k := by
  obtain ⟨g, hg, cg⟩ := h
  refine ⟨fun r ↦ shift (off T s w) (g r),
    fun r ha hb ↦ back_image hs hs' hw (hg r (Radius.mem_interval.mpr ⟨ha, hb⟩)), ?_⟩
  rintro p ⟨hp, hx⟩
  obtain ⟨q, hq, rfl⟩ := back_preimage hs hs' hw hp hx
  obtain ⟨r, hr, hd⟩ := cg q hq
  obtain ⟨ha, hb⟩ := Radius.mem_interval.mp hr
  exact ⟨r, ha, hb, by simpa only [shift_dist] using hd⟩

theorem end_spine (ht : Loose T) (w : Nat) :
    off T T.n w + T.b = T.spine + w := by
  have hn := ht.2.2.1
  simp only [off, Tree.spine, Nat.mul_add, Nat.mul_one]
  omega

theorem end_order (T : Tree) (w : Nat) :
    debit T T.n w + T.b = T.order + w := by
  have he : (bits T).take T.n = bits T :=
    List.take_of_length_le (by simp [bits])
  unfold debit
  rw [he]
  change _ = T.a+T.b+(T.n-1)*T.c+T.n*T.m+(bits T).sum+w
  omega

theorem past (ht : Loose T) (h : T.n < s ∨ (T.n = s ∧ T.b ≤ w)) :
    T.spine ≤ off T s w := by
  have hn := ht.2.2.1
  have hb := ht.2.1
  have he := end_spine ht w
  rcases h with h | ⟨rfl, _⟩
  · have hs := Nat.mul_le_mul_right (T.c+1) (show T.n-1+1 ≤ s-1 by omega)
    rw [Nat.succ_mul] at hs
    unfold off at *
    omega
  · omega

theorem done (ht : Loose T) (htk : t ≤ k) (hz : z ≤ k-t)
    (hf : Front T s w k t) (he : T.spine ≤ off T s w) :
    PartialCovers T (fun r ↦ r ∈ Radius.interval z k) := by
  apply merge htk hz hf
  have hx : 0 < T.spine := by have := ht.2.2.1; unfold Tree.spine; omega
  refine ⟨fun _ ↦ (0,0), fun _ _ _ ↦ ⟨hx, Or.inl rfl⟩, ?_⟩
  rintro p ⟨⟨hp,_⟩, hh⟩
  omega

theorem tail_flat {p : Point} (hp : T.vertex p) (hx : off T T.n w ≤ p.1) : p.2 = 0 := by
  rcases hp.2 with h | ⟨i, hg, _⟩
  · exact h
  · have := Nat.mul_le_mul_right (T.c+1) (show i.val ≤ T.n-1 by omega)
    unfold off at hx
    unfold Tree.gate at hg
    omega

theorem tail_path (ht : Loose T) (hw : w < T.b)
    (hc : T.b-w+z*z ≤ k*k) : Rear T T.n w z k := by
  have he := end_spine ht w
  let d := off T T.n w
  let x := fun r ↦ d + min (r*r+r-z*z) (T.b-w-1)
  refine ⟨fun r ↦ (x r, 0), ?_, ?_⟩
  · intro r _ _
    refine ⟨show x r < T.spine by unfold x d; omega, Or.inl rfl⟩
  · rintro p ⟨hp,hx⟩
    have hp' := hp.1
    have hd := tail_flat hp hx
    obtain ⟨r, hl, hu⟩ := square_partition k (p.1-off T T.n w+z*z) (by omega)
    have hr : z ≤ r.val := by
      by_cases h : r.val+1 ≤ z
      · have hsq := Nat.mul_le_mul h h
        rw [Nat.succ_mul, Nat.mul_succ] at hsq
        omega
      · omega
    have hsq := Nat.mul_le_mul hr hr
    refine ⟨r.val, hr, r.isLt, ?_⟩
    simp only [dist, gap, hd, x, d]
    grind

/-- The payment condition is needed only when an actual remainder survives. -/
def Pays (T : Tree) (s w H : Nat) : Prop :=
  off T s w < T.spine → H ≤ debit T s w

theorem paid_back (hs : 1 ≤ s) (hs' : s < T.n) (hw : w ≤ T.c) :
    off T s w < T.spine := by
  have := back_spine hs hs' hw
  have h : 0 < (back T s w).spine := by simp only [Tree.spine, back]; omega
  omega

theorem join_P (ht : Loose T) (hs : 1 ≤ s) (hw : w ≤ T.c) (htk : t ≤ k)
    (hN : T.order ≤ k*k) (hf : Front T s w k t) (pay : Pays T s w (t*(2*k-t)))
    (ih : Trim.P (k-t)) : Covers T k := by
  apply (partial_iff_covers ..).mp
  by_cases hx : T.spine ≤ off T s w
  · exact done ht htk (Nat.zero_le _) hf hx
  have hb := Radius.suffix_budget htk hN (pay (by omega))
  apply merge htk (Nat.zero_le _) hf
  by_cases hn : s < T.n
  · apply rear_back hs hn hw
    apply loose_P ih (back_loose ht hn w)
    have := back_order hs hn hw
    omega
  · have he : s = T.n ∧ w < T.b := by
      have h : ¬ (T.n < s ∨ (T.n = s ∧ T.b ≤ w)) := fun hh ↦ hx (past ht hh)
      omega
    obtain ⟨rfl, h⟩ := he
    apply tail_path ht h
    have := end_order T w
    omega

theorem join_Q (ht : Loose T) (hc : T.c = 0) (hs : 1 ≤ s) (htk : t < k)
    (hN : T.order ≤ k*(k-1)) (hf : Front T s 0 k t)
    (pay : Pays T s 0 (t*(2*k-t-1))) (ih : Trim.Q (k-t)) :
    PartialCovers T (fun r ↦ r ∈ Radius.interval 1 k) := by
  by_cases hx : T.spine ≤ off T s 0
  · exact done ht (by omega) (by omega) hf hx
  have hb := pay (by omega)
  have ha := ht.1
  have hb' := ht.2.1
  have hn : s < T.n := by
    have h : ¬ (T.n < s ∨ (T.n = s ∧ T.b ≤ 0)) := fun hh ↦ hx (past ht hh)
    omega
  apply merge (by omega) (by omega) hf
  apply rear_back hs hn (Nat.zero_le _)
  apply ih (back T s 0) ⟨show T.c-0 ≤ T.b by omega, ht.2.1, show 1 ≤ T.n-s by omega, ht.2.2.2⟩ hc
  have := Radius.q_charge htk
  have := back_order hs hn (Nat.zero_le _)
  omega

theorem prefix_sum (m : Nat) (l : List Nat) :
    (l.map (fun b ↦ m+b)).sum = l.length*m + l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem debit_formula (hs : s ≤ T.n) (w : Nat) :
    debit T s w = T.a + (((bits T).take s).map (fun b ↦ T.m+b)).sum + (s-1)*T.c + w := by
  rw [prefix_sum, List.length_take, show (bits T).length = T.n by simp [bits],
    Nat.min_eq_left hs]
  unfold debit
  omega

theorem off_uniform (ht : Loose T) (hs : 1 ≤ s) :
    off T s (T.c-T.a) = s*(T.c+1) := by
  have he : (s-1)*(T.c+1)+(T.c+1) = s*(T.c+1) := by
    rw [← Nat.succ_mul, show (s-1).succ = s by omega]
  have := ht.1
  unfold off
  omega

theorem debit_uniform (ht : Loose T) (hs : 1 ≤ s) :
    debit T s (T.c-T.a) = s*(T.m+T.c)+((bits T).take s).sum := by
  have he : (s-1)*T.c+T.c = s*T.c := by
    rw [← Nat.succ_mul, show (s-1).succ = s by omega]
  have := ht.1
  unfold debit
  rw [Nat.mul_add]
  omega

theorem off_zero (ht : Loose T) (hc : T.c = 0) (hs : 1 ≤ s) : off T s 0 = s := by
  simpa [hc] using off_uniform ht hs

theorem debit_zero (ht : Loose T) (hc : T.c = 0) (hs : 1 ≤ s) :
    debit T s 0 = s*T.m+((bits T).take s).sum := by
  simpa [hc] using debit_uniform ht hs

end Rake.Join

/- Trust audit for every exported theorem. -/
#print axioms Rake.Join.loose
#print axioms Rake.Join.flip_spine
#print axioms Rake.Join.flip_bits
#print axioms Rake.Join.flip_order
#print axioms Rake.Join.flip_gate
#print axioms Rake.Join.flip_vertex
#print axioms Rake.Join.unflip_vertex
#print axioms Rake.Join.flip_cover
#print axioms Rake.Join.loose_P
#print axioms Rake.Join.back_bits
#print axioms Rake.Join.back_loose
#print axioms Rake.Join.gap_split
#print axioms Rake.Join.back_order
#print axioms Rake.Join.back_spine
#print axioms Rake.Join.back_gate
#print axioms Rake.Join.back_image
#print axioms Rake.Join.back_preimage
#print axioms Rake.Join.shift_dist
#print axioms Rake.Join.merge
#print axioms Rake.Join.rear_back
#print axioms Rake.Join.end_spine
#print axioms Rake.Join.end_order
#print axioms Rake.Join.past
#print axioms Rake.Join.done
#print axioms Rake.Join.tail_flat
#print axioms Rake.Join.tail_path
#print axioms Rake.Join.paid_back
#print axioms Rake.Join.join_P
#print axioms Rake.Join.join_Q
#print axioms Rake.Join.prefix_sum
#print axioms Rake.Join.debit_formula
#print axioms Rake.Join.off_uniform
#print axioms Rake.Join.debit_uniform
#print axioms Rake.Join.off_zero
#print axioms Rake.Join.debit_zero
