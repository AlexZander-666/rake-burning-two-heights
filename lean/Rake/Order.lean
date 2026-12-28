import Rake.Layout

/-! The signed neighbouring-pair order in the narrow case.
A is the offset in the top v radii. The leading negative slot has offset zero.
The unpaired final positive slot, if present, gets offset v/2. -/
namespace Rake.Narrow

structure Order (v a b : Nat) (A : Nat → Nat) : Prop where
  bound : ∀ i, i < v → A i < v
  inj : ∀ i j, i < v → j < v → A i = A j → i = j
  gaps : ∀ i, i+1 < v → v < 2*A i+1 ∨ v < 2*A (i+1)+1
  first : A a = 0
  second : A b + 1 = v
  supp : ∀ i, i < v → 2*A i+1 ≤ v → 0 < A i →
    ∃ j, j < v ∧ (i+1=j ∨ j+1=i) ∧ v < 2*A j+1 ∧ A i + A j = v

variable {v a b i j : Nat} {A : Nat → Nat}

theorem Order.mirror (o : Order v a b A) (ha : a < v) (hb : b < v) :
    Order v (v-1-a) (v-1-b) (fun i ↦ A (v-1-i)) where
  bound i hi := o.bound _ (by omega)
  inj i j hi hj eq := by
    have := o.inj (v-1-i) (v-1-j) (by omega) (by omega) eq
    omega
  gaps i hi := by
    have := o.gaps (v-1-(i+1)) (by omega)
    rw [show v-1-(i+1)+1 = v-1-i by omega] at this
    exact this.symm
  first := by simpa only [show v-1-(v-1-a) = a by omega] using o.first
  second := by simpa only [show v-1-(v-1-b) = b by omega] using o.second
  supp i hi h1 h2 := by
    obtain ⟨j,hj,adj,pos,eq⟩ := o.supp (v-1-i) (by omega) h1 h2
    refine ⟨v-1-j,by omega,by omega,?_⟩
    rw [show v-1-(v-1-j) = j by omega]
    exact ⟨pos,eq⟩

def wing (v k len d : Nat) : Nat :=
  if d%2 = 0 then k+d/2 else if d = len then v/2 else v-(k+(d+1)/2)

structure Good (v k len : Nat) : Prop where
  room : 2*(k + len/2) < v
  odd : len%2 = 1 → v%2 = 0

variable {k len d : Nat}
theorem Good.shape (h : Good v k len) (hd : 1 ≤ d) (he : d ≤ len) :
    (d%2 = 0 ∧ wing v k len d = k+d/2 ∧ 0 < wing v k len d ∧ 2*wing v k len d < v) ∨
    (d%2 = 1 ∧ v < 2*wing v k len d+1 ∧ wing v k len d < v ∧
      ((d = len ∧ 2*wing v k len d = v) ∨
       (d < len ∧ wing v k len d + (k+(d+1)/2) = v ∧ v < 2*wing v k len d))) := by
  have := h.room
  have := h.odd
  unfold wing
  split
  · left; omega
  · right; split <;> omega

theorem Good.inj (h : Good v k len) (hi : 1 ≤ i) (hi' : i ≤ len)
    (hj : 1 ≤ j) (hj' : j ≤ len) (eq : wing v k len i = wing v k len j) : i = j := by
  have := h.shape hi hi'
  have := h.shape hj hj'
  omega

theorem Good.support (h : Good v k len) (hi : 1 ≤ i) (hi' : i ≤ len)
    (neg : 2*wing v k len i+1 ≤ v) :
    1 < i ∧ v < 2*wing v k len (i-1)+1 ∧ wing v k len i + wing v k len (i-1) = v := by
  have := h.shape hi hi'
  have := h.shape (d:=i-1) (by omega) (by omega)
  omega

theorem separate {u w : Nat} (h : Good v 0 u) (h' : Good v (u/2) w)
    (ht : u+1+w=v) (hi : 1 ≤ i) (hi' : i ≤ u) (hj : 1 ≤ j) (hj' : j ≤ w) :
    wing v 0 u i ≠ wing v (u/2) w j := by
  have := h.shape hi hi'
  have := h'.shape hj hj'
  omega

def pattern (v a i : Nat) :=
  if i = a then 0 else if a < i then wing v 0 (v-1-a) (i-a)
    else wing v ((v-1-a)/2) a (a-i)

theorem pattern_order (ha : a+1 < v) (hp : v%2 = 0 ∨ a%2 = 0)
    (hr : 2 < v → a+2 < v) : Order v a (a+1) (pattern v a) := by
  have h : Good v 0 (v-1-a) := ⟨by omega, by omega⟩
  have h' : Good v ((v-1-a)/2) a := ⟨by omega, by omega⟩
  have facts (i) (hi : i < v) :
      pattern v a i < v ∧ (pattern v a i = 0 ↔ i = a) ∧
      (i%2 ≠ a%2 → v < 2*pattern v a i + 1) := by
    unfold pattern
    split
    · omega
    split
    · have := h.shape (d:=i-a) (by omega) (by omega); omega
    · have := h'.shape (d:=a-i) (by omega) (by omega); omega
  refine ⟨fun i hi ↦ (facts i hi).1, ?_, ?_, by simp [pattern], ?_, ?_⟩
  · intro i j hi hj eq
    by_cases ei : i = a
    · have := facts i hi; have := facts j hj; omega
    by_cases ej : j = a
    · have := facts i hi; have := facts j hj; omega
    simp only [pattern, if_neg ei, if_neg ej] at eq
    split at eq <;> split at eq
    · have := h.inj (i:=i-a) (j:=j-a) (by omega) (by omega) (by omega) (by omega) eq; omega
    · exact (separate h h' (i:=i-a) (j:=a-j) (by omega) (by omega) (by omega)
        (by omega) (by omega) eq).elim
    · exact (separate h h' (i:=j-a) (j:=a-i) (by omega) (by omega) (by omega)
        (by omega) (by omega) eq.symm).elim
    · have := h'.inj (i:=a-i) (j:=a-j) (by omega) (by omega) (by omega) (by omega) eq; omega
  · intro i hi
    have := (facts i (by omega)).2.2
    have := (facts (i+1) hi).2.2
    omega
  · have := h.shape (d:=1) (by omega) (by omega)
    rw [pattern, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    omega
  · intro i hi neg pos
    have := (facts i hi).2.1
    by_cases lt : a < i
    · rw [pattern, if_neg (by omega), if_pos lt] at neg
      obtain ⟨hb, hp', eq⟩ := h.support (i:=i-a) (by omega) (by omega) neg
      refine ⟨i-1, by omega, by omega, ?_⟩
      simp only [pattern, if_neg (show i ≠ a by omega), if_pos lt,
        if_neg (show i-1 ≠ a by omega), if_pos (show a < i-1 by omega),
        show i-1-a = i-a-1 by omega]
      exact ⟨hp',eq⟩
    · rw [pattern,if_neg (by omega),if_neg lt] at neg
      obtain ⟨hb, hp', eq⟩ := h'.support (i:=a-i) (by omega) (by omega) neg
      refine ⟨i+1, by omega, by omega, ?_⟩
      simp only [pattern, if_neg (show i ≠ a by omega), if_neg lt,
        if_neg (show i+1 ≠ a by omega), if_neg (show ¬a < i+1 by omega),
        show a-(i+1) = a-i-1 by omega]
      exact ⟨hp',eq⟩

theorem order_bit_le (T : Tree) (i : Nat) : bit T i ≤ 1 := by
  unfold bit
  split
  · exact Bool.toNat_le _
  omega

theorem Order.layout (o : Order v a b A) (T : Tree) (η : Nat)
    (ha : a < v) (hb : b < v) (adj : a+1 = b ∨ b+1 = a)
    (hs : bit T a + bit T b ≤ T.c+η) (hf : v=4 → T.a=1 → bit T a = 0) :
    Layout T v η A where
  bound := o.bound
  inj := o.inj
  gaps := o.gaps
  support i hi hn := by
    by_cases h : A i = 0
    · have e := o.inj i a hi ha (h.trans o.first.symm)
      subst i
      have := o.second
      exact ⟨b,hb,adj,by omega,Or.inl ⟨o.first,o.second,hs⟩⟩
    obtain ⟨j,hj,hij,pos,eq⟩ := o.supp i hi hn (by omega)
    exact ⟨j,hj,hij,pos,Or.inr ⟨by omega,eq⟩⟩
  four i hi h4 he hz := by
    have e := o.inj i a hi ha (hz.trans o.first.symm)
    exact e.symm ▸ hf h4 he

def Start (v a b : Nat) : Prop :=
  a < v ∧ b < v ∧ (a+1=b ∨ b+1=a) ∧ (v%2 = 0 ∨ a%2 = 0) ∧
  (2 < v → (a+1=b → a+2 < v) ∧ (b+1=a → 2 ≤ a))

theorem arrange (T : Tree) (η : Nat) (h : Start v a b)
    (hs : bit T a + bit T b ≤ T.c+η) (hf : v=4 → T.a=1 → bit T a = 0) :
    ∃ A, Layout T v η A := by
  unfold Start at h
  have ex : ∃ A, Order v a b A := by
    by_cases e : a+1=b
    · subst b
      exact ⟨_, pattern_order (by omega) (by omega) (by omega)⟩
    · have q := pattern_order (v:=v) (a:=v-1-a) (by omega) (by omega) (by omega)
      have z := q.mirror (by omega) (by omega)
      rw [show v-1-(v-1-a) = a by omega, show v-1-(v-1-a+1) = b by omega] at z
      exact ⟨_,z⟩
  obtain ⟨A,o⟩ := ex
  exact ⟨A, o.layout T η h.1 h.2.1 h.2.2.1 hs hf⟩

theorem consecutive (T : Tree) (hi : i+1 < v)
    (hs : bit T i + bit T (i+1) = 0) : ∃ A, Layout T v 0 A := by
  have cases : Start v i (i+1) ∨ Start v (i+1) i := by unfold Start; omega
  rcases cases with h | h <;> exact arrange T 0 h (by omega) (by omega)

theorem one_short (T : Tree) (η : Nat) (hv : 2 ≤ v) (hi : i < v) (hs : bit T i = 0)
    (hc : 1 ≤ T.c+η) : ∃ A, Layout T v η A := by
  have cases : Start v i (i+1) ∨ Start v i (i-1) ∨ (v%2 = 1 ∧ Start v (i-1) i) := by
    unfold Start; omega
  rcases cases with h | h | ⟨hv',h⟩
  · have := order_bit_le T (i+1); exact arrange T η h (by omega) (by omega)
  · have := order_bit_le T (i-1); exact arrange T η h (by omega) (by omega)
  · have := order_bit_le T (i-1); exact arrange T η h (by omega) (by omega)

#print axioms consecutive
#print axioms one_short
end Rake.Narrow
