import Rake.Uniform
import Rake.Join

/-! Wide gaps and the three uniform reductions following (8). -/

namespace Rake.Wide

open Join Pair.Embed

variable {T U : Tree} {k v s j e x y z r R w : Nat}

def L (k v j : Nat) := k-v+j
def H (k j : Nat) := k-1-j
def M (k v : Nat) := k-v+v/2
def D (v j : Nat) := v-1-2*j
def cut (T : Tree) (s : Nat) := s*(T.c+1)
def cnt (T : Tree) (v : Nat) := ((bits T).take v).sum

/-- Reserve index e for the last pair. Move the displaced index into its place. -/
def slot (v e j : Nat) := if j = e then v/2-1 else j

def Bad (T : Tree) (v j : Nat) :=
  T.c ≤ 2*D v j ∧ 2*D v j ≤ T.c+2

structure Data (T : Tree) (k v : Nat) : Prop where
  a : T.a ≤ T.c
  b : T.b = T.c
  n : T.n = v
  m : 2 ≤ T.m
  c : 2 ≤ T.c
  vpos : 2 ≤ v
  vk : v ≤ k
  eq : T.m + T.c = 2*k-v
  left : T.a ≤ v-2

structure Choice (T : Tree) (v e : Nat) : Prop where
  lt : e < v/2
  special : T.a = T.c → e = 0
  rest : ∀ i, i < v/2 → i ≠ e → T.a = T.c ∨ ¬ Bad T v i

theorem choose (d : Data T k v) : ∃ e, Choice T v e := by
  have := d.vpos
  by_cases h : T.a = T.c
  · exact ⟨0, by omega, fun _ ↦ rfl, fun _ _ _ ↦ Or.inl h⟩
  by_cases hb : ∃ i, i < v/2 ∧ Bad T v i
  · obtain ⟨i, hi, hb⟩ := hb
    refine ⟨i, hi, fun he ↦ (h he).elim, ?_⟩
    intro j hj hne
    right
    intro hj'
    apply hne
    exact Pair.unique_index (v := v) (by unfold D; omega) (by unfold D; omega) hj' hb
  · exact ⟨0, by omega, fun he ↦ (h he).elim, fun i hi _ ↦
      Or.inr fun bad ↦ hb ⟨i,hi,bad⟩⟩

theorem safe_slot (hj : j < v/2-1) : slot v e j < v/2 ∧ slot v e j ≠ e := by
  unfold slot
  split <;> omega

theorem slot_inj {i : Nat} (hi : i < j) (hj : j < v/2-1) :
    slot v e i ≠ slot v e j := by
  unfold slot
  split <;> split <;> omega

theorem radii (d : Data T k v) (hj : j < v/2) :
    Pair.Radii (T.m+T.c) (D v j) (L k v j) (H k j) := by
  have := d.eq
  have := d.vk
  unfold D L H
  constructor <;> omega

def Free (k v e j r : Nat) : Prop :=
  k-v ≤ r ∧ r < k ∧
  ∀ i, i < j → r ≠ L k v (slot v e i) ∧ r ≠ H k (slot v e i)

theorem pair_free {i : Nat} (d : Data T k v) (hj : j ≤ v/2-1) (hi : i < v/2)
    (hne : ∀ l, l < j → slot v e l ≠ i) :
    Free k v e j (L k v i) ∧ Free k v e j (H k i) := by
  have := d.vk
  unfold Free L H
  refine ⟨⟨by omega, by omega, ?_⟩, ⟨by omega, by omega, ?_⟩⟩ <;> intro l hl <;>
    have h := (safe_slot (e := e) (show l < v/2-1 by omega)).1 <;>
    have := hne l hl <;> omega

theorem mid_free (d : Data T k v) (hodd : v%2 = 1) :
    Free k v e (v/2-1) (M k v) := by
  have := d.vk
  unfold Free M L H
  refine ⟨by omega, by omega, ?_⟩
  intro l hl
  have := (safe_slot (e := e) hl).1
  omega

def Plan (T : Tree) (S : Nat → Prop) (x y : Nat) : Prop :=
  ∃ f : Nat → Point, (∀ r, T.vertex (f r)) ∧
    ∀ p, T.vertex p → x ≤ p.1 → p.1 < y → ∃ r, S r ∧ dist (f r) p ≤ r

def Duo (T : Tree) (r R x y : Nat) := Two T r R (Slice T x (y-1))
def Solo (T : Tree) (r x y : Nat) := One T r (Slice T x (y-1))

theorem combine {S A : Nat → Prop} {a b : Nat}
    (pair : Duo T r R a b) (other : Plan T A x y) (hr : r < R)
    (hr₁ : S r) (hr₂ : S R) (hA : ∀ t, A t → S t ∧ t ≠ r ∧ t ≠ R)
    {p q : Nat} (cover : ∀ u, p ≤ u → u < q → (a ≤ u ∧ u < b) ∨ (x ≤ u ∧ u < y)) :
    Plan T S p q := by
  obtain ⟨u,v,hu,hv,h⟩ := pair
  obtain ⟨f,hf,hf'⟩ := other
  let g := fun t ↦ if t = r then u else if t = R then v else f t
  refine ⟨g, ?_, ?_⟩
  · intro t
    unfold g
    split
    · exact hu
    split
    · exact hv
    · exact hf _
  intro t ht hp hq
  rcases cover _ hp hq with h₁ | h₂
  · rcases h t ⟨ht, h₁.1, by omega⟩ with hl | hr'
    · exact ⟨r, hr₁, by simpa [g] using hl⟩
    · exact ⟨R, hr₂, by simpa [g, Nat.ne_of_gt hr] using hr'⟩
  obtain ⟨i,hi,h'⟩ := hf' t ht h₂.1 h₂.2
  obtain ⟨a',b',c'⟩ := hA i hi
  exact ⟨i,a',by simpa [g,b',c'] using h'⟩

theorem plan_one (h : Solo T r x y) : Plan T (· = r) x y := by
  obtain ⟨z,hz,h⟩ := h
  exact ⟨fun _ ↦ z, fun _ ↦ hz, fun p hp hl hr ↦ ⟨r,rfl,h p ⟨hp,hl,by omega⟩⟩⟩

theorem room (d : Data T k v) (i : Fin T.n) (hw : w ≤ T.c) :
    T.gate i + w < T.spine := by
  have h := Nat.mul_le_mul_right T.c (show i.val ≤ T.n-1 by omega)
  have := d.b
  unfold Tree.gate Tree.spine
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem height (d : Data T k v) (i : Fin T.n) :
    0 < T.height i ∧ T.height i ≤ T.m ∧ T.height i + 1 = T.m + (T.eps i).toNat := by
  have := d.m
  unfold Tree.height
  cases T.eps i <;> simp <;> omega

theorem pair_at (d : Data T k v) (hs : s+2 ≤ T.n) (hw : w ≤ T.c)
    (h : Pair.Block (T.height ⟨s,by omega⟩) T.a T.c (T.height ⟨s+1,by omega⟩) w r R) :
    Duo T r R (cut T s) (off T (s+2) w) := by
  let i : Fin T.n := ⟨s,by omega⟩
  let j : Fin T.n := ⟨s+1,by omega⟩
  have z := two_interval T i j rfl (show T.a ≤ T.gate i by unfold Tree.gate; omega)
    (room d j hw) d.a hw h
  rw [Uniform.left_eq] at z
  have e : off T (s+2) w - 1 = T.gate j + w := by
    simp only [off, Tree.gate, j, show s+2-1 = s+1 by omega]
    omega
  unfold Duo
  rwa [e]

theorem one_at (d : Data T k v) (hs : s+1 ≤ T.n) (hw : w ≤ T.c)
    {u : Nat} (hu : u ≤ T.a)
    (h : Pair.Gate (T.height ⟨s,by omega⟩) (T.a-u) w r) :
    Solo T r (cut T s + u) (off T (s+1) w) := by
  let i : Fin T.n := ⟨s,by omega⟩
  have z := one_interval T i (show T.a-u ≤ T.gate i by unfold Tree.gate; omega)
    (room d i hw) (Nat.le_trans (Nat.sub_le _ _) d.a) hw h
  have e : off T (s+1) w - 1 = T.gate i + w := by
    simp only [off, Tree.gate, i, Nat.add_sub_cancel]
    omega
  have f : T.gate i - (T.a-u) = cut T s + u := by
    simp only [Tree.gate, cut, i]
    omega
  unfold Solo
  rw [e, ← f]
  exact z

theorem eq_cut (d : Data T k v) (hs : 1 ≤ s) : off T s (T.c-T.a) = cut T s := by
  have := d.vpos
  have := d.n
  have := d.m
  exact off_uniform ⟨d.a, Nat.le_of_eq d.b, by omega, by omega⟩ hs

theorem ordinary (d : Data T k v) (c : Choice T v e) (hj : j < v/2-1) :
    Duo T (L k v (slot v e j)) (H k (slot v e j)) (cut T (2*j)) (cut T (2*(j+1))) := by
  have := d.n
  have hs : 2*j+2 ≤ T.n := by omega
  obtain ⟨h₁,h₂⟩ := safe_slot (e := e) hj
  have hh := (height d ⟨2*j,by omega⟩).2.1
  have hk := (height d ⟨2*j+1,by omega⟩).2.1
  have hrad := radii d h₁
  rw [show 2*(j+1) = 2*j+2 by omega, ← eq_cut d (s := 2*j+2) (by omega)]
  apply pair_at d hs (Nat.sub_le _ _)
  have ha := d.a
  rcases c.rest _ h₁ h₂ with h | h
  · exact Pair.extreme d.m d.c hh hk (by omega) hrad (by omega)
  · exact Pair.normal d.m d.c hh hk (by omega) hrad h

theorem chain {j : Nat} (d : Data T k v) (c : Choice T v e) (hj : j ≤ v/2-1)
    (tail : Plan T (Free k v e (v/2-1)) (cut T (2*(v/2-1))) y) :
    Plan T (Free k v e j) (cut T (2*j)) y := by
  by_cases he : j = v/2-1
  · rwa [he]
  have hj' : j < v/2-1 := by omega
  have more := chain d c (j := j+1) (by omega) tail
  have hslot := (safe_slot (e := e) hj').1
  obtain ⟨hl,hr⟩ := pair_free (e := e) d hj hslot (fun _ hi ↦ slot_inj hi hj')
  have hv := d.vk
  apply combine (ordinary d c hj') more (by unfold L H; omega) hl hr
  · intro t ht
    exact ⟨⟨ht.1,ht.2.1,fun i hi ↦ ht.2.2 i (by omega)⟩,ht.2.2 j (by omega)⟩
  · intros; omega
termination_by v/2-1-j

theorem count_last (d : Data T k v) (hs : s+1 = v) :
    (T.eps ⟨s,by have := d.n; omega⟩).toNat ≤ cnt T v := by
  have := d.n
  have hl : s < (bits T).length := by simp [bits]; omega
  unfold cnt
  subst v
  rw [List.take_succ_eq_append_getElem hl, List.sum_append, List.sum_singleton]
  simp only [bits, List.getElem_ofFn]
  omega

theorem count_pair (d : Data T k v) (hs : s+2 = v) :
    (T.eps ⟨s,by have := d.n; omega⟩).toNat +
    (T.eps ⟨s+1,by have := d.n; omega⟩).toNat ≤ cnt T v := by
  have := d.n
  have hl : s+1 < (bits T).length := by simp [bits]; omega
  unfold cnt
  subst v
  rw [List.take_succ_eq_append_getElem hl,
    List.take_succ_eq_append_getElem (show s < (bits T).length by omega),
    List.sum_append, List.sum_append, List.sum_singleton, List.sum_singleton]
  simp only [bits, List.getElem_ofFn]
  omega

theorem last_pair (d : Data T k v) (c : Choice T v e) (hs : s+2 = v) :
    ∃ w ≤ T.c, T.c-T.a ≤ w + cnt T v ∧ Duo T (L k v e) (H k e) (cut T s) (off T v w) := by
  have := d.n
  have ha := d.a
  let i : Fin T.n := ⟨s,by omega⟩
  let j : Fin T.n := ⟨s+1,by omega⟩
  obtain ⟨_,hi,hi'⟩ := height d i
  obtain ⟨_,hj,hj'⟩ := height d j
  obtain ⟨hu,hz,hb⟩ := Pair.trim_last d.m d.c hi hj hi' hj'
    (l := T.a) (w := T.c-T.a) (by omega) (radii d c.lt)
  have hsum : (T.eps i).toNat + (T.eps j).toNat ≤ cnt T v := count_pair d hs
  let w := T.c-T.a-min (T.c-T.a) ((T.eps i).toNat + (T.eps j).toNat)
  refine ⟨w, by unfold w; omega, by unfold w; omega, ?_⟩
  subst v
  exact pair_at d (by omega) (by unfold w; omega) hb

theorem final_free (d : Data T k v) (c : Choice T v e) :
    Free k v e (v/2-1) (L k v e) ∧ Free k v e (v/2-1) (H k e) :=
  pair_free d (Nat.le_refl _) c.lt (fun _ h ↦ (safe_slot h).2)

theorem odd_join {a b : Nat} (d : Data T k v) (c : Choice T v e) (ho : v%2 = 1)
    (pair : Duo T (L k v e) (H k e) a b) (one : Solo T (M k v) x y)
    {u z : Nat} (h : ∀ p, u ≤ p → p < z → (a ≤ p ∧ p < b) ∨ (x ≤ p ∧ p < y)) :
    Plan T (Free k v e (v/2-1)) u z := by
  obtain ⟨hl,hr⟩ := final_free d c
  have := d.vk
  have := c.lt
  refine combine pair (plan_one one) (by unfold L H; omega) hl hr ?_ h
  intro t ht
  change t = M k v at ht
  subst t
  exact ⟨mid_free d ho, by unfold M L; omega, by unfold M H; omega⟩

def Tail (T : Tree) (k v e s : Nat) :=
  ∃ w ≤ T.c, T.c-T.a ≤ w + cnt T v ∧
    Plan T (Free k v e (v/2-1)) (cut T s) (off T v w)

theorem even_tail (d : Data T k v) (c : Choice T v e) (hs : s+2 = v) : Tail T k v e s := by
  obtain ⟨w,hw,hc,h⟩ := last_pair d c hs
  obtain ⟨hl,hr⟩ := final_free d c
  have := d.vk
  have := c.lt
  have hempty : Plan T (fun _ ↦ False) 0 0 := by
    obtain ⟨z,_,hz,_⟩ := h
    exact ⟨fun _ ↦ z,fun _ ↦ hz, fun p _ _ hp ↦ by omega⟩
  exact ⟨w,hw,hc,combine h hempty (by unfold L H; omega) hl hr
    (fun _ h' ↦ h'.elim) (fun _ h₁ h₂ ↦ Or.inl ⟨h₁,h₂⟩)⟩

theorem mid_eq (d : Data T k v) (ho : v%2 = 1) : 2*M k v+1 = T.m+T.c := by
  have := d.eq
  have := d.vk
  unfold M
  omega

/-- Interior: the singleton precedes the reserved pair. -/
theorem interior_tail (d : Data T k v) (c : Choice T v e) (ho : v%2 = 1)
    (hs : s+3 = v) (ha : 0 < T.a) (hb : T.a < T.c) : Tail T k v e s := by
  have := d.n
  have hq := mid_eq d ho
  let i : Fin T.n := ⟨s, by omega⟩
  obtain ⟨h₁,h₂,_⟩ := height d i
  have h₃ : Pair.Gate (T.height i) (T.a-0) (T.c-T.a) (M k v) :=
    Pair.gate_interior h₁ (by omega) (by omega) (by omega)
  have one := one_at d (s := s) (by omega) (Nat.sub_le _ _) (Nat.zero_le _) h₃
  rw [Nat.add_zero, eq_cut d (by omega)] at one
  obtain ⟨w,hw,he,pair⟩ := last_pair d c (s := s+1) (by omega)
  exact ⟨w,hw,he,odd_join d c ho pair one (by intros; omega)⟩

/-- Zero left tail: shorten the terminal right tail exactly by the last bit. -/
theorem left_tail (d : Data T k v) (c : Choice T v e) (ho : v%2 = 1)
    (hs : s+3 = v) (ha : T.a = 0) : Tail T k v e s := by
  have := d.n
  have hq := mid_eq d ho
  have hc := d.c
  let i : Fin T.n := ⟨s+2,by omega⟩
  have hb : (T.eps i).toNat ≤ 1 := by cases T.eps i <;> decide
  have he : (T.eps i).toNat ≤ cnt T v := count_last d (by omega)
  let w := T.c-(T.eps i).toNat
  have hh := (height d i).2.2
  have hg : Pair.Gate (T.height i) (T.a-0) w (M k v) :=
    Pair.gate_small (by unfold w; omega)
  have one := one_at d (s := s+2) (by omega) (Nat.sub_le _ _) (Nat.zero_le _) hg
  rw [Nat.add_zero, show s+2+1=v by omega] at one
  have pair : Duo T (L k v e) (H k e) (cut T s) (cut T (s+2)) := by
    rw [← eq_cut d (s := s+2) (by omega)]
    apply pair_at d (by omega) (Nat.sub_le _ _)
    exact Pair.extreme d.m d.c (height d _).2.1 (height d _).2.1 (by omega)
      (radii d c.lt) (by omega)
  change Solo T (M k v) (cut T (s+2)) (off T v w) at one
  exact ⟨w,Nat.sub_le _ _,by unfold w; omega,odd_join d c ho pair one (by intros; omega)⟩

/-- Full left tail: shift one vertex from the singleton to the large-difference pair.
This same choice works for a short or long final tooth. -/
theorem right_tail (d : Data T k v) (c : Choice T v e) (ho : v%2 = 1)
    (hs : s+3 = v) (ha : T.a = T.c) : Tail T k v e s := by
  have := d.n
  have hq := mid_eq d ho
  have hc := d.c
  have hleft := d.left
  have hzero := c.special ha
  let i : Fin T.n := ⟨s+2,by omega⟩
  have hh := (height d i).2.1
  have hg : Pair.Gate (T.height i) (T.a-1) 0 (M k v) := Pair.gate_small (by omega)
  have one := one_at d (s := s+2) (by omega) (Nat.zero_le _) (by omega) hg
  rw [show s+2+1=v by omega] at one
  have pair : Duo T (L k v e) (H k e) (cut T s) (off T (s+2) 1) := by
    apply pair_at d (by omega) (by omega)
    rw [ha]
    exact Pair.shifted d.m d.c (height d _).2.1 (height d _).2.1
      (radii d c.lt) (by unfold D; omega)
  have he : off T (s+2) 1 = cut T (s+2)+1 := by
    rw [← eq_cut d (by omega)]
    unfold off
    omega
  rw [he] at pair
  exact ⟨0,by omega,by omega,odd_join d c ho pair one (by intros; omega)⟩

theorem allocation (d : Data T k v) :
    ∃ w ≤ T.c, T.c-T.a ≤ w + cnt T v ∧ Front T v w k v := by
  obtain ⟨e,c⟩ := choose d
  have := d.vpos
  have := d.a
  have tail : Tail T k v e (2*(v/2-1)) := by
    by_cases ho : v%2 = 1
    · by_cases ha : T.a = 0
      · exact left_tail d c ho (by omega) ha
      by_cases hb : T.a = T.c
      · exact right_tail d c ho (by omega) hb
      exact interior_tail d c ho (by omega) (by omega) (by omega)
    · exact even_tail d c (by omega)
  obtain ⟨w,hw,he,tail⟩ := tail
  obtain ⟨f,hf,h⟩ := chain d c (j := 0) (by omega) tail
  refine ⟨w,hw,he,f,fun r _ _ ↦ hf r,?_⟩
  rintro p ⟨hp,hx⟩
  obtain ⟨r,hr,hd⟩ := h p hp (by simp [cut]) hx
  exact ⟨r,hr.1,hr.2.1,hd⟩

/-- This legal supertree changes only the terminal tail. It handles either orientation. -/
def grow (T : Tree) : Tree := {T with b := T.c}

theorem grown (h : Loose T) : (grow T).legal := ⟨h.1,Nat.le_refl _,h.2.2⟩

theorem grow_inc (h : Loose T) {p : Point} (hp : T.vertex p) : (grow T).vertex p := by
  refine ⟨?_,hp.2⟩
  have := hp.1
  have := h.2.1
  simp only [Tree.spine, grow] at *
  omega

theorem project (ht : Loose T) (q : Point) :
    ∃ z, T.vertex z ∧ ∀ p, T.vertex p → dist z p ≤ dist q p := by
  obtain ⟨⟨u,v⟩,hz,h⟩ := Uniform.project (grown ht) q
  by_cases hu : u < T.spine
  · exact ⟨(u,v),⟨hu,hz.2⟩,fun p hp ↦ h p (grow_inc ht hp)⟩
  have hn := ht.2.2.1
  have hp : 0 < T.spine := by unfold Tree.spine; omega
  refine ⟨(T.spine-1,0),⟨show T.spine-1 < T.spine by omega,Or.inl rfl⟩,?_⟩
  rintro ⟨a,b⟩ ha
  apply Nat.le_trans _ (h _ (grow_inc ht ha))
  have : a < T.spine := ha.1
  simp only [dist, gap]
  split <;> split <;> omega

theorem transfer (ht : Loose T) (hf : Front U v w k v)
    (inc : ∀ p, Block T v w p → Block U v w p) : Front T v w k v := by
  obtain ⟨f,_,h⟩ := hf
  let g := fun r ↦ Classical.choose (project ht (f r))
  have spec := fun r ↦ Classical.choose_spec (project ht (f r))
  refine ⟨g,fun r _ _ ↦ (spec r).1,?_⟩
  intro p hp
  obtain ⟨r,hl,hr,hd⟩ := h p (inc p hp)
  exact ⟨r,hl,hr,Nat.le_trans ((spec r).2 p hp.1) hd⟩

def extend (T : Tree) (v : Nat) : Tree :=
  { T with b := T.c, n := v, eps := fun i ↦ if h : i.val < T.n then T.eps ⟨i.val,h⟩ else false }

theorem extend_inc (hv : 1 ≤ v) (hw : w ≤ T.c) (p : Point) (hp : Block T v w p) :
    Block (extend T v) v w p := by
  obtain ⟨⟨_,hp⟩,hx⟩ := hp
  refine ⟨⟨?_,?_⟩,hx⟩
  · simp only [Tree.spine, extend, off, Nat.mul_add, Nat.mul_one] at hx ⊢
    omega
  rcases hp with h | ⟨i,hi,hd⟩
  · exact Or.inl h
  have h' : i.val < v := by
    by_cases h : v ≤ i.val
    · have hm := Nat.mul_le_mul_right (T.c+1) (show v-1+1 ≤ i.val by omega)
      rw [Nat.succ_mul] at hm
      unfold off at hx
      unfold Tree.gate at hi
      omega
    · omega
  refine Or.inr ⟨⟨i.val,h'⟩,hi,?_⟩
  simp only [Tree.height, extend, dif_pos i.isLt] at hd ⊢
  exact hd

theorem extend_cnt (T : Tree) (hv : v ≤ T.n) : cnt (extend T v) v = cnt T v := by
  unfold cnt
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [bits,extend,Nat.min_eq_left hv]
  · intro i hi hj
    simp only [List.length_take,bits,List.length_ofFn,extend] at hi hj
    have hh : i < T.n := by omega
    simp only [bits, List.getElem_take, List.getElem_ofFn, extend, dif_pos hh]

/-- The charge is checked only if real vertices survive the proposed cut. -/
theorem front (T : Tree) (k v : Nat) (h : Loose T) (hm : 2 ≤ T.m)
    (hv : 2 ≤ v) (hvk : v ≤ k) (hq : T.m+T.c = 2*k-v)
    (ha : T.a ≤ v-2) (hc : 2 ≤ T.c) :
    ∃ w ≤ T.c, Front T v w k v ∧ Pays T v w (v*(2*k-v)) := by
  have d : Data (extend T v) k v := ⟨h.1,rfl,rfl,hm,hc,hv,hvk,hq,ha⟩
  obtain ⟨w,hw,he,hf⟩ := allocation d
  change w ≤ T.c at hw
  refine ⟨w,hw,transfer h hf (extend_inc (by omega) hw),?_⟩
  intro hrem
  have hn : v ≤ T.n := by
    have h' : ¬ T.n < v := fun ht ↦ (Nat.not_le.mpr hrem) (past h (Or.inl ht))
    omega
  change T.c-T.a ≤ w + cnt (extend T v) v at he
  rw [extend_cnt T hn] at he
  have paid := debit_uniform h (s := v) (by omega)
  rw [hq] at paid
  unfold cnt at he
  unfold debit at paid ⊢
  omega

theorem cover (T : Tree) (k v : Nat) (h : Loose T) (hn : 2 ≤ T.n) (hm : 3 ≤ T.m)
    (hN : T.order ≤ k*k) (hv : 2 ≤ v) (hvk : v ≤ k) (hq : T.m+T.c = 2*k-v)
    (he : T.a + (T.eps ⟨0, by omega⟩).toNat ≤ v-2)
    (ih : ∀ u, u < k → Trim.P u) (hc : 2 ≤ T.c) : Covers T k := by
  obtain ⟨w,hw,hf,hpay⟩ := front T k v h (by omega) hv hvk hq (by omega) hc
  exact join_P h (by omega) hw hvk hN hf hpay (ih _ (by omega))

/-- Uniform cuts are also valid in the reversed orientation. -/
theorem uniform_front (ht : Loose T) (hs : 1 ≤ s) (hk : s ≤ k)
    (hx : 1 ≤ x) (hq : x+T.c = 2*k-s)
    (hh : ∀ i : Fin T.n, i.val < s → T.height i + 1 ≤ x) :
    Front T s (T.c-T.a) k s := by
  have hu := Uniform.prefixBand (grow T) (grown ht) hk hx hq hh
  obtain ⟨f,hf,h⟩ := hu
  apply transfer (U := grow T) ht
  · refine ⟨f,hf,?_⟩
    rintro p ⟨hp,hp'⟩
    change p.1 < off T s (T.c-T.a) at hp'
    rw [off_uniform ht hs] at hp'
    exact h p hp (Nat.zero_le _) hp'
  · exact fun _ hp ↦ ⟨grow_inc ht hp.1,hp.2⟩

theorem all_long_count (hs : s ≤ T.n)
    (hl : ∀ i : Fin T.n, i.val < s → T.eps i = true) : cnt T s = s := by
  induction s with
  | zero => simp [cnt]
  | succ s ih =>
    have hlen : s < (bits T).length := by simp [bits]; omega
    have h := ih (by omega) (fun i hi ↦ hl i (by omega))
    have he : (bits T)[s] = 1 := by
      simp only [bits, List.getElem_ofFn]
      rw [hl _ (by simp)]
      rfl
    unfold cnt at h ⊢
    rw [List.take_succ_eq_append_getElem hlen, List.sum_append, List.sum_singleton, h, he]

/-- The first two reductions both take s=v-1. In the short-tree case the
projection already covers the whole tree and payment is never invoked. -/
theorem long_or_done (ht : Loose T) (hN : T.order ≤ k*k)
    (hv : 2 ≤ v) (hvk : v ≤ k) (hq : T.m+T.c = 2*k-v)
    (ih : ∀ u, u < k → Trim.P u)
    (case' : (T.c = 0 ∧ T.n < v) ∨
      (v-1 ≤ T.n ∧ ∀ i : Fin T.n, i.val < v-1 → T.eps i = true)) :
    Covers T k := by
  have hs : 1 ≤ v-1 := by omega
  have he : T.m+1+T.c = 2*k-(v-1) := by omega
  have hf := uniform_front ht hs (k := k) (by omega) (by omega) he
    (fun i _ ↦ Uniform.height_le (grown ht) i)
  apply join_P ht hs (Nat.sub_le _ _) (by omega) hN hf _ (ih _ (by omega))
  intro hx
  rcases case' with ⟨hc, hn⟩ | ⟨hn,hl⟩
  · have := ht.2.1
    have hu : T.n < v-1 ∨ (T.n = v-1 ∧ T.b ≤ T.c-T.a) := by omega
    exact False.elim ((Nat.not_le.mpr hx) (past ht hu))
  · have hc := all_long_count hn hl
    unfold cnt at hc
    rw [debit_uniform ht hs, hc, ← he, show T.m+1+T.c = (T.m+T.c)+1 by omega,
      Nat.mul_succ]
    exact Nat.le_refl _

theorem short_prefix (ht : Loose T) (hN : T.order ≤ k*k)
    (hv : 2 ≤ v) (hvk : v ≤ k) (hq : T.m+T.c = 2*k-v)
    (ih : ∀ u, u < k → Trim.P u) (hs : ∀ i : Fin T.n, i.val < v → T.eps i = false) :
    Covers T k := by
  have hm := ht.2.2.2
  have hf := uniform_front ht (by omega) hvk hm hq (by
    intro i hi
    rw [Tree.height, hs i hi]
    simp
    omega)
  apply join_P ht (by omega) (Nat.sub_le _ _) hvk hN hf _ (ih _ (by omega))
  intro _
  rw [debit_uniform ht (by omega), hq]
  omega

/-- Everything following (8) except the genuinely mixed cases c=0 or c=1. -/
theorem dispatch (T : Tree) (k v : Nat) (h : Loose T) (hn : 2 ≤ T.n) (hm : 3 ≤ T.m)
    (hN : T.order ≤ k*k) (hv : 2 ≤ v) (hvk : v ≤ k) (hq : T.m+T.c = 2*k-v)
    (he : T.a + (T.eps ⟨0, by omega⟩).toNat ≤ v-2)
    (ih : ∀ u, u < k → Trim.P u)
    (small : T.c ≤ 1 → (T.c = 0 → v ≤ T.n) →
      (¬ (v-1 ≤ T.n ∧ ∀ i : Fin T.n, i.val < v-1 → T.eps i = true)) →
      (¬ (∀ i : Fin T.n, i.val < v → T.eps i = false)) → Covers T k) : Covers T k := by
  by_cases hc : 2 ≤ T.c
  · exact cover T k v h hn hm hN hv hvk hq he ih hc
  by_cases h0 : T.c = 0 ∧ T.n < v
  · exact long_or_done h hN hv hvk hq ih (Or.inl h0)
  by_cases hl : v-1 ≤ T.n ∧ ∀ i : Fin T.n, i.val < v-1 → T.eps i = true
  · exact long_or_done h hN hv hvk hq ih (Or.inr hl)
  by_cases hs : ∀ i : Fin T.n, i.val < v → T.eps i = false
  · exact short_prefix h hN hv hvk hq ih hs
  exact small (by omega) (by omega) hl hs

end Rake.Wide
#print axioms Rake.Wide.choose
#print axioms Rake.Wide.safe_slot
#print axioms Rake.Wide.slot_inj
#print axioms Rake.Wide.radii
#print axioms Rake.Wide.pair_free
#print axioms Rake.Wide.mid_free
#print axioms Rake.Wide.combine
#print axioms Rake.Wide.plan_one
#print axioms Rake.Wide.room
#print axioms Rake.Wide.height
#print axioms Rake.Wide.pair_at
#print axioms Rake.Wide.one_at
#print axioms Rake.Wide.eq_cut
#print axioms Rake.Wide.ordinary
#print axioms Rake.Wide.chain
#print axioms Rake.Wide.count_last
#print axioms Rake.Wide.count_pair
#print axioms Rake.Wide.last_pair
#print axioms Rake.Wide.final_free
#print axioms Rake.Wide.odd_join
#print axioms Rake.Wide.even_tail
#print axioms Rake.Wide.mid_eq
#print axioms Rake.Wide.interior_tail
#print axioms Rake.Wide.left_tail
#print axioms Rake.Wide.right_tail
#print axioms Rake.Wide.allocation
#print axioms Rake.Wide.grown
#print axioms Rake.Wide.grow_inc
#print axioms Rake.Wide.project
#print axioms Rake.Wide.transfer
#print axioms Rake.Wide.extend_inc
#print axioms Rake.Wide.extend_cnt
#print axioms Rake.Wide.front
#print axioms Rake.Wide.cover
#print axioms Rake.Wide.uniform_front
#print axioms Rake.Wide.all_long_count
#print axioms Rake.Wide.long_or_done
#print axioms Rake.Wide.short_prefix
#print axioms Rake.Wide.dispatch
