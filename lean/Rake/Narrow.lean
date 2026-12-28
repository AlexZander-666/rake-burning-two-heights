import Rake.Layout
import Rake.Arms
import Rake.Join

/-! Section 7.2. Real centers for a signed layout on a narrow rake. -/
namespace Rake.Narrow
open Join
variable {T : Tree} {k v η i j : Nat} {A : Nat → Nat}

def G (T : Tree) (i : Nat) := T.a + i*(T.c+1)
def H (T : Tree) (i : Nat) := T.m-1 + bit T i

theorem bit_le (T : Tree) (i : Nat) : bit T i ≤ 1 := by
  unfold bit
  split
  · exact Bool.toNat_le _
  omega

theorem height (hi : i < T.n) : T.height ⟨i,hi⟩ = H T i := by
  simp [Tree.height, H, bit, hi]

theorem tooth (hi : i < T.n) {d : Nat} (hd : d ≤ H T i) : T.vertex (G T i,d) :=
  ⟨T.gate_inside ⟨i,hi⟩, Or.inr ⟨⟨i,hi⟩, rfl, by rwa [height]⟩⟩

theorem step (T : Tree) (i : Nat) : G T (i+1) = G T i + T.c + 1 := by
  simp [G, Nat.succ_mul, Nat.add_assoc]

/-- A block consists of complete columns, single gap points and possibly x=0. -/
theorem block {p : Point} (h : Loose T) (hc : T.c ≤ 1) (hv : 1 ≤ v)
    (hp : Block T v 0 p) :
    (∃ i, i < v ∧ p.1 = G T i ∧ p.2 ≤ H T i) ∨
    (T.a = 1 ∧ p = (0,0)) ∨
    (T.c = 1 ∧ ∃ i, i+1 < v ∧ p = (G T i + 1,0)) := by
  obtain ⟨⟨_, hd⟩, hx⟩ := hp
  have ha := h.1
  unfold off at hx
  rcases hd with hd | ⟨i, hg, hd⟩
  · by_cases e : p.1 < T.a
    · exact Or.inr (Or.inl ⟨by omega, Prod.ext (by change p.1 = 0; omega) hd⟩)
    by_cases c : T.c = 0
    · simp only [c, Nat.zero_add, Nat.mul_one] at hx
      exact Or.inl ⟨p.1-T.a, by omega, by simp [G,c]; omega, by omega⟩
    have c' : T.c = 1 := by omega
    rw [c'] at hx
    let a := (p.1-T.a)/2
    have ag : G T a = T.a + a*2 := by simp [G,c']
    by_cases eq : p.1 = G T a
    · exact Or.inl ⟨a, by omega, eq, by omega⟩
    exact Or.inr (Or.inr ⟨c', a, by unfold a at *; omega,
      Prod.ext (by change p.1 = G T a+1; unfold a at *; omega) hd⟩)
  left
  have hi : i.val < v := by
    apply Classical.byContradiction
    intro hh
    have := Nat.mul_le_mul_right (T.c+1) (show v-1+1 ≤ i.val by omega)
    rw [Nat.succ_mul] at this
    unfold Tree.gate at hg
    omega
  exact ⟨i.val, hi, hg.symm, by simpa only [← height i.isLt] using hd⟩

structure Data (T : Tree) (k v η : Nat) (A : Nat → Nat) : Prop where
  loose : Loose T
  hm : 3 ≤ T.m
  hv : 2 ≤ v
  hn : v ≤ T.n
  hvk : v ≤ k
  hq : T.m+T.c = 2*k-v
  hc : T.c ≤ 1
  ha : T.a = 0 ∨ 4 ≤ v
  he : η ≤ 1
  loan : η = 1 → v < k ∧ T.c = 0
  lay : Layout T v η A

def radius (k v : Nat) (A : Nat → Nat) (i : Nat) := k-v+A i
def D (v : Nat) (A : Nat → Nat) (i : Nat) := 2*A i+1-v
def E (v : Nat) (A : Nat → Nat) (i : Nat) := v-(2*A i+1)
def paid (η : Nat) (A : Nat → Nat) (i : Nat) := if A i = 0 then η else 0
def U (T : Tree) (v η : Nat) (A : Nat → Nat) (i : Nat) :=
  E v A i + bit T i - T.c - paid η A i

def big (T : Tree) (v : Nat) (A : Nat → Nat) (i : Nat) :=
  min (T.c+D v A i-bit T i) (if T.a = 1 ∧ v = 4 then D v A i else D v A i+1)

def small (T : Tree) (v : Nat) (A : Nat → Nat) (i : Nat) :=
  max T.c (D v A i-1)

def L (T : Tree) (v : Nat) (A : Nat → Nat) (i : Nat) :=
  max (if T.a = 1 ∧ 3 ≤ D v A i then 3 else 0)
    (if D v A i+1 = v ∧ 0<i ∧ A (i-1) = 0 then big T v A i else small T v A i)

def R (T : Tree) (v : Nat) (A : Nat → Nat) (i : Nat) :=
  if D v A i+1 = v ∧ i+1<v ∧ A (i+1) = 0 then big T v A i else small T v A i

theorem arm_math {a c m d e b s l r : Nat}
    (hc : c ≤ 1) (ha : a ≤ c) (hm : 3 ≤ m) (hv : v ≤ m+c)
    (hd : 1 ≤ d) (hd' : d < v) (he : e ≤ 1)
    (hb : b = min (c+d-e) (if a = 1 ∧ v = 4 then d else d+1))
    (hs : s = max c (d-1))
    (choice : (l = s ∧ r = s) ∨ (d+1 = v ∧ ((l = b ∧ r = s) ∨ (l = s ∧ r = b)))) :
    let x := max (if a = 1 ∧ 3 ≤ d then 3 else 0) l
    c ≤ x ∧ c ≤ r ∧ x + e ≤ c+d ∧ r+e ≤ c+d ∧ x+r ≤ m+c+d-1 := by
  have hb' : c ≤ b ∧ b+e ≤ c+d ∧ b ≤ d+1 ∧ (a = 1 → v = 4 → b ≤ d) := by
    split at hb <;> omega
  have hs' : c ≤ s ∧ s+e ≤ c+d ∧ s ≤ d ∧ (2 ≤ d → s ≤ d-1) := by omega
  clear hb hs
  dsimp only
  split <;> omega

theorem arm_choice (l : Layout T v η A) (i : Nat) :
    let s := small T v A i
    let b := big T v A i
    let x := if D v A i+1 = v ∧ 0<i ∧ A (i-1) = 0 then b else s
    let y := R T v A i
    (x = s ∧ y = s) ∨ (D v A i+1 = v ∧ ((x = b ∧ y = s) ∨ (x = s ∧ y = b))) := by
  dsimp only [R]
  split <;> split
  · have he := l.inj (i-1) (i+1) (by omega) (by omega) (by omega)
    omega
  all_goals omega

theorem limits (d : Data T k v η A) (hi : i < v) (hp : v < 2*A i+1) :
    T.c ≤ L T v A i ∧ T.c ≤ R T v A i ∧
    L T v A i + bit T i ≤ T.c+D v A i ∧ R T v A i + bit T i ≤ T.c+D v A i ∧
    L T v A i + R T v A i ≤ T.m + T.c + D v A i-1 := by
  have q := d.hq
  have r := d.hvk
  have h := d.lay.bound _ hi
  exact arm_math d.hc d.loose.1 d.hm (by omega)
    (show 1 ≤ D v A i by unfold D; omega) (by unfold D; omega)
    (bit_le T i) rfl rfl (arm_choice d.lay i)

theorem ball (d : Data T k v η A) (hi : i < v) (hp : v < 2*A i+1) :
    ∃ z, T.vertex z ∧ ∀ p, T.vertex p → Arms.Reach (G T i) (L T v A i) (R T v A i) p →
      dist z p ≤ radius k v A i := by
  have hin := Nat.lt_of_lt_of_le hi d.hn
  obtain ⟨_, _, hl, hr, hs⟩ := limits d hi hp
  have hb := d.lay.bound _ hi
  have q := d.hq
  have r := d.hvk
  have hc : 2*radius k v A i+1 = T.m+T.c+D v A i := by unfold radius D; omega
  unfold bit at hl hr
  rw [dif_pos hin] at hl hr
  exact Arms.eq13 (T := T) (i := ⟨i, hin⟩) d.loose.2.2.2
    (by unfold D; omega) hc hl hr (by omega)

def Match (T : Tree) (v η : Nat) (A : Nat → Nat) (i j : Nat) :=
  (A i = 0 ∧ A j+1 = v ∧ bit T i + bit T j ≤ T.c+η) ∨
  (0 < A i ∧ A i + A j = v)

/-- Negative radii cover the upper part. Its lower endpoint is exactly U. -/
theorem segment {g h r e u : Nat} (vg : T.vertex (g,h)) (he : e ≤ h)
    (hu : u = h-e-2*r) :
    ∃ p, T.vertex p ∧ ∀ y, u ≤ y → y+e ≤ h → dist p (g,y) ≤ r := by
  refine ⟨(g,h-e-r), T.down vg (show h-e-r ≤ h by omega), ?_⟩
  intro y hy hy'
  simp [dist, gap]
  omega

theorem upper (d : Data T k v η A) (hi : i < v) (hn : 2*A i+1 ≤ v) :
    ∃ z, T.vertex z ∧ ∀ y, U T v η A i ≤ y → y+paid η A i ≤ H T i →
      dist z (G T i,y) ≤ radius k v A i := by
  have e := d.he
  have m := d.hm
  have q := d.hq
  have r := d.hvk
  apply segment (tooth (Nat.lt_of_lt_of_le hi d.hn) (Nat.le_refl _))
  · unfold paid H
    split <;> omega
  unfold U E H radius
  omega

theorem need (d : Data T k v η A) (hi : i < v) (hn : 2*A i+1 ≤ v)
    (hm : Match T v η A i j) :
    (A i = 0 ∧ D v A j+1 = v ∧ T.c+U T v η A i ≤ big T v A j) ∨
    (0 < A i ∧ T.c+U T v η A i ≤ small T v A j) := by
  have h := d.hv
  have c := d.hc
  have b := bit_le T i
  have bj := bit_le T j
  rcases hm with ⟨a, eq, cond⟩ | ⟨a, eq⟩
  · have hf := d.lay.four i hi
    left
    unfold U E paid big D
    rw [if_pos a]
    split <;> omega
  right
  unfold U E paid small D
  rw [if_neg (by omega)]
  omega

theorem reach_root (d : Data T k v η A) (hi : i < v) (hn : 2*A i+1 ≤ v)
    (hm : Match T v η A i j) (adj : i+1=j ∨ j+1=i) {y : Nat} (hy : y < U T v η A i) :
    Arms.Reach (G T j) (L T v A j) (R T v A j) (G T i,y) := by
  have req := need d hi hn hm
  rcases adj with e | e
  · subst j
    simp only [Arms.Reach, L, Nat.add_sub_cancel, step]
    split <;> split <;> omega
  · subst i
    simp only [Arms.Reach, R, step]
    split <;> omega

def Swap (T : Tree) (v : Nat) (A : Nat → Nat) := T.a = 1 ∧ 2*A 0+1 = v

def Active (T : Tree) (v : Nat) (A : Nat → Nat) (i : Nat) :=
  Swap T v A → 2 ≤ i

theorem swap_info (d : Data T k v η A) (s : Swap T v A) :
    T.c = 1 ∧ 5 ≤ v ∧ 2*A 1+1 = v+2 := by
  have h := d.ha
  have a := d.loose.1
  have c := d.hc
  obtain ⟨ha, hb⟩ := s
  obtain ⟨j, _, adj, _, m⟩ := d.lay.support 0 (by omega) (by omega)
  have e : j = 1 := by omega
  subst j
  omega

theorem active_match (d : Data T k v η A) (hi : i < v) (ai : Active T v A i)
    (hj : j < v) (adj : i+1=j ∨ j+1=i) (hm : Match T v η A i j) :
    Active T v A j := by
  intro s
  have h := ai s
  obtain ⟨_, hv, eq⟩ := swap_info d s
  obtain ⟨_, h0⟩ := s
  by_cases h1 : j = 1
  · subst j
    have g : A i ≠ A 0 := fun e => by have := d.lay.inj i 0 hi (by omega) e; omega
    unfold Match at hm
    omega
  omega

def Duty (T : Tree) (k v η : Nat) (A : Nat → Nat) (i : Nat) (p z : Point) : Prop :=
  (v < 2*A i+1 → ∀ u, T.vertex u → Arms.Reach (G T i) (L T v A i) (R T v A i) u →
    dist p u ≤ radius k v A i) ∧
  (2*A i+1 ≤ v → ∀ y, U T v η A i ≤ y → y+paid η A i ≤ H T i →
    dist p (G T i,y) ≤ radius k v A i) ∧
  (A i = 0 → η = 1 → z = (G T i, H T i))

def Hits (k v η : Nat) (A : Nat → Nat) (w : Nat → Point) (z p : Point) :=
  (∃ i, i < v ∧ dist (w i) p ≤ radius k v A i) ∨ (η = 1 ∧ p = z)

structure Work (T : Tree) (k v η : Nat) (A : Nat → Nat) (w : Nat → Point) (z : Point) : Prop where
  valid : ∀ i, i < v → T.vertex (w i)
  extra : T.vertex z
  duty : ∀ i, i < v → Active T v A i → Duty T k v η A i (w i) z
  start : Swap T v A → ∀ p, T.vertex p → p.1 ≤ 3 → Hits k v η A w z p

theorem origin (h : Loose T) : T.vertex (0,0) :=
  ⟨show 0 < T.spine by have := h.2.2.1; unfold Tree.spine; omega, Or.inl rfl⟩

theorem initial (d : Data T k v η A) :
    ∃ w : Nat → Point, ∃ z, (∀ i, i < v → T.vertex (w i)) ∧ T.vertex z ∧
      ∀ i, i < v → Duty T k v η A i (w i) z := by
  classical
  have tip : ∃ z, T.vertex z ∧ ∀ i, i < v → A i = 0 → z = (G T i,H T i) := by
    by_cases h : ∃ i, i < v ∧ A i = 0
    · obtain ⟨i, hi, e⟩ := h
      refine ⟨_, tooth (Nat.lt_of_lt_of_le hi d.hn) (Nat.le_refl _), fun j hj ej => ?_⟩
      rw [d.lay.inj i j hi hj (e.trans ej.symm)]
    exact ⟨_, origin d.loose, fun i hi e => False.elim (h ⟨i,hi,e⟩)⟩
  obtain ⟨z, hz, tip⟩ := tip
  have all (i : Nat) : ∃ p, i < v → T.vertex p ∧ Duty T k v η A i p z := by
    by_cases hi : i < v
    · by_cases hp : v < 2*A i+1
      · obtain ⟨p, hv, cover⟩ := ball d hi hp
        exact ⟨p, fun _ => ⟨hv, fun _ => cover, fun h => by omega, fun e _ => tip i hi e⟩⟩
      obtain ⟨p, hv, cover⟩ := upper d hi (by omega)
      exact ⟨p, fun _ => ⟨hv, fun h => by omega, fun _ => cover, fun e _ => tip i hi e⟩⟩
    exact ⟨(0,0), fun h => False.elim (hi h)⟩
  exact ⟨fun i => Classical.choose (all i), z, fun i hi => (Classical.choose_spec (all i) hi).1,
    hz, fun i hi => (Classical.choose_spec (all i) hi).2⟩

theorem build (d : Data T k v η A) : ∃ w z, Work T k v η A w z := by
  obtain ⟨f,z,vf,vz,cf⟩ := initial d
  by_cases s : Swap T v A
  · obtain ⟨hc, hv, h₁⟩ := swap_info d s
    obtain ⟨ha, h₀⟩ := show Swap T v A from s
    have q := d.hq
    have n := d.hn
    have k' := d.hvk
    have m := d.hm
    let i : Fin T.n := ⟨0, by omega⟩
    let j : Fin T.n := ⟨1, by omega⟩
    have bi : Arms.Ball T i 1 1 (radius k v A 1) := by
      have := Bool.toNat_le (T.eps i)
      apply Arms.eq13 (D := 2) (by omega) (by omega)
      all_goals unfold radius at * <;> omega
    have bj : Arms.Ball T j 0 0 (radius k v A 0) := by
      have := Bool.toNat_le (T.eps j)
      apply Arms.eq13 (D := 0) (by omega) (by omega)
      all_goals unfold radius at * <;> omega
    obtain ⟨p, hp, cp⟩ := bi
    obtain ⟨u, hu, cu⟩ := bj
    let w (a : Nat) := if a = 0 then u else if a = 1 then p else f a
    refine ⟨w,z,?_,vz,?_,?_⟩
    · intro a h
      unfold w
      split
      · exact hu
      split
      · exact hp
      exact vf a h
    · intro a h hh
      have := hh s
      simpa only [w, if_neg (show a ≠ 0 by omega), if_neg (show a ≠ 1 by omega)] using cf a h
    · intro _ x hx h
      left
      have gi : T.gate i = 1 := by simp [Tree.gate,i,ha]
      have gj : T.gate j = 3 := by simp [Tree.gate,j,ha,hc]
      have sep := (Arms.shape i hx).2
      by_cases e : x.1 = 3
      · exact ⟨0, by omega, cu x hx (by unfold Arms.Reach; omega)⟩
      exact ⟨1, by omega, cp x hx (by unfold Arms.Reach; omega)⟩
  exact ⟨f,z,vf,vz,fun i hi _ => cf i hi,fun h => False.elim (s h)⟩


variable {w : Nat → Point} {z p : Point}

theorem Work.pos (W : Work T k v η A w z) (hi : i < v) (ai : Active T v A i)
    (hp : v < 2*A i+1) (hv : T.vertex p) (hh : Arms.Reach (G T i) (L T v A i) (R T v A i) p) :
    Hits k v η A w z p := Or.inl ⟨i, hi, (W.duty i hi ai).1 hp p hv hh⟩

theorem Work.col (W : Work T k v η A w z) (d : Data T k v η A)
    (hi : i < v) (ai : Active T v A i) {y : Nat} (hy : y ≤ H T i) :
    Hits k v η A w z (G T i,y) := by
  by_cases hp : v < 2*A i+1
  · exact W.pos hi ai hp (tooth (Nat.lt_of_lt_of_le hi d.hn) hy)
      (by simp [Arms.Reach])
  by_cases e : y < U T v η A i
  · obtain ⟨j,hj,adj,hp',hm⟩ := d.lay.support i hi (by omega)
    exact W.pos hj (active_match d hi ai hj adj hm) hp'
      (tooth (Nat.lt_of_lt_of_le hi d.hn) hy) (reach_root d hi (by omega) hm adj e)
  obtain ⟨_,hh,tip⟩ := W.duty i hi ai
  by_cases he : y+paid η A i ≤ H T i
  · exact Or.inl ⟨i,hi,hh (by omega) y (by omega) he⟩
  have h := d.he
  unfold paid at he
  split at he
  · exact Or.inr ⟨by omega, by rw [tip (by omega) (by omega), show y = H T i by omega]⟩
  omega

theorem Work.extraLeft (W : Work T k v η A w z) (d : Data T k v η A)
    (hi : i < v) (ai : Active T v A i) (ha : T.a = 1) (hc : T.c = 1)
    (hn : 2*A i+1 < v) (hj : i+1 < v) (hm : Match T v η A i (i+1))
    (hp : v < 2*A (i+1)+1) (hv : T.vertex p) (hx : p.1+1 = G T i) (hy : p.2 = 0) :
    Hits k v η A w z p := by
  have h := d.ha
  have eq : 3 ≤ D v A (i+1) := by unfold Match at hm; unfold D; omega
  apply W.pos hj (active_match d hi ai hj (Or.inl rfl) hm) hp hv
  rw [step]
  unfold Arms.Reach L
  rw [if_pos ⟨ha,eq⟩]
  omega

theorem Work.tail (W : Work T k v η A w z) (d : Data T k v η A)
    (ha : T.a = 1) (hv : T.vertex (0,0)) : Hits k v η A w z (0,0) := by
  have hc : T.c = 1 := by have := d.hc; have := d.loose.1; omega
  have h0 : 0 < v := by have := d.hv; omega
  have g : G T 0 = 1 := by simp [G,ha]
  by_cases s : Swap T v A
  · exact W.start s _ hv (by decide)
  have ai : Active T v A 0 := fun x => False.elim (s x)
  by_cases e : v < 2*A 0+1
  · have := (limits d h0 e).1
    apply W.pos h0 ai e hv
    simp only [Arms.Reach]
    omega
  have strict : 2*A 0+1 < v := by unfold Swap at s; omega
  obtain ⟨j,hj,adj,hp,hm⟩ := d.lay.support 0 h0 (by omega)
  have eq : j = 1 := by omega
  subst j
  exact W.extraLeft d h0 ai ha hc strict hj hm hp hv (by simp [g]) rfl

theorem Work.swapGap (W : Work T k v η A w z) (d : Data T k v η A)
    (s : Swap T v A) (hv : T.vertex p) (hx : p.1 = 4) (hy : p.2 = 0) :
    Hits k v η A w z p := by
  obtain ⟨hc, h, _⟩ := swap_info d s
  have ai : Active T v A 2 := fun _ => Nat.le_refl _
  have g : G T 2 = 5 := by simp [G,s.1,hc]
  have h2 : 2 < v := by omega
  by_cases hp : v < 2*A 2+1
  · have := (limits d h2 hp).1
    exact W.pos h2 ai hp hv (by unfold Arms.Reach; omega)
  have strict : 2*A 2+1 < v := by
    have := s.2
    have ne : A 2 ≠ A 0 := fun e => by have := d.lay.inj 2 0 h2 (by omega) e; omega
    omega
  obtain ⟨j,hj,adj,pos,hm⟩ := d.lay.support 2 h2 (by omega)
  have := active_match d h2 ai hj adj hm s
  have e : j = 3 := by omega
  subst j
  exact W.extraLeft d h2 ai s.1 hc strict hj hm pos hv (by omega) hy

theorem Work.gap (W : Work T k v η A w z) (d : Data T k v η A)
    (hc : T.c = 1) (hi : i+1 < v) (hv : T.vertex (G T i+1,0)) :
    Hits k v η A w z (G T i+1,0) := by
  by_cases ai : Active T v A i
  · rcases d.lay.gaps i hi with hp | hp
    · have hi' : i < v := by omega
      have := (limits d hi' hp).2.1
      apply W.pos hi' ai hp hv
      simp only [Arms.Reach]
      omega
    · have := (limits d hi hp).1
      have aj : Active T v A (i+1) := fun s => by have := ai s; omega
      apply W.pos hi aj hp hv
      rw [step]
      simp only [Arms.Reach]
      omega
  have s : Swap T v A := Classical.byContradiction (fun h => ai (fun e => False.elim (h e)))
  have h : i < 2 := by unfold Active at ai; omega
  rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
  · exact W.start s _ hv (by simp [G,s.1])
  exact W.swapGap d s hv (by simp [G,s.1,hc]) rfl

theorem Work.all (W : Work T k v η A w z) (d : Data T k v η A)
    (hb : Block T v 0 p) : Hits k v η A w z p := by
  rcases block d.loose d.hc (Nat.le_trans (by decide : 1 ≤ 2) d.hv) hb with
    ⟨i,hi,hx,hy⟩ | ⟨ha, rfl⟩ | ⟨hc,i,hi,rfl⟩
  · by_cases ai : Active T v A i
    · have e : p = (G T i,p.2) := Prod.ext hx rfl
      exact e.symm ▸ W.col d hi ai hy
    have s : Swap T v A := Classical.byContradiction (fun h => ai (fun e => False.elim (h e)))
    have h : i < 2 := by unfold Active at ai; omega
    have c := (swap_info d s).1
    exact W.start s _ hb.1 (by rw [hx,G,s.1,c]; omega)
  · exact W.tail d ha hb.1
  · exact W.gap d hc hi hb.1

def Paid (T : Tree) (k v η : Nat) :=
  ∃ f : Nat → Point, (∀ r, T.vertex (f r)) ∧
    ∀ p, Block T v 0 p → ∃ r, ((η = 1 ∧ r = 0) ∨ (k-v ≤ r ∧ r < k)) ∧ dist (f r) p ≤ r

theorem assemble (d : Data T k v η A) : Paid T k v η := by
  classical
  obtain ⟨w,z,W⟩ := build d
  let owns (r : Nat) := ∃ i, i < v ∧ radius k v A i = r
  let f (r : Nat) := if e : owns r then w (Classical.choose e) else z
  have use (i : Nat) (hi : i < v) : f (radius k v A i) = w i := by
    have e : owns (radius k v A i) := ⟨i, hi, rfl⟩
    unfold f
    rw [dif_pos e]
    obtain ⟨hj,hr⟩ := Classical.choose_spec e
    rw [d.lay.inj _ i hj hi (Nat.add_left_cancel hr)]
  refine ⟨f,?_,?_⟩
  · intro r
    unfold f
    split
    · rename_i e
      exact W.valid _ (Classical.choose_spec e).1
    exact W.extra
  intro p hp
  rcases W.all d hp with ⟨i,hi,hd⟩ | ⟨he,rfl⟩
  · have hh := d.lay.bound i hi
    have := d.hvk
    exact ⟨_, Or.inr (show k-v ≤ radius k v A i ∧ radius k v A i < k by unfold radius; omega),
      by rwa [use i hi]⟩
  · have ne : ¬ owns 0 := by
      rintro ⟨i,_,h⟩
      have := (d.loan he).1
      unfold radius at h
      omega
    exact ⟨0, Or.inl ⟨he,rfl⟩, by simp [f, ne, dist, gap]⟩

theorem front (h : Loose T) (hm : 3 ≤ T.m) (hv : 2 ≤ v) (hn : v ≤ T.n)
    (hvk : v ≤ k) (hq : T.m+T.c=2*k-v) (hc : T.c ≤ 1)
    (ha : T.a = 0 ∨ 4 ≤ v) (l : Layout T v 0 A) : Front T v 0 k v := by
  obtain ⟨f,hf,cf⟩ := assemble (T := T) (v := v) (η := 0) (A := A) (k := k)
    ⟨h,hm,hv,hn,hvk,hq,hc,ha,by decide,fun e => by omega,l⟩
  refine ⟨f,fun r _ _ => hf r,fun p hp => ?_⟩
  obtain ⟨r,hr,hd⟩ := cf p hp
  exact ⟨r,by omega,by omega,hd⟩

theorem borrow (h : Loose T) (hm : 3 ≤ T.m) (hv : 2 ≤ v) (hn : v ≤ T.n)
    (hvk : v < k) (hq : T.m+T.c=2*k-v) (hc : T.c = 0)
    (l : Layout T v 1 A) :
    ∃ f : Nat → Point, (∀ r, T.vertex (f r)) ∧
      ∀ p, Block T v 0 p → ∃ r, (r = 0 ∨ (k-v ≤ r ∧ r < k)) ∧ dist (f r) p ≤ r := by
  have ha := h.1
  obtain ⟨f,hf,cf⟩ := assemble (T := T) (v := v) (η := 1) (A := A) (k := k)
    ⟨h,hm,hv,hn,by omega,hq,by omega,Or.inl (by omega),by decide,fun _ => ⟨hvk,hc⟩,l⟩
  refine ⟨f,hf,fun p hp => ?_⟩
  obtain ⟨r,hr,hd⟩ := cf p hp
  exact ⟨r,by omega,hd⟩

#print axioms front
#print axioms borrow

/-- The three-position exception.  The target heights include the cases
where only the first two gates exist. -/
theorem local_ball {L R r δ : Nat} (h : Loose T) (hi : i < T.n)
    (hd : δ+1 ≤ T.m + T.c) (cap : 2*r+1 = T.m+T.c+δ)
    (hl : L+bit T i ≤ T.c+δ) (hr : R+bit T i ≤ T.c+δ) (hs : L+R ≤ 2*r) :
    ∃ z, T.vertex z ∧ ∀ p, T.vertex p → Arms.Reach (G T i) L R p → dist z p ≤ r := by
  unfold bit at hl hr
  rw [dif_pos hi] at hl hr
  exact Arms.eq13 (T := T) (i := ⟨i,hi⟩) h.2.2.2 hd cap hl hr hs

theorem threeTwo (h : Loose T) (hn : 2 ≤ T.n) (hm : 3 ≤ T.m)
    (hk : 3 ≤ k) (hq : T.m + T.c = 2*k - 3)
    (hc : T.c=1) (ha : T.a=1) (he : bit T 0 = 0) :
    Front T 2 1 k 2 := by
  have b := bit_le T 1
  obtain ⟨p,hp,cp⟩ := local_ball (i := 0) (δ := 2) (r := k-1) (L := 1) (R := 3)
    h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨q,hq',cq⟩ := local_ball (i := 1) (δ := 0) (r := k-2) (L := 0) (R := 0)
    h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f (r : Nat) := if r = k-1 then p else q
  refine ⟨f,fun r _ _ => ?_,?_⟩
  · unfold f
    split <;> assumption
  rintro x ⟨v,hx⟩
  have bound : x.1 < 5 := by simpa [off,ha,hc] using hx
  have g0 : G T 0 = 1 := by simp [G,ha]
  have g1 : G T 1 = 3 := by simp [G,ha,hc]
  have sep0 := (Arms.shape ⟨0, by omega⟩ v).2
  have eq0 : T.gate ⟨0, by omega⟩ = 1 := g0
  have sep := (Arms.shape ⟨1, by omega⟩ v).2
  have eq : T.gate ⟨1, by omega⟩ = 3 := g1
  by_cases e : x.1 = 3
  · refine ⟨k-2,by omega,by omega,?_⟩
    rw [show f (k-2) = q by simp [f,show k-2 ≠ k-1 by omega]]
    exact cq x v (by unfold Arms.Reach; omega)
  exact ⟨k-1,by omega,by omega,by simpa only [f, if_true] using cp x v (by unfold Arms.Reach; omega)⟩

theorem threeFull (h : Loose T) (hn : 3 ≤ T.n) (hm : 3 ≤ T.m)
    (hk : 3 ≤ k) (hq : T.m + T.c = 2*k - 3)
    (hc : T.c=1) (ha : T.a=1) (he : bit T 0 = 0) (hb : bit T 1 + bit T 2 ≤ 1) :
    Front T 3 0 k 3 := by
  obtain ⟨p,hp,cp⟩ := local_ball (i := 0) (δ := 0) (r := k-2) (L := 1) (R := 0)
    h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨q,hq',cq⟩ := local_ball (i := 1) (δ := 2) (r := k-1) (L := 1) (R := 2+bit T 2)
    h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨u,hu,cu⟩ := segment (g := G T 2) (h := H T 2) (r := k-3) (u := 1+bit T 2)
    (e := 0) (tooth (by omega) (Nat.le_refl _)) (Nat.zero_le _) (by unfold H; omega)
  let f (r : Nat) := if r = k-1 then q else if r = k-2 then p else u
  refine ⟨f,fun r _ _ => ?_,?_⟩
  · unfold f
    split
    · exact hq'
    split <;> assumption
  rintro x ⟨v,hx⟩
  have bound : x.1 < 6 := by simpa [off,ha,hc] using hx
  have g0 : G T 0 = 1 := by simp [G,ha]
  have g1 : G T 1 = 3 := by simp [G,ha,hc]
  have g2 : G T 2 = 5 := by simp [G,ha,hc]
  have s0 := (Arms.shape ⟨0, by omega⟩ v).2
  have s1 := (Arms.shape ⟨1, by omega⟩ v).2
  have h2 := (Arms.shape ⟨2, by omega⟩ v).1
  have eq0 : T.gate ⟨0, by omega⟩ = 1 := g0
  have eq1 : T.gate ⟨1, by omega⟩ = 3 := g1
  have eq2 : T.gate ⟨2, by omega⟩ = 5 := g2
  by_cases a : x.1 ≤ 1
  · refine ⟨k-2,by omega,by omega,?_⟩
    rw [show f (k-2) = p by simp [f,show k-2 ≠ k-1 by omega]]
    exact cp x v (by unfold Arms.Reach; omega)
  by_cases b : x.1 = 5 ∧ 1+bit T 2 ≤ x.2
  · refine ⟨k-3,by omega,by omega,?_⟩
    have h : x.2 ≤ H T 2 := by rw [← height (show 2 < T.n by omega)]; exact h2 (by omega)
    have e : (G T 2,x.2) = x := Prod.ext (by change G T 2 = x.1; omega) rfl
    rw [show f (k-3) = u by simp [f,show k-3 ≠ k-1 by omega, show k-3 ≠ k-2 by omega]]
    exact e ▸ cu x.2 b.2 h
  exact ⟨k-1,by omega,by omega,by simpa only [f, if_true] using cq x v (by unfold Arms.Reach; omega)⟩

theorem three (T : Tree) (k : Nat) (h : Loose T) (hn : 2 ≤ T.n) (hm : 3 ≤ T.m)
    (hN : T.order ≤ k*k) (hk : 3 ≤ k) (hq : T.m + T.c = 2*k - 3)
    (hc : T.c=1) (ha : T.a=1) (he : bit T 0 = 0)
    (ih : ∀ u, u < k → Trim.P u) : Covers T k := by
  by_cases full : 3 ≤ T.n ∧ bit T 1 + bit T 2 ≤ 1
  · apply join_P h (by decide) (Nat.zero_le _) hk hN
      (threeFull h full.1 hm hk hq hc ha he full.2) _ (ih _ (by omega))
    intro _
    simp only [debit,ha,hc]
    omega
  apply join_P h (by decide) (by omega) (show 2 ≤ k by omega) hN
    (threeTwo h hn hm hk hq hc ha he) _ (ih _ (by omega))
  intro remains
  have h3 : 3 ≤ T.n := by
    by_cases e : T.n = 2
    · have hp := past (s := 2) (w := 1) h (Or.inr ⟨e, by have := h.2.1; omega⟩)
      omega
    omega
  have b2 := bit_le T 2
  have e : 1 ≤ bit T 1 := by omega
  have len : 1 < (bits T).length := by simp [bits]; omega
  have b1 : (bits T)[1] = bit T 1 := by simp [bits,bit, show 1 < T.n by omega]
  have hb : bit T 1 ≤ ((bits T).take 2).sum := by
    rw [List.take_succ_eq_append_getElem len, List.sum_append, List.sum_singleton, b1]
    omega
  simp only [debit,ha,hc]
  omega

#print axioms limits
#print axioms segment
#print axioms reach_root
#print axioms build
#print axioms Work.all
#print axioms assemble
#print axioms threeTwo
#print axioms threeFull
#print axioms three

end Rake.Narrow
