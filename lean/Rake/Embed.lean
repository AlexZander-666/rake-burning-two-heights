import Rake.Model
import Rake.Pair

/-! Realization of the local two-gate and tripod coordinates inside the original rake.
The realization uses upper bounds on the original distance, so every center is a vertex
of the original tree and no global graph isomorphism is needed.
-/

namespace Rake.Pair.Embed

variable {T : Tree} {a b d e g l w r R : Nat}

/-- A parametrized segment of length n with distances bounded by index differences. -/
structure Segment (T : Tree) (n : Nat) where
  f : Nat → Point
  valid : ∀ i, i ≤ n → T.vertex (f i)
  lip : ∀ i j, i ≤ n → j ≤ n → Rake.dist (f i) (f j) ≤ gap i j

namespace Segment

def Has (A : Segment T a) (p : Point) : Prop := ∃ i ≤ a, A.f i = p

def rev (A : Segment T a) : Segment T a where
  f i := A.f (a - i)
  valid i _ := A.valid _ (by omega)
  lip i j hi hj := by
    refine Nat.le_trans (A.lip _ _ (by omega) (by omega)) ?_
    unfold gap
    omega

def join (A : Segment T a) (B : Segment T b) (h : A.f a = B.f 0) : Segment T (a+b) where
  f i := if i ≤ a then A.f i else B.f (i-a)
  valid i hi := by
    split
    · exact A.valid _ (by omega)
    · exact B.valid _ (by omega)
  lip i j hi hj := by
    split <;> split
    · exact A.lip _ _ (by omega) (by omega)
    · have u := A.lip i a (by omega) (by omega)
      rw [h] at u
      have v := B.lip 0 (j-a) (by omega) (by omega)
      have z := dist_triangle (A.f i) (B.f 0) (B.f (j-a))
      unfold gap at *
      omega
    · have u := A.lip a j (by omega) (by omega)
      rw [h] at u
      have v := B.lip (i-a) 0 (by omega) (by omega)
      have z := dist_triangle (B.f (i-a)) (B.f 0) (A.f j)
      unfold gap at *
      omega
    · refine Nat.le_trans (B.lip _ _ (by omega) (by omega)) ?_
      unfold gap
      omega

theorem join_left {A : Segment T a} {B : Segment T b} (h : A.f a = B.f 0)
    (i : Nat) (hi : i ≤ a) : (join A B h).f i = A.f i := if_pos hi

theorem join_right {A : Segment T a} {B : Segment T b} (h : A.f a = B.f 0)
    (i : Nat) : (join A B h).f (a + i) = B.f i := by
  by_cases hz : i = 0
  · subst i
    exact (join_left h a (Nat.le_refl _)).trans h
  · simp [join, show ¬ a + i ≤ a by omega]

theorem has_left {A : Segment T a} {B : Segment T b} (h : A.f a = B.f 0)
    {p : Point} (hp : A.Has p) : (join A B h).Has p := by
  obtain ⟨i, hi, rfl⟩ := hp
  exact ⟨i, by omega, join_left h i hi⟩

theorem has_right {A : Segment T a} {B : Segment T b} (h : A.f a = B.f 0)
    {p : Point} (hp : B.Has p) : (join A B h).Has p := by
  obtain ⟨i, hi, rfl⟩ := hp
  exact ⟨a+i, by omega, join_right h i⟩

theorem has_rev {A : Segment T a} {p : Point} (hp : A.Has p) : A.rev.Has p := by
  obtain ⟨i, hi, rfl⟩ := hp
  exact ⟨a-i, by omega, congrArg A.f (by omega : a - (a - i) = i)⟩

end Segment

def Image (A : Segment T a) (B : Segment T b) (G : Segment T g)
    (D : Segment T d) (E : Segment T e) (p : Point) : Prop :=
  A.Has p ∨ B.Has p ∨ G.Has p ∨ D.Has p ∨ E.Has p

/-- An abstract coordinate represents a point with a simultaneous distance bound
for *every* possible center on the long path. -/
def Realizes (F : Segment T (a+g+d)) (b e : Nat) (p : Point) : Prop :=
  ∃ x y, Vertex a b g d e x y ∧
    ∀ i ≤ a+g+d, Rake.dist (F.f i) p ≤ Pair.dist i x y

theorem via_arm {n s : Nat} (F : Segment T (a+g+d)) (H : Segment T n)
    (hs : s ≤ a+g+d) (h : F.f s = H.f 0)
    (hv : ∀ y ≤ n, Vertex a b g d e s y)
    {p : Point} (hp : H.Has p) : Realizes (a := a) (g := g) (d := d) F b e p := by
  obtain ⟨y, hy, rfl⟩ := hp
  refine ⟨s, y, hv y hy, ?_⟩
  intro i hi
  have u := F.lip i s hi hs
  rw [h] at u
  have v := H.lip 0 y (by omega) hy
  have z := dist_triangle (F.f i) (H.f 0) (H.f y)
  unfold gap at u v
  unfold Pair.dist
  omega

theorem layout (A : Segment T a) (B : Segment T b) (G : Segment T g)
    (D : Segment T d) (E : Segment T e)
    (ha : A.f 0 = G.f 0) (hb : B.f 0 = G.f 0)
    (hd : D.f 0 = G.f g) (he : E.f 0 = G.f g) :
    ∃ F : Segment T (a+g+d), ∀ p, Image A B G D E p →
      Realizes (a := a) (g := g) (d := d) F b e p := by
  have h₁ : A.rev.f a = G.f 0 := by simpa [Segment.rev] using ha
  let L := A.rev.join G h₁
  have h₂ : L.f (a+g) = D.f 0 := (Segment.join_right h₁ g).trans hd.symm
  let F := L.join D h₂
  refine ⟨F, ?_⟩
  intro p hp
  have main : F.Has p → Realizes (a := a) (g := g) (d := d) F b e p := by
    rintro ⟨x, hx, rfl⟩
    refine ⟨x, 0, Or.inl ⟨hx, rfl⟩, ?_⟩
    intro i hi
    have z := F.lip i x hi hx
    unfold gap at z
    unfold Pair.dist
    omega
  rcases hp with h | h | h | h | h
  · exact main (Segment.has_left h₂ (Segment.has_left h₁ (Segment.has_rev h)))
  · have hz : F.f a = B.f 0 := by
      rw [show F.f a = L.f a from Segment.join_left h₂ a (by omega)]
      exact (Segment.join_left h₁ a (by omega)).trans (h₁.trans hb.symm)
    exact via_arm F B (by omega) hz (fun _ hy ↦ Or.inr (Or.inl ⟨rfl, hy⟩)) h
  · exact main (Segment.has_left h₂ (Segment.has_right h₁ h))
  · exact main (Segment.has_right h₂ h)
  · have hz : F.f (a+g) = E.f 0 :=
      (Segment.join_left h₂ _ (by omega)).trans ((Segment.join_right h₁ g).trans he.symm)
    exact via_arm F E (by omega) hz (fun _ hy ↦ Or.inr (Or.inr ⟨rfl, hy⟩)) h

/-- Sort the arms independently at the two gates, retaining all five original segments. -/
theorem sort_layout (A : Segment T a) (B : Segment T b) (G : Segment T g)
    (D : Segment T d) (E : Segment T e)
    (ha : A.f 0 = G.f 0) (hb : B.f 0 = G.f 0)
    (hd : D.f 0 = G.f g) (he : E.f 0 = G.f g) :
    ∃ F : Segment T (max a b + g + max d e), ∀ p, Image A B G D E p →
      Realizes (a := max a b) (g := g) (d := max d e) F (min a b) (min d e) p := by
  rcases Nat.le_total b a with hl | hl
  · rw [Nat.max_eq_left hl, Nat.min_eq_right hl]
    rcases Nat.le_total e d with hr | hr
    · rw [Nat.max_eq_left hr, Nat.min_eq_right hr]
      exact layout A B G D E ha hb hd he
    · rw [Nat.max_eq_right hr, Nat.min_eq_left hr]
      obtain ⟨F, hF⟩ := layout A B G E D ha hb he hd
      exact ⟨F, fun p hp ↦ hF p (by unfold Image at hp ⊢; grind)⟩
  · rw [Nat.max_eq_right hl, Nat.min_eq_left hl]
    rcases Nat.le_total e d with hr | hr
    · rw [Nat.max_eq_left hr, Nat.min_eq_right hr]
      obtain ⟨F, hF⟩ := layout B A G D E hb ha hd he
      exact ⟨F, fun p hp ↦ hF p (by unfold Image at hp ⊢; grind)⟩
    · rw [Nat.max_eq_right hr, Nat.min_eq_left hr]
      obtain ⟨F, hF⟩ := layout B A G E D hb ha he hd
      exact ⟨F, fun p hp ↦ hF p (by unfold Image at hp ⊢; grind)⟩

def Two (T : Tree) (r R : Nat) (P : Point → Prop) : Prop :=
  ∃ z Z, T.vertex z ∧ T.vertex Z ∧
    ∀ p, P p → Rake.dist z p ≤ r ∨ Rake.dist Z p ≤ R

theorem two_segments (A : Segment T a) (B : Segment T b) (G : Segment T g)
    (D : Segment T d) (E : Segment T e)
    (ha : A.f 0 = G.f 0) (hb : B.f 0 = G.f 0)
    (hd : D.f 0 = G.f g) (he : E.f 0 = G.f g)
    (hs : Covered (max a b) (min a b) g (max d e) (min d e) r R) :
    Two T r R (Image A B G D E) := by
  obtain ⟨F, hF⟩ := sort_layout A B G D E ha hb hd he
  obtain ⟨i, j, hi, hj, hs⟩ := hs
  refine ⟨F.f i, F.f j, F.valid i hi, F.valid j hj, ?_⟩
  intro p hp
  obtain ⟨x, y, hv, h⟩ := hF p hp
  exact (hs x y hv).imp (Nat.le_trans (h i hi)) (Nat.le_trans (h j hj))

def tooth (T : Tree) (i : Fin T.n) : Segment T (T.height i) where
  f z := (T.gate i,z)
  valid z hz := ⟨T.gate_inside i, Or.inr ⟨i, rfl, hz⟩⟩
  lip x y _ _ := by simp [Rake.dist]

def leftTail (T : Tree) (i : Fin T.n) (l : Nat) (hl : l ≤ T.gate i) :
    Segment T l where
  f z := (T.gate i - z,0)
  valid z _ := ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) (T.gate_inside i), Or.inl rfl⟩
  lip x y hx hy := by
    simp only [Rake.dist, gap]
    split <;> omega

def rightTail (T : Tree) (i : Fin T.n) (w : Nat) (hw : T.gate i + w < T.spine) :
    Segment T w where
  f z := (T.gate i + z,0)
  valid z hz := ⟨show T.gate i + z < T.spine by omega, Or.inl rfl⟩
  lip x y hx hy := by
    simp only [Rake.dist, gap]
    split <;> omega

theorem adjacent {i j : Fin T.n} (h : j.val = i.val + 1) :
    T.gate i + (T.c + 1) = T.gate j := by
  unfold Tree.gate
  rw [h, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

/-- The full physical spine interval and the two teeth, with no assumption on which
of the four arms are longest. The tails need only fit inside the tree. -/
def Region (T : Tree) (i j : Fin T.n) (l w : Nat) (p : Point) : Prop :=
  (T.gate i - l ≤ p.1 ∧ p.1 ≤ T.gate j + w ∧ p.2 = 0) ∨
  (p.1 = T.gate i ∧ p.2 ≤ T.height i) ∨ (p.1 = T.gate j ∧ p.2 ≤ T.height j)

theorem two_gates (T : Tree) (i j : Fin T.n) (hij : j.val = i.val + 1)
    (hl : l ≤ T.gate i) (hw : T.gate j + w < T.spine)
    (hs : Block (T.height i) l T.c (T.height j) w r R) :
    Two T r R (Region T i j l w) := by
  have hg := adjacent (T := T) hij
  have hg' : T.gate i + (T.c+1) < T.spine := by omega
  have hroot : (T.gate j, 0) = (T.gate i + (T.c + 1), 0) :=
    congrArg (fun x ↦ (x,0)) hg.symm
  obtain ⟨z, Z, hz, hZ, cov⟩ := two_segments
    (tooth T i) (leftTail T i l hl) (rightTail T i (T.c+1) hg')
    (tooth T j) (rightTail T j w hw) rfl rfl hroot hroot hs
  refine ⟨z, Z, hz, hZ, ?_⟩
  rintro ⟨x,y⟩ hp
  apply cov
  simp only [Region] at hp
  rcases hp with ⟨h₁, h₂, rfl⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩
  · by_cases h : x ≤ T.gate i
    · exact Or.inr (Or.inl ⟨T.gate i - x, by omega,
        Prod.ext (show T.gate i - (T.gate i - x) = x by omega) rfl⟩)
    by_cases h' : x ≤ T.gate j
    · exact Or.inr (Or.inr (Or.inl ⟨x - T.gate i, by omega,
        Prod.ext (show T.gate i + (x - T.gate i) = x by omega) rfl⟩))
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x - T.gate j, by omega,
        Prod.ext (show T.gate j + (x - T.gate j) = x by omega) rfl⟩)))
  · exact Or.inl ⟨y, hy, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩)))

/-- Actual vertices with horizontal coordinate in a closed interval. -/
def Slice (T : Tree) (lo hi : Nat) (p : Point) : Prop :=
  T.vertex p ∧ lo ≤ p.1 ∧ p.1 ≤ hi

theorem gate_separation {i j : Fin T.n} (h : i.val < j.val) :
    T.gate i + (T.c + 1) ≤ T.gate j := by
  have t := Nat.mul_le_mul_right (T.c + 1) h
  rw [Nat.succ_mul] at t
  unfold Tree.gate
  omega

theorem interval_gates {i j k : Fin T.n} (hl : l ≤ T.c) (hw : w ≤ T.c)
    (hx : T.gate i - l ≤ T.gate k) (hy : T.gate k ≤ T.gate j + w) :
    i.val ≤ k.val ∧ k.val ≤ j.val := by
  constructor
  · by_cases h : k.val < i.val
    · have := gate_separation (T := T) h
      omega
    · omega
  · by_cases h : j.val < k.val
    · have := gate_separation (T := T) h
      omega
    · omega

/-- With ordinary cut lengths the two centers cover every original vertex in the slice. -/
theorem two_interval (T : Tree) (i j : Fin T.n) (hij : j.val = i.val + 1)
    (hl : l ≤ T.gate i) (hw : T.gate j + w < T.spine) (hl' : l ≤ T.c) (hw' : w ≤ T.c)
    (hs : Block (T.height i) l T.c (T.height j) w r R) :
    Two T r R (Slice T (T.gate i - l) (T.gate j + w)) := by
  obtain ⟨z, Z, hz, hZ, cov⟩ := two_gates T i j hij hl hw hs
  refine ⟨z, Z, hz, hZ, ?_⟩
  rintro p ⟨⟨_, hp⟩, hx, hy⟩
  apply cov
  rcases hp with h | ⟨k, hk, h⟩
  · exact Or.inl ⟨hx, hy, h⟩
  · rw [← hk] at hx hy
    have := interval_gates hl' hw' hx hy
    by_cases hki : k = i
    · subst k
      exact Or.inr (Or.inl ⟨hk.symm, h⟩)
    · have hkj : k = j := Fin.ext (by omega)
      subst k
      exact Or.inr (Or.inr ⟨hk.symm, h⟩)

def One (T : Tree) (R : Nat) (P : Point → Prop) : Prop :=
  ∃ Z, T.vertex Z ∧ ∀ p, P p → Rake.dist Z p ≤ R

/-- One gate is the degenerate layout with a zero-length central segment and final branch. -/
theorem one_gate (T : Tree) (i : Fin T.n)
    (hl : l ≤ T.gate i) (hw : T.gate i + w < T.spine)
    (hs : Gate (T.height i) l w R) :
    One T R (Region T i i l w) := by
  let G := rightTail T i 0 (T.gate_inside i)
  have H := sort_layout (tooth T i) (leftTail T i l hl) G
    (rightTail T i w hw) G rfl rfl rfl rfl
  rw [Nat.max_eq_left (Nat.zero_le w), Nat.min_eq_right (Nat.zero_le w)] at H
  obtain ⟨F, hF⟩ := H
  obtain ⟨j, hj, cov⟩ := hs
  refine ⟨F.f j, F.valid j hj, ?_⟩
  rintro ⟨x,y⟩ hp
  have hp' : Image (tooth T i) (leftTail T i l hl) G (rightTail T i w hw) G (x,y) := by
    simp only [Region] at hp
    rcases hp with ⟨h₁, h₂, rfl⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩
    · by_cases h : x ≤ T.gate i
      · exact Or.inr (Or.inl ⟨T.gate i - x, by omega,
          Prod.ext (show T.gate i - (T.gate i - x) = x by omega) rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x - T.gate i, by omega,
          Prod.ext (show T.gate i + (x - T.gate i) = x by omega) rfl⟩)))
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩
  obtain ⟨u, v, hv, h⟩ := hF _ hp'
  exact Nat.le_trans (h j hj) (cov u v hv)

theorem one_interval (T : Tree) (i : Fin T.n)
    (hl : l ≤ T.gate i) (hw : T.gate i + w < T.spine) (hl' : l ≤ T.c) (hw' : w ≤ T.c)
    (hs : Gate (T.height i) l w R) :
    One T R (Slice T (T.gate i - l) (T.gate i + w)) := by
  obtain ⟨Z, hZ, cov⟩ := one_gate T i hl hw hs
  refine ⟨Z, hZ, ?_⟩
  rintro p ⟨⟨_, hp⟩, hx, hy⟩
  apply cov
  rcases hp with h | ⟨k, hk, h⟩
  · exact Or.inl ⟨hx, hy, h⟩
  · rw [← hk] at hx hy
    have := interval_gates hl' hw' hx hy
    have hki : k = i := Fin.ext (by omega)
    subst k
    exact Or.inr (Or.inl ⟨hk.symm, h⟩)

end Rake.Pair.Embed
#print axioms Rake.Pair.Embed.Segment.join_left
#print axioms Rake.Pair.Embed.Segment.join_right
#print axioms Rake.Pair.Embed.Segment.has_left
#print axioms Rake.Pair.Embed.Segment.has_right
#print axioms Rake.Pair.Embed.Segment.has_rev
#print axioms Rake.Pair.Embed.via_arm
#print axioms Rake.Pair.Embed.layout
#print axioms Rake.Pair.Embed.sort_layout
#print axioms Rake.Pair.Embed.two_segments
#print axioms Rake.Pair.Embed.adjacent
#print axioms Rake.Pair.Embed.two_gates
#print axioms Rake.Pair.Embed.gate_separation
#print axioms Rake.Pair.Embed.interval_gates
#print axioms Rake.Pair.Embed.two_interval
#print axioms Rake.Pair.Embed.one_gate
#print axioms Rake.Pair.Embed.one_interval
