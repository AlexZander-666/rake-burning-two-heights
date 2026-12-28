import Std

/-!
# Two gates of a rake

The spine runs from 0 to a + g + d, where g is the inter-gate distance.
The shorter arms of lengths b and e are attached at a and a + g.
Coordinates are (projection onto the spine, depth off the spine).
-/

namespace Rake.Pair

/-- All vertices of the spine and the two shorter arms, including their tips. -/
def Vertex (a b g d e x y : Nat) : Prop :=
  (x ≤ a + g + d ∧ y = 0) ∨ (x = a ∧ y ≤ b) ∨ (x = a + g ∧ y ≤ e)

/-- Tree distance from the spine vertex p to the vertex (x,y). -/
def dist (p x y : Nat) : Nat := (x - p) + (p - x) + y

def Covered (a b g d e r R : Nat) : Prop :=
  ∃ p P : Nat, p ≤ a + g + d ∧ P ≤ a + g + d ∧
    ∀ x y, Vertex a b g d e x y → dist p x y ≤ r ∨ dist P x y ≤ R

def Single (a b g d e R : Nat) : Prop :=
  ∃ P : Nat, P ≤ a + g + d ∧ ∀ x y, Vertex a b g d e x y → dist P x y ≤ R

variable {a b g d e r R q D m c l w h k : Nat}

theorem dist_iff {p x y s : Nat} :
    dist p x y ≤ s ↔ x + y ≤ p + s ∧ p + y ≤ x + s := by
  unfold dist
  omega

/-- Midpoint of the longest required reach, adjusted for either short arm. -/
theorem single (hb : b ≤ a) (he : e ≤ d)
    (ha : a + b ≤ 2 * R) (hd : d + e ≤ 2 * R) (hf : a + g + d ≤ 2 * R) :
    Single a b g d e R := by
  refine ⟨max (a + g + d - R) (a + b - R), by omega, ?_⟩
  intro x y hv
  rw [dist_iff]
  rcases hv with h | h | h <;> omega

theorem Single.covered (hs : Single a b g d e R) : Covered a b g d e r R := by
  obtain ⟨P, hp, hs⟩ := hs
  exact ⟨0, P, Nat.zero_le _, hp, fun x y hv ↦ Or.inr (hs x y hv)⟩

/-- Small ball on the left. The final disjunction decides which ball takes the left arm. -/
theorem orient_left (hb : b ≤ a) (he : e ≤ d)
    (ha : a + b ≤ 2 * R) (hd : d + e ≤ 2 * R)
    (hr : r ≤ R) (hf : a + g + d ≤ 2 * r + 2 * R + 1)
    (hok : a + b ≤ 2 * r ∨ d + g + b ≤ 2 * R) : Covered a b g d e r R := by
  by_cases hshort : a + g + d ≤ 2 * R
  · exact (single hb he ha hd hshort).covered
  refine ⟨r, a + g + d - R, by omega, by omega, ?_⟩
  intro x y hv
  rw [dist_iff, dist_iff]
  rcases hv with h | h | h <;> omega

/-- Reflection swaps the two gates and preserves both radii. -/
theorem reflect (hs : Covered d e g a b r R) : Covered a b g d e r R := by
  obtain ⟨p, P, hp, hP, hs⟩ := hs
  let F := a + g + d
  refine ⟨F - p, F - P, by omega, by omega, ?_⟩
  intro x y hv
  have hx : x ≤ F := by unfold Vertex at hv; omega
  have hv' : Vertex d e g a b (F - x) y := by
    unfold Vertex at hv ⊢
    omega
  specialize hs (F - x) y hv'
  rw [dist_iff, dist_iff] at hs ⊢
  omega

theorem orient_right (hb : b ≤ a) (he : e ≤ d)
    (ha : a + b ≤ 2 * R) (hd : d + e ≤ 2 * R)
    (hr : r ≤ R) (hf : a + g + d ≤ 2 * r + 2 * R + 1)
    (hok : d + e ≤ 2 * r ∨ a + g + e ≤ 2 * R) : Covered a b g d e r R :=
  reflect (orient_left he hb hd ha hr (by omega) hok)

/-- If no two centers work then both endpoint tests (4) must fail. -/
theorem obstructed (hb : b ≤ a) (he : e ≤ d)
    (ha : a + b ≤ 2 * R) (hd : d + e ≤ 2 * R)
    (hr : r ≤ R) (hf : a + g + d ≤ 2 * r + 2 * R + 1)
    (hbad : ¬ Covered a b g d e r R) :
    2 * r + 1 ≤ a + b ∧ 2 * R + 1 ≤ d + g + b ∧
    2 * r + 1 ≤ d + e ∧ 2 * R + 1 ≤ a + g + e := by
  have hl := mt (orient_left hb he ha hd hr hf) hbad
  have ht := mt (orient_right hb he ha hd hr hf) hbad
  omega

theorem small_order (hb : b ≤ a) (he : e ≤ d)
    (ha : a + b ≤ 2 * R) (hd : d + e ≤ 2 * R) (hr : r ≤ R)
    (hn : a + g + d + 1 + b + e ≤ 2 * r + 2 * R + 2) :
    Covered a b g d e r R := by
  by_cases h : b ≤ e
  · exact orient_left hb he ha hd hr (by omega) (by omega)
  · exact orient_right hb he ha hd hr (by omega) (by omega)

theorem zero_arm (hb : b ≤ a) (he : e ≤ d)
    (ha : a + b ≤ 2 * R) (hd : d + e ≤ 2 * R)
    (hr : r ≤ R) (hf : a + g + d ≤ 2 * r + 2 * R + 1) (hz : b = 0 ∨ e = 0) :
    Covered a b g d e r R := by
  rcases hz with h | h
  · exact orient_left hb he ha hd hr hf (by omega)
  · exact orient_right hb he ha hd hr hf (by omega)

/-- Unsorted lengths: two teeth h,k and two tails l,w with c internal vertices. -/
def Block (h l c k w r R : Nat) : Prop :=
  Covered (max h l) (min h l) (c + 1) (max k w) (min k w) r R

/-- The balanced case of §3.2, including arbitrary placement of the cut l+w=c. -/
theorem balanced (hw : l + w = c) (hq : q = h + 1 + c)
    (hr : r ≤ R) (hs : r + R + 1 = q) : Block h l c h w r R := by
  unfold Block
  apply small_order <;> omega

/-- Radius equations written additively to avoid truncated subtraction. -/
structure Radii (q D r R : Nat) : Prop where
  pos : 1 ≤ D
  small : 2 * r + 1 + D = q
  large : 2 * R + 1 = q + D

/-- In §6.1 only the sum of the tails is needed. This also handles a shortened right tail. -/
theorem wide_bounds (hm : 2 ≤ m) (hc : 2 ≤ c) (hh : h ≤ m) (hk : k ≤ m)
    (hw : l + w ≤ c) (hs : Radii (m + c) D r R) :
    max h l + min h l ≤ 2 * R ∧ max k w + min k w ≤ 2 * R ∧
    max h l + (c + 1) + max k w ≤ 2 * r + 2 * R + 1 := by
  obtain ⟨_, _, _⟩ := hs
  omega

/-- Equation (11). The result holds for every arrangement of the two tooth heights. -/
theorem exceptional (hm : 2 ≤ m) (hc : 2 ≤ c) (hh : h ≤ m) (hk : k ≤ m)
    (hw : l + w ≤ c) (hs : Radii (m + c) D r R) (hb : ¬ Block h l c k w r R) :
    c ≤ 2 * D ∧ 2 * D ≤ c + 2 := by
  obtain ⟨ha, hd, hf⟩ := wide_bounds hm hc hh hk hw hs
  obtain ⟨_, _, _⟩ := hs
  have obstruction := obstructed (by omega) (by omega) ha hd (by omega) hf hb
  omega

theorem normal (hm : 2 ≤ m) (hc : 2 ≤ c) (hh : h ≤ m) (hk : k ≤ m)
    (hw : l + w ≤ c) (hs : Radii (m + c) D r R)
    (hn : ¬ (c ≤ 2 * D ∧ 2 * D ≤ c + 2)) : Block h l c k w r R := by
  exact Classical.byContradiction fun hb ↦ hn (exceptional hm hc hh hk hw hs hb)

/-- At most one index in a decreasing progression with common difference two can be exceptional. -/
theorem unique_index {v i j D' : Nat}
    (hi : D + 2 * i + 1 = v) (hj : D' + 2 * j + 1 = v)
    (h₁ : c ≤ 2 * D ∧ 2 * D ≤ c + 2) (h₂ : c ≤ 2 * D' ∧ 2 * D' ≤ c + 2) :
    i = j := by
  omega

/-- Either zero outer tail suffices, even at an exceptional difference. -/
theorem extreme (hm : 2 ≤ m) (hc : 2 ≤ c) (hh : h ≤ m) (hk : k ≤ m)
    (hw : l + w ≤ c) (hs : Radii (m + c) D r R) (hz : l = 0 ∨ w = 0) :
    Block h l c k w r R := by
  obtain ⟨ha, hd, hf⟩ := wide_bounds hm hc hh hk hw hs
  obtain ⟨_, _, _⟩ := hs
  exact zero_arm (by omega) (by omega) ha hd (by omega) hf (by omega)

/-- Shorten the last right tail by no more than the actual excess of the two teeth. -/
theorem trim_last {u z : Nat}
    (hm : 2 ≤ m) (hc : 2 ≤ c) (hh : h ≤ m) (hk : k ≤ m)
    (hu : h + 1 = m + u) (hz : k + 1 = m + z)
    (hw : l + w = c) (hs : Radii (m + c) D r R) :
    let t := min w (u + z)
    t ≤ u + z ∧ w - t + t = w ∧ Block h l c k (w - t) r R := by
  dsimp
  refine ⟨by omega, by omega, ?_⟩
  by_cases hcut : w ≤ u + z
  · exact extreme hm hc hh hk (by omega) hs (by omega)
  obtain ⟨ha, hd, _⟩ := wide_bounds hm hc hh hk
    (l := l) (w := w - min w (u + z)) (by omega) hs
  obtain ⟨_, _, _⟩ := hs
  exact small_order (by omega) (by omega) ha hd (by omega) (by omega)

/-- Transfer one unit of tail from the terminal gate to its predecessor (§6.2, u=c). -/
theorem shifted (hm : 2 ≤ m) (hc : 2 ≤ c) (hh : h ≤ m) (hk : k ≤ m)
    (hs : Radii (m + c) D r R) (hd : c + 1 ≤ D) : Block h c c k 1 r R := by
  obtain ⟨_, _, _⟩ := hs
  unfold Block
  apply orient_right <;> omega

/-- A single gate is a tripod. The third arm continues the spine after the gate. -/
def Gate (h l w R : Nat) : Prop :=
  Single (max h l) (min h l) 0 w 0 R

theorem gate (ha : h + l ≤ 2 * R) (hb : h + w ≤ 2 * R) (hc : l + w ≤ 2 * R) :
    Gate h l w R := by
  unfold Gate
  apply single <;> omega

theorem gate_small (hn : h + l + w + 1 ≤ 2 * R + 1) : Gate h l w R := by
  apply gate <;> omega

theorem gate_interior (hh : 0 < h) (hl : 0 < l) (hw : 0 < w)
    (hn : h + l + w + 1 ≤ 2 * R + 2) : Gate h l w R := by
  apply gate <;> omega

theorem gate_trim (hc : 1 ≤ c) (hq : 2 * R + 1 = m + c) :
    Gate m 0 (c - 1) R ∧ Gate m (c - 1) 0 R := by
  constructor <;> apply gate_small <;> omega

section Graph

variable {V : Type} {E : V → V → Prop}

/-- A walk of precisely n edges. No acyclicity or lower bound on distances is required. -/
inductive Walk (E : V → V → Prop) : V → V → Nat → Prop
  | nil (v : V) : Walk E v v 0
  | step {x y z : V} {n : Nat} : Walk E x y n → E y z → Walk E x z (n + 1)

def Ball (E : V → V → Prop) (p : V) (s : Nat) (v : V) : Prop :=
  ∃ n, n ≤ s ∧ Walk E p v n

/-- A chart in an ambient graph. A vertex may have several coordinates. -/
structure Chart (E : V → V → Prop) (a b g d e : Nat) where
  point : Nat → Nat → V
  forward : ∀ i, i < a + g + d → E (point i 0) (point (i + 1) 0)
  backward : ∀ i, i < a + g + d → E (point (i + 1) 0) (point i 0)
  branch : ∀ x y, Vertex a b g d e x (y + 1) → E (point x y) (point x (y + 1))

variable (C : Chart E a b g d e)

theorem Chart.axis {p x : Nat} (hp : p ≤ a + g + d) (hx : x ≤ a + g + d) :
    Walk E (C.point p 0) (C.point x 0) (x - p + (p - x)) := by
  suffices ∀ n, ∀ j ≤ a + g + d, j - p + (p - j) = n →
      Walk E (C.point p 0) (C.point j 0) n from this _ x hx rfl
  intro n
  induction n with
  | zero =>
    intro j _ heq
    have : j = p := by omega
    subst j
    exact .nil _
  | succ n ih =>
    intro j hj heq
    by_cases h : j ≤ p
    · exact .step (ih (j + 1) (by omega) (by omega)) (C.backward j (by omega))
    · have hedge := C.forward (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at hedge
      exact .step (ih (j - 1) (by omega) (by omega)) hedge

theorem Chart.walk {p x y : Nat} (hp : p ≤ a + g + d) (hv : Vertex a b g d e x y) :
    Walk E (C.point p 0) (C.point x y) (dist p x y) := by
  induction y with
  | zero =>
    exact C.axis hp (by unfold Vertex at hv; omega)
  | succ y ih =>
    have hv' : Vertex a b g d e x y := by unfold Vertex at hv ⊢; omega
    exact .step (ih hv') (C.branch x y hv)

/-- Centers belong to the actual spine; the resulting balls use graph walks. -/
theorem Chart.cover (hs : Covered a b g d e r R) :
    ∃ p P, p ≤ a + g + d ∧ P ≤ a + g + d ∧
      ∀ x y, Vertex a b g d e x y →
        Ball E (C.point p 0) r (C.point x y) ∨ Ball E (C.point P 0) R (C.point x y) := by
  obtain ⟨p, P, hp, hP, hs⟩ := hs
  refine ⟨p, P, hp, hP, ?_⟩
  intro x y hv
  rcases hs x y hv with h | h
  · exact Or.inl ⟨_, h, C.walk hp hv⟩
  · exact Or.inr ⟨_, h, C.walk hP hv⟩

theorem Chart.single (hs : Single a b g d e R) :
    ∃ P, P ≤ a + g + d ∧
      ∀ x y, Vertex a b g d e x y → Ball E (C.point P 0) R (C.point x y) := by
  obtain ⟨P, hP, hs⟩ := hs
  exact ⟨P, hP, fun x y hv ↦ ⟨_, hs x y hv, C.walk hP hv⟩⟩

end Graph

end Rake.Pair
#print axioms Rake.Pair.dist_iff
#print axioms Rake.Pair.single
#print axioms Rake.Pair.Single.covered
#print axioms Rake.Pair.orient_left
#print axioms Rake.Pair.reflect
#print axioms Rake.Pair.orient_right
#print axioms Rake.Pair.obstructed
#print axioms Rake.Pair.small_order
#print axioms Rake.Pair.zero_arm
#print axioms Rake.Pair.balanced
#print axioms Rake.Pair.wide_bounds
#print axioms Rake.Pair.exceptional
#print axioms Rake.Pair.normal
#print axioms Rake.Pair.unique_index
#print axioms Rake.Pair.extreme
#print axioms Rake.Pair.trim_last
#print axioms Rake.Pair.shifted
#print axioms Rake.Pair.gate
#print axioms Rake.Pair.gate_small
#print axioms Rake.Pair.gate_interior
#print axioms Rake.Pair.gate_trim
#print axioms Rake.Pair.Chart.axis
#print axioms Rake.Pair.Chart.walk
#print axioms Rake.Pair.Chart.cover
#print axioms Rake.Pair.Chart.single
