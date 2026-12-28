import Rake.Model

/-! Section 7.2. The horizontal motion never reaches a neighbouring gate.
The two arm bounds allow arbitrary branching past that first gate. -/
namespace Rake.Arms

variable {T : Tree}

/-- On its own column the whole tooth is required. -/
def Reach (g L R : Nat) (p : Point) : Prop :=
  (p.1 < g → g - p.1 + p.2 ≤ L) ∧ (g < p.1 → p.1 - g + p.2 ≤ R)

theorem separation {i j : Fin T.n} (h : T.gate i < T.gate j) :
    T.gate i + T.c + 1 ≤ T.gate j := by
  unfold Tree.gate at *
  have hij := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left h)
  have bound := Nat.mul_le_mul_right (T.c + 1) (show i.val + 1 ≤ j.val from hij)
  simpa [Nat.succ_mul, Nat.add_assoc] using Nat.add_le_add_left bound T.a

theorem shape (i : Fin T.n) {p : Point} (hp : T.vertex p) :
    (p.1 = T.gate i → p.2 ≤ T.height i) ∧
    (p.2 = 0 ∨ p.1 = T.gate i ∨ p.1 + T.c + 1 ≤ T.gate i ∨ T.gate i + T.c + 1 ≤ p.1) := by
  rcases hp.2 with hz | ⟨j, hj, h⟩
  · exact ⟨fun _ => hz.symm ▸ Nat.zero_le _, Or.inl hz⟩
  rw [← hj]
  exact ⟨fun eq => T.gate_unique eq ▸ h, Or.inr
    (match Nat.lt_trichotomy (T.gate j) (T.gate i) with
     | Or.inl lt => Or.inr (Or.inl (separation lt))
     | Or.inr (Or.inl eq) => Or.inl eq
     | Or.inr (Or.inr gt) => Or.inr (Or.inr (separation gt)))⟩

/-- An oversized horizontal request can extend beyond the ends of the spine.
Clip the centre itself to the spine in that case. -/
def center (T : Tree) (i : Fin T.n) (L R r : Nat) : Point :=
  (min (T.spine - 1) (T.gate i - (L - r) + (R - r)), T.height i - r)

structure Bounds (h c L R r : Nat) : Prop where
  left : h + L ≤ 2*r
  right : h + R ≤ 2*r
  cross : L + R ≤ 2*r
  leftMove : L ≤ r + c
  rightMove : R ≤ r + c

variable {i : Fin T.n} {L R r : Nat}

theorem center_vertex (b : Bounds (T.height i) T.c L R r) :
    T.vertex (center T i L R r) := by
  have hg := T.gate_inside i
  obtain ⟨hl, hr, _⟩ := b
  simp only [Tree.vertex, center]
  exact ⟨by omega, if h : T.height i ≤ r then Or.inl (Nat.sub_eq_zero_of_le h)
          else Or.inr ⟨i, by omega, Nat.sub_le ..⟩⟩

theorem center_motion (b : Bounds (T.height i) T.c L R r) :
    gap (center T i L R r).1 (T.gate i) ≤ T.c ∧
    ((center T i L R r).2 = 0 ∨ (center T i L R r).1 = T.gate i) := by
  have hg := T.gate_inside i
  obtain ⟨hl, hr, hsum, hml, hmr⟩ := b
  simp only [gap, center]
  omega

structure Positioned (g s h c L R r : Nat) (z : Point) : Prop where
  close : gap z.1 g ≤ c
  axis : z.2 = 0 ∨ z.1 = g
  base : gap z.1 g + z.2 ≤ r
  tip : gap z.1 g + h ≤ r + z.2
  left : z.1 + z.2 + L ≤ g + r ∨ z.1 = 0
  right : g + z.2 + R ≤ z.1 + r ∨ z.1 + 1 = s

theorem center_pos (b : Bounds (T.height i) T.c L R r) :
    Positioned (T.gate i) T.spine (T.height i) T.c L R r (center T i L R r) := by
  have hg := T.gate_inside i
  obtain ⟨hc, ha⟩ := center_motion b
  obtain ⟨hl, hr, hsum, hml, hmr⟩ := b
  refine ⟨hc, ha, ?_, ?_, ?_, ?_⟩
  all_goals simp only [center, gap]
  all_goals omega

theorem Positioned.covers {z p : Point}
    (hz : Positioned (T.gate i) T.spine (T.height i) T.c L R r z)
    (hp : T.vertex p) (ha : Reach (T.gate i) L R p) : dist z p ≤ r := by
  obtain ⟨hc, hx, hb, ht, hl, hr⟩ := hz
  obtain ⟨height, sep⟩ := shape i hp
  have hs := hp.1
  obtain ⟨pl, pr⟩ := ha
  unfold dist gap at *
  split <;> omega

/-- A single actual centre covers all required vertices, including branches. -/
def Ball (T : Tree) (i : Fin T.n) (L R r : Nat) : Prop :=
  ∃ z, T.vertex z ∧ ∀ p, T.vertex p → Reach (T.gate i) L R p → dist z p ≤ r

theorem ball (b : Bounds (T.height i) T.c L R r) :
    Ball T i L R r :=
  ⟨center T i L R r, center_vertex b, fun _ hp ha => (center_pos b).covers hp ha⟩

/-- The three diameter inequalities of (13), with q = m+c. -/
theorem eq13 {D : Nat} (hm : 1 ≤ T.m) (hd : D + 1 ≤ T.m + T.c)
    (cap : 2*r + 1 = T.m + T.c + D)
    (hl : L + (T.eps i).toNat ≤ T.c + D)
    (hr : R + (T.eps i).toNat ≤ T.c + D)
    (hs : L + R ≤ 2*r) : Ball T i L R r := by
  apply ball
  unfold Tree.height
  constructor <;> omega

/-- For c = 1 enlarging the left arm to three covers an extra spine
vertex one step beyond the neighbouring gate. -/
theorem forkLeft {D : Nat} (hc : T.c = 1) (hd : 3 ≤ D) (hq : D + 1 ≤ T.m + T.c)
    (cap : 2*r + 1 = T.m + T.c + D)
    (hl : L + (T.eps i).toNat ≤ T.c + D)
    (hr : R + (T.eps i).toNat ≤ T.c + D)
    (hs : L + R ≤ 2*r)
    (hextra : 3 + R ≤ 2*r) : Ball T i (max L 3) R r := by
  have he : (T.eps i).toNat ≤ 1 := Bool.toNat_le _
  exact eq13 (by omega) hq cap (by omega) hr (by omega)

/-- With a unit left tail and unit gaps the first four gates are at
1, 3, 5, 7. The +2 and zero-difference radii exchange places.
The ball at 7 keeps both original arms and gains the gap point at 4. -/
theorem leftSwap {D rp rz : Nat} (ha : T.a = 1) (hc : T.c = 1) (hn : 3 < T.n)
    (hd : 4 ≤ D) (hq : D + 1 ≤ T.m + T.c)
    (capP : 2*rp + 1 = T.m + T.c + 2) (capZ : 2*rz + 1 = T.m + T.c)
    (cap : 2*r + 1 = T.m + T.c + D)
    (hl : L + (T.eps ⟨3, hn⟩).toNat ≤ T.c + D)
    (hr : R + (T.eps ⟨3, hn⟩).toNat ≤ T.c + D)
    (hs : L + R ≤ 2*r) :
    ∃ zp zz z, T.vertex zp ∧ T.vertex zz ∧ T.vertex z ∧
      ∀ p, T.vertex p → (p.1 ≤ 4 ∨ Reach 7 L R p) →
        dist zp p ≤ rp ∨ dist zz p ≤ rz ∨ dist z p ≤ r := by
  let i₀ : Fin T.n := ⟨0, by omega⟩
  let i₁ : Fin T.n := ⟨1, by omega⟩
  let i₃ : Fin T.n := ⟨3, hn⟩
  have g₀ : T.gate i₀ = 1 := by simp [Tree.gate, i₀, ha]
  have g₁ : T.gate i₁ = 3 := by simp [Tree.gate, i₁, ha, hc]
  have g₃ : T.gate i₃ = 7 := by simp [Tree.gate, i₃, ha, hc]
  have e₀ := Bool.toNat_le (T.eps i₀)
  have e₁ := Bool.toNat_le (T.eps i₁)
  have bp : Ball T i₀ 1 1 rp := eq13 (by omega) (by omega) capP (by omega) (by omega) (by omega)
  have bz : Ball T i₁ 0 0 rz :=
    eq13 (D := 0) (by omega) (by omega) capZ (by omega) (by omega) (by omega)
  have b : Ball T i₃ (max L 3) R r := forkLeft hc (by omega) hq cap hl hr hs (by omega)
  obtain ⟨zp, hp, fp⟩ := bp
  obtain ⟨zz, hz, fz⟩ := bz
  obtain ⟨z, hv, f⟩ := b
  refine ⟨zp, zz, z, hp, hz, hv, fun p h a => ?_⟩
  have sep₀ := (shape i₀ h).2
  have sep₁ := (shape i₁ h).2
  have splitArm : Reach (T.gate i₀) 1 1 p ∨ Reach (T.gate i₁) 0 0 p ∨
      Reach (T.gate i₃) (max L 3) R p := by
    unfold Reach at a ⊢
    omega
  exact splitArm.imp (fp p h) (Or.imp (fz p h) (f p h))

/-- Convert a gap or an unpaid root from (12) to the side request.
The orientation does not matter. -/
theorem eq12 {g x d c D e η : Nat}
    (h : (gap x g ≤ c ∧ d = 0) ∨
      (gap x g = c + 1 ∧ d < D + e - c - η)) :
    gap x g + d ≤ max c (D + e - η) := by omega

theorem reachOfGap {g : Nat} {p : Point}
    (h : gap p.1 g + p.2 ≤ if p.1 < g then L else R) :
    Reach g L R p := by
  unfold gap at h
  unfold Reach
  split at h <;> omega

#print axioms center_vertex
#print axioms center_motion
#print axioms Positioned.covers
#print axioms ball
#print axioms eq13
#print axioms forkLeft
#print axioms leftSwap
#print axioms eq12
#print axioms reachOfGap

end Rake.Arms
