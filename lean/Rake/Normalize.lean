import Rake.Strip

/-! Left normalisation by exchanging the two arms at a column. -/
namespace Rake.Strip
namespace Left

def strip (a b : Nat) (l : List Nat) := List.replicate a 0 ++ b :: l

/-- Swap a horizontal arm of length a with the pendant arm of length b.
The suffix stays attached to the same junction. -/
def turn (a b : Nat) (p : Point) : Point :=
  if p.1 ≤ a then (b - p.2, a - p.1) else (b + (p.1 - a), p.2)

variable {a b : Nat} {l : List Nat} {p q : Point}

theorem col (x d : Nat) : V (strip a b l) (x,d) ↔
    (x < a ∧ d = 0) ∨ (x = a ∧ d ≤ b) ∨ (a < x ∧ V l (x - (a+1), d)) := by
  simp only [V, strip, List.length_append, List.length_replicate, List.length_cons]
  by_cases h : x < a
  · have hx : x < (List.replicate a 0).length := by simpa using h
    simp [List.getElem_append_left hx, h, Nat.ne_of_lt h, Nat.not_lt_of_le (Nat.le_of_lt h)]
    omega
  have hx : (List.replicate a 0).length ≤ x := by simpa using Nat.le_of_not_gt h
  simp only [List.getElem_append_right hx, List.length_replicate]
  by_cases e : x = a
  · simp [e]
  have lt : a < x := by omega
  have sub : x - a = x - (a + 1) + 1 := by omega
  simp [sub, h, e, lt]
  exact ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨by omega, h⟩⟩

theorem vertex (hp : V (strip a b l) p) : V (strip b a l) (turn a b p) := by
  have h := (col p.1 p.2).mp hp
  unfold turn
  split <;> rw [col]
  · omega
  rw [show b + (p.1 - a) - (b + 1) = p.1 - (a + 1) by omega]
  rcases h with h | h | h
  · omega
  · omega
  exact Or.inr (Or.inr ⟨by omega, h.2⟩)

theorem domain (hp : V (strip a b l) p) :
    (p.1 < a → p.2 = 0) ∧ (p.1 ≤ a → p.2 ≤ b) := by
  have h := (col p.1 p.2).mp hp
  omega

theorem inverse (hp : V (strip a b l) p) : turn b a (turn a b p) = p := by
  obtain ⟨hz, hb⟩ := domain hp
  unfold turn
  split <;> simp only [Prod.ext_iff]
  all_goals split <;> simp only [and_true] <;> omega

theorem isometry (hp : V (strip a b l) p) (hq : V (strip a b l) q) :
    dist (turn a b p) (turn a b q) = dist p q := by
  obtain ⟨hz, hb⟩ := domain hp
  obtain ⟨hz', hb'⟩ := domain hq
  unfold turn
  split <;> split <;> simp only [dist, gap]
  all_goals split <;> split <;> omega

theorem transfer (rs : List Nat) (H : Plan (strip a b l) rs) :
    Plan (strip b a l) rs := by
  obtain ⟨z, hz, cover⟩ := H
  refine ⟨fun r => turn a b (z r), fun r h => vertex (hz r h), fun p hp => ?_⟩
  obtain ⟨r, hr, hd⟩ := cover (turn b a p) (vertex hp)
  refine ⟨r, hr, ?_⟩
  have he := isometry (hz r hr) (vertex hp)
  rw [inverse hp] at he
  exact he.symm ▸ hd

theorem smallCons : Small (a :: l) ↔ a ≤ 2 ∧ Small l := by
  constructor
  · exact fun h => ⟨h 0 (by simp), fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
  rintro ⟨h, hs⟩ (_ | i) hi
  · exact h
  exact hs i (Nat.lt_of_succ_lt_succ hi)

theorem sumStrip : mass (strip a b l) = mass (strip b a l) := by
  simp [mass, strip]
  omega

theorem normPair (ha : a ≤ 1) (h : Small l) : Norm (0 :: a :: l) := by
  rintro (_ | _ | i) hi
  · exact Nat.le_refl _
  · exact ha
  exact Nat.le_trans (h i (by simpa using hi)) (show 2 ≤ i+1+1 by omega)

theorem pair {u : List Nat} (ha : a ≤ 1) (h : Small l)
    (hm : mass (0 :: a :: l) = mass u)
    (hp : ∀ rs, Plan (0 :: a :: l) rs → Plan u rs) :
    ∃ t : List Nat, t ≠ [] ∧ Small t ∧ Norm t ∧ mass t = mass u ∧
      ∀ rs, Plan t rs → Plan u rs :=
  ⟨0 :: a :: l, List.cons_ne_nil _ _,
    smallCons.mpr ⟨Nat.zero_le _, smallCons.mpr ⟨by omega, h⟩⟩, normPair ha h, hm, hp⟩

end Rake.Strip.Left

namespace Rake.Strip

theorem normalize (l : List Nat) (hne : l ≠ []) (hs : Small l) :
    ∃ t : List Nat, t ≠ [] ∧ Small t ∧ Norm t ∧ mass t = mass l ∧
      ∀ rs, Plan t rs → Plan l rs := by
  obtain _ | ⟨a,l⟩ := l
  · exact False.elim (hne rfl)
  obtain ⟨ha, hl⟩ := Left.smallCons.mp hs
  have cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · obtain _ | ⟨b, l⟩ := l
    · exact ⟨[0], hne, hs, fun i hi => by simp at hi; subst i; simp, rfl, fun _ h => h⟩
    obtain ⟨hb, h⟩ := Left.smallCons.mp hl
    by_cases h₁ : b ≤ 1
    · exact Left.pair h₁ h rfl (fun _ h => h)
    have h₂ : b = 2 := by omega
    subst b
    exact Left.pair (a := 0) (l := 1 :: l) (by decide) (Left.smallCons.mpr ⟨by decide, h⟩)
      (Left.sumStrip (a := 2) (b := 1) (l := l))
      (Left.transfer (a := 2) (b := 1) (l := l))
  · exact Left.pair (a := 0) (by decide) hl
      (Left.sumStrip (a := 1) (b := 0) (l := l))
      (Left.transfer (a := 1) (b := 0) (l := l))
  · exact Left.pair (a := 0) (l := 0 :: l) (by decide) (Left.smallCons.mpr ⟨by decide, hl⟩)
      (Left.sumStrip (a := 2) (b := 0) (l := l))
      (Left.transfer (a := 2) (b := 0) (l := l))

#print axioms Left.vertex
#print axioms Left.inverse
#print axioms Left.isometry
#print axioms Left.transfer
#print axioms normalize

end Rake.Strip
