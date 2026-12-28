import Rake.Model

/-! Unconditional path coverage and the bridge to walks in the original graph. -/
namespace Rake

def GraphCover (T : Tree) (k : Nat) : Prop :=
  ∃ z : Fin k → Point, (∀ r, T.vertex (z r)) ∧
    ∀ p, T.vertex p → ∃ (r : Fin k) (l : Nat), l ≤ r.val ∧ Walk T (z r) p l

theorem cover_iff_graph (T : Tree) (k : Nat) : Covers T k ↔ GraphCover T k := by
  constructor
  · rintro ⟨z, hv, hc⟩
    refine ⟨z, hv, fun p hp ↦ ?_⟩
    obtain ⟨r, hr⟩ := hc p hp
    exact ⟨r, _, hr, shortest (hv r) hp⟩
  · rintro ⟨z, hv, hc⟩
    refine ⟨z, hv, fun p hp ↦ ?_⟩
    obtain ⟨r, l, hr, hw⟩ := hc p hp
    exact ⟨r, Nat.le_trans (walk_lb hw) hr⟩

theorem square_partition (k x : Nat) (hx : x < k * k) :
    ∃ r : Fin k, r.val*r.val ≤ x ∧ x ≤ r.val*r.val + 2*r.val := by
  induction k with
  | zero => simp at hx
  | succ k ih =>
    by_cases h : x < k*k
    · obtain ⟨r, hr⟩ := ih h
      exact ⟨r.castSucc, hr⟩
    · refine ⟨⟨k, Nat.lt_succ_self k⟩, Nat.le_of_not_lt h, ?_⟩
      change x ≤ k*k + 2*k
      rw [Nat.succ_mul, Nat.mul_succ] at hx
      omega

theorem path_cover {T : Tree} {k : Nat} (hv : ∀ p, T.vertex p → p.2 = 0)
    (hs : 0 < T.spine) (hk : T.spine ≤ k*k) : Covers T k := by
  refine ⟨fun r ↦ (min (r.val*r.val+r.val) (T.spine-1),0), ?_, ?_⟩
  · intro r
    exact ⟨by dsimp; omega, Or.inl rfl⟩
  · intro p hp
    have h := hv p hp
    have hx := hp.1
    obtain ⟨r, hlo, hhi⟩ := square_partition k p.1 (Nat.lt_of_lt_of_le hx hk)
    refine ⟨r, ?_⟩
    simp only [dist, gap, h]
    split <;> omega

theorem zero_teeth {T : Tree} (hl : T.legal) (hm : T.m = 1)
    (he : ∀ i, T.eps i = false) : Covers T (budget T.order) := by
  have hp : 0 < T.spine := T.nonempty hl |>.1
  have hs : T.spine ≤ T.order := by
    unfold Tree.spine Tree.order
    rw [hm, Nat.mul_one]
    omega
  apply path_cover _ hp (Nat.le_trans hs ((budget_spec (Nat.lt_of_lt_of_le hp hs) _).mp (Nat.le_refl _)))
  intro p h
  rcases h.2 with hd | ⟨i, _, hd⟩
  · exact hd
  · simpa [Tree.height, hm, he] using hd

end Rake
