import Rake.Strip

/-! Counting obstructions to deleting entire columns with one radius. -/
namespace Rake.Strip
variable {l : List Nat} {r s t : Nat}

theorem split_sum (l : List Nat) (i : Nat) :
    (l.take i).sum + (l.drop i).sum = l.sum := by
  rw [← List.sum_append, List.take_append_drop]

theorem take_mono (l : List Nat) {i j : Nat} (h : i ≤ j) :
    (l.take i).sum ≤ (l.take j).sum := by
  have := split_sum (l.take j) i
  rw [List.take_take, Nat.min_eq_left h] at this
  omega

theorem count {i j : Nat} (hi : i < l.length) (h : i < j) :
    (l.take i).sum + l[i] ≤ (l.take j).sum := by
  have hm := take_mono l h
  rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton] at hm
  exact hm

theorem count_all {i : Nat} (hi : i < l.length) : (l.take i).sum + l[i] ≤ l.sum := by
  simpa using count hi hi

def Fail (l : List Nat) (r : Nat) : Prop :=
  ∃ i, ∃ hi : i < l.length, 2*r < i + l[i] ∧ i + (l.take i).sum ≤ 2*r

theorem two_bad (hs : Small l) (hn : Norm l) (hr : Fail l r) (ht : Fail l t)
    (h : r < t) :
    0 < r ∧ ∃ i j, ∃ (hi : i < l.length) (hj : j < l.length),
      i = 2*r ∧ j+1 = 2*t ∧ l[i] = 1 ∧ l[j] = 2 ∧
      (l.take i).sum = 0 ∧ (l.take j).sum = 1 := by
  obtain ⟨i, hi, hr1, hr2⟩ := hr
  obtain ⟨j, hj, ht1, ht2⟩ := ht
  have := hs j hj
  have := hn i hi
  have := count hi (show i < j by omega)
  exact ⟨by omega, i, j, hi, hj, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem incompatible (hs : Small l) (hn : Norm l) (hr : Fail l r)
    (hs' : Fail l s) (ht : Fail l t) (hrs : r < s) (hst : s < t) : False := by
  obtain ⟨_, i, j, hi, hj, _, a, _, b, _, c⟩ := two_bad hs hn hr hs' hrs
  obtain ⟨_, u, v, hu, hv, d, _, _, _, e, _⟩ := two_bad hs hn hs' ht hst
  have := count hj (show j < u by omega)
  omega

theorem three_bad (hs : Small l) (hn : Norm l) (hr : Fail l r)
    (hs' : Fail l s) (ht : Fail l t) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) : False := by
  have : (r < s ∧ s < t) ∨ (r < t ∧ t < s) ∨ (s < r ∧ r < t) ∨
      (s < t ∧ t < r) ∨ (t < s ∧ s < r) ∨ (t < r ∧ r < s) := by omega
  rcases this with h | h | h | h | h | h
  · exact incompatible hs hn hr hs' ht h.1 h.2
  · exact incompatible hs hn hr ht hs' h.1 h.2
  · exact incompatible hs hn hs' hr ht h.1 h.2
  · exact incompatible hs hn hs' ht hr h.1 h.2
  · exact incompatible hs hn ht hs' hr h.1 h.2
  · exact incompatible hs hn ht hr hs' h.1 h.2

theorem double_cover (hs : Small l) (hn : Norm l) (hr : Fail l r) (ht : Fail l t)
    (h : r < t) (hm : mass l ≤ (2*r+1)+(2*t+1)) : Plan l [r,t] := by
  obtain ⟨pos, i, j, hi, hj, ri, tj, ei, ej, pi, pj⟩ := two_bad hs hn hr ht h
  unfold mass at hm
  let z : Nat → Point := fun s ↦ if s = r then (r,0) else (min (2*r+t-1) (l.length-1),0)
  refine ⟨z, fun s _ ↦ ?_, ?_⟩
  · unfold z
    split <;> exact ⟨by simp; omega, Nat.zero_le _⟩
  · rintro ⟨x,d⟩ ⟨hx, hd⟩
    change x < l.length at hx
    change d ≤ l[x] at hd
    have sx := hs x hx
    by_cases lt : x < i
    · have := count hx lt
      refine ⟨r, by simp, ?_⟩
      simp [z, dist, gap] <;> split <;> omega
    · have low : d + 2*r ≤ x+1 := by
        by_cases hx' : x = i
        · subst x; omega
        omega
      have high : x+d ≤ 2*r+2*t-1 := by
        by_cases hj' : x ≤ j
        · omega
        have := count hj (show j < x by omega)
        have := count_all hx
        omega
      refine ⟨t, by simp, ?_⟩
      simp [z, dist, gap, Nat.ne_of_gt h] <;> split <;> omega


theorem first_cut (l : List Nat) (r : Nat) (hf : ¬Fail l r) :
    ∃ f, f ≤ l.length ∧ (∀ x (hx : x < l.length), x < f → x+l[x] ≤ 2*r) ∧
      (f = l.length ∨ 2*r+1 ≤ f + (l.take f).sum) := by
  have step : ∀ n, n ≤ l.length →
      (∃ f, f < n ∧ (∀ x (hx : x < l.length), x < f → x+l[x] ≤ 2*r) ∧
        2*r+1 ≤ f + (l.take f).sum) ∨
      (∀ x (hx : x < l.length), x < n → x+l[x] ≤ 2*r) := by
    intro n
    induction n with
    | zero => exact fun _ ↦ Or.inr fun x _ h ↦ (Nat.not_lt_zero x h).elim
    | succ n ih =>
      intro hn
      rcases ih (by omega) with ⟨f, h, a, b⟩ | prev
      · exact Or.inl ⟨f, by omega, a, b⟩
      have hn' : n < l.length := hn
      by_cases e : n+l[n] ≤ 2*r
      · right
        intro x hx h
        by_cases xx : x = n
        · subst x; exact e
        exact prev x hx (by omega)
      · left
        refine ⟨n, by omega, prev, ?_⟩
        exact Nat.lt_of_not_ge fun hb ↦ hf ⟨n, hn', by omega, hb⟩
  rcases step l.length (Nat.le_refl _) with ⟨f, h, a, b⟩ | a
  · exact ⟨f, Nat.le_of_lt h, a, Or.inr b⟩
  exact ⟨_, Nat.le_refl _, a, Or.inl rfl⟩

theorem prefix_ball (hne : l ≠ []) (hs : Small l) (hn : Norm l)
    {f : Nat} (hb : ∀ x (hx : x < l.length), x < f → x+l[x] ≤ 2*r) :
    ∃ z, V l z ∧ ∀ p, V l p → p.1 < f → dist z p ≤ r := by
  have : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨(min r (l.length-1),0), ⟨by dsimp; omega, Nat.zero_le _⟩, ?_⟩
  rintro ⟨x,d⟩ ⟨hx, hd⟩ h
  change x < l.length at hx
  change d ≤ l[x] at hd
  have := hn x hx
  have := hb x hx h
  have := hs x hx
  simp [dist, gap] <;> split <;> omega

def Step (k : Nat) : Prop :=
  ∀ (l rs : List Nat), rs.length < k → l ≠ [] → Small l → rs.Nodup →
    mass l ≤ Radius.cost rs → Plan l rs

theorem good (hne : l ≠ []) (hs : Small l) (hn : Norm l) {rs : List Nat}
    (hf : ¬Fail l r) (hd : (r::rs).Nodup) (hm : mass l ≤ Radius.cost (r::rs))
    (ih : Step (rs.length+1)) : Plan l (r::rs) := by
  obtain ⟨f, hfl, hb, h⟩ := first_cut l r hf
  obtain ⟨z, hz, hc⟩ := prefix_ball hne hs hn hb
  rcases h with he | hpay
  · exact ⟨fun _ ↦ z, fun _ _ ↦ hz, fun p hp ↦
      ⟨r, by simp, hc p hp (he.symm ▸ hp.choose)⟩⟩
  by_cases he : f = l.length
  · exact ⟨fun _ ↦ z, fun _ _ ↦ hz, fun p hp ↦
      ⟨r, by simp, hc p hp (he.symm ▸ hp.choose)⟩⟩
  have sm : Small (l.drop f) := by
    intro i hi
    rw [List.getElem_drop]; apply hs
  have pay : mass (l.drop f) ≤ Radius.cost rs := by
    have := split_sum l f
    unfold mass at *
    rw [List.length_drop]
    simp only [Radius.cost, List.map_cons, List.sum_cons, Radius.cap] at hm ⊢
    omega
  obtain ⟨w, hw, hwc⟩ := ih (l.drop f) rs (by omega)
    (List.length_pos_iff.mp (by rw [List.length_drop]; omega)) sm (List.nodup_cons.mp hd).2 pay
  let w' := fun s ↦ if s = r then z else (f+(w s).1,(w s).2)
  have shift (s) (h : s ∈ rs) : w' s = (f+(w s).1,(w s).2) := by
    have e : s ≠ r := by rintro rfl; exact (List.nodup_cons.mp hd).1 h
    simp [w',e]
  refine ⟨w', ?_, ?_⟩
  · intro s h
    rcases List.mem_cons.mp h with rfl | h
    · simpa [w'] using hz
    rw [shift s h]
    obtain ⟨hi, hu⟩ := hw s h
    rw [List.getElem_drop] at hu
    exact ⟨by simp; rw [List.length_drop] at hi; omega, hu⟩
  · rintro ⟨x,d⟩ hp
    by_cases h : x < f
    · exact ⟨r, by simp, by simpa [w'] using hc (x,d) hp h⟩
    have e : V (l.drop f) (x-f,d) := by
      obtain ⟨hx, hy⟩ := hp
      change x < l.length at hx
      refine ⟨by dsimp; rw [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop]
      simpa [Nat.add_sub_of_le (show f ≤ x by omega)] using hy
    obtain ⟨s, hx, hy⟩ := hwc _ e
    refine ⟨s, List.mem_cons_of_mem _ hx, ?_⟩
    rw [shift s hx]
    simp only [dist, gap] at hy ⊢
    split at hy <;> split <;> omega

end Rake.Strip
