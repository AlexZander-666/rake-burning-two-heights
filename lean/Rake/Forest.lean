import Rake.Model

/-! The sufficient side of the path forest bound, by removal of a largest interval.
The domain consists of (start, length) pairs, allowing zero lengths.
The centres are on the ambient ray and may subsequently be clamped to the spine. -/
namespace Rake.Forest
abbrev Seg := Nat × Nat
def total (l : List Seg) := (l.map Prod.snd).sum
def Has (l : List Seg) (x : Nat) := ∃ a ∈ l, a.1 ≤ x ∧ x < a.1 + a.2
def Covered (l : List Seg) (p : Nat) :=
  ∃ z : Nat → Nat, ∀ x, Has l x → ∃ r, r < p ∧ gap (z r) x ≤ r

theorem tiny (l : List Seg) (p : Nat) (hs : l.length ≤ p)
    (hb : ∀ a ∈ l, a.2 ≤ 2*(p-l.length)+1) : Covered l p := by
  induction l generalizing p with
  | nil => exact ⟨fun _ ↦ 0, by simp [Has]⟩
  | cons a l ih =>
    rw [List.length_cons] at hs hb
    have ha := hb a (by simp)
    obtain ⟨z, hz⟩ := ih (p-1) (by omega) (by
      intro b h
      have := hb b (List.mem_cons_of_mem _ h)
      omega)
    refine ⟨fun r ↦ if r = p-1 then a.1 + (p-1) else z r, ?_⟩
    rintro x ⟨b, h, hl, hu⟩
    rcases List.mem_cons.mp h with e | h
    · subst b
      refine ⟨p-1, by omega, ?_⟩
      simp only [if_true, gap]; omega
    obtain ⟨r, hr, hd⟩ := hz x ⟨_, h, hl, hu⟩
    exact ⟨r, by omega, by simpa [Nat.ne_of_lt hr] using hd⟩

theorem add_one {l u : List Seg} {p : Nat} (z0 : Nat) (h : Covered u p)
    (hs : ∀ x, Has l x → gap z0 x ≤ p ∨ Has u x) : Covered l (p+1) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨fun r ↦ if r = p then z0 else z r, ?_⟩
  intro x hx
  rcases hs x hx with e | e
  · exact ⟨p, by omega, by simpa using e⟩
  obtain ⟨r, hr, hd⟩ := hz x e
  exact ⟨r, by omega, by simpa [Nat.ne_of_lt hr] using hd⟩

theorem empty_cost {l : List Seg} {p : Nat} (h : total l = 0) : Covered l p := by
  refine ⟨fun _ ↦ 0, ?_⟩
  rintro x ⟨a, ha, hl, hu⟩
  obtain ⟨s,t,rfl⟩ := List.append_of_mem ha
  simp [total] at h
  omega

theorem forest (p : Nat) (l : List Seg)
    (hb : total l + (l.length-1)*(l.length-1) ≤ p*p) : Covered l p := by
  induction p generalizing l with
  | zero => exact empty_cost (by omega)
  | succ p ih =>
    by_cases h0 : total l = 0
    · exact empty_cost h0
    have hs : l.length ≤ p+1 := by
      apply Classical.byContradiction
      intro h
      have h' : p+1 ≤ l.length-1 := by omega
      have := Nat.mul_le_mul h' h'
      omega
    by_cases hh : ∀ a ∈ l, a.2 ≤ 2*(p+1-l.length)+1
    · exact tiny _ _ hs hh
    obtain ⟨a, ha⟩ := Classical.not_forall.mp hh
    have hm : a ∈ l := Classical.byContradiction fun he ↦ ha (fun h ↦ (he h).elim)
    have hsize : 2*(p+1-l.length)+1 < a.2 :=
      Nat.lt_of_not_ge fun h ↦ ha fun _ ↦ h
    obtain ⟨s,t,rfl⟩ := List.append_of_mem hm
    rw [List.length_append, List.length_cons] at hs hsize hb
    rw [Nat.succ_mul, Nat.mul_succ] at hb
    simp only [total, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hb
    by_cases big : 2*p+1 < a.2
    · let b := (a.1 + (2*p+1),a.2-(2*p+1))
      apply add_one (a.1+p) (ih (s ++ b::t) (by
        simp only [total, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          List.length_append, List.length_cons, b]
        omega))
      rintro x ⟨c, h, hl, hu⟩
      simp only [List.mem_append, List.mem_cons] at h
      rcases h with h | rfl | h
      · exact Or.inr ⟨_,List.mem_append_left _ h,hl,hu⟩
      · by_cases hx : x < c.1+(2*p+1)
        · left; unfold gap; omega
        · right
          refine ⟨b, by simp, ?_, ?_⟩ <;> dsimp [b] <;> omega
      exact Or.inr ⟨_,List.mem_append_right _ (List.mem_cons_of_mem _ h),hl,hu⟩
    · apply add_one (a.1+p) (ih (s ++ t) (by
        simp only [total, List.map_append, List.sum_append, List.length_append]
        have e : s.length+(t.length+1)-1 = s.length+t.length := by omega
        rw [e] at hb
        cases eq : s.length+t.length with
        | zero => rw [eq] at hb; simp at hb ⊢; omega
        | succ n =>
          rw [eq, Nat.succ_mul, Nat.mul_succ] at hb
          simp only [Nat.add_sub_cancel]
          omega))
      rintro x ⟨c, h, hl, hu⟩
      simp only [List.mem_append, List.mem_cons] at h
      rcases h with h | rfl | h
      · exact Or.inr ⟨_,List.mem_append_left _ h,hl,hu⟩
      · left; unfold gap; omega
      exact Or.inr ⟨_,List.mem_append_right _ h,hl,hu⟩

end Rake.Forest
#print axioms Rake.Forest.forest
