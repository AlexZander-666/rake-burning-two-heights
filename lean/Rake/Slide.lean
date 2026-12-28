import Rake.Forest

/-! Moving disjoint intervals to accommodate a bounded overshoot. -/
namespace Rake.Slide

def acc (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => acc f i + f i

theorem acc_mono {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    acc f n ≤ acc g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih fun i hi ↦ h i (by omega)) (h _ (by omega))

structure Layout where
  n : Nat
  P : Nat
  a : Nat → Nat
  w : Nat → Nat
  inside : ∀ i, i < n → a i + w i ≤ P
  sep : ∀ i, i+1 < n → a i + w i ≤ a (i+1)

namespace Layout
variable (D : Layout)

def Hit (shift : Nat → Nat) (i x : Nat) :=
  ∃ j, i ≤ j ∧ j < D.n ∧ D.a j + shift j ≤ x ∧ x < D.a j + shift j + D.w j

def Fill (p B : Nat) :=
  ∃ shift z : Nat → Nat, (∀ i, i < D.n → shift i ≤ B) ∧
    ∀ x, x < D.P → D.Hit shift 0 x ∨ ∃ r, r < p ∧ gap (z r) x ≤ r

theorem holes {i u : Nat} (hi : i ≤ D.n) (hu : u ≤ D.P)
    (hb : i < D.n → u ≤ D.a i) :
    ∃ l, l.length + i = D.n + 1 ∧
      Forest.total l + acc D.w D.n + u = D.P + acc D.w i ∧
      ∀ x, u ≤ x → x < D.P → D.Hit (fun _ ↦ 0) i x ∨ Forest.Has l x := by
  by_cases h : i = D.n
  · subst i
    refine ⟨[(u,D.P-u)], by simp; omega, by simp [Forest.total]; omega,
      fun x hx hy ↦ Or.inr ⟨_, List.mem_singleton_self _, hx, ?_⟩⟩
    dsimp; omega
  have h' : i < D.n := by omega
  have := hb h'
  obtain ⟨l, hl, he, hc⟩ := holes (i:=i+1) h' (D.inside i h') (D.sep i)
  refine ⟨(u,D.a i-u)::l, by simp; omega, ?_, ?_⟩
  · simp only [Forest.total, List.map_cons, List.sum_cons, acc] at he ⊢
    omega
  intro x hx hy
  by_cases left : x < D.a i
  · exact Or.inr ⟨_, List.mem_cons_self, hx, by dsimp; omega⟩
  by_cases mid : x < D.a i + D.w i
  · exact Or.inl ⟨i, by omega, h', by simp; omega, by simp; omega⟩
  rcases hc x (by omega) hy with ⟨j,hj,b⟩ | ⟨a,ha,b⟩
  · exact Or.inl ⟨j, by omega, b⟩
  exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, b⟩
termination_by D.n-i
decreasing_by omega

theorem forest_fill {p B : Nat} (h : D.P + D.n*D.n ≤ acc D.w D.n + p*p) :
    D.Fill p B := by
  obtain ⟨l, hl, he, hc⟩ := D.holes (Nat.zero_le _) (Nat.zero_le _) (fun _ ↦ Nat.zero_le _)
  have eq : l.length-1 = D.n := by omega
  rw [acc] at he
  obtain ⟨z,hz⟩ := Forest.forest p l (by rw [eq]; omega)
  exact ⟨fun _ ↦ 0,z,fun _ _ ↦ Nat.zero_le _, fun x hx ↦
    (hc x (Nat.zero_le _) hx).imp_right (hz x)⟩

def pay (B r : Nat) := min (2*r+1) (B+1)

theorem slide_aux {p B i u : Nat} (hi : i ≤ D.n) (hb : i < D.n → u ≤ D.a i+B)
    (h : D.P + acc D.w i ≤ u + acc D.w D.n + acc (pay B) p) :
    ∃ shift z : Nat → Nat, (∀ j, i ≤ j → j < D.n → shift j ≤ B) ∧
      ∀ x, u ≤ x → x < D.P → D.Hit shift i x ∨ ∃ r, r < p ∧ gap (z r) x ≤ r := by
  by_cases skip : i < D.n ∧ D.a i ≤ u
  · have hnext := D.sep i
    obtain ⟨shift,z,hs,hc⟩ := slide_aux (p:=p) (B:=B) (i:=i+1) (u:=u+D.w i)
      skip.1 (fun hh ↦ by have := hnext hh; have := hb skip.1; omega) (by rw [acc]; omega)
    let d := fun j ↦ if j = i then u-D.a i else shift j
    refine ⟨d,z,?_,?_⟩
    · intro j hj hh
      unfold d; split
      · have := hb skip.1; omega
      · exact hs _ (by omega) hh
    intro x hx hy
    by_cases mid : x < u + D.w i
    · exact Or.inl ⟨i, by omega, skip.1, by simp [d]; omega, by simp [d]; omega⟩
    rcases hc x (by omega) hy with ⟨j,hj,hn,hj1,hj2⟩ | e
    · exact Or.inl ⟨j, by omega, hn, by simpa [d,show j ≠ i by omega] using hj1,
        by simpa [d,show j ≠ i by omega] using hj2⟩
    exact Or.inr e
  have tail : i < D.n → u < D.a i := by omega
  cases p with
  | zero =>
    have : D.P ≤ u := by
      rw [acc] at h
      by_cases e : i = D.n
      · subst i; omega
      have := tail (by omega)
      have := D.inside i (by omega)
      obtain ⟨l',_,he',_⟩ := D.holes (i:=i) (u:=D.a i) hi (by omega) (fun _ ↦ by omega)
      omega
    exact ⟨fun _ ↦ 0,fun _ ↦ 0,fun _ _ _ ↦ Nat.zero_le _,fun x a b ↦ by omega⟩
  | succ p =>
    obtain ⟨shift,z,hs,hc⟩ := slide_aux (p:=p) (B:=B) (u:=u+pay B p) hi
      (fun ht ↦ by have := tail ht; unfold pay; omega) (by rw [acc] at h; omega)
    refine ⟨shift,fun r ↦ if r = p then u+p else z r,hs,?_⟩
    intro x hx hy
    by_cases lt : x < u + pay B p
    · exact Or.inr ⟨p,by omega,by simp only [if_true,gap]; unfold pay at lt; omega⟩
    rcases hc x (by omega) hy with hit | ⟨r,hr,hd⟩
    · exact Or.inl hit
    exact Or.inr ⟨r,by omega,by simpa [Nat.ne_of_lt hr] using hd⟩
termination_by (D.n-i)+p
decreasing_by all_goals omega

theorem slide {p B : Nat} (h : D.P ≤ acc D.w D.n + acc (pay B) p) :
    D.Fill p B := by
  obtain ⟨s,z,hs,hc⟩ := D.slide_aux (p:=p) (B:=B) (Nat.zero_le _) (u:=0)
    (fun _ ↦ Nat.zero_le _) (by simpa [acc] using h)
  exact ⟨s,z,fun i hi ↦ hs i (Nat.zero_le _) hi,fun x hx ↦ hc x (Nat.zero_le _) hx⟩

end Layout
end Rake.Slide
