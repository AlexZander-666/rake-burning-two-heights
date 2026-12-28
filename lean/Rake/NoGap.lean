import Rake.Join
import Rake.Uniform
import Rake.Short

/-! Q without assuming P. A direct spine center suffices for low teeth. -/
namespace Rake.Join

variable {T : Tree} {s w t k d : Nat}

theorem front_band (h : Uniform.Band T (k-t) k 0 (off T s w)) :
    Front T s w k t := by
  obtain ⟨f, hf, cf⟩ := h
  exact ⟨f, hf, fun p hp ↦ cf p hp.1 (Nat.zero_le _) hp.2⟩

theorem uniform_front (ht : T.legal) (ht' : 1 ≤ t) (htk : t ≤ k) {x : Nat}
    (hx : 1 ≤ x) (hq : x+T.c = 2*k-t) (hh : ∀ i : Fin T.n, i.val < t → T.height i+1 ≤ x) :
    Front T t (T.c-T.a) k t := by
  apply front_band
  rw [off_uniform (loose ht) ht']
  exact Uniform.prefixBand T ht htk hx hq hh

theorem middle_Q (ht : T.legal) (hc : T.c = 0) (hk : 2 ≤ k)
    (hm : k ≤ T.m) (hm' : T.m ≤ 2*k-2) (hN : T.order ≤ k*(k-1))
    (ih : ∀ u, u < k → Trim.Q u) :
    PartialCovers T (fun r ↦ r ∈ Radius.interval 1 k) := by
  let t := 2*k-T.m-1
  obtain ⟨hp, htk, _, hd, band, _, _⟩ := Uniform.q_middle ht hc hk hm hm' hN
  apply join_Q (s := t) (t := t) (loose ht) hc hp htk hN _ _ (ih _ hd)
  · apply front_band
    rwa [off_zero (loose ht) hc hp]
  · intro _
    have he : 2*k-t-1 = T.m := by unfold t; omega
    rw [debit_zero (loose ht) hc hp, he]
    exact Nat.le_add_right _ _

theorem one_front (ht : T.legal) (hc : T.c = 0) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hwidth : s ≤ 2*d+1) (hheight : ∀ i, T.height i+d ≤ k-1) :
    Front T s 0 k 1 := by
  have hsp : 0 < T.spine := (T.nonempty ht).1
  let x := min d (T.spine-1)
  refine ⟨fun _ ↦ (x, 0), fun _ _ _ ↦ ⟨show x < T.spine by unfold x; omega, Or.inl rfl⟩, ?_⟩
  rintro p ⟨hp, hx⟩
  rw [off_zero (loose ht) hc hs] at hx
  have hy := hp.1
  obtain ⟨i, _, hd⟩ := Trim.no_gap ht hc hp
  have hbound := hheight i
  refine ⟨k-1, Nat.le_refl _, by omega, ?_⟩
  simp only [dist, gap, x]
  grind

theorem one_Q (ht : T.legal) (hc : T.c = 0) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (pay : 2*k-2 ≤ s*T.m) (hN : T.order ≤ k*(k-1))
    (hf : Front T s 0 k 1) (ih : ∀ u, u < k → Trim.Q u) :
    PartialCovers T (fun r ↦ r ∈ Radius.interval 1 k) := by
  apply join_Q (loose ht) hc hs (by omega) hN hf _ (ih _ (by omega))
  intro _
  rw [debit_zero (loose ht) hc hs, Nat.one_mul]
  omega

theorem low_pay {m : Nat} (hm : 3 ≤ m) (hd : 1 ≤ d) :
    2*(m+d) ≤ (2*d+1)*m := by
  have he : (2*d+1)*m = 2*(d*(m-1))+2*d+m := by
    have e : m = (m-1)+1 := by omega
    generalize m-1 = a at e ⊢
    rw [e]
    grind
  have := Nat.mul_le_mul_right (m-1) hd
  rw [Nat.one_mul] at this
  omega

theorem low_Q (ht : T.legal) (hc : T.c = 0) (hk : 2 ≤ k)
    (hm : 3 ≤ T.m) (hm' : T.m ≤ k-1) (hN : T.order ≤ k*(k-1))
    (ih : ∀ u, u < k → Trim.Q u) :
    PartialCovers T (fun r ↦ r ∈ Radius.interval 1 k) := by
  by_cases hn : T.n ≤ k-1
  · exact Uniform.q_low ht hc hk (by omega) hn
  by_cases hm₀ : T.m = k-1
  · apply one_Q (s := 2) ht hc hk (by omega) (by omega) hN _ ih
    apply one_front (d := 1) ht hc hk (by omega) (by omega)
    intro i
    have he := Trim.eps_le T i
    have hs := Nat.mul_le_mul_right T.m (show k ≤ T.n by omega)
    rw [← hm₀] at hN
    unfold Tree.order at hN
    unfold Tree.height
    omega
  · let d := k-1-T.m
    have hd : 1 ≤ d := by unfold d; omega
    have he : k-1 = T.m+d := by unfold d; omega
    have hp := low_pay hm hd
    apply one_Q (s := 2*d+1) ht hc hk (by omega) (by omega) hN _ ih
    apply one_front (d := d) ht hc hk (by omega) (by omega)
    intro i
    have := Uniform.height_le ht i
    omega

theorem lower_Q : Trim.LowerQRule := by
  intro k ih T ht hc hN hm hu
  have hk : 2 ≤ k := by omega
  by_cases h : k ≤ T.m
  · exact middle_Q ht hc hk h hu hN ih
  · exact low_Q ht hc hk hm (by omega) hN ih

theorem all_Q (k : Nat) : Trim.Q k := Trim.all_Q Strip.height_two lower_Q k

end Rake.Join

/- Trust audit for every exported theorem. -/
#print axioms Rake.Join.front_band
#print axioms Rake.Join.uniform_front
#print axioms Rake.Join.middle_Q
#print axioms Rake.Join.one_front
#print axioms Rake.Join.one_Q
#print axioms Rake.Join.low_pay
#print axioms Rake.Join.low_Q
#print axioms Rake.Join.lower_Q
#print axioms Rake.Join.all_Q
