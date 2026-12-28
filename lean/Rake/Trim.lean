import Rake.Model
import Rake.Radius

/-! Lifting the two-column allocation from arithmetic to a single center map. -/
namespace Rake

/-- On S exactly one center is chosen per radius, and the centers must be vertices. -/
def PartialCovers (T : Tree) (S : Nat → Prop) : Prop :=
  ∃ w : Nat → Point, (∀ r, S r → T.vertex (w r)) ∧
    ∀ p, T.vertex p → ∃ r, S r ∧ dist (w r) p ≤ r

theorem partial_iff_covers (T : Tree) (k : Nat) :
    PartialCovers T (fun r ↦ r ∈ Radius.interval 0 k) ↔ Covers T k := by
  constructor
  · rintro ⟨w, hw, hc⟩
    refine ⟨fun r ↦ w r.val, fun r ↦ hw _ (Radius.mem_interval.mpr ⟨Nat.zero_le _, r.isLt⟩), ?_⟩
    intro p hp
    obtain ⟨r, hr, hd⟩ := hc p hp
    exact ⟨⟨r, (Radius.mem_interval.mp hr).2⟩, hd⟩
  · rintro ⟨w, hw, hc⟩
    refine ⟨fun r ↦ if hr : r < k then w ⟨r, hr⟩ else (0,0), ?_, ?_⟩
    · intro r hr
      simp only [dif_pos (Radius.mem_interval.mp hr).2]
      exact hw _
    · intro p hp
      obtain ⟨r, hd⟩ := hc p hp
      refine ⟨r.val, Radius.mem_interval.mpr ⟨Nat.zero_le _, r.isLt⟩, ?_⟩
      simp only [dif_pos r.isLt]
      exact hd

namespace Trim
open Radius

variable {T : Tree} {k z : Nat}

def cut (T : Tree) (k : Nat) : Tree := { T with m := T.m - L k T.n T.m }
def left (T : Tree) (k : Nat) := j k T.n T.m
def rest (T : Tree) (z k : Nat) := rem z k T.n (left T k)

theorem cut_legal (ht : T.legal) (hm : 2*k < T.m) : (cut T k).legal := by
  refine ⟨ht.1, ht.2.1, ht.2.2.1, ?_⟩
  change 1 ≤ T.m-L k T.n T.m
  have := trim_lt hm T.n
  omega

theorem cut_height (hm : 2*k < T.m) (i : Fin T.n) :
    (cut T k).height i + L k T.n T.m = T.height i := by
  simp only [Tree.height, cut]
  have := trim_lt hm T.n
  omega

theorem cut_order (hm : 2*k < T.m) :
    (cut T k).order + T.n*L k T.n T.m = T.order := by
  simp only [cut, Tree.order]
  have := trim_count hm T.n 0
  omega

theorem cut_subset (hm : 2*k < T.m) {p : Point} (hp : (cut T k).vertex p) :
    T.vertex p := by
  refine ⟨hp.1, ?_⟩
  rcases hp.2 with h | ⟨i, hi', hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨i, hi', Nat.le_trans hd ?_⟩
    exact Nat.le.intro (cut_height hm i)

theorem outside {p : Point} (hp : T.vertex p) (h : ¬ (cut T k).vertex p) :
    ∃ i : Fin T.n, p.1 = T.gate i ∧ (cut T k).height i < p.2 ∧ p.2 ≤ T.height i := by
  rcases hp.2 with he | ⟨i, he, hd⟩
  · exact False.elim (h ⟨hp.1, Or.inl he⟩)
  · exact ⟨i, he.symm, Nat.lt_of_not_ge fun hh ↦ h ⟨hp.1, Or.inr ⟨i, he, hh⟩⟩, hd⟩

variable {s : Nat}

def Pair (T : Tree) (k s : Nat) (i : Fin T.n) (r : Nat) :=
  r = lo s i.val ∨ r = hi k i.val

theorem pair_unique (hf : Fits z k T.n s) {i t : Fin T.n} {r : Nat}
    (hi' : Pair T k s i r) (ht : Pair T k s t r) : i = t := by
  apply Fin.ext
  rcases hi' with h | h <;> rcases ht with g | g
  · exact Fits.lower_inj (h.symm.trans g)
  · have := hf.separate i.isLt t.isLt
    omega
  · have := hf.separate t.isLt i.isLt
    omega
  · exact hf.upper_inj i.isLt t.isLt (h.symm.trans g)

theorem pair_in (hf : Fits z k T.n s) {i : Fin T.n} {r : Nat}
    (hp : Pair T k s i r) : r ∈ interval z k := by
  have := hf.bounds i.isLt
  rw [mem_interval]
  rcases hp with h | h <;> omega

theorem rest_iff (hf : Fits z k T.n (left T k)) {r : Nat} :
    r ∈ rest T z k ↔ r ∈ interval z k ∧ ¬ ∃ i, Pair T k (left T k) i r := by
  rw [rest, hf.rem_iff]
  have hu : Used k T.n (left T k) r ↔ ∃ i, Pair T k (left T k) i r := by
    constructor
    · rintro ⟨i, hi', hp⟩
      exact ⟨⟨i, hi'⟩, hp⟩
    · rintro ⟨i, hp⟩
      exact ⟨i.val, i.isLt, hp⟩
  rw [hu]

theorem tooth_pair (hf : Fits z k T.n (left T k)) (hm : 2*k < T.m) (i : Fin T.n) :
    ∃ f : Nat → Point, (∀ r, Pair T k (left T k) i r → T.vertex (f r)) ∧
      ∀ d, (cut T k).height i < d → d ≤ T.height i →
        ∃ r, Pair T k (left T k) i r ∧ Rake.dist (f r) (T.gate i,d) ≤ r := by
  have h₀ : T.height i = T.m+(T.eps i).toNat-1 := by unfold Tree.height; omega
  have h₁ : (cut T k).height i = T.m-L k T.n T.m+(T.eps i).toNat-1 := by
    have := trim_lt hm T.n
    simp only [cut, Tree.height]
    omega
  have ha := trim_centers (e := (T.eps i).toNat) hf hm i.isLt
  dsimp only at ha
  rw [← h₀, ← h₁] at ha
  obtain ⟨ca, cb, _, hu, _, hv, hc, _⟩ := ha
  let a := lo (left T k) i.val
  let b := hi k i.val
  have hne : b ≠ a := Nat.ne_of_gt (hf.separate i.isLt i.isLt)
  refine ⟨fun r ↦ (T.gate i, if r = a then ca else cb), ?_, ?_⟩
  · intro r _
    refine ⟨T.gate_inside i, Or.inr ⟨i, rfl, ?_⟩⟩
    change (if r = a then ca else cb) ≤ T.height i
    split <;> assumption
  · intro d hd hm'
    rcases hc d hd hm' with h | h
    · refine ⟨a, Or.inl rfl, ?_⟩
      simp only [Rake.dist, gap, ↓reduceIte]
      change ca-d+(d-ca) ≤ lo (j k T.n T.m) i.val
      unfold Radius.dist at h
      omega
    · refine ⟨b, Or.inr rfl, ?_⟩
      simp only [if_neg hne, Rake.dist, gap]
      unfold Radius.dist at h
      change cb-d+(d-cb) ≤ hi k i.val
      omega

/-- Reuse every remaining radius at its actual value and fill the two removed columns.
Uniqueness of the pair index makes the resulting global center map well-defined. -/
theorem lift (hf : Fits z k T.n (left T k)) (hm : 2*k < T.m)
    (hr : PartialCovers (cut T k) (fun r ↦ r ∈ rest T z k)) :
    PartialCovers T (fun r ↦ r ∈ interval z k) := by
  classical
  obtain ⟨w, hw, hc⟩ := hr
  obtain ⟨f, hpair⟩ := Classical.axiomOfChoice (tooth_pair hf hm)
  let g := fun r ↦ if h : ∃ i, Pair T k (left T k) i r then f h.choose r else w r
  have gf (r : Nat) (i : Fin T.n) (hp : Pair T k (left T k) i r) : g r = f i r := by
    have h : ∃ i, Pair T k (left T k) i r := ⟨i, hp⟩
    simp only [g, dif_pos h, pair_unique hf h.choose_spec hp]
  have gw (r : Nat) (hr : r ∈ rest T z k) : g r = w r := by
    simp only [g, dif_neg ((rest_iff hf).mp hr).2]
  refine ⟨g, ?_, ?_⟩
  · intro r h
    by_cases hs : ∃ i, Pair T k (left T k) i r
    · obtain ⟨i, hp⟩ := hs
      rw [gf r i hp]
      exact (hpair i).1 r hp
    · have hr := (rest_iff hf).mpr ⟨h, hs⟩
      rw [gw r hr]
      exact cut_subset hm (hw r hr)
  · intro p hp
    by_cases hx : (cut T k).vertex p
    · obtain ⟨r, h, hd⟩ := hc p hx
      exact ⟨r, ((rest_iff hf).mp h).1, (gw r h).symm ▸ hd⟩
    · obtain ⟨i, hg, hd, hu⟩ := outside hp hx
      obtain ⟨r, h, hs⟩ := (hpair i).2 p.2 hd hu
      refine ⟨r, pair_in hf h, ?_⟩
      rw [gf r i h]
      rw [← hg] at hs
      exact hs

/-- The precise short-tree premise needed only when a hole remains. -/
def ShortRule : Prop :=
  ∀ U : Tree, U.legal → U.m ≤ 2 → ∀ rs : List Nat, rs.Nodup → U.order ≤ cost rs →
    PartialCovers U (fun r ↦ r ∈ rs)

def P (k : Nat) : Prop := ∀ U : Tree, U.legal → U.order ≤ k*k → Covers U k

def Q (k : Nat) : Prop :=
  ∀ U : Tree, U.legal → U.c = 0 → U.order ≤ k*(k-1) →
    PartialCovers U (fun r ↦ r ∈ interval 1 k)

theorem order_lower (T : Tree) : T.n*T.m ≤ T.order := by unfold Tree.order; omega

theorem cut_sub (hm : 2*k < T.m) :
    (cut T k).order = T.order-T.n*L k T.n T.m := by
  have := cut_order hm
  omega

theorem lift_hole (short : ShortRule) (ht : T.legal)
    (hf : Fits z k T.n (left T k)) (hm : 2*k < T.m)
    (hj : left T k < K k T.n) (hN : T.order + z*z ≤ k*k) :
    PartialCovers T (fun r ↦ r ∈ interval z k) := by
  apply lift hf hm
  apply short _ (cut_legal ht hm) _ _ (Fits.nodup_rem ..)
  · rw [cut_sub hm]
    exact trim_budget hf hN
  · change T.m - L k T.n T.m ≤ 2
    have := trim_small hm hj
    omega

theorem lift_initial (hf : Fits z k T.n (left T k)) (hm : 2*k < T.m)
    (hj : left T k = K k T.n)
    (hc : PartialCovers (cut T k) (fun r ↦ r ∈ interval z (K k T.n))) :
    PartialCovers T (fun r ↦ r ∈ interval z k) := by
  apply lift hf hm
  rw [rest, hj, Fits.at_K]
  exact hc

/-- §3.1. Discharge the long-tooth branch of P using only a smaller P or the short rule. -/
theorem long_P (short : ShortRule) (ih : ∀ t, t < k → P t)
    (ht : T.legal) (hm : 2*k < T.m) (hN : T.order ≤ k*k) : Covers T k := by
  obtain ⟨hf, _, hd, _, h⟩ := trim_P ht.2.2.1 hm (order_lower T) hN
  apply (partial_iff_covers T k).mp
  rcases h with ⟨hj, _, _⟩ | ⟨hj, _, hb⟩
  · exact lift_hole short ht hf hm hj hN
  · apply lift_initial hf hm hj
    apply (partial_iff_covers ..).mpr
    apply ih _ hd _ (cut_legal ht hm)
    rw [cut_sub hm]
    exact hb

/-- The common long-tooth branch of Q and the post-loan budget. -/
theorem reduced_Q (short : ShortRule) (ih : ∀ t, t < k → Q t)
    (ht : T.legal) (hc : T.c = 0) (hm : 2*k < T.m)
    (h : ReducedQ k T.n T.m T.order) :
    PartialCovers T (fun r ↦ r ∈ interval 1 k) := by
  obtain ⟨hf, _, hd, _, h⟩ := h
  apply lift hf hm
  rcases h with ⟨_, hs, hb⟩ | ⟨_, he, hb⟩
  · apply short _ (cut_legal ht hm) hs _ (Fits.nodup_rem ..)
    rw [cut_sub hm]
    exact hb
  · unfold rest left
    rw [he]
    apply ih _ hd _ (cut_legal ht hm) hc
    rw [cut_sub hm]
    exact hb

theorem long_Q (short : ShortRule) (ih : ∀ t, t < k → Q t)
    (ht : T.legal) (hc : T.c = 0) (hm : 2*k+2 < T.m) (hN : T.order ≤ k*(k-1)) :
    PartialCovers T (fun r ↦ r ∈ interval 1 k) :=
  reduced_Q short ih ht hc (by omega) (trim_Q ht.2.2.1 hm (order_lower T) hN)

/-- §7.3 when v ≥ 3. Here T is the actual suffix and k is the remaining budget h. -/
theorem after_loan_many {v E : Nat} (short : ShortRule) (ih : ∀ t, t < k → Q t)
    (ht : T.legal) (hc : T.c = 0) (hv : 3 ≤ v) (he : v/2 ≤ E)
    (hm : T.m = 2*k+v) (hN : T.order+E ≤ k*k) :
    PartialCovers T (fun r ↦ r ∈ interval 1 k) := by
  apply reduced_Q short ih ht hc (by omega)
  have hmin := order_lower T
  rw [hm] at hmin ⊢
  exact (borrow_many ht.2.2.1 hv he hmin hN).2

/-! Whole-tooth pairs in the no-gap case. -/

theorem no_gap (ht : T.legal) (hc : T.c = 0) {p : Point} (hp : T.vertex p) :
    ∃ i, p.1 = T.gate i ∧ p.2 ≤ T.height i := by
  rcases hp.2 with h | ⟨i, h, hd⟩
  · have ha : T.a = 0 := by have := ht.1; have := ht.2.1; omega
    have hb : T.b = 0 := by have := ht.2.1; omega
    have hx : p.1 < T.n := by simpa [Tree.spine, ha, hb, hc] using hp.1
    exact ⟨⟨p.1, hx⟩, by simp [Tree.gate, ha, hc], by omega⟩
  · exact ⟨i, h.symm, hd⟩

theorem full_pair (hf : Fits z k T.n s) (i : Fin T.n)
    (hsize : T.height i + 1 ≤ cap (lo s i.val) + cap (hi k i.val)) :
    ∃ f : Nat → Point, (∀ r, Pair T k s i r → T.vertex (f r)) ∧
      ∀ d, d ≤ T.height i → ∃ r, Pair T k s i r ∧ Rake.dist (f r) (T.gate i,d) ≤ r := by
  let a := lo s i.val
  let b := hi k i.val
  let H := T.height i
  have hne : b ≠ a := Nat.ne_of_gt (hf.separate i.isLt i.isLt)
  change H+1 ≤ 2*a+1+(2*b+1) at hsize
  refine ⟨fun r ↦ (T.gate i, if r = a then min a H else H-b), ?_, ?_⟩
  · intro r _
    refine ⟨T.gate_inside i, Or.inr ⟨i, rfl, ?_⟩⟩
    change (if r = a then min a H else H-b) ≤ H
    split <;> omega
  · intro d hd
    change d ≤ H at hd
    by_cases h : d ≤ 2*a
    · refine ⟨a, Or.inl rfl, ?_⟩
      simp only [Rake.dist, gap, ↓reduceIte]
      omega
    · refine ⟨b, Or.inr rfl, ?_⟩
      simp only [Rake.dist, gap, if_neg hne, ↓reduceIte]
      omega

theorem whole (ht : T.legal) (hc : T.c = 0) (hf : Fits z k T.n s)
    (hsize : ∀ i, T.height i + 1 ≤ cap (lo s i.val) + cap (hi k i.val)) :
    PartialCovers T (fun r ↦ r ∈ interval z k) := by
  classical
  obtain ⟨f, hpair⟩ := Classical.axiomOfChoice (fun i ↦ full_pair hf i (hsize i))
  let g := fun r ↦ if h : ∃ i, Pair T k s i r then f h.choose r else (0,0)
  have gf (r : Nat) (i : Fin T.n) (hp : Pair T k s i r) : g r = f i r := by
    have h : ∃ i, Pair T k s i r := ⟨i, hp⟩
    simp only [g, dif_pos h, pair_unique hf h.choose_spec hp]
  refine ⟨g, ?_, ?_⟩
  · intro r _
    by_cases h : ∃ i, Pair T k s i r
    · obtain ⟨i, hp⟩ := h
      rw [gf r i hp]
      exact (hpair i).1 r hp
    · simp only [g, dif_neg h]
      exact T.nonempty ht
  · intro p hp
    obtain ⟨i, hg, hd⟩ := no_gap ht hc hp
    obtain ⟨r, h, hs⟩ := (hpair i).2 p.2 hd
    refine ⟨r, pair_in hf h, ?_⟩
    rw [gf r i h]
    rw [← hg] at hs
    exact hs

theorem eps_le (T : Tree) (i : Fin T.n) :
    (T.eps i).toNat ≤ (List.ofFn fun j ↦ (T.eps j).toNat).sum := by
  have aux : ∀ l : List Nat, ∀ x ∈ l, x ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro x hx
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | h
      · omega
      · have := ih _ h
        omega
  exact aux _ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem after_loan_two {E : Nat} (ht : T.legal) (hc : T.c = 0)
    (he : 1 ≤ E) (hm : T.m = 2*k+2) (hN : T.order+E ≤ k*k) :
    PartialCovers T (fun r ↦ r ∈ interval 1 k) := by
  have hsum : T.n*(2*k+2)+(List.ofFn fun j ↦ (T.eps j).toNat).sum+E ≤ k*k := by
    unfold Tree.order at hN
    rw [hm] at hN
    omega
  obtain ⟨_, hf, h⟩ := borrow_two ht.2.2.1 he hsum
  apply whole ht hc hf
  intro i
  rw [hf.pair_cap i.isLt, Tree.height, hm]
  have hbit := Bool.toNat_le (T.eps i)
  have hs := eps_le T i
  rcases h with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega

theorem near_Q (ht : T.legal) (hc : T.c = 0) (hk : 2 ≤ k)
    (hm : 2*k-1 ≤ T.m) (hu : T.m ≤ 2*k+2) (hN : T.order ≤ k*(k-1)) :
    PartialCovers T (fun r ↦ r ∈ interval 1 k) := by
  obtain ⟨hf, hmax⟩ := q_pairs hk hm hu (Nat.le_trans (order_lower T) hN)
  apply whole ht hc hf
  intro i
  rw [hf.pair_cap i.isLt, Tree.height]
  have := Bool.toNat_le (T.eps i)
  have := hf.room
  unfold K at *
  omega

theorem order_pos (ht : T.legal) : 0 < T.order :=
  Nat.lt_of_lt_of_le (Nat.mul_pos ht.2.2.1 ht.2.2.2) (order_lower T)

theorem short_Q (short : ShortRule) (ht : T.legal) (hm : T.m ≤ 2)
    (hN : T.order ≤ k*(k-1)) : PartialCovers T (fun r ↦ r ∈ interval 1 k) := by
  have hk : 1 ≤ k := by
    have hp := order_pos ht
    by_cases h : k ≤ 1
    · have := q_base h hN
      omega
    · omega
  exact short _ ht hm _ List.nodup_range' (q_capacity hk hN)

/-- Remaining no-gap cases after dispatching the short, paired and long regimes. -/
def LowerQRule : Prop :=
  ∀ k, (∀ t, t < k → Q t) → ∀ T : Tree, T.legal → T.c = 0 → T.order ≤ k*(k-1) →
    3 ≤ T.m → T.m ≤ 2*k-2 → PartialCovers T (fun r ↦ r ∈ interval 1 k)

/-- No assumption about P is needed for Q. -/
theorem all_Q (short : ShortRule) (lower : LowerQRule) (k : Nat) : Q k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro T ht hc hN
    have hk : 2 ≤ k := by
      have hp := order_pos ht
      by_cases h : k ≤ 1
      · have := q_base h hN
        omega
      · omega
    by_cases hs : T.m ≤ 2
    · exact short_Q short ht hs hN
    by_cases hl : 2*k+2 < T.m
    · exact long_Q short ih ht hc hl hN
    by_cases hn : 2*k-1 ≤ T.m
    · exact near_Q ht hc hk hn (by omega) hN
    exact lower k ih T ht hc hN (by omega) (by omega)

/-- All nonempty suffixes after lending radius zero. -/
theorem after_loan {v E : Nat} (short : ShortRule) (ih : ∀ t, t < k → Q t)
    (ht : T.legal) (hc : T.c = 0) (hv : 2 ≤ v) (he : v/2 ≤ E)
    (hm : T.m = 2*k+v) (hN : T.order+E ≤ k*k) :
    PartialCovers T (fun r ↦ r ∈ interval 1 k) := by
  by_cases h : v = 2
  · exact after_loan_two ht hc (by omega) (by omega) hN
  · exact after_loan_many short ih ht hc (by omega) he hm hN

theorem short_P (short : ShortRule) (ht : T.legal) (hm : T.m ≤ 2)
    (hN : T.order ≤ k*k) : Covers T k := by
  apply (partial_iff_covers ..).mp
  apply short _ ht hm _ List.nodup_range'
  change T.order ≤ cost (interval 0 k)
  have := cost_interval (show 0 ≤ k by omega)
  omega

/-- This is a hypothesis about the remaining cases, not a proof of them. -/
def MiddlePRule : Prop :=
  ∀ k, (∀ t, t < k → P t) → ∀ T : Tree, T.legal → T.order ≤ k*k →
    3 ≤ T.m → T.m ≤ 2*k → Covers T k

theorem all_P (short : ShortRule) (middle : MiddlePRule) (k : Nat) : P k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro T ht hN
    by_cases hs : T.m ≤ 2
    · exact short_P short ht hs hN
    by_cases hl : 2*k < T.m
    · exact long_P short ih ht hl hN
    exact middle k ih T ht hN (by omega) (by omega)

/-- Conditional reduction of the model target. Both premises are explicit. -/
theorem target_of_rules (short : ShortRule) (middle : MiddlePRule) : Target := by
  intro T ht _
  exact all_P short middle _ T ht ((budget_spec (order_pos ht) _).mp (Nat.le_refl _))

end Trim
end Rake

/- Trust audit for every exported theorem. -/
#print axioms Rake.partial_iff_covers
#print axioms Rake.Trim.cut_legal
#print axioms Rake.Trim.cut_height
#print axioms Rake.Trim.cut_order
#print axioms Rake.Trim.cut_subset
#print axioms Rake.Trim.outside
#print axioms Rake.Trim.pair_unique
#print axioms Rake.Trim.pair_in
#print axioms Rake.Trim.rest_iff
#print axioms Rake.Trim.tooth_pair
#print axioms Rake.Trim.lift
#print axioms Rake.Trim.order_lower
#print axioms Rake.Trim.cut_sub
#print axioms Rake.Trim.lift_hole
#print axioms Rake.Trim.lift_initial
#print axioms Rake.Trim.long_P
#print axioms Rake.Trim.reduced_Q
#print axioms Rake.Trim.long_Q
#print axioms Rake.Trim.after_loan_many
#print axioms Rake.Trim.no_gap
#print axioms Rake.Trim.full_pair
#print axioms Rake.Trim.whole
#print axioms Rake.Trim.eps_le
#print axioms Rake.Trim.after_loan_two
#print axioms Rake.Trim.near_Q
#print axioms Rake.Trim.order_pos
#print axioms Rake.Trim.short_Q
#print axioms Rake.Trim.all_Q
#print axioms Rake.Trim.after_loan
#print axioms Rake.Trim.short_P
#print axioms Rake.Trim.all_P
#print axioms Rake.Trim.target_of_rules
