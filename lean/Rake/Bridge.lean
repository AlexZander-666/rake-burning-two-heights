import Rake.Strip
import Rake.Trim

/-! Flatten a rake onto its spine, retaining all columns, including the two tails. -/
namespace Rake.Strip

variable {n m : Nat}

def total {n : Nat} (f : Fin n → Nat) := (List.ofFn f).sum

theorem total_succ (f : Fin (n+1) → Nat) :
    total f = f 0 + total (fun i : Fin n ↦ f i.succ) := by
  unfold total
  rw [List.ofFn_succ, List.sum_cons]

theorem total_const (n a : Nat) : total (fun _ : Fin n ↦ a) = n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total_succ, ih, Nat.succ_mul, Nat.add_comm]

theorem total_zero (f : Fin n → Nat) (h : ∀ i, f i = 0) : total f = 0 := by
  rw [funext h, total_const, Nat.mul_zero]

theorem total_add (f g : Fin n → Nat) :
    total (fun i ↦ f i + g i) = total f + total g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total_succ, total_succ f, total_succ g, ih (fun i ↦ f i.succ) (fun i ↦ g i.succ)]
    omega

theorem total_comm (f : Fin n → Fin m → Nat) :
    total (fun i ↦ total (f i)) = total (fun j ↦ total (fun i ↦ f i j)) := by
  induction n with
  | zero =>
    simp only [total, List.ofFn_zero, List.sum_nil]
    exact (total_zero _ (fun _ ↦ rfl)).symm
  | succ n ih =>
    rw [total_succ, ih (fun i ↦ f i.succ)]
    simp only [total_succ (n := n)]
    rw [total_add (f 0) (fun j ↦ total (fun i : Fin n ↦ f i.succ j))]

theorem total_single (f : Fin n → Nat) (i : Fin n) (h : ∀ j, j ≠ i → f j = 0) :
    total f = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [total_succ]
    cases i using Fin.cases with
    | zero =>
      rw [total_zero _ (fun j ↦ h j.succ (Fin.succ_ne_zero j)), Nat.add_zero]
    | succ i =>
      rw [h 0 (Fin.succ_ne_zero i).symm, Nat.zero_add]
      exact ih (fun j ↦ f j.succ) i (fun j hj ↦ h _ (mt Fin.succ_inj.mp hj))

def column (T : Tree) (x : Nat) :=
  total (fun i : Fin T.n ↦ if x = T.gate i then T.height i else 0)

def flatten (T : Tree) := List.ofFn (fun x : Fin T.spine ↦ column T x.val)

theorem column_gate (T : Tree) (i : Fin T.n) : column T (T.gate i) = T.height i := by
  unfold column
  rw [total_single _ i]
  · simp
  · intro j hj
    exact if_neg (fun h ↦ hj (T.gate_unique h).symm)

theorem column_plain (T : Tree) {x : Nat} (h : ¬ ∃ i, T.gate i = x) :
    column T x = 0 := by
  exact total_zero _ (fun i ↦ if_neg fun he ↦ h ⟨i, he.symm⟩)

theorem flatten_sum (T : Tree) :
    (flatten T).sum = T.n*(T.m-1) + (List.ofFn fun i ↦ (T.eps i).toNat).sum := by
  change total (fun x : Fin T.spine ↦ total (fun i : Fin T.n ↦
    if x.val = T.gate i then T.height i else 0)) = _
  have he (i : Fin T.n) : total (fun x : Fin T.spine ↦
      if x.val = T.gate i then T.height i else 0) = T.height i := by
    rw [total_single _ ⟨T.gate i, T.gate_inside i⟩]
    · simp
    · intro j hj
      exact if_neg (fun h ↦ hj (Fin.ext h))
  rw [total_comm (fun x : Fin T.spine ↦ fun i : Fin T.n ↦
      if x.val = T.gate i then T.height i else 0), funext he]
  unfold Tree.height
  rw [total_add (fun _ : Fin T.n ↦ T.m-1) (fun i ↦ (T.eps i).toNat), total_const]
  rfl

theorem flatten_length (T : Tree) : (flatten T).length = T.spine := List.length_ofFn

theorem flatten_nonempty {T : Tree} (ht : T.legal) : flatten T ≠ [] := by
  have hx : 0 < T.spine := (T.nonempty ht).1
  intro h
  have hlen := flatten_length T
  rw [h, List.length_nil] at hlen
  omega

theorem flatten_mass {T : Tree} (ht : T.legal) : mass (flatten T) = T.order := by
  rw [mass, flatten_length, flatten_sum]
  have he : T.n*(T.m-1) + T.n = T.n*T.m := by
    have := ht.2.2.2
    rw [← Nat.mul_succ, show (T.m-1).succ = T.m by omega]
  unfold Tree.spine Tree.order
  omega

theorem flatten_get {T : Tree} {x : Nat} (hx : x < (flatten T).length) :
    (flatten T)[x] = column T x := by
  unfold flatten at *
  rw [List.getElem_ofFn]

theorem flatten_vertex (T : Tree) (p : Point) : V (flatten T) p ↔ T.vertex p := by
  have he : V (flatten T) p ↔ p.1 < T.spine ∧ p.2 ≤ column T p.1 := by
    constructor
    · rintro ⟨hx, hd⟩
      rw [flatten_get] at hd
      exact ⟨by rwa [flatten_length] at hx, hd⟩
    · rintro ⟨hx, hd⟩
      refine ⟨by rwa [flatten_length], ?_⟩
      rw [flatten_get]
      exact hd
  rw [he]
  constructor
  · rintro ⟨hx, hd⟩
    refine ⟨hx, ?_⟩
    by_cases hg : ∃ i, T.gate i = p.1
    · obtain ⟨i, hi⟩ := hg
      rw [← hi, column_gate] at hd
      exact Or.inr ⟨i, hi, hd⟩
    · rw [column_plain T hg] at hd
      exact Or.inl (Nat.eq_zero_of_le_zero hd)
  · rintro ⟨hx, hd | ⟨i, hi, hd⟩⟩
    · exact ⟨hx, by omega⟩
    · exact ⟨hx, by rwa [← hi, column_gate]⟩

theorem flatten_small_iff (T : Tree) :
    Small (flatten T) ↔ ∀ i, T.height i ≤ 2 := by
  constructor
  · intro h i
    have hi := h (T.gate i) (by rw [flatten_length]; exact T.gate_inside i)
    rw [flatten_get] at hi
    change column T (T.gate i) ≤ 2 at hi
    rwa [column_gate] at hi
  · intro h x hx
    rw [flatten_get]
    change column T x ≤ 2
    by_cases hg : ∃ i, T.gate i = x
    · obtain ⟨i, rfl⟩ := hg
      rw [column_gate]
      exact h i
    · rw [column_plain T hg]
      omega

theorem flatten_small {T : Tree} (hm : T.m ≤ 2) : Small (flatten T) := by
  apply (flatten_small_iff T).mpr
  intro i
  have := Bool.toNat_le (T.eps i)
  unfold Tree.height
  omega

theorem flatten_plan (T : Tree) (rs : List Nat) :
    Plan (flatten T) rs ↔ PartialCovers T (fun r ↦ r ∈ rs) := by
  simp only [Plan, PartialCovers, flatten_vertex]

/-- Exact bridge from the strip theorem to every short rake, with arbitrary spare radii. -/
theorem toShort (univ : Universal) : Trim.ShortRule := by
  intro T ht hm rs hrs hN
  apply (flatten_plan T rs).mp
  apply univ _ _ (flatten_nonempty ht) (flatten_small hm) hrs
  rwa [flatten_mass ht]

end Rake.Strip

/- Trust audit for every exported theorem. -/
#print axioms Rake.Strip.total_succ
#print axioms Rake.Strip.total_const
#print axioms Rake.Strip.total_zero
#print axioms Rake.Strip.total_add
#print axioms Rake.Strip.total_comm
#print axioms Rake.Strip.total_single
#print axioms Rake.Strip.column_gate
#print axioms Rake.Strip.column_plain
#print axioms Rake.Strip.flatten_sum
#print axioms Rake.Strip.flatten_length
#print axioms Rake.Strip.flatten_nonempty
#print axioms Rake.Strip.flatten_mass
#print axioms Rake.Strip.flatten_get
#print axioms Rake.Strip.flatten_vertex
#print axioms Rake.Strip.flatten_small_iff
#print axioms Rake.Strip.flatten_small
#print axioms Rake.Strip.flatten_plan
#print axioms Rake.Strip.toShort
