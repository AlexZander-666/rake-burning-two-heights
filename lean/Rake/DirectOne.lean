import Rake.Zig
import Rake.Embed

/-! The one-ball-per-gate regime. -/
namespace Rake.Direct
open Slide
variable {T : Tree} {p : Nat}

structure Setup (T : Tree) (p : Nat) : Prop where
  ht : T.legal
  ho : T.order ≤ (p+T.n)*(p+T.n)
  hp : T.n ≤ p
  hm : T.m < 2*p
  ha : 2*(p+T.n) ≤ T.a + (T.m+1)
  hb : 2*(p+T.n) ≤ T.b + (T.m+1)

def h (T : Tree) (i : Nat) := if hi : i < T.n then T.height ⟨i,hi⟩ else 0
def g (T : Tree) (i : Nat) := T.a + i*(T.c+1)
def R (T : Tree) (i : Nat) := 2*zig T.n i+1
def gain (T : Tree) (i : Nat) := min (h T i) (R T i)
def sig (T : Tree) (i : Nat) := if i%2=0 then 0 else T.m - h T i
def B (T : Tree) (p : Nat) := 2*p-(T.m+1)
def L (T : Tree) (p i : Nat) := 2*p-(h T i+1) + gain T i
def start (T : Tree) (p i : Nat) := g T i - (L T p i - sig T i)
def wid (T : Tree) (p i : Nat) := L T p i + R T i + 1

namespace Setup
variable (d : Setup T p)
include d

theorem hbnd {i : Nat} (hi : i < T.n) : T.m-1 ≤ h T i ∧ h T i ≤ T.m := by
  have := d.ht.2.2.2
  have := Bool.toNat_le (T.eps ⟨i,hi⟩)
  simp only [h, dif_pos hi, Tree.height]
  omega

theorem room {i : Nat} (hi : i < T.n) :
    sig T i + B T p ≤ 2*p - (h T i + 1) ∧
    L T p i ≤ g T i ∧ R T i + sig T i ≤ T.b := by
  have := d.hbnd hi
  have := d.ht.2.2.2
  have := d.hm
  have := d.ha
  have := d.hb
  have := zig_lt hi
  unfold sig B L g gain R
  split <;> omega

omit d in
theorem below {i : Nat} (hi : i < T.n) : g T i + T.b < T.spine := by
  have := Nat.mul_le_mul_right T.c (show i ≤ T.n-1 by omega)
  unfold g Tree.spine
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem inside (i : Nat) (hi : i < T.n) : start T p i + wid T p i ≤ T.spine := by
  have := d.room hi
  have := below (T:=T) hi
  unfold start wid
  omega

theorem sep (i : Nat) (hi : i+1 < T.n) :
    start T p i + wid T p i ≤ start T p (i+1) := by
  have := d.ha
  have := d.ht.1
  have := d.ht.2.1
  have := d.ht.2.2.2
  have := d.hm
  have := d.hbnd (show i < T.n by omega)
  have := d.hbnd hi
  have hd := d.room (show i < T.n by omega)
  have step : g T (i+1) = g T i + (T.c + 1) := by unfold g; rw [Nat.succ_mul, Nat.add_assoc]
  have overlap : R T i + sig T i + L T p (i+1) ≤ T.c + sig T (i+1) := by
    unfold sig L gain R zig
    split <;> split <;> omega
  unfold wid start
  omega

def layout : Layout := ⟨T.n,T.spine,start T p,wid T p,d.inside,d.sep⟩

theorem count : T.spine + acc (gain T) T.n ≤ acc (wid T p) T.n + p*p := by
  have e : acc (wid T p) T.n + acc (h T) T.n =
      acc (fun i ↦ Radius.cap (p+zig T.n i)) T.n + acc (gain T) T.n := by
    rw [← acc_add, ← acc_add]
    apply acc_eq
    intro i hi
    have := d.hbnd hi
    have := d.hm
    unfold wid L R Radius.cap
    omega
  have eh : T.spine + acc (h T) T.n = T.order := by
    have hh : acc (h T) T.n = Strip.total T.height := by
      rw [acc_total]
      exact congrArg Strip.total (funext fun i ↦ by simp [h])
    rw [hh]
    have e' := Strip.flatten_mass d.ht
    rw [Strip.mass, Strip.flatten_length, Strip.flatten_sum] at e'
    have e'' : Strip.total T.height =
        T.n*(T.m-1)+(List.ofFn fun i ↦ (T.eps i).toNat).sum := by
      unfold Tree.height
      rw [Strip.total_add (fun _ ↦ T.m-1) (fun i ↦ (T.eps i).toNat), Strip.total_const]
      rfl
    rw [e'']
    exact e'
  have := d.ho
  have := gate_cost p T.n
  omega

theorem fill : d.layout.Fill p (B T p) := by
  by_cases hm : T.m < 2*T.n
  · apply Layout.slide
    have e : acc (fun i ↦ min (T.m-1) (2*zig T.n i+1)) T.n ≤ acc (gain T) T.n := by
      apply acc_mono; intro i hi; unfold gain R; have := d.hbnd hi; omega
    have := payment hm d.hp
    have := d.count
    change T.spine ≤ acc (wid T p) T.n + acc (Layout.pay (2*p-(T.m+1))) p
    omega
  apply Layout.forest_fill
  have eq : acc (gain T) T.n = T.n*T.n := by
    rw [← cap_sum, ← sum_zig T.n Radius.cap]
    apply acc_eq
    intro i hi
    have := d.hbnd hi
    have := zig_lt hi
    unfold gain R Radius.cap
    omega
  have e := d.count
  rw [eq] at e
  exact e

theorem place (i : Fin T.n) {s : Nat} (hs : s ≤ B T p) :
    ∃ z, T.vertex z ∧ ∀ q : Point,
      ((start T p i + s ≤ q.1 ∧ q.1 < start T p i + s + wid T p i ∧ q.2 = 0) ∨
        (q.1 = T.gate i ∧ q.2 ≤ T.height i)) → dist z q ≤ p+zig T.n i := by
  let t := sig T i + s
  let l := L T p i - t
  let w := R T i + t
  have room' := d.room i.isLt
  have mid := d.hm
  have bound := d.hbnd i.isLt
  have hei : h T i = T.height i := by simp [h]
  have base : g T i = T.gate i := rfl
  have left : l ≤ T.gate i := by unfold l; omega
  have lo : T.gate i - l = start T p i + s := by unfold start l L t; unfold L at *; omega
  have up : T.gate i+w+1 = start T p i + s + wid T p i := by
    unfold start wid w t; unfold L at *; omega
  have right : T.gate i + w < T.spine := by
    have step := d.inside i i.isLt
    have next : i.val+1 < T.n → start T p (i.val+1) + B T p ≤ T.spine := by
      intro hn
      have := d.inside _ hn
      have := d.room hn
      unfold wid L at *
      omega
    by_cases hh : i.val+1 < T.n
    · have := next hh; have := d.sep _ hh; omega
    have := d.hb
    have := zig_lt i.isLt
    have := below (T:=T) i.isLt
    have s1 : sig T i ≤ 1 := by unfold sig; split <;> omega
    unfold w t R
    unfold B at hs
    omega
  have hg : Pair.Gate (T.height i) l w (p+zig T.n i) := by
    unfold w l t
    unfold L gain R at *
    apply Pair.gate <;> omega
  obtain ⟨z, hz, hc⟩ := Pair.Embed.one_gate T i left right hg
  refine ⟨z,hz,fun q hq ↦ hc q ?_⟩
  rcases hq with ⟨h1,h2,h3⟩ | e
  · exact Or.inl ⟨by omega,by omega,h3⟩
  · exact Or.inr (Or.inl e)

theorem cover : Covers T (p+T.n) := by
  classical
  obtain ⟨s,y,hs,hc⟩ := d.fill
  have exist (i : Fin T.n) := d.place i (hs i i.isLt)
  let z (i : Fin T.n) := Classical.choose (exist i)
  have hz (i : Fin T.n) := Classical.choose_spec (exist i)
  let idx := fun r ↦ ∃ i : Fin T.n, r = p+zig T.n i
  let f := fun r ↦ if h : idx r then z h.choose else (min (y r) (T.spine-1),0)
  have eq (i : Fin T.n) : f (p+zig T.n i) = z i := by
    have e : idx (p+zig T.n i) := ⟨i,rfl⟩
    unfold f
    rw [dif_pos e]
    exact congrArg z (Fin.ext (zig_inj e.choose.isLt i.isLt (Nat.add_left_cancel e.choose_spec.symm)))
  have valid (r : Nat) : T.vertex (f r) := by
    unfold f
    split
    · exact (hz _).1
    have hpos : 0 < T.spine := (T.nonempty d.ht).1
    exact ⟨by dsimp; omega,Or.inl rfl⟩
  refine ⟨fun r ↦ f r.val,fun r ↦ valid _,?_⟩
  intro q hq
  have useGate (i : Fin T.n) (h : dist (z i) q ≤ p+zig T.n i) :
      ∃ r : Fin (p+T.n), dist (f r.val) q ≤ r.val := by
    refine ⟨⟨p+zig T.n i, Nat.add_lt_add_left (zig_lt i.isLt) _⟩, ?_⟩
    simpa only [eq] using h
  rcases hq.2 with flat | ⟨i,he,hb⟩
  · rcases hc q.1 hq.1 with ⟨j,_,hj,h1,h2⟩ | ⟨r,hr,hd⟩
    · exact useGate ⟨j,hj⟩ ((hz ⟨j,hj⟩).2 _ (Or.inl ⟨h1,h2,flat⟩))
    · have ne : ¬idx r := by
        rintro ⟨i,h⟩
        omega
      refine ⟨⟨r,by omega⟩, ?_⟩
      have := hq.1
      simp only [f,dif_neg ne,dist,flat,gap]
      unfold gap at hd
      split <;> omega
  · exact useGate i ((hz i).2 _ (Or.inr ⟨he.symm,hb⟩))

end Setup
end Rake.Direct
