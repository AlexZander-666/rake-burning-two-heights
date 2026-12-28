import Rake.Model
import Rake.Radius

/-! Coordinates of a path with one pendant path per column; values exclude the spine. -/
namespace Rake.Strip

def V (l : List Nat) (p : Point) : Prop :=
  ∃ hi : p.1 < l.length, p.2 ≤ l[p.1]'hi

def Small (l : List Nat) : Prop := ∀ i (hi : i < l.length), l[i] ≤ 2

def Norm (l : List Nat) : Prop := ∀ i (hi : i < l.length), l[i] ≤ i

def mass (l : List Nat) := l.length + l.sum

def Plan (l rs : List Nat) : Prop :=
  ∃ z : Nat → Point, (∀ r ∈ rs, V l (z r)) ∧
    ∀ p, V l p → ∃ r ∈ rs, dist (z r) p ≤ r

def Universal : Prop :=
  ∀ l rs : List Nat, l ≠ [] → Small l → rs.Nodup → mass l ≤ Radius.cost rs → Plan l rs

end Rake.Strip
