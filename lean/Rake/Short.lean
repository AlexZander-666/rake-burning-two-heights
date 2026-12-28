import Rake.Prefix
import Rake.Bridge
import Rake.Normalize

namespace Rake.Strip
variable {l rs ss : List Nat}

theorem plan_perm (e : rs.Perm ss) (h : Plan l ss) : Plan l rs := by
  rcases h with ⟨z, hz, hc⟩
  refine ⟨z, fun r hr ↦ hz r (e.mem_iff.mp hr), fun p hp ↦ ?_⟩
  obtain ⟨r, hr, hd⟩ := hc _ hp
  exact ⟨r, e.mem_iff.mpr hr, hd⟩

theorem normal_case (hne : l ≠ []) (hs : Small l) (hn : Norm l)
    (hd : rs.Nodup) (hm : mass l ≤ Radius.cost rs) (ih : Step rs.length) : Plan l rs := by
  have try_ball (r : Nat) (tail : List Nat) (e : rs.Perm (r::tail)) (hf : ¬Fail l r) :
      Plan l rs := by
    have ec : Radius.cost rs = Radius.cost (r::tail) := (e.map Radius.cap).sum_nat
    apply plan_perm e
    apply good hne hs hn hf (e.nodup_iff.mp hd) (ec ▸ hm)
    rwa [e.length_eq] at ih
  match rs with
  | [] =>
    have := List.length_pos_iff.mpr hne
    change l.length + l.sum ≤ 0 at hm
    omega
  | r::tail =>
    by_cases f : Fail l r
    · cases tail with
      | nil =>
        obtain ⟨i, hi, ha, _⟩ := f
        have := count_all hi
        simp [mass, Radius.cost, Radius.cap] at hm
        omega
      | cons s tail =>
        have swap := List.Perm.swap s r tail
        by_cases g : Fail l s
        · have ne : r ≠ s := by
            intro e
            exact (List.nodup_cons.mp hd).1 (by simp [e])
          cases tail with
          | nil =>
            simp [Radius.cost, Radius.cap] at hm
            rcases Nat.lt_or_gt_of_ne ne with h | h
            · exact double_cover hs hn f g h (by omega)
            · exact plan_perm swap (double_cover hs hn g f h (by omega))
          | cons t tail =>
            have rt : r ≠ t := by
              intro e
              exact (List.nodup_cons.mp hd).1 (by simp [e])
            have st : s ≠ t := by
              intro e
              exact (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1 (by simp [e])
            exact try_ball t (r::s::tail)
              (((List.Perm.swap t s tail).cons r).trans (List.Perm.swap t r (s::tail)))
              (fun bad ↦ three_bad hs hn f g bad ne rt st)
        · exact try_ball s _ swap g
    · exact try_ball r _ (List.Perm.refl _) f

theorem all_strips : Universal := by
  have aux (k : Nat) : Step k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro l rs hlt hne hs hd hm
      obtain ⟨t, ht, hs', hn, he, back⟩ := normalize l hne hs
      exact back rs (normal_case ht hs' hn hd (he.symm ▸ hm) (ih rs.length hlt))
  intro l rs
  exact aux (rs.length+1) l rs (by omega)

theorem height_two : Trim.ShortRule := toShort all_strips

#print axioms all_strips
#print axioms height_two
end Rake.Strip
