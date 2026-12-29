import SFDsG7

/-!
# [R] Theorem 1 at the profile level
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace DsD

theorem mono_v1 {P M j : ℤ} {d x c : ℤ} (h : j + d ≤ x) :
    min (P - 1) (j + max (min (M - 1 - j) d) (d - c)) ≤ min (P - 1) (max (min (M - 1) x) (x - c)) := by
  simp only [min_def, max_def]; split_ifs <;> omega

theorem mono_v2 {P M k A B B' C : ℤ} (h : B ≤ B') :
    min (P - 1) (M + k + max A (min B C)) ≤ min (P - 1) (M + k + max A (min B' C)) := by
  simp only [min_def, max_def]; split_ifs <;> omega

theorem getD_append_left' {l l' : List ℤ} {j : ℕ} (hj : j < l.length) :
    (l ++ l').getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem getD_append_right' {l l' : List ℤ} (j : ℕ) : (l ++ l').getD (l.length + j) 0 = l'.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

namespace ProfOK

variable {h s l ρ e : ℕ} {ord : List (List ℕ)} {nb cnt : ℕ → ℕ} {first second : List ℕ}

theorem first_take (H : ProfOK h s l ρ e ord nb cnt first second) {i : ℕ} (hi : i ≤ first.length) :
    (first.take i).sum = ∑ i' ∈ range i, cnt i' := by
  rw [take_sum]
  refine sum_congr rfl fun i' hi' => ?_
  have := mem_range.1 hi'
  rw [← H.hfs i' (by have := H.hlen; omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i' < first.length by omega)]

/-- A first-part centre row. -/
theorem firstCentre (H : ProfOK h s l ρ e ord nb cnt first second) {r : ℕ}
    (hr : r < (∑ p ∈ range (h + s), nb p) + first.sum) (hrN : r < rsO ord (h + s))
    (hc : 1 ≤ lkO ord (h + s) r) :
    ∃ i < first.length, ∃ t < cnt i, r = rsO ord (h + i) + nb (h + i) + t ∧ ppO ord (h + s) r = h + i := by
  obtain ⟨hp, t, ht, hrt⟩ := row_blk hrN
  set p := ppO ord (h + s) r with hpdef
  have hz := H.hzero p hp t ht
  have hlk : lkO ord (h + s) r = (ord.getD p []).getD t 0 := by
    rw [hrt]; exact lkO_blk hp ht
  have htn : nb p ≤ t := by
    by_contra h'; push Not at h'; have := hz.2 h'; omega
  have hph : h ≤ p := by
    by_contra h'; push Not at h'
    have := H.hprof p hp; rw [if_pos h'] at this; omega
  have hl := H.hlen
  clear_value p
  obtain ⟨i, rfl⟩ : ∃ i, p = h + i := ⟨p - h, by omega⟩
  have hi : i < s := by omega
  have hia : i < first.length := by
    by_contra h'; push Not at h'
    rcases Nat.lt_or_ge first.length s with ha | ha
    · have e1 := H.hTM ha
      have e2 := rsO_mono ord (show h + first.length ≤ h + i by omega)
      rcases Nat.eq_or_lt_of_le h' with h'' | h''
      · rw [← h''] at hrt htn; omega
      · have e3 := rsO_succ ord (h + first.length)
        have e4 := rsO_mono ord (show h + first.length + 1 ≤ h + i by omega)
        have e5 := H.nb_le (p := h + first.length) (by omega)
        omega
    · omega
  have e6 := H.lenO_h hi
  exact ⟨i, hia, t - nb (h + i), by omega, by omega, rfl⟩

theorem nb_split (H : ProfOK h s l ρ e ord nb cnt first second) {i : ℕ} (hi : i < s) :
    ∑ p ∈ range (h + s), nb p = ∑ p ∈ range (h + i + 1), nb p + ∑ i' ∈ Ioo i s, nb (h + i') := by
  rw [show h + s = (h + i + 1) + (s - i - 1) by omega, sum_range_add]
  congr 1
  rw [show Ioo i s = Ico (i + 1) s by ext; simp, sum_Ico_eq_sum_range]
  exact sum_congr rfl fun t _ => congrArg nb (by omega)

end ProfOK

theorem okL_trydesc {e : ℕ} {u : ℤ} {v : List ℤ}
    (h : Scr.okL ((List.replicate e ((Scr.sortZ v).headD 0) ++ Scr.sortZ v).map (· - u)) = true) :
    Scr.ListOK ((List.replicate e ((Scr.sortZ v).headD 0) ++ Scr.sortZ v).map (· - u)) := by
  refine Scr.okL_sound ?_ h
  rw [List.pairwise_map, List.pairwise_append]
  refine ⟨List.pairwise_replicate.2 (Or.inr le_rfl), (sortZ_sorted v).imp fun h => by omega,
    fun x hx y hy => ?_⟩
  rw [List.eq_of_mem_replicate hx]
  have := headD_le ((sortZ_perm v).mem_iff.1 hy); omega

end DsD

end SevenFifths
