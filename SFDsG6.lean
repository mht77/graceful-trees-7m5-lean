import SFDsG5

/-!
# [R] Theorem 1 glue: the leaf list, `m_k` and the first list test
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace DsD

theorem getD_map' {α β : Type*} (f : α → β) {l : List α} {i : ℕ} (d : α) (d' : β) (hi : i < l.length) :
    (l.map f).getD i d' = f (l.getD i d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem headD_le {v : List ℤ} {y : ℤ} (hy : y ∈ v) : (Scr.sortZ v).headD 0 ≤ y := by
  have hs := sortZ_sorted v
  have hy' : y ∈ Scr.sortZ v := (sortZ_perm v).mem_iff.2 hy
  rcases hv : Scr.sortZ v with _ | ⟨x, xs⟩
  · rw [hv] at hy'; simp at hy'
  · rw [hv] at hy' hs
    rcases List.mem_cons.1 hy' with rfl | h
    · simp
    · simpa using List.rel_of_pairwise_cons hs h

/-- **Leaf list**: centre rows carry at least one leaf, the rest of the leaves are `e` extras. -/
theorem leafOK {N e : ℕ} {lk : ℕ → ℕ} {Cn : Finset ℕ} (hCn : Cn ⊆ range N)
    (hlk0 : ∀ r < N, r ∉ Cn → lk r = 0) (hlk1 : ∀ r ∈ Cn, 1 ≤ lk r)
    (hsum : ∑ r ∈ range N, lk r = #Cn + e) {val : ℕ → ℤ} {v : List ℤ} (hvl : v.length = #Cn)
    {ι : ℕ → ℕ} (hι : ∀ r ∈ Cn, ι r < v.length ∧ v.getD (ι r) 0 ≤ val r)
    (hιi : ∀ r ∈ Cn, ∀ r' ∈ Cn, ι r = ι r' → r = r') {u : ℤ}
    (hok : Scr.ListOK ((List.replicate e ((Scr.sortZ v).headD 0) ++ Scr.sortZ v).map (· - u))) :
    Scr.ListOK ((List.range (bs lk N)).map fun l => val (bp lk N l) - u) := by
  classical
  set m := (Scr.sortZ v).headD 0
  set d := (List.replicate e m ++ Scr.sortZ v).map (· - u) with hd
  have hD : bs lk N = #Cn + e := hsum
  have hsorted : d.Pairwise (· ≤ ·) := by
    rw [hd, List.pairwise_map, List.pairwise_append]
    refine ⟨List.pairwise_replicate.2 (Or.inr le_rfl), (sortZ_sorted v).imp fun h => by omega,
      fun x hx y hy => ?_⟩
    rw [List.eq_of_mem_replicate hx]
    have := headD_le ((sortZ_perm v).mem_iff.1 hy); omega
  refine listOK_count hsorted hok (by rw [hd]; simp [hD, (sortZ_perm v).length_eq, hvl]; omega) _ fun x => ?_
  have h1 := card_bp lk (fun r => val r - u ≤ x) N
  rw [h1]
  have hcount : d.countP (· ≤ x) = (if m - u ≤ x then e else 0) +
      v.countP (fun y => decide (y - u ≤ x)) := by
    rw [hd, List.countP_map, List.countP_append, List.countP_replicate,
      (sortZ_perm v).countP_eq]
    simp [Function.comp_def]
  rw [hcount]
  set C := Cn.filter fun r => val r - u ≤ x
  have hs1 : ∑ p ∈ (range N).filter (fun r => val r - u ≤ x), lk p = ∑ p ∈ C, lk p := by
    symm
    refine sum_subset (fun r hr => ?_) fun r hr hrC => ?_
    · simp only [C, mem_filter] at hr ⊢; exact ⟨hCn hr.1, hr.2⟩
    · simp only [C, mem_filter, mem_range] at hr hrC
      exact hlk0 r hr.1 fun h => hrC ⟨h, hr.2⟩
  rw [hs1]
  have hs2 : ∑ p ∈ C, lk p = #C + ∑ p ∈ C, (lk p - 1) := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun r hr => by have := hlk1 r (filter_subset _ _ hr); omega
  have hs3 : ∑ p ∈ C, (lk p - 1) ≤ e := by
    have e1 : ∑ p ∈ Cn, (lk p - 1) = e := by
      have : ∑ r ∈ range N, lk r = ∑ r ∈ Cn, lk r :=
        (sum_subset hCn fun r hr hrC => hlk0 r (mem_range.1 hr) hrC).symm
      have e2 : ∑ p ∈ Cn, lk p = #Cn + ∑ p ∈ Cn, (lk p - 1) := by
        rw [card_eq_sum_ones, ← sum_add_distrib]
        exact sum_congr rfl fun r hr => by have := hlk1 r hr; omega
      omega
    rw [← e1]; exact sum_le_sum_of_subset (filter_subset _ _)
  have hcv : #C ≤ v.countP (fun y => decide (y - u ≤ x)) := by
    rw [countP_eq_card _ v 0]
    refine card_le_card_of_injOn ι (fun r hr => ?_) fun r hr r' hr' h =>
      hιi r (filter_subset _ _ hr) r' (filter_subset _ _ hr') h
    simp only [C, coe_filter, Set.mem_setOf_eq] at hr
    have := hι r hr.1
    simp only [coe_filter, mem_range, Set.mem_setOf_eq, decide_eq_true_eq]
    exact ⟨this.1, by omega⟩
  rcases C.eq_empty_or_nonempty with hC | ⟨r, hr⟩
  · rw [hs2, hC]; simp
  · have hr' := mem_filter.1 hr
    have := hι r hr'.1
    have hm : m ≤ v.getD (ι r) 0 := headD_le (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this.1]; exact List.getElem_mem _)
    rw [if_pos (by omega)]
    omega

theorem defs_length (second : List ℕ) : (defsOf second).length = second.sum := by
  have := flat_length (fun i => i) second 0
  simpa [defsOf] using this

/-- **`m_k`** (`ranks`, averaged offsets). -/
theorem hm_of {F n2 g : ℕ} {pp : ℕ → ℕ} {second : List ℕ} (hn : second.sum = n2)
    (hdef : ∀ j < n2, (defsOf second).getD j 0 + g = pp (F + j))
    (hmono : ∀ r r', r ≤ r' → r' < F + n2 → pp r ≤ pp r') :
    ∀ A ⊆ Ico F (F + n2), ∀ k, #A = k + 1 → (k + 1) * mOf second k ≤ ∑ r ∈ A, (pp r - g) + k := by
  intro A hA k hk
  have hkn : k < n2 := by have := card_le_card hA; simp at this; omega
  have hp := sum_prefix (F := F) (n := n2) (off := fun r => pp r - g) (fun t t' h h' => by
    have := hmono (F + t) (F + t') (by omega) (by omega); omega) A hA
  have hacc : (Scr.accum (defsOf second) 0).getD k 0 = ∑ t ∈ range #A, (pp (F + t) - g) := by
    rw [accum_getD _ _ _ (by rw [defs_length]; omega), take_sum, zero_add, hk]
    exact sum_congr rfl fun t ht => by have := hdef t (by have := mem_range.1 ht; omega); omega
  unfold mOf
  rw [hacc]
  have := Nat.mul_div_le (∑ t ∈ range #A, (pp (F + t) - g) + k) (k + 1)
  exact this.trans (by omega)

theorem inds_length (second : List ℕ) : (indsOf second).length = second.sum := by
  have := flat_length (fun i => i) second.reverse 0
  simpa [indsOf] using this

/-- **First list test** in row order. -/
theorem hd1_of {b c : ℕ} {second : List ℕ}
    (hok : Scr.okL ((indsOf second).map fun (i : ℕ) => min ((i : ℤ) - (b : ℤ)) (c : ℤ)) = true) :
    ∃ d1 : List ℤ, Scr.ListOK d1 ∧ d1.length = second.sum ∧ ∀ j i2, i2 < second.length →
      (second.take i2).sum ≤ j → j < (second.take (i2 + 1)).sum →
      d1.getD j 0 = min ((second.length : ℤ) - 1 - i2 - b) c := by
  set n2 := second.sum
  set r := second.length
  set I := (indsOf second).map fun (i : ℕ) => min ((i : ℤ) - (b : ℤ)) (c : ℤ) with hI
  have hIl : I.length = n2 := by rw [hI, List.length_map, inds_length]
  have hIs : I.Pairwise (· ≤ ·) := by
    rw [hI, List.pairwise_map]
    exact (flat_sorted second.reverse 0).imp fun h => by
      have : ((_ : ℕ) : ℤ) ≤ _ := Nat.cast_le.2 h; omega
  have hIok := Scr.okL_sound hIs hok
  have hE : IsEnum (range I.length) (fun j => n2 - 1 - j) :=
    ⟨fun j hj => by simp only [mem_range, card_range] at hj ⊢; omega,
      fun j hj j' hj' h => by simp only [mem_range] at hj hj' h; omega⟩
  refine ⟨_, Scr.listOK_reindex hIok hE, by simp [hIl], fun j i2 hi2 h1 h2 => ?_⟩
  have hjn : j < n2 := by
    have : (second.take (i2 + 1)).sum ≤ second.sum :=
      List.Sublist.sum_le_sum (List.take_sublist _ _) (fun _ _ => Nat.zero_le _)
    omega
  rw [Scr.getD_map_range _ (by rw [hIl]; exact hjn), hI, getD_map' _ 0 _ (by rw [inds_length]; omega)]
  have k1 := reverse_take_sum second (k := r - 1 - i2) (by omega)
  have k2 := reverse_take_sum second (k := r - 1 - i2 + 1) (by omega)
  rw [show second.length - (r - 1 - i2) = i2 + 1 by omega] at k1
  rw [show second.length - (r - 1 - i2 + 1) = i2 by omega] at k2
  have := flat_getD (fun i => i) 0 second.reverse 0 (r - 1 - i2) (n2 - 1 - j)
    (by simp; omega) (by omega) (by omega)
  simp only [zero_add] at this
  unfold indsOf
  rw [this]
  congr 1; omega

end DsD

end SevenFifths
