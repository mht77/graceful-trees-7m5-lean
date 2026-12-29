import SFDsG1

/-!
# [R] Theorem 1 glue: the `trydesc` side (`core.py` `plans`, `first_choices`, `ranks`)
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace DsD

theorem flat_length {α : Type*} (f : ℕ → α) :
    ∀ (cnt : List ℕ) (n : ℕ), ((cnt.zipIdx n).flatMap fun q => List.replicate q.1 (f q.2)).length = cnt.sum
  | [], _ => by simp
  | c :: cs, n => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_replicate,
      flat_length f cs (n + 1), List.sum_cons]

/-- Entry `j` of a block list lies in block `i`. -/
theorem flat_getD {α : Type*} (f : ℕ → α) (dflt : α) :
    ∀ (cnt : List ℕ) (n i j : ℕ), i < cnt.length → (cnt.take i).sum ≤ j →
      j < (cnt.take (i + 1)).sum →
      ((cnt.zipIdx n).flatMap fun q => List.replicate q.1 (f q.2)).getD j dflt = f (n + i)
  | [], _, _, _, h, _, _ => by simp at h
  | c :: cs, n, i, j, hi, h1, h2 => by
    rw [List.zipIdx_cons, List.flatMap_cons]
    rcases i with _ | i
    · simp only [List.take_zero, List.sum_nil, List.take_succ_cons, List.sum_cons] at h1 h2
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_replicate, show j < c by omega]
    · simp only [List.take_succ_cons, List.sum_cons, List.length_cons] at h1 h2 hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
        ← List.getD_eq_getElem?_getD, List.length_replicate,
        flat_getD f dflt cs (n + 1) i (j - c) (by omega) (by omega) (by omega)]
      congr 1; omega

/-- Running sums. -/
theorem accum_getD : ∀ (l : List ℕ) (a k : ℕ), k < l.length →
    (Scr.accum l a).getD k 0 = a + (l.take (k + 1)).sum
  | [], _, _, h => by simp at h
  | x :: xs, a, k, h => by
    rcases k with _ | k
    · simp [Scr.accum]
    · simp only [Scr.accum, List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [accum_getD xs (a + x) k (by simp at h; omega)]; ring

theorem accum_length : ∀ (l : List ℕ) (a : ℕ), (Scr.accum l a).length = l.length
  | [], _ => rfl
  | x :: xs, a => by simp [Scr.accum, accum_length xs]

theorem sortZ_perm (l : List ℤ) : (Scr.sortZ l).Perm l := List.perm_insertionSort _ _

theorem sortZ_sorted (l : List ℤ) : (Scr.sortZ l).Pairwise (· ≤ ·) :=
  (List.pairwise_insertionSort (· ≤ ·) l)

/-- **Shape of `plans`**. -/
theorem plans_shape {mixed pure : List ℕ} {fs : List ℕ × List ℕ} (h : fs ∈ Scr.plans mixed pure) :
    (∃ k ≤ pure.length, fs = (mixed ++ pure.drop k, (pure.take k).reverse)) ∨
      (mixed ≠ [] ∧ fs = (mixed.dropLast, mixed.getLast?.toList ++ pure.reverse)) := by
  unfold Scr.plans at h
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with (rfl | ⟨i, hi, rfl⟩) | h
  · exact Or.inl ⟨0, Nat.zero_le _, by simp⟩
  · exact Or.inl ⟨i + 1, by omega, rfl⟩
  · split_ifs at h with hm
    · simp at h
    · simp only [List.mem_singleton] at h
      exact Or.inr ⟨hm, h⟩

/-- **`first_choices`**. -/
theorem firstChoices_spec {second : List ℕ} {bc : ℕ × ℕ} (h : bc ∈ Scr.firstChoices second) :
    (second = [] ∧ bc = (0, 0)) ∨ (second ≠ [] ∧ 1 ≤ bc.1 ∧ 1 ≤ bc.2 ∧ bc.1 + bc.2 ≤ second.length ∧
      Scr.okL (((second.reverse.zipIdx).flatMap fun p => List.replicate p.1 p.2).map
        fun (i : ℕ) => min ((i : ℤ) - (bc.1 : ℤ)) (bc.2 : ℤ)) = true) := by
  unfold Scr.firstChoices at h
  split_ifs at h with hs
  · exact Or.inl ⟨hs, by simpa using h⟩
  · right
    obtain ⟨b, hb, hfind⟩ := List.mem_filterMap.1 h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hfind
    have hcm := List.mem_of_find?_eq_some hc
    have hcp := List.find?_some hc
    simp only [List.mem_range'_1] at hb hcm
    exact ⟨hs, by simp only; omega, by simp only; omega, by simp only; omega, hcp⟩

end DsD

end SevenFifths
