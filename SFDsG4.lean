import SFDsG3

/-!
# [R] Theorem 1 glue: counting lemmas for lists and blocks
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace DsD

theorem take_sum (l : List ℕ) : ∀ n, (l.take n).sum = ∑ t ∈ range n, l.getD t 0 := by
  induction l with
  | nil => intro n; simp
  | cons x xs ih =>
    intro n
    rcases n with _ | n
    · simp
    · rw [List.take_succ_cons, List.sum_cons, ih n, sum_range_succ']
      simp [add_comm]

theorem countP_eq_card {α : Type*} [Inhabited α] (q : α → Bool) : ∀ (w : List α) (dflt : α),
    w.countP q = #((range w.length).filter fun k => q (w.getD k dflt) = true)
  | [], _ => by simp
  | x :: xs, dflt => by
    rw [List.countP_cons, countP_eq_card q xs dflt, List.length_cons, range_add_one']
    rw [filter_insert, filter_map]
    simp only [List.getD_cons_zero, Function.comp_def]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), card_map]; simp [h]; rfl
    · rw [card_map]; simp [h]; rfl

theorem card_bp (len : ℕ → ℕ) (Q : ℕ → Prop) [DecidablePred Q] : ∀ n,
    #((range (bs len n)).filter fun x => Q (bp len n x)) = ∑ p ∈ (range n).filter Q, len p := by
  intro n
  rw [sum_filter]
  have key : ∀ m ≤ n, #((range (bs len m)).filter fun x => Q (bp len n x)) =
      ∑ p ∈ range m, if Q p then len p else 0 := by
    intro m
    induction m with
    | zero => intro _; simp [bs]
    | succ m ih =>
      intro hm
      rw [bs_succ, range_add, filter_union, card_union_of_disjoint (disjoint_filter_filter
        (disjoint_range_addLeftEmbedding _ _)), ih (by omega), sum_range_succ, filter_map, card_map]
      congr 1
      have : ∀ t ∈ range (len m), bp len n ((addLeftEmbedding (bs len m)) t) = m := fun t ht => by
        simp only [addLeftEmbedding_apply]; exact bp_blk len (by omega) (mem_range.1 ht)
      split_ifs with hq
      · rw [filter_true_of_mem fun t ht => by
          simp only [Function.comp_apply]; rw [this t ht]; exact hq, card_range]
      · rw [filter_false_of_mem fun t ht => by
          simp only [Function.comp_apply]; rw [this t ht]; exact hq]; rfl
  exact key n le_rfl

theorem flat_mem {y n : ℕ} {cnt : List ℕ}
    (h : y ∈ (cnt.zipIdx n).flatMap fun q => List.replicate q.1 q.2) : n ≤ y := by
  obtain ⟨q, hq, hy⟩ := List.mem_flatMap.1 h
  rw [List.eq_of_mem_replicate hy]
  exact (List.mem_zipIdx hq).1

theorem flat_sorted : ∀ (cnt : List ℕ) (n : ℕ),
    ((cnt.zipIdx n).flatMap fun q => List.replicate q.1 q.2).Pairwise (· ≤ ·)
  | [], _ => by simp
  | c :: cs, n => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate.2 (Or.inr le_rfl), flat_sorted cs (n + 1), fun x hx y hy => ?_⟩
    rw [List.eq_of_mem_replicate hx]
    have := flat_mem hy; omega

theorem reverse_take_sum (l : List ℕ) {k : ℕ} (hk : k ≤ l.length) :
    (l.reverse.take k).sum + (l.take (l.length - k)).sum = l.sum := by
  rw [List.take_reverse, List.sum_reverse, add_comm]
  have := List.take_append_drop (l.length - k) l
  rw [← List.sum_append, this]

end DsD

end SevenFifths
