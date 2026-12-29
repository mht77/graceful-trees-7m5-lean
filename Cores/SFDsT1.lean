import SFDsG9

/-!
# [R] Theorem 1, tree side: list facts (`partitions`, `allgroups`, `plans`)
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace DsD

theorem len_mul_le_sum : ∀ (l : List ℕ) (x : ℕ), (∀ z ∈ l, x ≤ z) → l.length * x ≤ l.sum
  | [], _, _ => by simp
  | y :: ys, x, h => by
    have := len_mul_le_sum ys x fun z hz => h z (by simp [hz])
    have := h y (by simp)
    simp only [List.length_cons, List.sum_cons]; nlinarith

/-- `partitions` lists every nondecreasing tuple. -/
theorem mem_partitions : ∀ (l : List ℕ) (m : ℕ), l.Pairwise (· ≤ ·) → (∀ x ∈ l, m ≤ x) →
    l ∈ Scr.partitions l.length l.sum m
  | [], m, _, _ => by simp [Scr.partitions]
  | [x], m, _, h => by simp [Scr.partitions, h x (by simp)]
  | x :: y :: ys, m, hs, h => by
    have hs' := List.pairwise_cons.1 hs
    have hrest := mem_partitions (y :: ys) x hs'.2 hs'.1
    have hlen : (x :: y :: ys).length = ys.length + 2 := by simp
    rw [hlen]
    unfold Scr.partitions
    simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map, decide_eq_true_eq]
    refine ⟨x, ⟨?_, h x (by simp)⟩, y :: ys, ?_, rfl⟩
    · have hsum : (ys.length + 2) * x ≤ (x :: y :: ys).sum := by
        have : ∀ z ∈ x :: y :: ys, x ≤ z := fun z hz => by
          rcases List.mem_cons.1 hz with rfl | hz
          · exact le_rfl
          · exact hs'.1 z hz
        have := len_mul_le_sum _ x this
        simpa using this
      have h3 : x * (ys.length + 2) ≤ (x :: y :: ys).sum := by rw [mul_comm]; exact hsum
      have := (Nat.le_div_iff_mul_le (show 0 < ys.length + 2 by omega)).2 h3
      omega
    · have e1 : (x :: y :: ys).sum - x = (y :: ys).sum := by simp
      have e2 : (y :: ys).length = ys.length + 1 := by simp
      rw [e1, ← e2]; exact hrest

theorem mem_allgroups {s p l : ℕ} {mixed pure : List ℕ} (hm : mixed.Pairwise (· ≤ ·))
    (hp : pure.Pairwise (· ≤ ·)) (hm1 : ∀ x ∈ mixed, 1 ≤ x) (hp1 : ∀ x ∈ pure, 1 ≤ x)
    (hml : mixed.length = l) (hpl : pure.length = s - l) (hls : l ≤ s)
    (hsum : mixed.sum + pure.sum = p) : (mixed, pure) ∈ Scr.allgroups s p l := by
  have hmz : l ≤ mixed.sum := by
    have := List.length_le_sum_of_one_le mixed hm1; omega
  have hpz : s - l ≤ pure.sum := by
    have := List.length_le_sum_of_one_le pure hp1; omega
  unfold Scr.allgroups
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨mixed.sum, ?_, mixed, ?_, pure, ?_, rfl⟩
  · split_ifs with h0
    · subst h0; have : mixed = [] := List.length_eq_zero_iff.1 hml
      subst this; simp
    · exact List.mem_map.2 ⟨mixed.sum - l, List.mem_range.2 (by omega), by omega⟩
  · have := mem_partitions mixed 1 hm hm1; rwa [hml] at this
  · have := mem_partitions pure 1 hp hp1
    rw [hpl] at this; rwa [show p - mixed.sum = pure.sum by omega]

/-- The inverse position map of a plan. -/
def piInv (np k j : ℕ) : ℕ := if j + k < np then j + k else np - 1 - j

/-- Position of pure parent of rank `x`. -/
def piK (np k x : ℕ) : ℕ := if k ≤ x then x - k else np - 1 - x

theorem piK_lt {np k x : ℕ} (hk : k ≤ np) (hx : x < np) : piK np k x < np := by
  unfold piK; split_ifs <;> omega

theorem piK_inj {np k x y : ℕ} (hk : k ≤ np) (hx : x < np) (hy : y < np) (h : piK np k x = piK np k y) :
    x = y := by
  unfold piK at h; split_ifs at h <;> omega

theorem piInv_piK {np k x : ℕ} (hk : k ≤ np) (hx : x < np) : piInv np k (piK np k x) = x := by
  unfold piInv piK; split_ifs <;> omega

theorem piInv_lt {np k j : ℕ} (hj : j < np) : piInv np k j < np := by
  unfold piInv; split_ifs <;> omega

/-- The plan list: mixed parents first, then pure parents in `piInv` order. -/
theorem plan_getD {mixed pure : List ℕ} {fs : List ℕ × List ℕ} (h : fs ∈ Scr.plans mixed pure) :
    ∃ k ≤ pure.length, (fs.1.length = mixed.length + pure.length - k ∨
        (k = pure.length ∧ mixed ≠ [] ∧ fs.1.length + 1 = mixed.length)) ∧
      ∀ i, (fs.1 ++ fs.2).getD i 0 = if i < mixed.length then mixed.getD i 0 else
        if i < mixed.length + pure.length then pure.getD (piInv pure.length k (i - mixed.length)) 0
        else 0 := by
  rcases plans_shape h with ⟨k, hk, rfl⟩ | ⟨hm, rfl⟩
  · refine ⟨k, hk, Or.inl (by simp; omega), fun i => ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    split_ifs with h1 h2
    · rw [List.getElem?_append_left (by omega)]
    · rw [List.getElem?_append_right (by omega)]
      unfold piInv
      split_ifs with h3
      · rw [List.getElem?_append_left (by rw [List.length_drop]; omega), List.getElem?_drop]
        first | rfl | (congr 2; omega) | (rw [Nat.add_comm])
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_reverse (by simp; omega),
          List.getElem?_take]
        simp only [List.length_drop, List.length_take]
        rw [if_pos (by omega)]
        rw [show min k pure.length - 1 - (i - mixed.length - (pure.length - k)) =
          pure.length - 1 - (i - mixed.length) by omega]
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  · refine ⟨pure.length, le_rfl, Or.inr ⟨rfl, hm, by simp; have := List.length_pos_of_ne_nil hm; omega⟩,
      fun i => ?_⟩
    have e : mixed.dropLast ++ (mixed.getLast?.toList ++ pure.reverse) = mixed ++ pure.reverse := by
      rcases mixed.eq_nil_or_concat with h | ⟨L, b, rfl⟩
      · exact absurd h hm
      · simp
    simp only [List.getD_eq_getElem?_getD]
    rw [e]
    split_ifs with h1 h2
    · rw [List.getElem?_append_left (by omega)]
    · rw [List.getElem?_append_right (by omega), List.getElem?_reverse (by omega)]
      unfold piInv; rw [if_neg (by omega)]
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl

end DsD

end SevenFifths
