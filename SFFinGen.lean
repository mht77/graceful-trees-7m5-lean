import SFFinShape

/-!
# Enumeration of short-tree codes and its completeness

`codes τ` lists canonical codes (sorted by `ckLe`: rank, sum, lexicographic) with tuple `τ`:
`t` leaves, `h` all-zero codes (`genH`) and `s` codes with a positive entry (`genP`, by blocks of
equal sum). `codes_complete`: every canonical code with tuple `τ` is listed.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-! ## Counts -/

theorem sumF_cons {β : Type*} (F : β → ℕ) (a : β) (l : List β) : sumF F (a :: l) = F a + sumF F l := by
  simp [sumF]

theorem sumF_add {β : Type*} (F G : β → ℕ) (l : List β) :
    sumF (fun x => F x + G x) l = sumF F l + sumF G l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumF_cons, ih]; omega

theorem sumF_mono {β : Type*} {F G : β → ℕ} (l : List β) (h : ∀ x ∈ l, F x ≤ G x) :
    sumF F l ≤ sumF G l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [sumF_cons]
    have := h a (by simp); have := ih fun x hx => h x (by simp [hx]); omega

theorem le_sumF {β : Type*} (F : β → ℕ) {l : List β} {x : β} (hx : x ∈ l) : F x ≤ sumF F l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [sumF_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · omega
    · have := ih h; omega

theorem sumF_congr {β : Type*} {F G : β → ℕ} {l : List β} (h : ∀ x ∈ l, F x = G x) :
    sumF F l = sumF G l :=
  le_antisymm (sumF_mono l fun x hx => (h x hx).le) (sumF_mono l fun x hx => (h x hx).ge)

theorem zC_cons (a : ℕ) (x : List ℕ) : zC (a :: x) = (if a = 0 then 1 else 0) + zC x := rfl
theorem pC_cons (a : ℕ) (x : List ℕ) : pC (a :: x) = (if 0 < a then 1 else 0) + pC x := rfl

theorem zC_eq (x : List ℕ) : zC x = sumF (fun a => ind (decide (a = 0))) x := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [zC_cons, sumF_cons, ih]; by_cases h : a = 0 <;> simp [ind, h]

theorem pC_eq (x : List ℕ) : pC x = sumF (fun a => ind (decide (0 < a))) x := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [pC_cons, sumF_cons, ih]; by_cases h : 0 < a <;> simp [ind, h]

theorem sum_eq (x : List ℕ) : x.sum = sumF id x := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [List.sum_cons, sumF_cons, ih]; rfl

theorem len_zp (x : List ℕ) : x.length = zC x + pC x := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [zC_cons, pC_cons, List.length_cons, ih]; split_ifs <;> omega

theorem pC_le_sum (x : List ℕ) : pC x ≤ x.sum := by
  induction x with
  | nil => exact le_rfl
  | cons a x ih => rw [pC_cons, List.sum_cons]; split_ifs <;> omega

theorem pC_zero {x : List ℕ} (h : pC x = 0) : x = List.replicate x.length 0 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [pC_cons] at h
    have ha : a = 0 := by by_contra ha; rw [if_pos (Nat.pos_of_ne_zero ha)] at h; omega
    rw [if_neg (by omega)] at h
    rw [List.length_cons, List.replicate_succ, ha, ← ih (by omega)]

theorem sum_of_pC {x : List ℕ} (h : pC x = 0) : x.sum = 0 := by
  rw [pC_zero h]; simp

theorem zC_pos_of {x : List ℕ} (hx : x ≠ []) (h : pC x = 0) : 1 ≤ zC x := by
  have := len_zp x
  have := List.length_pos_iff.2 hx
  omega

theorem rk_lt {x : List ℕ} : rk x ≤ 2 := by unfold rk; split_ifs <;> omega

theorem sum_rk {x : List ℕ} (h : rk x < 2) : x.sum = 0 := by
  unfold rk at h
  split_ifs at h with h1 h2
  · rw [h1]; rfl
  · exact sum_of_pC h2
  · omega

theorem pC_rk {x : List ℕ} (h : rk x < 2) : pC x = 0 := by
  unfold rk at h
  split_ifs at h with h1 h2
  · rw [h1]; rfl
  · exact h2
  · omega

theorem zC_rk0 {x : List ℕ} (h : rk x = 0) : zC x = 0 := by
  unfold rk at h
  split_ifs at h with h1
  · rw [h1]; rfl

theorem rk_two {x : List ℕ} : rk x = 2 ↔ 0 < pC x := by
  unfold rk
  constructor
  · intro h; split_ifs at h with h1 h2 <;> omega
  · intro h
    have : x ≠ [] := fun e => by rw [e] at h; exact absurd h (by decide)
    rw [if_neg this, if_neg (by omega)]

theorem isEmpty_rk (x : List ℕ) : x.isEmpty = decide (rk x = 0) := by
  unfold rk
  cases x with
  | nil => rfl
  | cons a x => simp; split_ifs <;> simp

theorem pC_zero_iff (x : List ℕ) : pC x = 0 ↔ ∀ a ∈ x, a = 0 := by
  induction x with
  | nil => simp [pC]
  | cons a x ih =>
    rw [pC_cons, List.forall_mem_cons, ← ih]
    by_cases h : a = 0
    · simp [h]
    · rw [if_pos (Nat.pos_of_ne_zero h)]; simp [h]

theorem zC_pos_iff (x : List ℕ) : 0 < zC x ↔ 0 ∈ x := by
  induction x with
  | nil => simp [zC]
  | cons a x ih =>
    rw [zC_cons, List.mem_cons, ← ih]
    by_cases h : a = 0
    · simp [h]
    · simp [h, Ne.symm h]

theorem isHc_rk (x : List ℕ) : isHc x = decide (rk x = 1) := by
  have key : isHc x = true ↔ rk x = 1 := by
    unfold isHc rk
    rw [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
    simp only [beq_iff_eq]
    rw [← pC_zero_iff]
    cases x with
    | nil => simp
    | cons a x => simp only [List.isEmpty_cons, true_and, reduceCtorEq, if_false]; split_ifs <;> simp_all
  cases h : isHc x <;> simp_all

theorem isSc_rk (x : List ℕ) : isSc x = decide (rk x = 2) := by
  have key : isSc x = true ↔ rk x = 2 := by
    rw [rk_two]
    unfold isSc
    rw [List.any_eq_true]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, h⟩
      by_contra h0
      have := (pC_zero_iff x).1 (by omega) a ha
      omega
    · intro h
      by_contra hn
      push Not at hn
      have := (pC_zero_iff x).2 fun a ha => by have := hn a ha; omega
      omega
  cases h : isSc x <;> simp_all

theorem isMc_rk (x : List ℕ) : isMc x = (decide (rk x = 2) && decide (0 < zC x)) := by
  rw [Bool.eq_iff_iff]
  simp only [isMc, isSc_rk, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, zC_pos_iff]

/-- Counting a Boolean predicate. -/
theorem sumF_ind {β : Type*} (b : β → Bool) (l : List β) :
    sumF (fun x => ind (b x)) l = (l.filter b).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sumF_cons, ih, List.filter_cons]
    cases b a <;> simp [ind] <;> omega

theorem sumF_append' {β : Type*} (F : β → ℕ) (l l' : List β) :
    sumF F (l ++ l') = sumF F l + sumF F l' := by
  simp [sumF]

theorem sumF_zero {β : Type*} {F : β → ℕ} {l : List β} (h : ∀ x ∈ l, F x = 0) : sumF F l = 0 := by
  rw [sumF_congr (G := fun _ => 0) h]
  induction l with
  | nil => rfl
  | cons a l ih => rw [sumF_cons, ih fun x hx => h x (by simp [hx])]

/-! ## Generators -/

/-- Nondecreasing lists with entries `≥ lo`, at most `zc` zeros and `pc` positive entries,
sum exactly `S`, length at most `f`. -/
def gen3 : ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _, _, S => if S = 0 then [[]] else []
  | f + 1, lo, zc, pc, S => (if S = 0 then [[]] else []) ++
      (List.range' lo (S + 1 - lo)).flatMap fun a =>
        if a = 0 then (if 0 < zc then (gen3 f 0 (zc - 1) pc S).map (0 :: ·) else [])
        else (if 0 < pc then (gen3 f a zc (pc - 1) (S - a)).map (a :: ·) else [])

theorem gen3_complete : ∀ (f lo zc pc : ℕ) (x : List ℕ), x.Pairwise (· ≤ ·) → (∀ a ∈ x, lo ≤ a) →
    x.length ≤ f → zC x ≤ zc → pC x ≤ pc → x ∈ gen3 f lo zc pc x.sum
  | 0, _, _, _, x, _, _, hl, _, _ => by
    obtain rfl : x = [] := List.length_eq_zero_iff.1 (by omega)
    simp [gen3]
  | f + 1, lo, zc, pc, [], _, _, _, _, _ => by simp [gen3]
  | f + 1, lo, zc, pc, a :: x, hs, hlo, hl, hz, hp => by
    rw [List.pairwise_cons] at hs
    rw [zC_cons] at hz
    rw [pC_cons] at hp
    have hla := hlo a (by simp)
    unfold gen3
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨a, List.mem_range'.2 ⟨a - lo, by
      rw [List.sum_cons]; omega, by omega⟩, ?_⟩)
    by_cases ha : a = 0
    · subst ha
      rw [if_pos rfl] at hz
      rw [if_pos rfl, if_pos (by omega), List.sum_cons, Nat.zero_add]
      exact List.mem_map_of_mem (gen3_complete f 0 (zc - 1) pc x hs.2 (fun _ _ => Nat.zero_le _)
        (by simp at hl; omega) (by omega) (by simpa using hp))
    · have hpos : 0 < a := Nat.pos_of_ne_zero ha
      rw [if_neg ha] at hz
      rw [if_pos hpos] at hp
      rw [if_neg ha, if_pos (by omega), List.sum_cons, show a + x.sum - a = x.sum by omega]
      exact List.mem_map_of_mem (gen3_complete f a zc (pc - 1) x hs.2 (fun b hb => hs.1 b hb)
        (by simp at hl; omega) (by omega) (by omega))

/-- Codes with a positive entry, by sum `0 ≤ σ ≤ D`. -/
def blocks (T P D : ℕ) : List (List (List ℕ)) :=
  (List.range (D + 1)).map fun σ => (gen3 (T + P) 0 T P σ).filter fun x => decide (0 < pC x)

theorem mem_blocks {T P D : ℕ} {x : List ℕ} (hs : x.Pairwise (· ≤ ·)) (hp : 0 < pC x)
    (hz : zC x ≤ T) (hP : pC x ≤ P) (hD : x.sum ≤ D) : x ∈ (blocks T P D).getD x.sum [] := by
  unfold blocks
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some, List.mem_filter, decide_eq_true_eq]
  exact ⟨gen3_complete _ 0 T P x hs (fun _ _ => Nat.zero_le _) (by rw [len_zp]; omega) hz hP, hp⟩

/-- `1` on mixed codes (a zero entry). -/
def mx (x : List ℕ) : ℕ := if 0 < zC x then 1 else 0

/-- `n` codes with a positive entry, `ckLe`-nondecreasing from `lo`, with exactly `lc` mixed codes,
`zc` zeros, `pc` positive entries and sum `S`. -/
def genP (B : List (List (List ℕ))) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → List (List (List ℕ))
  | 0, _, lc, zc, pc, S => if lc = 0 ∧ zc = 0 ∧ pc = 0 ∧ S = 0 then [[]] else []
  | n + 1, lo, lc, zc, pc, S => (List.range' lo.sum (S / (n + 1) + 1 - lo.sum)).flatMap fun σ =>
      ((B.getD σ []).filter fun x => ckLe lo x && decide (mx x ≤ lc) && decide (zC x ≤ zc) &&
        decide (pC x ≤ pc)).flatMap fun x =>
        (genP B n x (lc - mx x) (zc - zC x) (pc - pC x) (S - σ)).map (x :: ·)

theorem sum_lower (c : List (List ℕ)) (m : ℕ) (h : ∀ y ∈ c, m ≤ y.sum) :
    c.length * m ≤ sumF List.sum c := by
  induction c with
  | nil => simp [sumF]
  | cons y c ih =>
    rw [sumF_cons, List.length_cons]
    have := h y (by simp)
    have := ih fun z hz => h z (by simp [hz])
    nlinarith

theorem ckLe_sum {x y : List ℕ} (h : ckLe x y = true) (hy : rk y = 2) : x.sum ≤ y.sum := by
  simp only [ckLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨e, h | ⟨h, -⟩⟩
  · rw [sum_rk (by omega)]; exact Nat.zero_le _
  · omega
  · omega

theorem genP_complete (B : List (List (List ℕ))) : ∀ (n : ℕ) (lo : List ℕ) (lc zc pc : ℕ)
    (c : List (List ℕ)), (lo :: c).Pairwise (fun a b => ckLe a b = true) →
    (∀ x ∈ c, rk x = 2 ∧ x ∈ B.getD x.sum []) → c.length = n →
    c ∈ genP B n lo lc zc pc (sumF List.sum c) ∨
      ¬ (sumF mx c = lc ∧ sumF zC c = zc ∧ sumF pC c = pc)
  | 0, _, lc, zc, pc, c, _, _, hl => by
    rw [List.length_eq_zero_iff.1 hl]
    by_cases h : lc = 0 ∧ zc = 0 ∧ pc = 0
    · left; simp [genP, h, sumF]
    · right; simp only [sumF, List.map_nil, List.sum_nil]; omega
  | n + 1, _, _, _, _, [], _, _, hl => by simp at hl
  | n + 1, lo, lc, zc, pc, x :: c, hs, hB, hl => by
    by_cases hb : sumF mx (x :: c) = lc ∧ sumF zC (x :: c) = zc ∧ sumF pC (x :: c) = pc
    · left
      obtain ⟨h1, h2, h3⟩ := hb
      rw [sumF_cons] at h1 h2 h3
      rw [List.pairwise_cons] at hs
      have hx := hs.1 x (by simp)
      have hs2 := hs.2
      have hxB := hB x (by simp)
      have hmin : ∀ y ∈ c, x.sum ≤ y.sum := fun y hy =>
        ckLe_sum ((List.pairwise_cons.1 hs2).1 y hy) (hB y (by simp [hy])).1
      have hlow : (n + 1) * x.sum ≤ sumF List.sum (x :: c) := by
        rw [sumF_cons]
        have := sum_lower c x.sum hmin
        have hc : c.length = n := by simpa using hl
        rw [hc] at this
        nlinarith
      have hrest := genP_complete B n x (lc - mx x) (zc - zC x) (pc - pC x) c hs2
        (fun y hy => hB y (by simp [hy])) (by simpa using hl)
      rcases hrest with hrest | hrest
      · unfold genP
        refine List.mem_flatMap.2 ⟨x.sum, List.mem_range'.2 ⟨x.sum - lo.sum, ?_, ?_⟩, ?_⟩
        · have h4 : x.sum ≤ sumF List.sum (x :: c) / (n + 1) :=
            (Nat.le_div_iff_mul_le (Nat.succ_pos n)).2 (by rw [Nat.mul_comm]; exact hlow)
          have := ckLe_sum hx hxB.1
          omega
        · have := ckLe_sum hx hxB.1; omega
        refine List.mem_flatMap.2 ⟨x, ?_, ?_⟩
        · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hxB.2, ⟨⟨hx, by omega⟩, by omega⟩, by omega⟩
        · rw [sumF_cons, show x.sum + sumF List.sum c - x.sum = sumF List.sum c by omega]
          exact List.mem_map_of_mem hrest
      · exact absurd ⟨by omega, by omega, by omega⟩ hrest
    · right; exact hb

/-- `n` all-zero codes of nondecreasing lengths `≥ lo` with `z` zeros in all. -/
def genH : ℕ → ℕ → ℕ → List (List (List ℕ))
  | 0, _, z => if z = 0 then [[]] else []
  | n + 1, lo, z => (List.range' lo (z + 1 - lo)).flatMap fun a =>
      (genH n a (z - a)).map (List.replicate a 0 :: ·)

theorem lexLe_rep : ∀ a b : ℕ, lexLe (List.replicate a 0) (List.replicate b 0) = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | a + 1, 0, h => by simp [List.replicate, lexLe] at h
  | a + 1, b + 1, h => by
    simp only [List.replicate_succ, lexLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      lt_irrefl, false_or, true_and] at h
    have := lexLe_rep a b h; omega

theorem rk1 {x : List ℕ} (h : rk x = 1) : x ≠ [] ∧ pC x = 0 := by
  unfold rk at h; split_ifs at h with h1 h2 <;> first | omega | exact ⟨h1, h2⟩

theorem ckLe_rk {x y : List ℕ} (h : ckLe x y = true) : rk x ≤ rk y := by
  simp only [ckLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h, -⟩ <;> omega

theorem genH_complete : ∀ (n lo : ℕ) (Hs : List (List ℕ)), Hs.Pairwise (fun a b => ckLe a b = true) →
    (∀ x ∈ Hs, rk x = 1 ∧ lo ≤ x.length) → Hs.length = n → Hs ∈ genH n lo (sumF zC Hs)
  | 0, _, Hs, _, _, hl => by
    obtain rfl : Hs = [] := List.length_eq_zero_iff.1 hl
    simp [genH, sumF]
  | n + 1, _, [], _, _, hl => by simp at hl
  | n + 1, lo, x :: R, hs, hx, hl => by
    rw [List.pairwise_cons] at hs
    obtain ⟨hx1, hxl⟩ := hx x (by simp)
    obtain ⟨hne, hp⟩ := rk1 hx1
    have hrep := pC_zero hp
    have hz : zC x = x.length := by have := len_zp x; omega
    have hR : ∀ y ∈ R, rk y = 1 ∧ x.length ≤ y.length := by
      intro y hy
      obtain ⟨hy1, hyl⟩ := hx y (by simp [hy])
      refine ⟨hy1, ?_⟩
      have hc := hs.1 y hy
      simp only [ckLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      have e1 : x.sum = 0 := sum_rk (by omega)
      have e2 : y.sum = 0 := sum_rk (by omega)
      rcases hc with hc | ⟨-, hc | ⟨-, hc⟩⟩
      · omega
      · omega
      · rw [hrep, pC_zero (rk1 hy1).2] at hc
        exact lexLe_rep _ _ hc
    have := genH_complete n x.length R hs.2 hR (by simpa using hl)
    unfold genH
    refine List.mem_flatMap.2 ⟨x.length, List.mem_range'.2 ⟨x.length - lo, ?_, by omega⟩, ?_⟩
    · rw [sumF_cons, hz]; omega
    · rw [sumF_cons, hz, show x.length + sumF zC R - x.length = sumF zC R by omega]
      have e : x :: R = List.replicate x.length 0 :: R := by
        conv => lhs; rw [hrep]
      rw [e]
      exact List.mem_map_of_mem this

/-- All canonical codes with tuple `τ`. -/
def codes (τ : Tup) : List (List (List ℕ)) :=
  let T := τ.h + τ.l + τ.ρ
  let D := τ.P + τ.e
  (List.range' τ.h (T + 1 - τ.h)).flatMap fun zh => (genH τ.h 1 zh).flatMap fun Hs =>
    (genP (blocks T τ.P D) τ.s [] τ.l (T - zh) τ.P D).map fun Ps =>
      List.replicate τ.t [] ++ Hs ++ Ps

theorem rank_split : ∀ (c : List (List ℕ)), c.Pairwise (fun a b => ckLe a b = true) →
    c = c.filter (fun x => decide (rk x = 0)) ++ c.filter (fun x => decide (rk x = 1)) ++
      c.filter (fun x => decide (rk x = 2))
  | [], _ => rfl
  | x :: c, h => by
    rw [List.pairwise_cons] at h
    have ih := rank_split c h.2
    have hge : ∀ y ∈ c, rk x ≤ rk y := fun y hy => ckLe_rk (h.1 y hy)
    have hx2 := @rk_lt x
    have e0 : rk x ≥ 1 → c.filter (fun x => decide (rk x = 0)) = [] := fun h1 =>
      List.filter_eq_nil_iff.2 fun y hy => by have := hge y hy; simp; omega
    have e1 : rk x = 2 → c.filter (fun x => decide (rk x = 1)) = [] := fun h1 =>
      List.filter_eq_nil_iff.2 fun y hy => by have := hge y hy; simp; omega
    simp only [List.filter_cons]
    rcases (show rk x = 0 ∨ rk x = 1 ∨ rk x = 2 by omega) with h0 | h0 | h0
    · rw [if_pos (by simp [h0]), if_neg (by simp [h0]), if_neg (by simp [h0]), List.cons_append,
        List.cons_append, ← ih]
    · rw [if_neg (by simp [h0]), if_pos (by simp [h0]), if_neg (by simp [h0]), e0 (by omega),
        List.nil_append, List.cons_append]
      rw [e0 (by omega), List.nil_append] at ih
      rw [← ih]
    · rw [if_neg (by simp [h0]), if_neg (by simp [h0]), if_pos (by simp [h0]), e0 (by omega),
        e1 h0, List.nil_append, List.nil_append]
      rw [e0 (by omega), e1 h0, List.nil_append, List.nil_append] at ih
      rw [← ih]

theorem sumF_filter_zero {F : List ℕ → ℕ} {c : List (List ℕ)} {p : List ℕ → Bool}
    (h : ∀ x ∈ c, p x = true → F x = 0) : sumF F (c.filter p) = 0 :=
  sumF_zero fun x hx => by rw [List.mem_filter] at hx; exact h x hx.1 hx.2

/-- **Completeness** of `codes`. -/
theorem codes_complete {τ : Tup} {c : List (List ℕ)} (hs : c.Pairwise fun a b => ckLe a b = true)
    (hx : ∀ x ∈ c, x.Pairwise (· ≤ ·)) (hst : cstat c = τ) : c ∈ codes τ := by
  subst hst
  set E := c.filter (fun x => decide (rk x = 0))
  set Hs := c.filter (fun x => decide (rk x = 1))
  set Ps := c.filter (fun x => decide (rk x = 2))
  have hsplit := rank_split c hs
  have hsum : ∀ F : List ℕ → ℕ, sumF F c = sumF F E + sumF F Hs + sumF F Ps := fun F => by
    conv => lhs; rw [hsplit]
    simp only [sumF, List.map_append, List.sum_append]
    rfl
  have mE : ∀ x ∈ E, rk x = 0 := fun x hx => by simpa using (List.mem_filter.1 hx).2
  have mH : ∀ x ∈ Hs, rk x = 1 := fun x hx => by simpa using (List.mem_filter.1 hx).2
  have mP : ∀ x ∈ Ps, rk x = 2 := fun x hx => by simpa using (List.mem_filter.1 hx).2
  -- the seven statistics
  have ht : (cstat c).t = E.length := by
    show sumF (fun x => ind x.isEmpty) c = _
    rw [sumF_congr (G := fun x => ind (decide (rk x = 0))) fun x _ => by rw [isEmpty_rk],
      sumF_ind]
  have hh : (cstat c).h = Hs.length := by
    show sumF (fun x => ind (isHc x)) c = _
    rw [sumF_congr (G := fun x => ind (decide (rk x = 1))) fun x _ => by rw [isHc_rk], sumF_ind]
  have hsC : (cstat c).s = Ps.length := by
    show sumF (fun x => ind (isSc x)) c = _
    rw [sumF_congr (G := fun x => ind (decide (rk x = 2))) fun x _ => by rw [isSc_rk], sumF_ind]
  have hP : (cstat c).P = sumF pC Ps := by
    show sumF (sumF fun a => ind (decide (0 < a))) c = _
    rw [sumF_congr (G := pC) fun x _ => (pC_eq x).symm, hsum]
    rw [sumF_zero fun x hx => pC_rk (by rw [mE x hx]; omega),
      sumF_zero fun x hx => pC_rk (by rw [mH x hx]; omega)]
    simp
  have hsm : sumF (sumF id) c = sumF List.sum Ps := by
    rw [sumF_congr (G := List.sum) fun x _ => (sum_eq x).symm, hsum]
    rw [sumF_zero fun x hx => sum_rk (by rw [mE x hx]; omega),
      sumF_zero fun x hx => sum_rk (by rw [mH x hx]; omega)]
    simp
  have hl : (cstat c).l = sumF mx Ps := by
    show sumF (fun x => ind (isMc x)) c = _
    rw [hsum]
    rw [sumF_zero fun x hx => by rw [isMc_rk, mE x hx]; rfl,
      sumF_zero fun x hx => by rw [isMc_rk, mH x hx]; rfl,
      sumF_congr (G := mx) fun x hx => by rw [isMc_rk, mP x hx]; simp [ind, mx]]
    simp
  have hz : sumF (sumF fun a => ind (decide (a = 0))) c = sumF zC Hs + sumF zC Ps := by
    rw [sumF_congr (G := zC) fun x _ => (zC_eq x).symm, hsum,
      sumF_zero fun x hx => zC_rk0 (mE x hx)]
    simp
  have hzH : Hs.length ≤ sumF zC Hs := by
    have := sumF_mono (F := fun _ => 1) (G := zC) Hs fun x hx => by
      obtain ⟨h1, h2⟩ := rk1 (mH x hx); exact zC_pos_of h1 h2
    have e : sumF (fun _ => 1) Hs = Hs.length := by
      clear this; induction Hs with
      | nil => rfl
      | cons a l ih => rw [sumF_cons, ih, List.length_cons]; omega
    omega
  have hzP : sumF mx Ps ≤ sumF zC Ps := sumF_mono Ps fun x _ => by unfold mx; split_ifs <;> omega
  have hpS : sumF pC Ps ≤ sumF List.sum Ps := sumF_mono Ps fun x _ => pC_le_sum x
  have hT : (cstat c).h + (cstat c).l + (cstat c).ρ = sumF zC Hs + sumF zC Ps := by
    show (cstat c).h + (cstat c).l + (sumF (sumF fun a => ind (decide (a = 0))) c - (cstat c).h -
      (cstat c).l) = _
    rw [hz, hh, hl]; omega
  have hD : (cstat c).P + (cstat c).e = sumF List.sum Ps := by
    show (cstat c).P + (sumF (sumF id) c - (cstat c).P) = _
    rw [hsm, hP]; omega
  have hE : E = List.replicate E.length [] := by
    refine List.eq_replicate_iff.2 ⟨rfl, fun x hx => ?_⟩
    have := mE x hx; unfold rk at this; split_ifs at this with h1 <;> first | exact h1 | omega
  unfold codes
  simp only []
  rw [hT, hD, ht, hh, hsC, hl, hP]
  refine List.mem_flatMap.2 ⟨sumF zC Hs, List.mem_range'.2 ⟨sumF zC Hs - Hs.length, by omega,
    by omega⟩, List.mem_flatMap.2 ⟨Hs, ?_, ?_⟩⟩
  · exact genH_complete _ 1 Hs (hs.filter _) (fun x hx => ⟨mH x hx, by
      obtain ⟨h1, -⟩ := rk1 (mH x hx); exact List.length_pos_iff.2 h1⟩) rfl
  · rw [show sumF zC Hs + sumF zC Ps - sumF zC Hs = sumF zC Ps by omega]
    have hg := genP_complete (blocks (sumF zC Hs + sumF zC Ps) (sumF pC Ps) (sumF List.sum Ps))
      Ps.length [] (sumF mx Ps) (sumF zC Ps) (sumF pC Ps) Ps
      (List.pairwise_cons.2 ⟨fun x hx => by
        simp only [ckLe, Bool.or_eq_true, decide_eq_true_eq]
        left; rw [mP x hx]; decide, hs.filter _⟩)
      (fun y hy => ⟨mP y hy, mem_blocks (hx y (List.mem_of_mem_filter hy))
        (rk_two.1 (mP y hy)) (by have := le_sumF zC hy; omega) (le_sumF pC hy)
        (le_sumF List.sum hy)⟩) rfl
    rcases hg with hg | hg
    · have hc : c = List.replicate E.length [] ++ Hs ++ Ps := by rw [← hE]; exact hsplit
      rw [hc]
      exact List.mem_map_of_mem (f := fun Ps => List.replicate E.length [] ++ Hs ++ Ps) hg
    · exact absurd ⟨rfl, rfl, rfl⟩ hg

section Main

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V)

theorem codeOf_sorted (u : V) : (codeOf T u).Pairwise fun a b => ckLe a b = true := by
  classical
  unfold codeOf
  exact List.pairwise_insertionSort _ _

theorem codeOf_inner (u : V) : ∀ x ∈ codeOf T u, x.Pairwise (· ≤ ·) := by
  classical
  intro x hx
  rw [(codeOf_perm T u).mem_iff, List.mem_map] at hx
  obtain ⟨c, -, rfl⟩ := hx
  unfold gcode
  exact List.pairwise_insertionSort _ _

/-- **Shape bridge**: the code of the short tree is listed by `codes (tupOf T u)`, and the short
tree is enumerated by its word. -/
theorem shortT_code (u : V) :
    codeOf T u ∈ codes (tupOf T u) ∧ IsShapeOn T.par (shortT T u) u (wordC (codeOf T u)) :=
  ⟨codes_complete (codeOf_sorted T u) (codeOf_inner T u) (cstat_codeOf T u), shapeOn_shortT T u⟩

end Main

end SevenFifths
