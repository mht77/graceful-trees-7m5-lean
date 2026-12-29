import SFLay

/-!
# The list refinements of `generic` (`source/cut/proof.tex` l.336–382)

Soundness of `Scr.cutR` (the greatest passing saving on `min(I(n', m), cap) - b`), monotonicity of
`ListOK`, and the prefix-mean bound "row `i` has group index at least `I(n', m)_i`".
-/

open Finset

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Scr

/-- Larger list bounds are easier. -/
theorem listOK_mono {d d' : List ℤ} (h : ListOK d) (hl : d.length = d'.length)
    (hle : ∀ j < d.length, d.getD j 0 ≤ d'.getD j 0) : ListOK d' := by
  intro L w hL
  obtain ⟨x, hx, hd⟩ := h L w fun j hj => by
    have := hL j (hl ▸ hj); have := hle j hj; rw [hl]; omega
  exact ⟨x, fun j hj => hx j (hl ▸ hj), fun i hi j hj hij => hd i (hl ▸ hi) j (hl ▸ hj) hij⟩

theorem downOK_spec (d : List ℤ) (k : ℕ) :
    downOK d k ≤ k ∧ (downOK d k = 0 ∨ okL (d.map (· - ((downOK d k : ℕ) : ℤ))) = true) := by
  induction k with
  | zero => exact ⟨le_rfl, Or.inl rfl⟩
  | succ k ih =>
    unfold downOK
    split_ifs with h
    · exact ⟨le_rfl, Or.inr h⟩
    · exact ⟨ih.1.trans (Nat.le_succ k), ih.2⟩

theorem sumZ_eq (l : List ℤ) : sumZ l = l.sum := by
  unfold sumZ; induction l with
  | nil => rfl
  | cons a l ih => simp [List.foldr, ih]

/-- The vector of `cutR`. -/
def cutV (n m cap : ℕ) (avg : Bool) : List ℤ := (List.range n).map fun i =>
  min (cap : ℤ) (if avg then ((((i + 1) * m - 1) / n : ℕ) : ℤ) else (((i + m) - n : ℕ) : ℤ))

theorem cutV_getD {n m cap : ℕ} {avg : Bool} {i : ℕ} (hi : i < n) :
    (cutV n m cap avg).getD i 0 =
      min (cap : ℤ) (if avg then ((((i + 1) * m - 1) / n : ℕ) : ℤ) else (((i + m) - n : ℕ) : ℤ)) := by
  unfold cutV
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem cutV_len (n m cap : ℕ) (avg : Bool) : (cutV n m cap avg).length = n := by
  simp [cutV]

theorem cutV_mono (n m cap : ℕ) (avg : Bool) : (cutV n m cap avg).Pairwise (· ≤ ·) := by
  unfold cutV
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {a b} (h : a < b) => ?_) List.pairwise_lt_range
  refine min_le_min le_rfl ?_
  cases avg
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_le]; omega
  · simp only [↓reduceIte, Nat.cast_le]
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) _)

theorem cutV_nonneg (n m cap : ℕ) (avg : Bool) : ∀ x ∈ cutV n m cap avg, 0 ≤ x := by
  intro x hx
  simp only [cutV, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  refine le_min (by positivity) ?_
  split_ifs <;> positivity

theorem cutV_le (n m cap : ℕ) (avg : Bool) : ∀ x ∈ cutV n m cap avg, x ≤ cap := by
  intro x hx
  simp only [cutV, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact min_le_left _ _

theorem cutR_eq (n m cap : ℕ) (avg : Bool) :
    cutR n m cap avg = if n = 0 ∨ m = 0 then 0 else
      downOK (cutV n m cap avg) ((sumZ (cutV n m cap avg)).toNat / n) := rfl

/-- **`cutR` is sound**: the vector minus the returned saving passes, and the saving is at most
the cap. -/
theorem cutR_spec (n m cap : ℕ) (avg : Bool) :
    ListOK ((cutV n m cap avg).map (· - ((cutR n m cap avg : ℕ) : ℤ))) ∧
      (0 < n → cutR n m cap avg ≤ cap) := by
  rw [cutR_eq]
  split_ifs with h0
  · refine ⟨listOK_nonneg fun x hx => ?_, fun _ => Nat.zero_le _⟩
    simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using cutV_nonneg n m cap avg y hy
  · push Not at h0
    set k := (sumZ (cutV n m cap avg)).toNat / n
    obtain ⟨hk, hor⟩ := downOK_spec (cutV n m cap avg) k
    refine ⟨?_, fun hn => hk.trans ?_⟩
    · rcases hor with h | h
      · rw [h]
        refine listOK_nonneg fun x hx => ?_
        simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        simpa using cutV_nonneg n m cap avg y hy
      · refine okL_sound ?_ h
        rw [List.pairwise_map]
        exact (cutV_mono n m cap avg).imp fun h => by omega
    · have hs : sumZ (cutV n m cap avg) ≤ n * cap := by
        rw [sumZ_eq]
        have := List.sum_le_card_nsmul (cutV n m cap avg) (cap : ℤ) (cutV_le n m cap avg)
        rw [cutV_len] at this
        simpa using this
      have hs0 : 0 ≤ sumZ (cutV n m cap avg) := by
        rw [sumZ_eq]; exact List.sum_nonneg (cutV_nonneg n m cap avg)
      have : (sumZ (cutV n m cap avg)).toNat ≤ n * cap := by omega
      exact Nat.div_le_of_le_mul this

/-- Prefix means of a nondecreasing sequence are at most the overall mean. -/
theorem prefix_mean {f : ℕ → ℕ} {m : ℕ} (hf : ∀ i j, i ≤ j → j < m → f i ≤ f j) {t : ℕ}
    (ht : t ≤ m) : m * ∑ k ∈ range t, f k ≤ t * ∑ k ∈ range m, f k := by
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · simp
  set v := f (t - 1)
  have h1 : ∑ k ∈ range t, f k ≤ t * v := by
    have := sum_le_card_nsmul (range t) f v fun k hk => hf k (t - 1) (by simp at hk; omega) (by omega)
    simpa using this
  have h2 : (m - t) * v ≤ ∑ k ∈ Ico t m, f k := by
    have := card_nsmul_le_sum (Ico t m) f v fun k hk => hf (t - 1) k (by simp at hk; omega)
      (by simp at hk; omega)
    simpa using this
  have h3 : ∑ k ∈ range m, f k = ∑ k ∈ range t, f k + ∑ k ∈ Ico t m, f k := by
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le t) ht, range_eq_Ico]
  rw [h3, Nat.mul_add]
  obtain ⟨d, rfl⟩ : ∃ d, m = t + d := ⟨m - t, by omega⟩
  rw [show t + d - t = d by omega] at h2
  have h4 : d * ∑ k ∈ range t, f k ≤ t * ∑ k ∈ Ico t (t + d), f k := by
    calc d * ∑ k ∈ range t, f k ≤ d * (t * v) := Nat.mul_le_mul_left _ h1
      _ = t * (d * v) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  nlinarith

/-- Rows in nondecreasing group order with prefix counts bounded by the mean: row `i` has group
index at least `I(n', m)_i = ⌊((i+1)m - 1)/n'⌋` (`source/cut/proof.tex` l.365–368). -/
theorem group_index {n m : ℕ} (gr : ℕ → ℕ) (hmono : ∀ i i', i ≤ i' → i' < n → gr i ≤ gr i')
    (hpre : ∀ t ≤ m, m * #((range n).filter (fun i => gr i < t)) ≤ t * n) {i : ℕ} (hi : i < n) :
    ((i + 1) * m - 1) / n ≤ gr i := by
  have hn : 0 < n := by omega
  suffices h : (i + 1) * m - 1 < (gr i + 1) * n by
    have := (Nat.div_lt_iff_lt_mul hn).2 h; omega
  by_cases hj : m ≤ gr i
  · have h1 : (i + 1) * m ≤ n * m := Nat.mul_le_mul_right _ (by omega)
    have h2 : n * m ≤ (gr i + 1) * n := by
      rw [Nat.mul_comm n m]; exact Nat.mul_le_mul_right _ (by omega)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.mul_zero, Nat.zero_sub]; positivity
    · have : 1 ≤ (i + 1) * m := Nat.mul_pos (by omega) hm
      omega
  · push Not at hj
    have hc : i + 1 ≤ #((range n).filter (fun i' => gr i' < gr i + 1)) := by
      have : range (i + 1) ⊆ (range n).filter (fun i' => gr i' < gr i + 1) := fun i' hi' => by
        simp only [mem_range] at hi'
        simp only [mem_filter, mem_range]
        exact ⟨by omega, by have := hmono i' i (by omega) hi; omega⟩
      simpa using card_le_card this
    have h1 := hpre (gr i + 1) (by omega)
    have h2 : m * (i + 1) ≤ m * #((range n).filter (fun i' => gr i' < gr i + 1)) :=
      Nat.mul_le_mul_left m hc
    have h3 : (i + 1) * m = m * (i + 1) := Nat.mul_comm _ _
    have h4 : (i + 1) * m ≤ (gr i + 1) * n := by rw [h3]; exact h2.trans h1
    have h5 : 1 ≤ (gr i + 1) * n := Nat.mul_pos (by omega) hn
    omega

/-- Prefix-mean bounded on `[a, a + n)`: every prefix mean is at most the mean. -/
def PM (f : ℕ → ℕ) (a n : ℕ) : Prop :=
  ∀ t ≤ n, n * ∑ k ∈ Ico a (a + t), f k ≤ t * ∑ k ∈ Ico a (a + n), f k

theorem PM_of_mono {f : ℕ → ℕ} {a n : ℕ} (hf : ∀ i j, a ≤ i → i ≤ j → j < a + n → f i ≤ f j) :
    PM f a n := by
  intro t ht
  have := prefix_mean (f := fun k => f (a + k)) (m := n)
    (fun i j hij hj => hf (a + i) (a + j) (by omega) (by omega) (by omega)) ht
  simpa [sum_Ico_eq_sum_range] using this

theorem pm_arith1 {n1 n2 t SA SB X : ℕ} (hA : n1 * X ≤ t * SA) (hm : n2 * SA ≤ n1 * SB)
    (hX0 : n1 = 0 → X = 0) : (n1 + n2) * X ≤ t * (SA + SB) := by
  rcases Nat.eq_zero_or_pos n1 with h0 | hpos
  · rw [hX0 h0]; simp
  · have h : n1 * (n2 * X) ≤ n1 * (t * SB) := by
      calc n1 * (n2 * X) = n2 * (n1 * X) := by ring
        _ ≤ n2 * (t * SA) := Nat.mul_le_mul_left _ hA
        _ = t * (n2 * SA) := by ring
        _ ≤ t * (n1 * SB) := Nat.mul_le_mul_left _ hm
        _ = n1 * (t * SB) := by ring
    have h' := Nat.le_of_mul_le_mul_left h hpos
    have e1 : (n1 + n2) * X = n1 * X + n2 * X := by ring
    have e2 : t * (SA + SB) = t * SA + t * SB := by ring
    omega

theorem pm_arith2 {n1 s r SA Ps Q : ℕ} (hB : (s + r) * Ps ≤ s * (Ps + Q))
    (hm : (s + r) * SA ≤ n1 * (Ps + Q)) :
    (n1 + (s + r)) * (SA + Ps) ≤ (n1 + s) * (SA + (Ps + Q)) := by
  have hB' : r * Ps ≤ s * Q := by
    have e1 : (s + r) * Ps = s * Ps + r * Ps := by ring
    have e2 : s * (Ps + Q) = s * Ps + s * Q := by ring
    omega
  rcases Nat.eq_zero_or_pos (s + r) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : s = 0 ∧ r = 0 := by omega
    simp only [Nat.add_zero]
    exact Nat.mul_le_mul_left _ (by omega)
  have key : (s + r) * (r * SA) ≤ (s + r) * (n1 * Q) := by
    calc (s + r) * (r * SA) = r * ((s + r) * SA) := by ring
      _ ≤ r * (n1 * (Ps + Q)) := Nat.mul_le_mul_left _ hm
      _ = n1 * (r * Ps) + n1 * (r * Q) := by ring
      _ ≤ n1 * (s * Q) + n1 * (r * Q) := by
        have := Nat.mul_le_mul_left n1 hB'; omega
      _ = (s + r) * (n1 * Q) := by ring
  have key' : r * SA ≤ n1 * Q := Nat.le_of_mul_le_mul_left key hpos
  have e1 : (n1 + (s + r)) * (SA + Ps) = n1 * SA + n1 * Ps + s * SA + s * Ps + r * SA + r * Ps := by
    ring
  have e2 : (n1 + s) * (SA + (Ps + Q)) = n1 * SA + n1 * Ps + n1 * Q + s * SA + s * Ps + s * Q := by
    ring
  omega

/-- **Concatenation**: two prefix-mean bounded blocks with nondecreasing means. -/
theorem PM_append {f : ℕ → ℕ} {a n1 n2 : ℕ} (h1 : PM f a n1) (h2 : PM f (a + n1) n2)
    (hm : n2 * ∑ k ∈ Ico a (a + n1), f k ≤ n1 * ∑ k ∈ Ico (a + n1) (a + n1 + n2), f k) :
    PM f a (n1 + n2) := by
  intro t ht
  have hAB : ∑ k ∈ Ico a (a + (n1 + n2)), f k =
      ∑ k ∈ Ico a (a + n1), f k + ∑ k ∈ Ico (a + n1) (a + n1 + n2), f k := by
    rw [← Nat.add_assoc, sum_Ico_consecutive _ (show a ≤ a + n1 by omega) (by omega)]
  rw [hAB]
  by_cases htA : t ≤ n1
  · exact pm_arith1 (h1 t htA) hm (fun h0 => by
      have : t = 0 := by omega
      subst this; simp)
  · obtain ⟨s', rfl⟩ : ∃ s', t = n1 + s' := ⟨t - n1, by omega⟩
    have hs : s' ≤ n2 := by omega
    have hsplit : ∑ k ∈ Ico a (a + (n1 + s')), f k =
        ∑ k ∈ Ico a (a + n1), f k + ∑ k ∈ Ico (a + n1) (a + n1 + s'), f k := by
      rw [← Nat.add_assoc, sum_Ico_consecutive _ (show a ≤ a + n1 by omega) (by omega)]
    have hB := h2 s' hs
    have hQ : ∑ k ∈ Ico (a + n1) (a + n1 + n2), f k =
        ∑ k ∈ Ico (a + n1) (a + n1 + s'), f k + ∑ k ∈ Ico (a + n1 + s') (a + n1 + n2), f k :=
      (sum_Ico_consecutive _ (by omega) (by omega)).symm
    rw [hsplit]
    rw [hQ] at hB hm ⊢
    obtain ⟨r, rfl⟩ : ∃ r, n2 = s' + r := ⟨n2 - s', by omega⟩
    exact pm_arith2 hB hm

/-! ## The structure of `scr` (for `real_scr`) -/

/-- The forced score of `scr`. -/
def fsc (τ : Tup) : ℤ :=
  let g := formula τ
  let r := rates τ
  let f0 := g + 6 * r.1
  let f1 := if f0 < 8 then max f0 (g + 6 * (max (generic τ) (sp τ) : ℕ)) else f0
  let u := Int.fdiv (13 - g) 6
  if f1 < 8 then
      (if trydesc τ u then max f1 (g + 6 * u)
       else if f1 < 6 ∧ trydesc τ (u - 1) then max f1 (g + 6 * u - 6) else f1)
    else f1

theorem scr_eq (τ : Tup) : scr τ =
    if τ.s = 2 ∧ τ.P = 2 ∧ τ.h = 0 ∧ τ.h + τ.l + τ.ρ ≤ 2 ∧ τ.e ≤ 1 then
      (fsc τ, max (formula τ + 6 * (rates τ).2.1) (fsc τ),
        max (max (formula τ + 6 * (rates τ).2.2) (fsc τ))
          (if τ.h + τ.l + τ.ρ = 0 ∧ τ.e = 0 ∨ τ.e = 1 ∧ τ.l = 1 then formula τ + 6 else formula τ + 12),
        formula τ + 12)
    else if (τ.h, τ.s, τ.P, τ.e, τ.l, τ.ρ) = (1, 1, 1, 0, 0, 1) then
      (fsc τ, max (formula τ + 6 * (rates τ).2.1) (fsc τ),
        max (formula τ + 6 * (rates τ).2.2) (fsc τ), formula τ + 6)
    else
      (fsc τ, max (formula τ + 6 * (rates τ).2.1) (fsc τ),
        max (formula τ + 6 * (rates τ).2.2) (fsc τ), max (formula τ + 6 * (rates τ).2.2) (fsc τ)) := by
  rfl

theorem formula_wt (τ : Tup) (t' : ℕ) : formula (τ.wt t') = formula τ - 2 * τ.t + 2 * t' := by
  unfold formula Tup.wt
  simp only
  push_cast
  ring

theorem wt_self (τ : Tup) : τ.wt τ.t = τ := by cases τ; rfl

theorem generic_wt (τ : Tup) (t' : ℕ) : generic (τ.wt t') = generic τ := rfl
theorem sp_wt (τ : Tup) (t' : ℕ) : sp (τ.wt t') = sp τ := rfl
theorem trydesc_wt (τ : Tup) (t' : ℕ) (S : ℤ) : trydesc (τ.wt t') S = trydesc τ S := rfl

theorem rates_F_nonneg (τ : Tup) : 0 ≤ (rates τ).1 := by
  unfold rates
  simp only
  split_ifs <;> simp only [le_max_iff] <;> omega

/-- Any property closed under `max` and holding for every candidate saving holds for `fsc`. -/
theorem fsc_of (τ : Tup) (Pp : ℤ → Prop) (hmax' : ∀ a b c, Pp a → Pp b → (c = a ∨ c = b) → Pp c)
    (hF : Pp (formula τ + 6 * (rates τ).1)) (hG : Pp (formula τ + 6 * (generic τ : ℤ)))
    (hSp : 0 < sp τ → Pp (formula τ + 6 * (sp τ : ℤ)))
    (hD : ∀ S : ℤ, 0 < S → trydesc τ S = true → Pp (formula τ + 6 * S)) : Pp (fsc τ) := by
  have hmax : ∀ a b, Pp a → Pp b → Pp (max a b) := fun a b ha hb =>
    hmax' a b _ ha hb (by rcases le_total a b with h | h
                          · exact Or.inr (max_eq_right h)
                          · exact Or.inl (max_eq_left h))
  have hF0 := rates_F_nonneg τ
  set g := formula τ with hg
  have hGS : Pp (g + 6 * ((max (generic τ) (sp τ) : ℕ) : ℤ)) := by
    rcases le_total (sp τ) (generic τ) with h | h
    · rw [max_eq_left h]; exact hG
    · rw [max_eq_right h]
      rcases Nat.eq_zero_or_pos (sp τ) with h0 | h0
      · rw [h0]; have : generic τ = 0 := by omega
        rw [this] at hG; exact hG
      · exact hSp h0
  set f0 := g + 6 * (rates τ).1 with hf0
  set f1 := if f0 < 8 then max f0 (g + 6 * ((max (generic τ) (sp τ) : ℕ) : ℤ)) else f0 with hf1
  have P1 : Pp f1 := by rw [hf1]; split_ifs; exacts [hmax _ _ hF hGS, hF]
  have g1 : g ≤ f1 := by
    rw [hf1]; split_ifs
    · exact le_trans (by omega) (le_max_left _ _)
    · omega
  have hmx : ∀ S : ℤ, trydesc τ S = true → Pp (max f1 (g + 6 * S)) := fun S hS => by
    rcases Int.lt_or_le 0 S with hS0 | hS0
    · exact hmax _ _ P1 (hD S hS0 hS)
    · rw [max_eq_left (by omega)]; exact P1
  show Pp (if f1 < 8 then
      (if trydesc τ (Int.fdiv (13 - g) 6) then max f1 (g + 6 * Int.fdiv (13 - g) 6)
       else if f1 < 6 ∧ trydesc τ (Int.fdiv (13 - g) 6 - 1) then
         max f1 (g + 6 * Int.fdiv (13 - g) 6 - 6) else f1) else f1)
  split_ifs with h1 h2 h3
  · exact hmx _ h2
  · have := hmx _ h3.2
    rwa [show g + 6 * (Int.fdiv (13 - g) 6 - 1) = g + 6 * Int.fdiv (13 - g) 6 - 6 by ring] at this
  · exact P1
  · exact P1

theorem scr_fst (σ : Tup) : (scr σ).1 = fsc σ := by rw [scr_eq]; split_ifs <;> rfl

theorem scr_snd (σ : Tup) : (scr σ).2.1 = max (formula σ + 6 * (rates σ).2.1) (fsc σ) := by
  rw [scr_eq]; split_ifs <;> rfl

theorem scr_trd (σ : Tup) : (scr σ).2.2.1 =
    if σ.s = 2 ∧ σ.P = 2 ∧ σ.h = 0 ∧ σ.h + σ.l + σ.ρ ≤ 2 ∧ σ.e ≤ 1 then
      max (max (formula σ + 6 * (rates σ).2.2) (fsc σ))
        (if σ.h + σ.l + σ.ρ = 0 ∧ σ.e = 0 ∨ σ.e = 1 ∧ σ.l = 1 then formula σ + 6 else formula σ + 12)
    else max (formula σ + 6 * (rates σ).2.2) (fsc σ) := by
  rw [scr_eq]; split_ifs <;> rfl

theorem scr_fth (σ : Tup) : (scr σ).2.2.2 =
    if σ.s = 2 ∧ σ.P = 2 ∧ σ.h = 0 ∧ σ.h + σ.l + σ.ρ ≤ 2 ∧ σ.e ≤ 1 then formula σ + 12
    else if (σ.h, σ.s, σ.P, σ.e, σ.l, σ.ρ) = (1, 1, 1, 0, 0, 1) then formula σ + 6
    else max (formula σ + 6 * (rates σ).2.2) (fsc σ) := by
  rw [scr_eq]; split_ifs <;> rfl

theorem max_cases (a b : ℤ) : max a b = a ∨ max a b = b := by
  rcases le_total a b with h | h
  · exact Or.inr (max_eq_right h)
  · exact Or.inl (max_eq_left h)

theorem scr_snd_cases (σ : Tup) :
    (scr σ).2.1 = formula σ + 6 * (rates σ).2.1 ∨ (scr σ).2.1 = fsc σ := by
  rw [scr_snd]; exact max_cases _ _

theorem scr_trd_cases (σ : Tup) :
    (scr σ).2.2.1 = formula σ + 6 * (rates σ).2.2 ∨ (scr σ).2.2.1 = fsc σ ∨
    ((σ.s = 2 ∧ σ.P = 2 ∧ σ.h = 0 ∧ σ.h + σ.l + σ.ρ ≤ 2 ∧ σ.e ≤ 1) ∧
      (((σ.l + σ.ρ = 0 ∧ σ.e = 0 ∨ σ.e = 1 ∧ σ.l = 1) ∧ (scr σ).2.2.1 = formula σ + 6) ∨
       (¬ (σ.l + σ.ρ = 0 ∧ σ.e = 0 ∨ σ.e = 1 ∧ σ.l = 1) ∧ (scr σ).2.2.1 = formula σ + 12))) := by
  rw [scr_trd]
  split_ifs with h1 h2
  · rcases max_cases (max (formula σ + 6 * (rates σ).2.2) (fsc σ)) (formula σ + 6) with e | e <;>
      rw [e]
    · rcases max_cases (formula σ + 6 * (rates σ).2.2) (fsc σ) with e' | e' <;> rw [e'] <;> simp
    · exact Or.inr (Or.inr ⟨h1, Or.inl ⟨by have := h1.2.2.1; omega, rfl⟩⟩)
  · rcases max_cases (max (formula σ + 6 * (rates σ).2.2) (fsc σ)) (formula σ + 12) with e | e <;>
      rw [e]
    · rcases max_cases (formula σ + 6 * (rates σ).2.2) (fsc σ) with e' | e' <;> rw [e'] <;> simp
    · exact Or.inr (Or.inr ⟨h1, Or.inr ⟨by have := h1.2.2.1; omega, rfl⟩⟩)
  · rcases max_cases (formula σ + 6 * (rates σ).2.2) (fsc σ) with e' | e' <;> rw [e'] <;> simp

theorem scr_fth_cases (σ : Tup) :
    ((σ.s = 2 ∧ σ.P = 2 ∧ σ.h = 0 ∧ σ.h + σ.l + σ.ρ ≤ 2 ∧ σ.e ≤ 1) ∧
      (scr σ).2.2.2 = formula σ + 12) ∨
    ((σ.h, σ.s, σ.P, σ.e, σ.l, σ.ρ) = (1, 1, 1, 0, 0, 1) ∧ (scr σ).2.2.2 = formula σ + 6) ∨
    ((scr σ).2.2.2 = formula σ + 6 * (rates σ).2.2 ∨ (scr σ).2.2.2 = fsc σ) := by
  rw [scr_fth]
  split_ifs with h1 h2
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨h2, rfl⟩)
  · exact Or.inr (Or.inr (max_cases _ _))

theorem ite_ge {c : Prop} [Decidable c] (a x : ℤ) : a ≤ if c then max a x else a := by
  split_ifs <;> simp

theorem rates_F0_le (τ : Tup) :
    max ((((τ.h + τ.P) / 3 : ℕ) : ℤ) - (if τ.P = 1 ∧ τ.h % 3 = 2 ∧
        τ.h + τ.l + τ.ρ + τ.e + τ.t > τ.h then 1 else 0))
      (max ((τ.h / 3 + min (τ.P - 1) (min ((τ.P - 1 + (τ.h - 2 * (τ.h / 3))) / 2)
        (τ.P / 3 + (τ.h - 2 * (τ.h / 3)))) : ℕ) : ℤ)
       (((τ.s - τ.l) / 3 + min (τ.P - 1) (min ((τ.P - 1 + (τ.h + 1) / 2) / 2)
        ((τ.P - τ.e) / 3 + (τ.h + 1) / 2)) : ℕ) : ℤ)) ≤ (rates τ).1 := by
  unfold rates
  simp only
  refine le_trans ?_ (ite_ge _ _)
  refine le_trans ?_ (ite_ge _ _)
  refine le_trans ?_ (ite_ge _ _)
  refine le_trans ?_ (ite_ge _ _)
  refine le_trans ?_ (ite_ge _ _)
  exact le_rfl

theorem rates_F_ge (τ : Tup) :
    ((τ.h + τ.P) / 3 : ℕ) - (1 : ℤ) ≤ (rates τ).1 ∧
    (¬ (τ.P = 1 ∧ τ.h % 3 = 2) → (((τ.h + τ.P) / 3 : ℕ) : ℤ) ≤ (rates τ).1) ∧
    ((τ.h / 3 + min (τ.P - 1) (min ((τ.P - 1 + (τ.h - 2 * (τ.h / 3))) / 2)
      (τ.P / 3 + (τ.h - 2 * (τ.h / 3)))) : ℕ) : ℤ) ≤ (rates τ).1 := by
  have hF0 := rates_F0_le τ
  refine ⟨?_, fun h => ?_, ?_⟩
  · refine le_trans ?_ hF0; refine le_trans ?_ (le_max_left _ _); split_ifs <;> omega
  · refine le_trans ?_ hF0; refine le_trans ?_ (le_max_left _ _); rw [if_neg (by omega)]; omega
  · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hF0

/-- First saving of [F] (`cut_E`): `e + ℓ + ρ ≥ s + 8` forces score eight. -/
theorem cutE_arith (τ : Tup) (hE : τ.s + 8 ≤ τ.e + τ.l + τ.ρ) : 8 ≤ formula τ + 6 * (rates τ).1 := by
  obtain ⟨h1, h2, -⟩ := rates_F_ge τ
  unfold formula
  simp only
  split_ifs <;> push_cast <;> omega

/-- Trailing bound of [F] (`cut_E3`): `P ≥ 3`, `e + min(h, P) ≥ s + 5` forces score eight. -/
theorem cutE3_arith (τ : Tup) (hP : 3 ≤ τ.P) (hE : τ.s + 5 ≤ τ.e + min τ.h τ.P) :
    8 ≤ formula τ + 6 * (rates τ).1 := by
  obtain ⟨-, -, h3⟩ := rates_F_ge τ
  unfold formula
  simp only
  split_ifs <;> push_cast at h3 ⊢ <;> omega

end Scr

end SevenFifths
