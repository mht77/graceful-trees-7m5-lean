import SFDsD4

/-!
# [R] Theorem 1 glue: tree-free list tools

`listOK_count` (a vector whose sorted values dominate a sorted passing vector passes),
`sum_prefix` (monotone offsets: the first rows minimise sums), `blk` (block layouts).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace DsD

theorem countP_le_of_sorted {d : List ℤ} (hs : d.Pairwise (· ≤ ·)) {k : ℕ} {x : ℤ}
    (hk : k < d.length) (hx : x < d.getD k 0) : d.countP (· ≤ x) ≤ k := by
  have hsplit : (d.take k ++ d.drop k).countP (· ≤ x) =
      (d.take k).countP (· ≤ x) + (d.drop k).countP (· ≤ x) := List.countP_append
  rw [List.take_append_drop] at hsplit
  have hd : (d.drop k).countP (· ≤ x) = 0 := by
    rw [List.countP_eq_zero]
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rw [List.getElem_drop]
    simp only [List.length_drop] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hx
    have : d[k] ≤ d[k + i] := by
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; exact le_rfl
      · exact List.pairwise_iff_getElem.1 hs k (k + i) hk (by omega) (by omega)
    simp only [decide_eq_true_eq]; omega
  have ht : (d.take k).countP (· ≤ x) ≤ k := (List.countP_le_length).trans (by simp)
  omega

/-- **Counting form of the list test**: values whose counts below every level are at most those of
a sorted passing vector pass. -/
theorem listOK_count {d : List ℤ} {D : ℕ} (hs : d.Pairwise (· ≤ ·)) (hd : Scr.ListOK d)
    (hl : d.length = D) (w : ℕ → ℤ)
    (hc : ∀ x : ℤ, #((range D).filter (fun l => w l ≤ x)) ≤ d.countP (· ≤ x)) :
    Scr.ListOK ((List.range D).map w) := by
  classical
  set σ := enumOf (range D) w with hσ
  have hE : IsEnum (range D) σ := enumOf_enum (range D) w
  have hE' : IsEnum (range d.length) σ := by rw [hl]; exact hE
  have h1 := Scr.listOK_reindex hd hE'
  refine Scr.listOK_mono h1 (by simp [hl]) fun i hi => ?_
  simp only [List.length_map, List.length_range] at hi
  rw [Scr.getD_map_range _ hi, Scr.getD_map_range _ (by omega)]
  have hσi : σ i < D := by have := hE.lt i (mem_range.2 (by omega)); rwa [card_range] at this
  by_contra hlt
  push Not at hlt
  have hA : #((range D).filter (σ · < σ i + 1)) = σ i + 1 :=
    hE.card_filter_lt (by rw [card_range]; omega)
  have hsub : (range D).filter (σ · < σ i + 1) ⊆ (range D).filter (fun l => w l ≤ w i) :=
    fun l hl' => by
      simp only [mem_filter, mem_range] at hl' ⊢
      refine ⟨hl'.1, ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hl'.2) with h | h
      · exact enumOf_le (S := range D) (κ := w) (mem_range.2 hl'.1) (mem_range.2 (by omega)) h
      · rw [hE.inj l (mem_range.2 hl'.1) i (mem_range.2 (by omega)) h]
  have h2 := (card_le_card hsub).trans (hc (w i))
  have h3 := countP_le_of_sorted hs (show σ i < d.length by omega) hlt
  omega

/-- **Monotone offsets**: the first `#A` rows have the least sum among sets of rows. -/
theorem sum_prefix {F n : ℕ} {off : ℕ → ℕ}
    (hmono : ∀ t t', t ≤ t' → t' < n → off (F + t) ≤ off (F + t')) :
    ∀ A : Finset ℕ, A ⊆ Ico F (F + n) → ∑ t ∈ range #A, off (F + t) ≤ ∑ a ∈ A, off a := by
  intro A
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert x A hlt ih =>
    intro hA
    have hx : x ∉ A := fun h => lt_irrefl _ (hlt x h)
    rw [card_insert_of_notMem hx, sum_insert hx, sum_range_succ]
    have h1 := ih fun a ha => hA (mem_insert_of_mem ha)
    have hxI := mem_Ico.1 (hA (mem_insert_self x A))
    have h2 : #A ≤ x - F := by
      have : A ⊆ Ico F x := fun a ha => mem_Ico.2 ⟨(mem_Ico.1 (hA (mem_insert_of_mem ha))).1,
        hlt a ha⟩
      simpa using card_le_card this
    have h3 := hmono #A (x - F) h2 (by omega)
    rw [show F + (x - F) = x by omega] at h3
    omega

/-- Block start of part `p` for part lengths `len`. -/
def bs (len : ℕ → ℕ) (p : ℕ) : ℕ := ∑ q ∈ range p, len q

/-- The part containing position `r` (number of parts ending at or before `r`). -/
def bp (len : ℕ → ℕ) (n r : ℕ) : ℕ := #((range n).filter fun q => bs len (q + 1) ≤ r)

theorem bs_mono (len : ℕ → ℕ) {p p' : ℕ} (h : p ≤ p') : bs len p ≤ bs len p' :=
  sum_le_sum_of_subset (range_subset_range.2 h)

theorem bs_succ (len : ℕ → ℕ) (p : ℕ) : bs len (p + 1) = bs len p + len p := sum_range_succ _ _

theorem bp_blk (len : ℕ → ℕ) {n p i : ℕ} (hp : p < n) (hi : i < len p) :
    bp len n (bs len p + i) = p := by
  unfold bp
  have : (range n).filter (fun q => bs len (q + 1) ≤ bs len p + i) = range p := by
    ext q; simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3; push Not at h3
      have := bs_mono len (show p + 1 ≤ q + 1 by omega); rw [bs_succ] at this; omega
    · intro h; exact ⟨by omega, (bs_mono len (show q + 1 ≤ p by omega)).trans (Nat.le_add_right _ _)⟩
  rw [this, card_range]

theorem bp_mono (len : ℕ → ℕ) (n : ℕ) {r r' : ℕ} (h : r ≤ r') : bp len n r ≤ bp len n r' := by
  unfold bp
  exact card_le_card fun q hq => by simp only [mem_filter] at hq ⊢; exact ⟨hq.1, by omega⟩

theorem bp_lt (len : ℕ → ℕ) {n r : ℕ} (hr : r < bs len n) : bp len n r < n := by
  unfold bp
  have h : #((range n).filter fun q => bs len (q + 1) ≤ r) < #(range n) := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _, fun e => ?_⟩)
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp [bs] at hr
    have : n - 1 ∈ (range n).filter (fun q => bs len (q + 1) ≤ r) := by
      rw [e]; exact mem_range.2 (by omega)
    simp only [mem_filter, mem_range] at this
    rw [show n - 1 + 1 = n by omega] at this; omega
  rwa [card_range] at h

/-- Every position lies in its part. -/
theorem bp_spec (len : ℕ → ℕ) {n r : ℕ} (hr : r < bs len n) :
    bs len (bp len n r) ≤ r ∧ r < bs len (bp len n r + 1) := by
  set p := bp len n r with hp
  have hpn := bp_lt len hr
  have hsub : ∀ q < n, bs len (q + 1) ≤ r ↔ q < p := by
    intro q hq
    constructor
    · intro h
      by_contra h'; push Not at h'
      have : range p ⊆ ((range n).filter fun q => bs len (q + 1) ≤ r).erase q := by
        intro q' hq'
        simp only [mem_erase, mem_filter, mem_range] at hq' ⊢
        exact ⟨by omega, by omega, (bs_mono len (show q' + 1 ≤ q + 1 by omega)).trans h⟩
      have := card_le_card this
      have hq' : q ∈ (range n).filter (fun q => bs len (q + 1) ≤ r) := mem_filter.2 ⟨mem_range.2 hq, h⟩
      have hpos := card_pos.2 ⟨q, hq'⟩
      rw [card_range, card_erase_of_mem hq'] at this
      unfold bp at hp; omega
    · intro h
      by_contra h'; push Not at h'
      have : (range n).filter (fun q => bs len (q + 1) ≤ r) ⊆ range q := by
        intro q' hq'
        simp only [mem_filter, mem_range] at hq' ⊢
        by_contra h''; push Not at h''
        have := bs_mono len (show q + 1 ≤ q' + 1 by omega); omega
      have := card_le_card this
      rw [card_range] at this; unfold bp at hp; omega
  constructor
  · rcases Nat.eq_zero_or_pos p with h | h
    · rw [h]; simp [bs]
    · have := (hsub (p - 1) (by omega)).2 (by omega)
      rwa [show p - 1 + 1 = p by omega] at this
  · by_contra h; push Not at h
    exact lt_irrefl _ ((hsub p hpn).1 h)

end DsD

end SevenFifths
