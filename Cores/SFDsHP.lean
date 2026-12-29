import SFScLay

/-!
# List lemmas for the last leaves (`high.tex`, "Placing the last leaves")

Leaves of the centre `c` from `A`, of the centre `p = c + Δ` from `B`: distinct positions and
no `y = y' + Δ` for `y` at `c`, `y'` at `p`. `pickOne`: one leaf at `c`, `β` at `p`;
`pickTwo`: two leaves at `c`, one at `p`. `T` is the start of the top interval, `H ≤ T + Δ`.
-/

open Finset

namespace SevenFifths

namespace HP

theorem pickOne {A B : Finset ℕ} {Δ β H T : ℕ} (hΔ : 0 < Δ) (hA : ∀ y ∈ A, y < H)
    (hB : ∀ y ∈ B, y < H) (hT : H ≤ T + Δ)
    (h : (1 ≤ #A ∧ β + 2 ≤ #B) ∨ (β + 1 ≤ #A ∧ β + 1 ≤ #B) ∨
      (1 ≤ #A ∧ β + 1 ≤ #(B.filter (T ≤ ·))) ∨
      (β = 2 ∧ 2 ≤ #A ∧ 3 ≤ #B ∧ 2 ≤ #(B.filter (T ≤ ·)))) :
    ∃ y ∈ A, ∃ Yb ⊆ B, #Yb = β ∧ y ∉ Yb ∧ ∀ y' ∈ Yb, y ≠ y' + Δ := by
  classical
  set E : ℕ → Finset ℕ := fun y => B.filter fun b => b ≠ y ∧ b + Δ ≠ y with hE
  suffices ∃ y ∈ A, β ≤ #(E y) by
    obtain ⟨y, hy, hc⟩ := this
    obtain ⟨Yb, hs, hc'⟩ := exists_subset_card_eq hc
    refine ⟨y, hy, Yb, hs.trans (filter_subset _ _), hc', fun h => ?_, fun y' h' e => ?_⟩
    · have := (mem_filter.1 (hs h)).2.1; exact this rfl
    · have := (mem_filter.1 (hs h')).2.2; exact this e.symm
  have two : ∀ y, #B ≤ #(E y) + 2 := fun y => by
    have : B ⊆ E y ∪ {y, y - Δ} := fun b hb => by
      by_cases h1 : b ≠ y ∧ b + Δ ≠ y
      · exact mem_union_left _ (mem_filter.2 ⟨hb, h1⟩)
      · refine mem_union_right _ ?_; simp only [mem_insert, mem_singleton]; omega
    exact (card_le_card this).trans ((card_union_le _ _).trans (by
      have := card_le_two (a := y) (b := y - Δ); omega))
  have one : ∀ y, (y ∉ B ∨ y - Δ ∉ B ∨ y < Δ) → #B ≤ #(E y) + 1 := fun y hy => by
    rcases hy with hy | hy | hy
    · have : B ⊆ E y ∪ {y - Δ} := fun b hb => by
        by_cases h1 : b ≠ y ∧ b + Δ ≠ y
        · exact mem_union_left _ (mem_filter.2 ⟨hb, h1⟩)
        · refine mem_union_right _ ?_; simp only [mem_singleton]
          rcases not_and_or.1 h1 with h | h
          · exact absurd (by push Not at h; exact h ▸ hb) hy
          · omega
      exact (card_le_card this).trans ((card_union_le _ _).trans (by simp))
    · have : B ⊆ E y ∪ {y} := fun b hb => by
        by_cases h1 : b ≠ y ∧ b + Δ ≠ y
        · exact mem_union_left _ (mem_filter.2 ⟨hb, h1⟩)
        · refine mem_union_right _ ?_; simp only [mem_singleton]
          rcases not_and_or.1 h1 with h | h
          · push Not at h; exact h
          · push Not at h; exact absurd (by rw [show b = y - Δ by omega] at hb; exact hb) hy
      exact (card_le_card this).trans ((card_union_le _ _).trans (by simp))
    · have : B ⊆ E y ∪ {y} := fun b hb => by
        by_cases h1 : b ≠ y ∧ b + Δ ≠ y
        · exact mem_union_left _ (mem_filter.2 ⟨hb, h1⟩)
        · refine mem_union_right _ ?_; simp only [mem_singleton]; omega
      exact (card_le_card this).trans ((card_union_le _ _).trans (by simp))
  -- killers: `y ∈ B` with `y - Δ ∈ B` and `Δ ≤ y`
  have kill : ∀ K ⊆ B, 1 ≤ #B → (∀ y ∈ K, Δ ≤ y ∧ y - Δ ∈ B) → #K + 1 ≤ #B := fun K hK hB1 hk => by
    rcases K.eq_empty_or_nonempty with e | hne
    · rw [e, card_empty]; omega
    · obtain ⟨y, hy⟩ := hne
      have hBne : B.Nonempty := ⟨y, hK hy⟩
      have : K ⊆ B.erase (B.min' hBne) := fun x hx => mem_erase.2 ⟨fun e => by
        have := B.min'_le (x - Δ) (hk x hx).2; have := (hk x hx).1; omega, hK hx⟩
      have := card_le_card this; rw [card_erase_of_mem (min'_mem _ _)] at this
      have : 1 ≤ #B := card_pos.2 hBne; omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, h1, h2, h3⟩
  · obtain ⟨y, hy⟩ := card_pos.1 (show 0 < #A by omega); exact ⟨y, hy, by have := two y; omega⟩
  · by_cases hb : β + 2 ≤ #B
    · obtain ⟨y, hy⟩ := card_pos.1 (show 0 < #A by omega); exact ⟨y, hy, by have := two y; omega⟩
    by_contra hn; push Not at hn
    have hk : ∀ y ∈ A, Δ ≤ y ∧ y ∈ B ∧ y - Δ ∈ B := fun y hy => by
      by_contra hc
      have := one y (by
        by_contra hc'; push Not at hc'; exact hc ⟨by omega, hc'.1, hc'.2.1⟩)
      have := hn y hy; omega
    have := kill (A.filter (· ∈ B)) (fun x hx => (mem_filter.1 hx).2) (by omega)
      (fun y hy => ⟨(hk y (mem_filter.1 hy).1).1, (hk y (mem_filter.1 hy).1).2.2⟩)
    have e : A.filter (· ∈ B) = A := filter_true_of_mem fun y hy => (hk y hy).2.1
    rw [e] at this; omega
  · obtain ⟨y, hy⟩ := card_pos.1 (show 0 < #A by omega)
    refine ⟨y, hy, ?_⟩
    have : (B.filter (T ≤ ·)).erase y ⊆ E y := fun b hb => by
      simp only [mem_erase, mem_filter] at hb
      have := hA y hy
      exact mem_filter.2 ⟨hb.2.1, hb.1, by omega⟩
    have := card_le_card this
    have := pred_card_le_card_erase (s := B.filter (T ≤ ·)) (a := y)
    omega
  · by_cases hb : 4 ≤ #B
    · obtain ⟨y, hy⟩ := card_pos.1 (show 0 < #A by omega); exact ⟨y, hy, by have := two y; omega⟩
    by_contra hn; push Not at hn
    have hk : ∀ y ∈ A, Δ ≤ y ∧ y ∈ B ∧ y - Δ ∈ B := fun y hy => by
      by_contra hc
      have := one y (by
        by_contra hc'; push Not at hc'; exact hc ⟨by omega, hc'.1, hc'.2.1⟩)
      have := hn y hy; omega
    obtain ⟨y1, h1A, y2, h2A, h12⟩ := one_lt_card.1 (show 1 < #A by omega)
    wlog hlt : y1 < y2 generalizing y1 y2
    · exact this y2 h2A y1 h1A (Ne.symm h12) (by omega)
    obtain ⟨d1, b1, c1⟩ := hk y1 h1A
    obtain ⟨d2, b2, c2⟩ := hk y2 h2A
    have hB3 : #B = 3 := by omega
    have hsub : ({y1 - Δ, y1, y2} : Finset ℕ) = B := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hB3, card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
          card_singleton]
    have hy2 : y2 - Δ = y1 := by
      have := hsub ▸ c2; simp only [mem_insert, mem_singleton] at this; omega
    have hT2 := h3
    have hsubT : B.filter (T ≤ ·) ⊆ ({y1 - Δ, y1, y2} : Finset ℕ) := hsub ▸ filter_subset _ _
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < #(B.filter (T ≤ ·)) by omega)
    have hu' := hsubT hu; have hv' := hsubT hv
    have tu := (mem_filter.1 hu).2; have tv := (mem_filter.1 hv).2
    have Hu := hB u (mem_filter.1 hu).1; have Hv := hB v (mem_filter.1 hv).1
    simp only [mem_insert, mem_singleton] at hu' hv'
    clear two one kill hn hk hsubT hsub
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> omega

theorem pickTwo {A B : Finset ℕ} {Δ H T : ℕ} (hΔ : 0 < Δ) (hA : ∀ y ∈ A, y < H) (hT : H ≤ T + Δ)
    (h : (3 ≤ #A ∧ 3 ≤ #B) ∨ (2 ≤ #A ∧ 3 ≤ #(B.filter (T ≤ ·))) ∨
      (2 ≤ #A ∧ 2 ≤ #(B.filter (T ≤ ·)) ∧ ∃ y ∈ A, y < T)) :
    ∃ y1 ∈ A, ∃ y2 ∈ A, y1 ≠ y2 ∧ ∃ y' ∈ B, y' ≠ y1 ∧ y' ≠ y2 ∧ y' + Δ ≠ y1 ∧ y' + Δ ≠ y2 := by
  classical
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, y1, hy1, hy1T⟩
  · by_cases h4 : 4 ≤ #A
    · obtain ⟨y', hy'⟩ := card_pos.1 (show 0 < #B by omega)
      have : 2 ≤ #((A.erase y').erase (y' + Δ)) := by
        have := pred_card_le_card_erase (s := A) (a := y')
        have := pred_card_le_card_erase (s := A.erase y') (a := y' + Δ); omega
      obtain ⟨y1, hy1, y2, hy2, h12⟩ := one_lt_card.1 (show 1 < _ by exact this)
      simp only [mem_erase] at hy1 hy2
      exact ⟨y1, hy1.2.2, y2, hy2.2.2, h12, y', hy', Ne.symm hy1.2.1, Ne.symm hy2.2.1,
        Ne.symm hy1.1, Ne.symm hy2.1⟩
    have hAne : A.Nonempty := card_pos.1 (by omega)
    have hk : #(B.filter (fun y' => y' ∈ A ∧ y' + Δ ∈ A)) ≤ 2 := by
      have : B.filter (fun y' => y' ∈ A ∧ y' + Δ ∈ A) ⊆ A.erase (A.max' hAne) := fun x hx => by
        simp only [mem_filter] at hx
        refine mem_erase.2 ⟨fun e => ?_, hx.2.1⟩
        have := A.le_max' _ hx.2.2
        omega
      have := card_le_card this; rw [card_erase_of_mem (max'_mem _ _)] at this; omega
    obtain ⟨y', hy'⟩ : (B.filter (fun y' => ¬ (y' ∈ A ∧ y' + Δ ∈ A))).Nonempty := card_pos.1 (by
      have := card_filter_add_card_filter_not (s := B) (fun y' => y' ∈ A ∧ y' + Δ ∈ A); omega)
    simp only [mem_filter] at hy'
    have : 2 ≤ #((A.erase y').erase (y' + Δ)) := by
      have e1 := pred_card_le_card_erase (s := A) (a := y')
      have e2 := pred_card_le_card_erase (s := A.erase y') (a := y' + Δ)
      by_cases a1 : y' ∈ A
      · have : y' + Δ ∉ A.erase y' := fun h => hy'.2 ⟨a1, (mem_erase.1 h).2⟩
        rw [erase_eq_of_notMem this]; omega
      · rw [erase_eq_of_notMem a1]
        have := pred_card_le_card_erase (s := A) (a := y' + Δ); omega
    obtain ⟨y1, hy1, y2, hy2, h12⟩ := one_lt_card.1 (show 1 < _ by exact this)
    simp only [mem_erase] at hy1 hy2
    exact ⟨y1, hy1.2.2, y2, hy2.2.2, h12, y', hy'.1, Ne.symm hy1.2.1, Ne.symm hy2.2.1,
      Ne.symm hy1.1, Ne.symm hy2.1⟩
  · obtain ⟨y1, hy1, y2, hy2, h12⟩ := one_lt_card.1 (show 1 < #A by omega)
    have : 1 ≤ #(((B.filter (T ≤ ·)).erase y1).erase y2) := by
      have := pred_card_le_card_erase (s := B.filter (T ≤ ·)) (a := y1)
      have := pred_card_le_card_erase (s := (B.filter (T ≤ ·)).erase y1) (a := y2); omega
    obtain ⟨y', hy'⟩ := card_pos.1 this
    simp only [mem_erase, mem_filter] at hy'
    have := hA y1 hy1; have := hA y2 hy2
    exact ⟨y1, hy1, y2, hy2, h12, y', hy'.2.2.1, hy'.2.1, hy'.1, by omega, by omega⟩
  · obtain ⟨y2, hy2, h12⟩ := exists_mem_ne (show 1 < #A by omega) y1
    have : 1 ≤ #((B.filter (T ≤ ·)).erase y2) := by
      have := pred_card_le_card_erase (s := B.filter (T ≤ ·)) (a := y2); omega
    obtain ⟨y', hy'⟩ := card_pos.1 this
    simp only [mem_erase, mem_filter] at hy'
    have := hA y1 hy1; have := hA y2 hy2
    exact ⟨y1, hy1, y2, hy2, Ne.symm h12, y', hy'.2.1, by omega, hy'.1, by omega, by omega⟩

end HP

end SevenFifths
