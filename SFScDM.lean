import SFScVY

/-!
# Lemma `double` with the leaf at the double parent (`source-18b/fifth/proof.tex` l.614–683)

Tuple `(1, 1, 1, 0, 1, 0, t)`: one height-one parent with one bare child, one mixed height-two
parent with a bare child and a centre carrying one leaf. Profile `(4, 3 + t)`.
`DM.place`: single parent at `l`, double parent at `r` (first two permitted), `c` least at `l`,
the greatest permitted first position `b` at `r` for the centre; when no third position is left
(`q = 0`, `l = 0`, `r = 1`) explicit placements (not those of the source).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace DM

/-- Double parent `v` (bare child `a`, centre `b` with leaf `y`), single parent `w` (child
`c`). -/
theorem mk {q : ℕ} {G : Finset ℕ} {X Y v w a b c y : ℕ}
    (hp : v ≠ w ∧ v < Y ∧ w < Y ∧ v ∉ G ∧ w ∉ G) (hy : y < Y ∧ y ≠ v ∧ y ≠ w)
    (hx : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ q + 1 ≤ a ∧ q + 1 ≤ b ∧ q + 1 ≤ c ∧ a < q + X ∧ b < q + X ∧
      c < q + X)
    (hg : a + v ∉ G ∧ b + v ∉ G ∧ c + w ∉ G ∧ y + b ∉ G)
    (hs : a + v ≠ v ∧ a + v ≠ w ∧ b + v ≠ v ∧ b + v ≠ w ∧ c + w ≠ v ∧ c + w ≠ w ∧ y + b ≠ v ∧
      y + b ≠ w ∧ a + v ≠ b + v ∧ a + v ≠ c + w ∧ a + v ≠ y + b ∧ b + v ≠ c + w ∧
      b + v ≠ y + b ∧ c + w ≠ y + b) :
    Lay2 q G X Y 0 2 3 1 (fun r => if r = 0 then 0 else 1) (fun _ => 2) (fun _ => 0)
      (fun i => if i = 0 then w else v) (fun r => if r = 0 then c else if r = 1 then a else b)
      (fun _ => y) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  obtain ⟨y1, y2, y3⟩ := hy
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := hx
  obtain ⟨g1, g2, g3, g4⟩ := hg
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14⟩ := hs
  refine
    { pp_lt := fun r hr => by split_ifs <;> omega
      lc_lt := fun _ _ => by omega
      dl_lt := fun j hj => absurd hj (by omega)
      dl_inj := fun j hj => absurd hj (by omega)
      dl_G := fun j hj => absurd hj (by omega)
      dl_yp := fun j hj => absurd hj (by omega)
      dl_lp := fun j hj => absurd hj (by omega)
      yp_lt := fun i hi => ?_
      yp_inj := fun i hi i' hi' e => ?_
      yp_G := fun i hi => ?_
      yp_lp := fun i hi l hl' => ?_
      yp_row := fun i hi r hr => ?_
      yp_lf := fun i hi l hl' => ?_
      xp_rng := fun r hr => ?_
      xp_inj := fun r hr r' hr' e => ?_
      row_inj := fun r hr r' hr' e => ?_
      row_G := fun r hr => ?_
      row_lf := fun r hr l hl' => ?_
      lp_lt := fun l hl' => y1
      lp_inj := fun l hl' l' hl'' _ => by omega
      lf_inj := fun l hl' l' hl'' _ => by omega
      lf_G := fun l hl' => g4 }
  · interval_cases i <;> simp <;> omega
  · interval_cases i <;> interval_cases i' <;> simp at e ⊢ <;> omega
  · interval_cases i <;> simp <;> assumption
  · interval_cases i <;> simp <;> omega
  · interval_cases i <;> interval_cases r <;> simp <;> omega
  · interval_cases i <;> simp <;> omega
  · interval_cases r <;> simp <;> omega
  · interval_cases r <;> interval_cases r' <;> simp at e ⊢ <;> omega
  · interval_cases r <;> interval_cases r' <;> simp at e ⊢ <;> omega
  · interval_cases r <;> simp <;> assumption
  · interval_cases r <;> simp <;> omega

/-- Parents `v, w ≤ m` (double, single), rows `a < b` at `v` and `c < b` at `w`, all sums above
`m`; every value below `m` other than the parents is a guard. -/
def Pre (q K : ℕ) (G : Finset ℕ) (v w a b c m : ℕ) : Prop :=
  v ≤ m ∧ w ≤ m ∧ (v = m ∨ w = m) ∧ v ≠ w ∧ v ∉ G ∧ w ∉ G ∧ q + 1 ≤ a ∧ q + 1 ≤ c ∧ a < b ∧
    c < b ∧ a ≠ c ∧ b ≤ q + K + 3 ∧ m < a + v ∧ m < b + v ∧ m < c + w ∧ a + v ∉ G ∧
    b + v ∉ G ∧ c + w ∉ G ∧ a + v ≠ c + w ∧ b + v ≠ c + w ∧
    ∀ n < m, n ≠ v → n ≠ w → n ∈ G

set_option maxHeartbeats 1000000 in
/-- The placement of `[F]` Lemma `double`, with its two exceptional guard sets. -/
theorem place {q K : ℕ} {G : Finset ℕ} (hK : #G ≤ K) :
    (q = 0 ∧ K = 0 ∧ G = ∅) ∨ (q = 0 ∧ 1 ≤ K ∧ G = Ico 2 (K + 2)) ∨
      ∃ v w a b c m, Pre q K G v w a b c m := by
  classical
  set ys := Stage.grd G 0 (fun _ => 0) with hys
  have ysm : StrictMono ys := Stage.grd_mono G 0 _
  have ysG : ∀ j, ys j ∉ G := fun j => by simpa using Stage.grd_avoid G 0 (fun _ => 0) j
  have y01 : ys 0 < ys 1 := ysm (by norm_num)
  have fc1 : ys 1 ≤ 1 + #(G.filter (· < ys 1)) := free_count G 1 (ys 1) le_rfl
  set l := ys 0 with hl
  set r := ys 1 with hr
  set C0 := q + 1 + (r - l - q) with hC0
  set c := Stage.nxt G C0 l with hc
  have cC0 : C0 ≤ c := Stage.nxt_ge G C0 l
  have cG : c + l ∉ G := Stage.nxt_avoid G C0 l
  have cmin : ∀ n, C0 ≤ n → n < c → n + l ∈ G := fun n h1 h2 => Stage.nxt_min G h1 h2
  have hcnt : c ≤ C0 + 0 + #(G.filter (fun z => C0 + l ≤ z ∧ z < c + l)) :=
    Stage.grd_cnt G C0 (c := fun _ => l) (fun _ _ _ => le_rfl) 0
  have hcK := OT.card2 G (a := r) (b := C0 + l) (c := c + l) (e := c + l + 1) (by omega)
    (by omega) (by omega)
  have hGe : #(G.filter (· < c + l + 1)) ≤ K := (card_filter_le _ _).trans hK
  set M := q + K + 3 with hM
  set Dl := (Ico (q + 1) (M + 1)).filter (fun x => r + x ∉ G) with hDl
  have hDm : ∀ x ∈ Dl, q + 1 ≤ x ∧ x ≤ M ∧ x + r ∉ G := fun x hx => by
    simp only [hDl, mem_filter, mem_Ico] at hx
    exact ⟨hx.1.1, by omega, by rw [Nat.add_comm]; exact hx.2⟩
  -- a position above `c` at `r`
  have habove : (Dl.filter (c < ·)).Nonempty := by
    have cov : Ioc c M ⊆ Dl.filter (c < ·) ∪ (Ioc c M).filter (fun x => r + x ∈ G) := by
      intro x hx
      simp only [hDl, mem_union, mem_filter, mem_Ioc, mem_Ico] at hx ⊢
      by_cases h1 : r + x ∈ G
      · exact Or.inr ⟨hx, h1⟩
      · exact Or.inl ⟨⟨⟨by omega, by omega⟩, h1⟩, hx.1⟩
    have c1 := card_le_card cov
    have c3 := card_union_le (Dl.filter (c < ·)) ((Ioc c M).filter (fun x => r + x ∈ G))
    have c5 : #((Ioc c M).filter (fun x => r + x ∈ G)) ≤
        #(G.filter (fun z => r + (c + 1) ≤ z ∧ z < r + (M + 1))) := by
      have := N2.filt_le G r (c + 1) (M + 1)
      rwa [show Ico (c + 1) (M + 1) = Ioc c M by ext x; simp only [mem_Ico, mem_Ioc]; omega] at this
    have c6 := OT.card3 G (a := r) (b := c + l) (c := r + (c + 1)) (d := r + (M + 1))
      (by omega) (by omega)
    have c7 : #(G.filter (fun z => r ≤ z ∧ z < c + l)) ≥
        #(G.filter (fun z => C0 + l ≤ z ∧ z < c + l)) :=
      card_le_card fun z hz => by
        simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega, hz.2.2⟩
    rw [Nat.card_Ioc] at c1
    exact card_pos.1 (by omega)
  set b := Dl.max' (habove.mono (filter_subset _ _)) with hb
  have hbD : b ∈ Dl := max'_mem _ _
  have hbmax : ∀ x ∈ Dl, x ≤ b := fun x hx => le_max' _ _ hx
  have hbc : c < b := by
    obtain ⟨x, hx⟩ := habove
    simp only [mem_filter] at hx
    have := hbmax x hx.1; omega
  have hbm := hDm b hbD
  have hlow : ∀ n, n < r → n ≠ l → n ∈ G := fun n h1 h2 => by
    by_contra hn
    obtain ⟨j, hj, e⟩ := grd0_surj G hn 1 h1
    have : j = 0 := by omega
    subst this; exact h2 e.symm
  have hDc : r + 2 ≤ #Dl := by
    have cov : Ico (q + 1) (M + 1) ⊆ Dl ∪ (Ico (q + 1) (M + 1)).filter (fun x => r + x ∈ G) := by
      intro x hx
      by_cases h1 : r + x ∈ G
      · exact mem_union_right _ (mem_filter.2 ⟨hx, h1⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h1⟩)
    have c1 := card_le_card cov
    have c3 := card_union_le Dl ((Ico (q + 1) (M + 1)).filter (fun x => r + x ∈ G))
    have c5 := N2.filt_le G r (q + 1) (M + 1)
    have c6 := OT.card2 G (a := r) (b := r + (q + 1)) (c := r + (M + 1)) (e := r + (M + 1))
      (by omega) (by omega) le_rfl
    have hlowc : r - 1 ≤ #(G.filter (· < r)) := by
      have : (range r).erase l ⊆ G.filter (· < r) := fun n hn => by
        simp only [mem_erase, mem_range] at hn
        exact mem_filter.2 ⟨hlow n hn.2 hn.1, hn.2⟩
      have := card_le_card this
      rw [card_erase_of_mem (mem_range.2 (by omega)), card_range] at this; omega
    have := (card_filter_le G (· < r + (M + 1))).trans hK
    rw [Nat.card_Ico] at c1
    omega
  by_cases hA : ∃ a ∈ Dl, a ≠ b ∧ a ≠ c ∧ a + r ≠ c + l
  · obtain ⟨a, haD, hab, hac, hsac⟩ := hA
    have ham := hDm a haD
    have hab' := hbmax a haD
    exact Or.inr (Or.inr ⟨r, l, a, b, c, r, by omega, by omega, Or.inl rfl, by omega, ysG 1,
      ysG 0, ham.1, by omega, by omega, hbc, hac, hbm.2.1, by omega, by omega, by omega, ham.2.2,
      hbm.2.2, cG, hsac, by omega, fun n h1 h2 h3 => hlow n h1 h3⟩)
  -- no third position: `r = 1`, `l = 0`, `D = {c - 1, c, b}`
  push Not at hA
  have hsub : Dl ⊆ {b, c, c + l - r} := fun x hx => by
    have := hA x hx
    simp only [mem_insert, mem_singleton]
    by_cases h1 : x = b
    · exact Or.inl h1
    · by_cases h2 : x = c
      · exact Or.inr (Or.inl h2)
      · have := this h1 h2; exact Or.inr (Or.inr (by omega))
  have h3 := (card_le_card hsub).trans card_le_three
  have hr1 : r = 1 := by omega
  have hl0 : l = 0 := by omega
  have hD3 : #Dl = 3 := by omega
  have hcD : c ∈ Dl ∧ c - 1 ∈ Dl ∧ 1 ≤ c := by
    have hsub' : ({b, c, c + l - r} : Finset ℕ) ⊆ Dl := by
      by_contra hn
      have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => hn (e ▸ subset_refl _)⟩)
      have := card_le_three (a := b) (b := c) (c := c + l - r); omega
    have hc' : c ∈ Dl := hsub' (by simp)
    have hc1 : c + l - r ∈ Dl := hsub' (by simp)
    have hcard : #({b, c, c + l - r} : Finset ℕ) = 3 := by
      have := card_le_card hsub'; have := card_le_card hsub
      omega
    have hne : c + l - r ≠ c := fun e => by
      rw [e] at hcard; simp at hcard
      have := card_le_two (a := b) (b := c); omega
    refine ⟨hc', by rw [show c - 1 = c + l - r by omega]; exact hc1, by omega⟩
  have hcm := hDm c hcD.1
  have hc1m := hDm (c - 1) hcD.2.1
  have hq0 : q = 0 := by
    by_contra hq
    have hC : C0 = q + 1 := by omega
    have hqG : q + 1 ∈ G := by
      have := cmin (q + 1) (by omega) (by have := hc1m.1; omega); rwa [hl0, Nat.add_zero] at this
    have cov : Ico (q + 1) (M + 1) ⊆ Dl ∪ (Ico (q + 1) (M + 1)).filter (fun x => r + x ∈ G) := by
      intro x hx
      by_cases h1 : r + x ∈ G
      · exact mem_union_right _ (mem_filter.2 ⟨hx, h1⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h1⟩)
    have c1 := card_le_card cov
    have c3 := card_union_le Dl ((Ico (q + 1) (M + 1)).filter (fun x => r + x ∈ G))
    have c5 := N2.filt_le G r (q + 1) (M + 1)
    have c6 := OT.card2 G (a := q + 2) (b := r + (q + 1)) (c := r + (M + 1)) (e := r + (M + 1))
      (by omega) (by omega) le_rfl
    have c7 : 1 ≤ #(G.filter (· < q + 2)) :=
      card_pos.2 ⟨q + 1, mem_filter.2 ⟨hqG, by omega⟩⟩
    have := (card_filter_le G (· < r + (M + 1))).trans hK
    rw [Nat.card_Ico] at c1
    omega
  have g0 : (0 : ℕ) ∉ G := hl0 ▸ ysG 0
  have g1 : (1 : ℕ) ∉ G := hr1 ▸ ysG 1
  have gc : c ∉ G := by have := hc1m.2.2; rwa [show c - 1 + r = c by omega] at this
  have gc1 : c + 1 ∉ G := by have := hcm.2.2; rwa [hr1] at this
  have gb1 : b + 1 ∉ G := by have := hbm.2.2; rwa [hr1] at this
  have hc2 : 2 ≤ c := by omega
  by_cases hB1 : c + 1 < b
  · exact Or.inr (Or.inr ⟨1, 0, c - 1, b, c + 1, 1, by omega, by omega, Or.inl rfl, by omega, g1,
      g0, by omega, by omega, by omega, hB1, by omega, hbm.2.1, by omega, by omega, by omega,
      by rw [show c - 1 + 1 = c by omega]; exact gc, gb1, gc1, by omega, by omega,
      fun n h1 h2 h3 => by omega⟩)
  have hbc1 : b = c + 1 := by omega
  have gc2 : c + 2 ∉ G := by rw [show c + 2 = b + 1 by omega]; exact gb1
  by_cases hB2 : c + 2 ≤ M
  · exact Or.inr (Or.inr ⟨0, 1, c + 1, c + 2, c - 1, 1, by omega, by omega, Or.inr rfl, by omega,
      g0, g1, by omega, by omega, by omega, by omega, by omega, hB2, by omega, by omega, by omega,
      gc1, gc2, by rw [show c - 1 + 1 = c by omega]; exact gc, by omega, by omega,
      fun n h1 h2 h3 => by omega⟩)
  have hcM : c = M - 1 := by omega
  rcases Nat.eq_zero_or_pos K with hK0 | hK0
  · exact Or.inl ⟨hq0, hK0, card_eq_zero.1 (by omega)⟩
  · have hlowG : ∀ n, 2 ≤ n → n < c → n ∈ G := fun n h1 h2 => by
      have := cmin n (by omega) h2; rwa [hl0, Nat.add_zero] at this
    have hsub : Ico 2 (K + 2) ⊆ G := fun n hn => by
      simp only [mem_Ico] at hn; exact hlowG n hn.1 (by omega)
    exact Or.inr (Or.inl ⟨hq0, hK0, (eq_of_subset_of_card_le hsub (by
      rw [Nat.card_Ico]; omega)).symm⟩)

theorem lcount {K Y0 v w m : ℕ} {G : Finset ℕ} (hK : #G ≤ K) (hv : v ≤ m) (hw : w ≤ m)
    (hm : v = m ∨ w = m) (hvw : v ≠ w) (hlow : ∀ n < m, n ≠ v → n ≠ w → n ∈ G) (x : ℕ)
    (hY : 2 ≤ Y0) : Y0 - 2 ≤ #((Ico (m + 1) (Y0 + K)).filter (fun y => x + y ∉ G)) := by
  have hlc : m - 1 ≤ #(G.filter (· < m)) := by
    have : (range m).erase (min v w) ⊆ G.filter (· < m) := fun n hn => by
      simp only [mem_erase, mem_range] at hn
      exact mem_filter.2 ⟨hlow n hn.2 (by omega) (by omega), hn.2⟩
    have := card_le_card this
    rw [card_erase_of_mem (mem_range.2 (by omega)), card_range] at this; omega
  have hmK : m - 1 ≤ K := hlc.trans ((card_filter_le _ _).trans hK)
  have hs := card_filter_add_card_filter_not (s := Ico (m + 1) (Y0 + K)) (fun y => x + y ∈ G)
  have c5 := N2.filt_le G x (m + 1) (Y0 + K)
  have c6 := OT.card2 G (a := m) (b := x + (m + 1)) (c := x + (Y0 + K)) (e := x + (Y0 + K))
    (by omega) (by omega) le_rfl
  have := (card_filter_le G (· < x + (Y0 + K))).trans hK
  beta_reduce at hs
  rw [Nat.card_Ico] at hs
  omega

/-- **[F] Lemma `double`, leaf at the double parent**: lengths `(4 + K, 3 + K)`. -/
theorem coreDM {q K : ℕ} {G : Finset ℕ} (hK : #G ≤ K) :
    ∃ yp xp lp, Lay2 q G (4 + K) (3 + K) 0 2 3 1 (fun r => if r = 0 then 0 else 1) (fun _ => 2)
      (fun _ => 0) yp xp lp := by
  rcases place (q := q) hK with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hK0, rfl⟩ | ⟨v, w, a, b, c, m, hp⟩
  ·     exact ⟨_, _, _, mk (q := 0) (v := 2) (w := 0) (a := 3) (b := 2) (c := 1) (y := 1)
      ⟨by omega, by omega, by omega, by simp, by simp⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      ⟨by simp, by simp, by simp, by simp⟩
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega⟩⟩
  · exact ⟨_, _, _, mk (q := 0) (v := 0) (w := K + 2) (a := 1) (b := K + 3) (c := 3) (y := 1)
      ⟨by omega, by omega, by omega, by simp, by simp⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      ⟨by simp, by simp, by simp only [mem_Ico]; omega, by simp only [mem_Ico]; omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, hlow⟩ := hp
  have hcy := lcount (Y0 := 3) hK h1 h2 h3 h4 hlow b (by norm_num)
  obtain ⟨y, hy⟩ := card_pos.1 (show 0 < #((Ico (m + 1) (3 + K)).filter (fun y => b + y ∉ G)) by
    omega)
  simp only [mem_filter, mem_Ico] at hy
  exact ⟨_, _, _, mk (q := q) (v := v) (w := w) (a := a) (b := b) (c := c) (y := y)
    ⟨h4, by omega, by omega, h5, h6⟩ ⟨by omega, by omega, by omega⟩
    ⟨by omega, h11, by omega, h7, by omega, h8, by omega, by omega, by omega⟩
    ⟨h16, h17, h18, by rw [Nat.add_comm]; exact hy.2⟩
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      h19, by omega, h20, by omega, by omega⟩⟩

end DM

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

namespace DM

noncomputable def eP (u v : V) : ℕ := if v ∈ hch T u then 0 else 1
noncomputable def B0 (u : V) : Finset V := (bareG T u).filter fun w => T.par w ∈ hch T u
noncomputable def B1 (u : V) : Finset V := (bareG T u).filter fun w => T.par w ∉ hch T u
noncomputable def eG (u w : V) : ℕ :=
  if w ∈ bareG T u then (if T.par w ∈ hch T u then 0 else 1) else 2

theorem enum (u : V) (hh : #(hch T u) = 1) (hs : s2 T u = 1) (hP : #(cents T u) = 1)
    (hl : #(mixd T u) = 1) (hT : #(bareG T u) = 2) (hD : #(fLv T u) = 1) :
    Enum T u (tLv T u) 2 3 1 (fun r => if r = 0 then 0 else 1) (fun _ => 2) (oD T u) (eP T u)
      (eG T u) (enumOf (fLv T u) fun _ => (0 : ℕ)) := by
  have hs' : #(sch T u) = 1 := hs
  have one : ∀ S : Finset V, #S ≤ 1 → ∀ v ∈ S, ∀ w ∈ S, v = w := fun S h v hv w hw =>
    card_le_one.1 h v hv w hw
  have disj := hch_sch_disj T u
  obtain ⟨A, hA⟩ := card_pos.1 (show 0 < #(hch T u) by omega)
  obtain ⟨Mx, hM⟩ := card_pos.1 (show 0 < #(mixd T u) by omega)
  have hMs : Mx ∈ sch T u := (mem_filter.1 hM).1
  obtain ⟨w1, hw1c, hw1e⟩ := (mem_filter.1 hM).2
  have hw1 : w1 ∈ B1 T u := by
    obtain ⟨hMu, -, h3⟩ := (mem_sch T).1 hMs
    refine mem_filter.2 ⟨mem_filter.2 ⟨(mem_gS T).2 ⟨Mx, hMu, h3, hw1c⟩, hw1e⟩, ?_⟩
    rw [ch_par T hw1c]; exact fun h => disjoint_left.1 disj h hMs
  obtain ⟨w0, hw0c⟩ : (T.ch A).Nonempty :=
    nonempty_iff_ne_empty.2 ((htGe_one T).1 ((mem_hch T).1 hA).2.1)
  have hw0 : w0 ∈ B0 T u := mem_filter.2 ⟨ch_hch_bare T hA hw0c, by rw [ch_par T hw0c]; exact hA⟩
  have hsum : #(B0 T u) + #(B1 T u) = 2 := by rw [B0, B1, card_filter_add_card_filter_not, hT]
  have c0 : #(B0 T u) ≤ 1 := by have := card_pos.2 ⟨w1, hw1⟩; omega
  have c1 : #(B1 T u) ≤ 1 := by have := card_pos.2 ⟨w0, hw0⟩; omega
  have eLE := enumOf_enum (fLv T u) (fun _ => (0 : ℕ))
  have parS : ∀ v ∈ pars T u, v ∉ hch T u → v ∈ sch T u := fun v hv h => by
    rcases mem_union.1 ((pars_eq T u) ▸ hv) with a | a
    · exact absurd a h
    · exact a
  exact {
    hD := fun v hv => (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
    hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
    hP := fun v hv => by unfold eP; split_ifs <;> omega
    hPi := fun v hv w hw h => by
      unfold eP at h
      by_cases a : v ∈ hch T u <;> by_cases b : w ∈ hch T u
      · exact one _ (by omega) v a w b
      · rw [if_pos a, if_neg b] at h; omega
      · rw [if_neg a, if_pos b] at h; omega
      · exact one _ (by omega) v (parS v hv a) w (parS w hw b)
    hG := fun w hw => by
      unfold eG eP
      by_cases hb : w ∈ bareG T u
      · by_cases hp : T.par w ∈ hch T u <;> simp [hb, hp]
      · have := par_cent T (bare_or_cent T hw hb)
        have hn : T.par w ∉ hch T u := fun h => disjoint_left.1 disj h this
        simp [hb, hn]
    hGi := fun v hv w hw h => by
      unfold eG at h
      by_cases a : v ∈ bareG T u <;> by_cases b : w ∈ bareG T u
      · by_cases a' : T.par v ∈ hch T u <;> by_cases b' : T.par w ∈ hch T u <;>
          simp only [a, b, a', b', if_true, if_false] at h <;> try omega
        · exact one _ c0 v (mem_filter.2 ⟨a, a'⟩) w (mem_filter.2 ⟨b, b'⟩)
        · exact one _ c1 v (mem_filter.2 ⟨a, a'⟩) w (mem_filter.2 ⟨b, b'⟩)
      · simp only [a, b, if_true, if_false] at h; split_ifs at h <;> omega
      · simp only [a, b, if_true, if_false] at h; split_ifs at h <;> omega
      · exact one _ (by omega) v (bare_or_cent T hv a) w (bare_or_cent T hw b)
    hL := fun x hx => ⟨by have := eLE.lt x hx; omega, by
      unfold eG; rw [if_neg (cent_not_bare T (fLv_cent T hx))]⟩
    hLi := eLE.inj }

end DM

/-- **Lemma `double`, leaf at the double parent**: tuple `(1, 1, 1, 0, 1, 0, t)`, terminal
profile `(4, t + 3)`. -/
theorem dmT (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (1, 1, 1, 0, 1, 0)) :
    UProf T.par col (shortT T u) u 4 ((tupOf T u).t + 3) := by
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hτ
  have eT := card_bareG T u
  have eD := card_fLv T u
  unfold Tup.T at eT; unfold Tup.D at eD
  have he := DM.enum T u (by exact h1) (by exact h2) (by exact h3) (by exact h5) (by omega)
    (by omega)
  refine fun q Z _ => ?_
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
  have hc := card_downG Z a
  obtain ⟨yp, xp, lp, hlay⟩ := DM.coreDM (q := q) (G := downG Z a) (K := #(downG Z a)) le_rfl
  have hs := hlay.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hlay.yp_G i hi))
    (fun r hr => not_mem_of_downG (hlay.row_G r hr))
    (fun l hl' => not_mem_of_downG (hlay.lf_G l hl'))
  have hm := hs.mono (X' := 4 + #Z) (Y' := (tupOf T u).t + 3 + #Z) (by omega)
    (by have : tLv T u = (tupOf T u).t := rfl; omega)
  obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm (oD T u) (DM.eP T u) (DM.eG T u)
    (enumOf (fLv T u) fun _ => (0 : ℕ)) he.hD he.hDi he.hP he.hPi he.hG he.hGi
    he.hL he.hLi
  exact ⟨pos, hfit⟩


/-- The virtual widths still without a construction. -/
def vEx4 : List (Tup × ℕ × ℕ) :=
  [(⟨3, 1, 1, 0, 0, 0, 0⟩, 7, 6), (⟨4, 1, 1, 0, 0, 1, 0⟩, 10, 7)]

theorem vEx3_hV (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hV : ∀ x ∈ vEx4, tupOf T u = x.1 → Virt T col u x.2.1 x.2.2) :
    ∀ x ∈ vEx3, tupOf T u = x.1 → Virt T col u x.2.1 x.2.2 := by
  intro x hx ht
  by_cases hx4 : x ∈ vEx4
  · exact hV x hx4 ht
  simp only [vEx3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h <;> subst h <;> try (simp [vEx4] at hx4; done)
  simp only at ht ⊢
  have hU := dmT T col hcol u (by rw [ht])
  rw [ht] at hU
  exact (virt_of_uprof T col hcol (by rw [ht]; decide) hU).1

/-- **`wd_V`** of SFScreen (`clsOf`, `wdTab` unfolded), given the rows `vEx4`. -/
theorem wdV_all4 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hV : ∀ x ∈ vEx4, tupOf T u = x.1 → Virt T col u x.2.1 x.2.2)
    {c : GD} (hc : (tab.find? fun e => e.τ == tupOf T u).map Ent.c = some c) (hg : c.g = .V)
    {a b : ℕ} (hab : (a, b) ∈ ((tab.find? fun e => e.τ == tupOf T u).map Ent.w).getD []) :
    Virt T col u a b ∧ sc T u a b (tupOf T u).eta = c.d :=
  wdV_all3 T col hcol u (vEx3_hV T col hcol u hV) hc hg hab

end Tree

end SevenFifths
