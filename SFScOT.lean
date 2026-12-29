import SFScVW

/-!
# Lemma `otherterminal`, `s = 1` (`source-18b/fifth/proof.tex` l.489–514)

Tuple `(2, 1, 2, 0, 0, 0, t)`: two height-one parents with one bare child each, one height-two
parent with two centres, one leaf each. Profile `(6, 5 + t)` (saving two, `b = 1`).
`ctrLeaf`: centres from `U` on at one parent, their leaves from `R` on. `coreOT`: the ordinary
case (parents `y₀, y₂` bare, `y₁` centres) or the fallback (`y₀ = 0`, `y₁ = 1`, bare at `c₀`
and `U − 1`, centres at `y₂`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace OT

def pp (r : ℕ) : ℕ := if r < 2 then r else 2
def lc (l : ℕ) : ℕ := 2 + l

theorem pick2 {A B : Finset ℕ} (hA : 2 ≤ #A) (hB : 2 ≤ #B) (wa wb : ℕ) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a + wa ≠ b + wb := by
  obtain ⟨x, hx, hne⟩ := Stage.list_pick (n := 2) (d := [0, 0])
    (Scr.okL_sound (by decide) (by decide)) rfl (fun r => if r = 0 then A else B)
    (fun r => if r = 0 then wa else wb) (fun r hr => by interval_cases r <;> simp <;> omega)
  have h0 := hx 0 (by omega); have h1 := hx 1 (by omega)
  have n := hne 0 (by omega) 1 (by omega) (by omega)
  simp only [one_ne_zero, ↓reduceIte] at h0 h1 n
  exact ⟨_, h0, _, h1, n⟩

theorem pick13 {A B : Finset ℕ} (hA : 1 ≤ #A) (hB : 3 ≤ #B) (wa wb : ℕ) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a + wa ≠ b + wb := by
  obtain ⟨x, hx, hne⟩ := Stage.list_pick (n := 2) (d := [-1, 1])
    (Scr.okL_sound (by decide) (by decide)) rfl (fun r => if r = 0 then A else B)
    (fun r => if r = 0 then wa else wb) (fun r hr => by
      interval_cases r
      · show (2 : ℤ) + -1 ≤ ((if 0 = 0 then A else B).card : ℤ)
        simp only [↓reduceIte]; omega
      · show (2 : ℤ) + 1 ≤ ((if 1 = 0 then A else B).card : ℤ)
        simp only [one_ne_zero, ↓reduceIte]; omega)
  have h0 := hx 0 (by omega); have h1 := hx 1 (by omega)
  have n := hne 0 (by omega) 1 (by omega) (by omega)
  simp only [one_ne_zero, ↓reduceIte] at h0 h1 n
  exact ⟨_, h0, _, h1, n⟩

/-- Three disjoint ranges of guards. -/
theorem card3 (G : Finset ℕ) {a b c d : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    #(G.filter (· < a)) + #(G.filter (fun z => a ≤ z ∧ z < b)) +
      #(G.filter (fun z => c ≤ z ∧ z < d)) ≤ #G := by
  have d1 : Disjoint (G.filter (· < a)) (G.filter (fun z => a ≤ z ∧ z < b)) :=
    disjoint_left.2 fun z h1 h2 => by simp only [mem_filter] at h1 h2; omega
  have d2 : Disjoint (G.filter (· < a) ∪ G.filter (fun z => a ≤ z ∧ z < b))
      (G.filter (fun z => c ≤ z ∧ z < d)) :=
    disjoint_left.2 fun z h1 h2 => by simp only [mem_union, mem_filter] at h1 h2; omega
  rw [← card_union_of_disjoint d1, ← card_union_of_disjoint d2]
  exact card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _))

/-- Two centres at one parent `pc` from `U` on (skipping guarded sums), their leaves from `R`
(the first one from `R + δ` plus the skip difference). -/
theorem ctrLeaf {q K U pc R i δ : ℕ} {G : Finset ℕ} (hK : #G ≤ K)
    (hi : i ≤ #(G.filter (· < U + pc))) (hRi : R + δ + 2 ≤ 5 + i) (hpc : pc + 2 ≤ R + δ)
    (hpR : pc < R) (hU : U ≤ q + 4 + i) :
    ∃ c0 c1 l0 l1, U ≤ c0 ∧ c0 < c1 ∧ c1 < q + 6 + K ∧ c0 + pc ∉ G ∧ c1 + pc ∉ G ∧ R ≤ l0 ∧
      R ≤ l1 ∧ l0 < 5 + K ∧ l1 < 5 + K ∧ l0 ≠ l1 ∧ c0 + l0 ≠ c1 + l1 ∧ c0 + l0 ∉ G ∧
      c1 + l1 ∉ G ∧ c1 + pc < c0 + l0 ∧ c1 + pc < c1 + l1 := by
  classical
  set cs := Stage.grd G U (fun _ => pc) with hcs
  have c0U : U ≤ cs 0 := by simpa using Stage.grd_ge G U (fun _ => pc) 0
  have c01 : cs 0 < cs 1 := Stage.grd_succ G U _ 0
  have c0G : cs 0 + pc ∉ G := Stage.grd_avoid G U (fun _ => pc) 0
  have c1G : cs 1 + pc ∉ G := Stage.grd_avoid G U (fun _ => pc) 1
  have hcnt : cs 1 ≤ U + 1 + #(G.filter (fun z => U + pc ≤ z ∧ z < cs 1 + pc)) :=
    Stage.grd_cnt G U (c := fun _ => pc) (fun _ _ _ => le_rfl) 1
  set lo := R + δ + (cs 1 - 1) - cs 0 with hlo
  set L0 := (Ico lo (5 + K)).filter (fun y => cs 0 + y ∉ G) with hL0
  set L1 := (Ico R (5 + K)).filter (fun y => cs 1 + y ∉ G) with hL1
  have hbad0 : #((Ico lo (5 + K)).filter (fun y => cs 0 + y ∈ G)) + #L0 = 5 + K - lo := by
    rw [hL0, card_filter_add_card_filter_not, Nat.card_Ico]
  have hbad1 : #((Ico R (5 + K)).filter (fun y => cs 1 + y ∈ G)) + #L1 = 5 + K - R := by
    rw [hL1, card_filter_add_card_filter_not, Nat.card_Ico]
  have f0 := N2.filt_le G (cs 0) lo (5 + K)
  have f1 := N2.filt_le G (cs 1) R (5 + K)
  have k0 := card3 G (a := U + pc) (b := cs 1 + pc) (c := cs 0 + lo) (d := cs 0 + (5 + K))
    (by omega) (by omega)
  have k1 := card3 G (a := U + pc) (b := cs 1 + pc) (c := cs 1 + R) (d := cs 1 + (5 + K))
    (by omega) (by omega)
  have hA : 2 ≤ #L0 := by omega
  have hB : 2 ≤ #L1 := by omega
  obtain ⟨l0, hl0, l1, hl1, hne, hsne⟩ := pick2 hA hB (cs 0) (cs 1)
  simp only [hL0, hL1, mem_filter, mem_Ico] at hl0 hl1
  refine ⟨cs 0, cs 1, l0, l1, c0U, c01, by omega, c0G, c1G, by omega, hl1.1.1, hl0.1.2, hl1.1.2,
    hne, by omega, hl0.2, hl1.2, by omega, by omega⟩

theorem mk {q : ℕ} {G : Finset ℕ} {X Y R P0 P1 P2 x0 x1 c0 c1 l0 l1 : ℕ}
    (hP : P0 ≠ P1 ∧ P0 ≠ P2 ∧ P1 ≠ P2 ∧ P0 < R ∧ P1 < R ∧ P2 < R ∧ P0 ∉ G ∧ P1 ∉ G ∧ P2 ∉ G)
    (hx : q + 1 ≤ x0 ∧ q + 1 ≤ x1 ∧ x0 ≠ x1 ∧ x0 < c0 ∧ x1 < c0 ∧ c0 < c1 ∧ c1 < q + X)
    (hb : x0 + P0 ∉ G ∧ x1 + P1 ∉ G ∧ x0 + P0 ≠ x1 + P1 ∧ x0 + P0 ≠ P1 ∧ x0 + P0 ≠ P2 ∧
      x1 + P1 ≠ P0 ∧ x1 + P1 ≠ P2 ∧ x0 + P0 < c0 + P2 ∧ x1 + P1 < c0 + P2 ∧ R ≤ c0 + P2)
    (hc : c0 + P2 ∉ G ∧ c1 + P2 ∉ G)
    (hl : R ≤ l0 ∧ R ≤ l1 ∧ l0 < Y ∧ l1 < Y ∧ l0 ≠ l1 ∧ c0 + l0 ≠ c1 + l1 ∧ c0 + l0 ∉ G ∧
      c1 + l1 ∉ G ∧ c1 + P2 < c0 + l0 ∧ c1 + P2 < c1 + l1) (hRY : R ≤ Y) :
    Lay2 q G X Y 0 3 4 2 pp lc (fun _ => 0)
      (fun i => if i = 0 then P0 else if i = 1 then P1 else P2)
      (fun r => if r = 0 then x0 else if r = 1 then x1 else if r = 2 then c0 else c1)
      (fun l => if l = 0 then l0 else l1) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hP
  obtain ⟨x1', x2', x3', x4', x5', x6', x7'⟩ := hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hb
  obtain ⟨c1', c2'⟩ := hc
  obtain ⟨l1', l2', l3', l4', l5', l6', l7', l8', l9', l10'⟩ := hl
  refine
    { pp_lt := fun r hr => by unfold pp; split_ifs <;> omega
      lc_lt := fun l hl => by unfold lc; omega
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
      lp_lt := fun l hl' => ?_
      lp_inj := fun l hl' l' hl'' e => ?_
      lf_inj := fun l hl' l' hl'' e => ?_
      lf_G := fun l hl' => ?_ }
  all_goals try simp only [pp, lc] at *
  · interval_cases i <;> simp <;> omega
  · interval_cases i <;> interval_cases i' <;> simp at e ⊢ <;> omega
  · interval_cases i <;> simp <;> assumption
  · interval_cases i <;> interval_cases l <;> simp <;> omega
  · interval_cases i <;> interval_cases r <;> simp <;> omega
  · interval_cases i <;> interval_cases l <;> simp <;> omega
  · interval_cases r <;> simp <;> omega
  · interval_cases r <;> interval_cases r' <;> simp at e ⊢ <;> omega
  · interval_cases r <;> interval_cases r' <;> simp at e ⊢ <;> omega
  · interval_cases r <;> simp <;> assumption
  · interval_cases r <;> interval_cases l <;> simp <;> omega
  · interval_cases l <;> simp <;> omega
  · interval_cases l <;> interval_cases l' <;> simp at e ⊢ <;> omega
  · interval_cases l <;> interval_cases l' <;> simp at e ⊢ <;> omega
  · interval_cases l <;> simp <;> rw [Nat.add_comm] <;> assumption

theorem card2 (G : Finset ℕ) {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) :
    #(G.filter (· < a)) + #(G.filter (fun z => b ≤ z ∧ z < c)) ≤ #(G.filter (· < e)) := by
  have d1 : Disjoint (G.filter (· < a)) (G.filter (fun z => b ≤ z ∧ z < c)) :=
    disjoint_left.2 fun z h1 h2 => by simp only [mem_filter] at h1 h2; omega
  rw [← card_union_of_disjoint d1]
  exact card_le_card (union_subset (fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩)
    (fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩))

set_option maxHeartbeats 1000000 in
/-- **[F] Lemma `otherterminal`, `s = 1`**: lengths `(6 + K, 5 + K)`. -/
theorem coreOT {q K : ℕ} {G : Finset ℕ} (hK : #G ≤ K) :
    ∃ yp xp lp, Lay2 q G (6 + K) (5 + K) 0 3 4 2 pp lc (fun _ => 0) yp xp lp := by
  classical
  set ys := Stage.grd G 0 (fun _ => 0) with hys
  have ysm : StrictMono ys := Stage.grd_mono G 0 _
  have ysG : ∀ j, ys j ∉ G := fun j => by simpa using Stage.grd_avoid G 0 (fun _ => 0) j
  have y01 : ys 0 < ys 1 := ysm (by norm_num)
  have y12 : ys 1 < ys 2 := ysm (by norm_num)
  have fc0 : ys 0 ≤ 0 + #(G.filter (· < ys 0)) := free_count G 0 (ys 0) le_rfl
  have fc2 : ys 2 ≤ 2 + #(G.filter (· < ys 2)) := free_count G 2 (ys 2) le_rfl
  obtain ⟨i, hi, -⟩ := Stage.exists_fix (fun i => #(G.filter (· < q + 4 + i + ys 1)))
    (fun a b h => card_le_card fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩) K
    (fun i => (card_filter_le _ _).trans hK)
  have hiK : i ≤ K := hi ▸ (card_filter_le _ _).trans hK
  have hUR : ys 2 + 1 ≤ q + 4 + i + ys 1 := by
    by_contra h
    have := free_count G 2 (q + 4 + i + ys 1) (show _ ≤ ys 2 by omega)
    rw [hi] at this; omega
  have hzi : ys 2 ≤ 2 + i := by
    have : #(G.filter (· < ys 2)) ≤ #(G.filter (· < q + 4 + i + ys 1)) :=
      card_le_card fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
    omega
  set A := (Ico (q + 1) (q + 4 + i)).filter (fun x => ys 0 + x ∉ G ∧ ys 0 + x ≠ ys 1 ∧
    ys 0 + x ≠ ys 2 ∧ ys 0 + x < q + 4 + i + ys 1) with hAd
  set B := (Ico (q + 1) (q + 4 + i)).filter (fun x => ys 2 + x ∉ G ∧
    ys 2 + x < q + 4 + i + ys 1) with hBd
  have hA : 1 + ys 0 ≤ #A := by
    have cov : Ico (q + 1) (q + 4 + i) ⊆ A ∪ (Ico (q + 1) (q + 4 + i)).filter
        (fun x => ys 0 + x ∈ G) ∪ (Ico (q + 1) (q + 4 + i)).filter
        (fun x => ys 0 + x = ys 1 ∨ ys 0 + x = ys 2) := by
      intro x hx
      simp only [hAd, mem_union, mem_filter, mem_Ico] at hx ⊢
      by_cases h1 : ys 0 + x ∈ G
      · exact Or.inl (Or.inr ⟨hx, h1⟩)
      · by_cases h2 : ys 0 + x = ys 1 ∨ ys 0 + x = ys 2
        · exact Or.inr ⟨hx, h2⟩
        · exact Or.inl (Or.inl ⟨hx, h1, by omega, by omega, by omega⟩)
    have c1 := card_le_card cov
    have c2 := card_union_le (A ∪ (Ico (q + 1) (q + 4 + i)).filter (fun x => ys 0 + x ∈ G))
      ((Ico (q + 1) (q + 4 + i)).filter (fun x => ys 0 + x = ys 1 ∨ ys 0 + x = ys 2))
    have c3 := card_union_le A ((Ico (q + 1) (q + 4 + i)).filter (fun x => ys 0 + x ∈ G))
    have c4 : #((Ico (q + 1) (q + 4 + i)).filter (fun x => ys 0 + x = ys 1 ∨ ys 0 + x = ys 2))
        ≤ 2 := by
      refine (card_le_card (t := {ys 1 - ys 0, ys 2 - ys 0}) fun x hx => ?_).trans card_le_two
      simp only [mem_filter, mem_insert, mem_singleton] at hx ⊢; omega
    have c5 := N2.filt_le G (ys 0) (q + 1) (q + 4 + i)
    have c6 := card2 G (a := ys 0) (b := ys 0 + (q + 1)) (c := ys 0 + (q + 4 + i))
      (e := q + 4 + i + ys 1) (by omega) (by omega) (by omega)
    rw [Nat.card_Ico] at c1
    omega
  have hB : 1 + ys 1 ≤ #B := by
    have cov : Ico (q + 1) (q + 4 + i + ys 1 - ys 2) ⊆ B ∪
        (Ico (q + 1) (q + 4 + i + ys 1 - ys 2)).filter (fun x => ys 2 + x ∈ G) := by
      intro x hx
      simp only [hBd, mem_union, mem_filter, mem_Ico] at hx ⊢
      by_cases h1 : ys 2 + x ∈ G
      · exact Or.inr ⟨hx, h1⟩
      · exact Or.inl ⟨⟨hx.1, by omega⟩, h1, by omega⟩
    have c1 := card_le_card cov
    have c3 := card_union_le B ((Ico (q + 1) (q + 4 + i + ys 1 - ys 2)).filter
      (fun x => ys 2 + x ∈ G))
    have c5 := N2.filt_le G (ys 2) (q + 1) (q + 4 + i + ys 1 - ys 2)
    have c6 := card2 G (a := ys 2) (b := ys 2 + (q + 1)) (c := ys 2 + (q + 4 + i + ys 1 - ys 2))
      (e := q + 4 + i + ys 1) (by omega) (by omega) (by omega)
    rw [Nat.card_Ico] at c1
    omega
  have hRY : ys 2 + 1 ≤ 5 + K := by omega
  by_cases hp : ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a + ys 0 ≠ b + ys 2
  · obtain ⟨a, ha, b, hb, hab, hsab⟩ := hp
    simp only [hAd, hBd, mem_filter, mem_Ico] at ha hb
    obtain ⟨d0, d1, m0, m1, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ :=
      ctrLeaf (q := q) (K := K) (U := q + 4 + i) (pc := ys 1) (R := ys 2 + 1) (i := i) (δ := 0)
        hK (by rw [hi]) (by omega) (by omega) (by omega) le_rfl
    exact ⟨_, _, _, mk (R := ys 2 + 1)
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, ysG 0, ysG 2, ysG 1⟩
      ⟨by omega, by omega, hab, by omega, by omega, e2, by omega⟩
      ⟨by rw [Nat.add_comm]; exact ha.2.1, by rw [Nat.add_comm]; exact hb.2.1, hsab, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega⟩
      ⟨e4, e5⟩ ⟨e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ hRY⟩
  · have hy : ys 0 = 0 ∧ ys 1 = 1 := by
      by_contra h
      exact hp (pick13 (by omega) (by omega) (ys 0) (ys 2))
    obtain ⟨w, hw⟩ := card_pos.1 (show 0 < #A by omega)
    have hpB : ∀ b ∈ B, b = w ∨ b + ys 2 = w + ys 0 := fun b hb => by
      by_contra h
      exact hp ⟨w, hw, b, hb, by omega, by omega⟩
    obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.1 (show 1 < #B by omega)
    have key : w ∈ B ∧ ∃ b' ∈ B, b' + ys 2 = w := by
      rcases hpB b1 hb1 with h1 | h1 <;> rcases hpB b2 hb2 with h2 | h2
      · omega
      · exact ⟨h1 ▸ hb1, b2, hb2, by omega⟩
      · exact ⟨h2 ▸ hb2, b1, hb1, by omega⟩
      · omega
    obtain ⟨hwB, b', hb'B, hb'w⟩ := key
    have hw' := hw
    simp only [hAd, hBd, mem_filter, mem_Ico] at hw' hwB hb'B
    rw [hy.1, Nat.zero_add] at hw'
    have hU : w + ys 2 = q + 4 + i := by
      by_contra h
      apply hp
      refine ⟨ys 2 + w, ?_, b', ?_, by omega, by omega⟩
      · simp only [hAd, mem_filter, mem_Ico]
        rw [hy.1, Nat.zero_add]
        exact ⟨⟨by omega, by omega⟩, hwB.2.1, by omega, by omega, by omega⟩
      · simp only [hBd, mem_filter, mem_Ico]; exact hb'B
    have hUG : q + 3 + i + ys 1 ∉ G := by
      rw [show q + 3 + i + ys 1 = ys 2 + w by omega]; exact hwB.2.1
    have hi2 : i ≤ #(G.filter (· < q + 4 + i + ys 2)) := by
      rw [← hi]; exact card_le_card fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
    obtain ⟨d0, d1, m0, m1, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ :=
      ctrLeaf (q := q) (K := K) (U := q + 4 + i) (pc := ys 2) (R := ys 2 + 1) (i := i) (δ := 1)
        hK hi2 (by omega) (by omega) (by omega) le_rfl
    exact ⟨_, _, _, mk (R := ys 2 + 1) (x0 := w) (x1 := q + 3 + i)
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, ysG 0, ysG 1, ysG 2⟩
      ⟨by omega, by omega, by omega, by omega, by omega, e2, by omega⟩
      ⟨by rw [hy.1, Nat.add_zero]; exact hw'.2.1, hUG, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩
      ⟨e4, e5⟩ ⟨e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ hRY⟩

end OT

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

namespace OT

noncomputable def eP (u v : V) : ℕ :=
  if v ∈ hch T u then enumOf (hch T u) (fun _ => (0 : ℕ)) v else 2
noncomputable def eG (u w : V) : ℕ :=
  if w ∈ bareG T u then eP T u (T.par w) else 2 + enumOf (cents T u) (fun _ => (0 : ℕ)) w
noncomputable def eL (u x : V) : ℕ := enumOf (cents T u) (fun _ => (0 : ℕ)) (T.par x)

theorem enum (u : V) (hh : #(hch T u) = 2) (hs : s2 T u = 1) (hP : #(cents T u) = 2)
    (hl : #(mixd T u) = 0) (hT : #(bareG T u) = 2) (hD : #(fLv T u) = 2) :
    Enum T u (tLv T u) 3 4 2 pp lc (oD T u) (eP T u) (eG T u) (eL T u) := by
  have hmix : mixd T u = ∅ := card_eq_zero.1 hl
  have bpar : ∀ w ∈ bareG T u, T.par w ∈ hch T u := fun w hw => by
    rcases bare_par T hw with h | h
    · exact h
    · rw [hmix] at h; simp at h
  have hs' : #(sch T u) = 1 := hs
  have one : ∀ v ∈ sch T u, ∀ w ∈ sch T u, v = w := fun v hv w hw =>
    card_le_one.1 (by omega) v hv w hw
  have eH := enumOf_enum (hch T u) (fun _ => (0 : ℕ))
  have eC := enumOf_enum (cents T u) (fun _ => (0 : ℕ))
  have ePh : ∀ v ∈ hch T u, eP T u v = enumOf (hch T u) (fun _ => (0 : ℕ)) v := fun v h => by
    simp only [eP, if_pos h]
  have ePs : ∀ v ∈ sch T u, eP T u v = 2 := fun v h => by
    simp only [eP, if_neg (fun h' => disjoint_left.1 (hch_sch_disj T u) h' h)]
  have eGb : ∀ w ∈ bareG T u, eG T u w = eP T u (T.par w) := fun w hw => by
    simp only [eG, if_pos hw]
  have eGc : ∀ w ∈ cents T u, eG T u w = 2 + enumOf (cents T u) (fun _ => (0 : ℕ)) w :=
    fun w hw => by simp only [eG, if_neg (cent_not_bare T hw)]
  have injB : Set.InjOn T.par (bareG T u) := T9.injOn_of_onto T.par bpar (fun c hc => by
    obtain ⟨hcu, h1, -⟩ := (mem_hch T).1 hc
    obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 ((htGe_one T).1 h1)
    exact ⟨w, ch_hch_bare T hc hw, ch_par T hw⟩) (by rw [hT, hh])
  have injL : Set.InjOn T.par (fLv T u) := T9.injOn_of_onto T.par (fun x hx => fLv_cent T hx)
    (fun w hw => by
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 (mem_filter.1 hw).2
      exact ⟨x, mem_biUnion.2 ⟨w, cent_gS T hw, hx⟩, ch_par T hx⟩) (by rw [hD, hP])
  exact {
    hD := fun v hv => (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
    hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
    hP := fun v hv => by
      rcases mem_union.1 ((pars_eq T u) ▸ hv) with a | a
      · rw [ePh v a]; have := eH.lt v a; omega
      · rw [ePs v a]; omega
    hPi := fun v hv w hw h => by
      rcases mem_union.1 ((pars_eq T u) ▸ hv) with a | a <;>
        rcases mem_union.1 ((pars_eq T u) ▸ hw) with b | b
      · rw [ePh v a, ePh w b] at h; exact eH.inj v a w b h
      · rw [ePh v a, ePs w b] at h; have := eH.lt v a; omega
      · rw [ePs v a, ePh w b] at h; have := eH.lt w b; omega
      · exact one v a w b
    hG := fun w hw => by
      by_cases hb : w ∈ bareG T u
      · have hp := bpar w hb
        rw [eGb w hb, ePh _ hp]
        have := eH.lt _ hp
        exact ⟨by omega, by unfold pp; rw [if_pos (by omega)]⟩
      · have hc := bare_or_cent T hw hb
        rw [eGc w hc, ePs _ (par_cent T hc)]
        have := eC.lt w hc
        exact ⟨by omega, by unfold pp; rw [if_neg (by omega)]⟩
    hGi := fun v hv w hw h => by
      by_cases hbv : v ∈ bareG T u <;> by_cases hbw : w ∈ bareG T u
      · rw [eGb v hbv, eGb w hbw, ePh _ (bpar v hbv), ePh _ (bpar w hbw)] at h
        exact injB hbv hbw (eH.inj _ (bpar v hbv) _ (bpar w hbw) h)
      · rw [eGb v hbv, eGc w (bare_or_cent T hw hbw), ePh _ (bpar v hbv)] at h
        have := eH.lt _ (bpar v hbv); omega
      · rw [eGc v (bare_or_cent T hv hbv), eGb w hbw, ePh _ (bpar w hbw)] at h
        have := eH.lt _ (bpar w hbw); omega
      · rw [eGc v (bare_or_cent T hv hbv), eGc w (bare_or_cent T hw hbw)] at h
        exact eC.inj _ (bare_or_cent T hv hbv) _ (bare_or_cent T hw hbw) (by omega)
    hL := fun x hx => by
      have hc := fLv_cent T hx
      refine ⟨by have := eC.lt _ hc; unfold eL; omega, ?_⟩
      rw [eGc _ hc]; rfl
    hLi := fun v hv w hw h => injL hv hw (eC.inj _ (fLv_cent T hv) _ (fLv_cent T hw) h) }

end OT

/-- **[F] Lemma `otherterminal`, `s = 1`** (tuple `(2, 1, 2, 0, 0, 0, t)`): terminal profile
`(6, 5 + t)`. -/
theorem otT (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (2, 1, 2, 0, 0, 0)) :
    UProf T.par col (shortT T u) u 6 ((tupOf T u).t + 5) := by
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hτ
  have eT := card_bareG T u
  have eD := card_fLv T u
  unfold Tup.T at eT; unfold Tup.D at eD
  have he := OT.enum T u (by exact h1) (by exact h2) (by exact h3) (by exact h5) (by omega)
    (by omega)
  refine fun q Z _ => ?_
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
  have hc := card_downG Z a
  obtain ⟨yp, xp, lp, hl⟩ := OT.coreOT (q := q) (G := downG Z a) (K := #(downG Z a)) le_rfl
  have hs := hl.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hl.yp_G i hi))
    (fun r hr => not_mem_of_downG (hl.row_G r hr)) (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
  have hm := hs.mono (X' := 6 + #Z) (Y' := (tupOf T u).t + 5 + #Z) (by omega)
    (by have : tLv T u = (tupOf T u).t := rfl; omega)
  obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm (oD T u) (OT.eP T u) (OT.eG T u)
    (OT.eL T u) he.hD he.hDi he.hP he.hPi he.hG he.hGi he.hL he.hLi
  exact ⟨pos, hfit⟩

/-- `rates` V5 at `s = 1`: saving two. -/
theorem ot_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (2, 1, 2, 0, 0, 0)) :
    ∃ A B, Sav T col u .term A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta =
      Scr.formula (tupOf T u) + 6 * ((2 : ℕ) : ℤ) := by
  refine ⟨_, _, otT T col hcol u hτ, ?_⟩
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hτ
  rw [sc_eq]
  have := scT_eq (tupOf T u) (b := 1) (S := 2) (by omega) (by omega)
  convert this using 2 <;> simp only [h1, h2, h3, h4, h5, h6] <;> omega

end Tree

end SevenFifths
