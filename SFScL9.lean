import SFScRatesV

/-!
# The `[D]` Lemma 9 rows of `wd_V` (`P = s = 1`, `h = 2`, `T = 3, 4`, no bare child at the
height-two parent; `source-18b/fifth/proof.tex` l.795–812, `source-18b/deeper/proof.tex`
l.667–744)

Two height-one parents with `l ≤ r` bare children (`T = l + r`), one height-two parent with one
centre carrying `D` leaves. Profile `(T + 3, 3 + D)`. `chainPart`: the partition of the targets
in the failure case of the list lemma (a chain `W, W − p, …` at the parent at `p`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace L9

theorem exists_thresh (S : Finset ℕ) {k : ℕ} (hk : k ≤ #S) : ∃ θ, #(S.filter (· < θ)) = k := by
  classical
  have ex : ∃ θ, k ≤ #(S.filter (· < θ)) := ⟨S.sup id + 1, by
    rw [filter_true_of_mem (fun x hx => by
      have := le_sup (f := id) hx; simp only [id] at this; omega)]; exact hk⟩
  rcases Nat.eq_zero_or_pos (Nat.find ex) with h0 | hpos
  · have := Nat.find_spec ex
    rw [h0] at this
    have e : S.filter (· < 0) = ∅ := filter_false_of_mem (fun x _ => by omega)
    rw [e, card_empty] at this
    exact ⟨0, by rw [e, card_empty]; omega⟩
  · refine ⟨Nat.find ex, le_antisymm ?_ (Nat.find_spec ex)⟩
    have hmin : ¬ k ≤ #(S.filter (· < Nat.find ex - 1)) := Nat.find_min ex (by omega)
    have hsub : S.filter (· < Nat.find ex) ⊆ insert (Nat.find ex - 1)
        (S.filter (· < Nat.find ex - 1)) := fun x hx => by
      simp only [mem_filter, mem_insert] at hx ⊢
      by_cases hx' : x = Nat.find ex - 1
      · exact Or.inl hx'
      · exact Or.inr ⟨hx.1, by omega⟩
    have := (card_le_card hsub).trans (card_insert_le _ _)
    omega

/-- The targets `U` split between the parents at `0` and `p`: either a set `U₁ ∋ W` of size `r`
for the parent at `p` with no target outside `U₁` one step `p` below one in `U₁`, or a chain of
`r + 1` targets `W − j p`. -/
theorem chainPart (U : Finset ℕ) {W p r : ℕ} (hp : 1 ≤ p) (hW : W ∈ U) (hr1 : 1 ≤ r)
    (hr : r ≤ #U) :
    (∃ U1 ⊆ U, #U1 = r ∧ W ∈ U1 ∧ ∀ u ∈ U, u ∉ U1 → u + p ∉ U1) ∨
      (∀ j ≤ r, j * p ≤ W ∧ W - j * p ∈ U) := by
  classical
  by_cases hall : ∀ j ≤ r, j * p ≤ W ∧ W - j * p ∈ U
  · exact Or.inr hall
  left
  have ex : ∃ j, ¬ (j * p ≤ W ∧ W - j * p ∈ U) := by
    push Not at hall ⊢
    obtain ⟨j, -, h⟩ := hall
    exact ⟨j, h⟩
  set m := Nat.find ex with hm
  have hmP : ¬ (m * p ≤ W ∧ W - m * p ∈ U) := Nat.find_spec ex
  have hlt : ∀ i < m, i * p ≤ W ∧ W - i * p ∈ U := fun i hi => not_not.1 (Nat.find_min ex hi)
  have hm1 : 1 ≤ m := by
    by_contra h
    exact hmP ⟨by rw [show m = 0 by omega]; simp, by rw [show m = 0 by omega]; simpa⟩
  have hmr : m ≤ r := by
    by_contra h
    push Not at h
    apply hall
    intro j hj
    exact hlt j (by omega)
  set chain := (range m).image (fun i => W - i * p) with hch
  have chU : chain ⊆ U := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact (hlt i (mem_range.1 hi)).2
  have chc : #chain = m := by
    rw [hch, card_image_of_injOn, card_range]
    intro i hi j hj e
    simp only [coe_range, Set.mem_Iio] at hi hj
    have h1 := (hlt i hi).1; have h2 := (hlt j hj).1
    have : i * p = j * p := by simp only at e; omega
    exact Nat.eq_of_mul_eq_mul_right hp this
  set rest := U \ chain with hrest
  have hrc : #rest = #U - m := by rw [hrest, card_sdiff_of_subset chU, chc]
  obtain ⟨θ, hθ⟩ := exists_thresh rest (k := r - m) (by omega)
  set F := rest.filter (· < θ) with hF
  have hd : Disjoint chain F := disjoint_left.2 fun x h1 h2 => by
    simp only [hF, hrest, mem_filter, mem_sdiff] at h2; exact h2.1.2 h1
  refine ⟨chain ∪ F, union_subset chU (fun x hx => by
    simp only [hF, hrest, mem_filter, mem_sdiff] at hx; exact hx.1.1), ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hd, chc, hθ]; omega
  · exact mem_union_left _ (mem_image.2 ⟨0, mem_range.2 (by omega), by simp⟩)
  · intro u hu hn hup
    rcases mem_union.1 hup with h | h
    · obtain ⟨i, hi, e⟩ := mem_image.1 h
      have hi' := mem_range.1 hi
      have h1 := (hlt i hi').1
      by_cases hi1 : i + 1 < m
      · apply hn
        refine mem_union_left _ (mem_image.2 ⟨i + 1, mem_range.2 hi1, ?_⟩)
        have := (hlt (i + 1) hi1).1
        rw [Nat.succ_mul]; omega
      · have him : m = i + 1 := by omega
        apply hmP
        rw [him, Nat.succ_mul]
        refine ⟨by omega, ?_⟩
        rw [show W - (i * p + p) = u by omega]; exact hu
    · simp only [hF, hrest, mem_filter, mem_sdiff] at h
      apply hn
      refine mem_union_right _ ?_
      simp only [hF, hrest, mem_filter, mem_sdiff]
      exact ⟨⟨hu, fun hc => hn (mem_union_left _ hc)⟩, by omega⟩

def pp (l T rr : ℕ) : ℕ := if rr < l then 0 else if rr < T then 1 else 2

theorem mk {q : ℕ} {G : Finset ℕ} {X Y l T D P0 P1 P2 cs : ℕ} {x lp : ℕ → ℕ} (hlT : l ≤ T)
    (hP : P0 ≠ P1 ∧ P0 ≠ P2 ∧ P1 ≠ P2 ∧ P0 < cs ∧ P1 < cs ∧ P2 < cs ∧ P0 ∉ G ∧ P1 ∉ G ∧
      P2 ∉ G ∧ P0 < Y ∧ P1 < Y ∧ P2 < Y)
    (hx : ∀ r < T, q + 1 ≤ x r ∧ x r < cs)
    (hxi : ∀ r < T, ∀ r' < T, x r = x r' → r = r')
    (hs : ∀ r < T, x r + (if r < l then P0 else P1) ∉ G ∧
      x r + (if r < l then P0 else P1) ≠ P0 ∧ x r + (if r < l then P0 else P1) ≠ P1 ∧
      x r + (if r < l then P0 else P1) ≠ P2 ∧ x r + (if r < l then P0 else P1) < cs + P2)
    (hsi : ∀ r < T, ∀ r' < T, x r + (if r < l then P0 else P1) =
      x r' + (if r' < l then P0 else P1) → r = r')
    (hc : q + 1 ≤ cs ∧ cs < q + X ∧ cs + P2 ∉ G)
    (hl : ∀ j < D, lp j < Y ∧ lp j ≠ P0 ∧ lp j ≠ P1 ∧ P2 < lp j ∧ cs + lp j ∉ G)
    (hli : ∀ j < D, ∀ j' < D, lp j = lp j' → j = j') :
    Lay2 q G X Y 0 3 (T + 1) D (pp l T) (fun _ => T) (fun _ => 0)
      (fun i => if i = 0 then P0 else if i = 1 then P1 else P2)
      (fun r => if r < T then x r else cs) lp := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := hP
  obtain ⟨c1, c2, c3⟩ := hc
  have ypc : ∀ i < 3, (if i = 0 then P0 else if i = 1 then P1 else P2) < cs := fun i hi => by
    split_ifs <;> omega
  have rs : ∀ r < T + 1, (r < T ∧ (if r < T then x r else cs) = x r ∧
      (if pp l T r = 0 then P0 else if pp l T r = 1 then P1 else P2) =
        (if r < l then P0 else P1)) ∨
      (r = T ∧ (if r < T then x r else cs) = cs ∧
        (if pp l T r = 0 then P0 else if pp l T r = 1 then P1 else P2) = P2) := by
    intro r hr
    by_cases h : r < T
    · refine Or.inl ⟨h, if_pos h, ?_⟩
      unfold pp
      by_cases h' : r < l
      · simp [h']
      · simp [h', h]
    · refine Or.inr ⟨by omega, if_neg h, ?_⟩
      unfold pp
      simp [show ¬ r < l by omega, h]
  refine
    { pp_lt := fun r hr => by unfold pp; split_ifs <;> omega
      lc_lt := fun _ _ => by omega
      dl_lt := fun j hj => absurd hj (by omega)
      dl_inj := fun j hj => absurd hj (by omega)
      dl_G := fun j hj => absurd hj (by omega)
      dl_yp := fun j hj => absurd hj (by omega)
      dl_lp := fun j hj => absurd hj (by omega)
      yp_lt := fun i hi => by split_ifs <;> omega
      yp_inj := fun i hi i' hi' e => by
        beta_reduce at e; split_ifs at e <;> omega
      yp_G := fun i hi => by split_ifs <;> assumption
      yp_lp := fun i hi j hj => by
        have := hl j hj; beta_reduce; split_ifs <;> omega
      yp_row := fun i hi r hr => ?_
      yp_lf := fun i hi j hj => by
        have := ypc i hi; beta_reduce; simp only [lt_irrefl, if_false]; omega
      xp_rng := fun r hr => ?_
      xp_inj := fun r hr r' hr' e => ?_
      row_inj := fun r hr r' hr' e => ?_
      row_G := fun r hr => ?_
      row_lf := fun r hr j hj => ?_
      lp_lt := fun j hj => (hl j hj).1
      lp_inj := hli
      lf_inj := fun j hj j' hj' e => hli j hj j' hj' (by
        beta_reduce at e; simp only [lt_irrefl, if_false] at e; omega)
      lf_G := fun j hj => by
        beta_reduce; simp only [lt_irrefl, if_false]; rw [Nat.add_comm]; exact (hl j hj).2.2.2.2 }
  · beta_reduce
    rcases rs r hr with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> rw [e1, e2]
    · have := hs r h
      split_ifs at this ⊢ <;> omega
    · have := ypc i hi; omega
  · beta_reduce
    rcases rs r hr with ⟨h, e1, -⟩ | ⟨h, e1, -⟩ <;> rw [e1]
    · have := hx r h; omega
    · omega
  · beta_reduce at e
    rcases rs r hr with ⟨h, e1, -⟩ | ⟨h, e1, -⟩ <;> rcases rs r' hr' with ⟨h', e1', -⟩ | ⟨h', e1', -⟩ <;>
      rw [e1, e1'] at e
    · exact hxi r h r' h' e
    · have := hx r h; omega
    · have := hx r' h'; omega
    · omega
  · beta_reduce at e
    rcases rs r hr with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> rcases rs r' hr' with ⟨h', e1', e2'⟩ | ⟨h', e1', e2'⟩ <;>
      rw [e1, e1', e2, e2'] at e
    · exact hsi r h r' h' e
    · have := (hs r h).2.2.2.2; omega
    · have := (hs r' h').2.2.2.2; omega
    · omega
  · beta_reduce
    rcases rs r hr with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> rw [e1, e2]
    · exact (hs r h).1
    · exact c3
  · have hlj := hl j hj
    beta_reduce
    simp only [lt_irrefl, if_false]
    rcases rs r hr with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> rw [e1, e2]
    · have := (hs r h).2.2.2.2; omega
    · omega

/-- The centre of the continuation from `W` on at parent `P2`, its `D` leaves in
`[H + 1, H + 1 + D + K - i)`. -/
theorem cen {G : Finset ℕ} {K W P2 i D H : ℕ} (hK : #G ≤ K)
    (hi : i ≤ #(G.filter (· < W + P2))) (hP2H : P2 ≤ H) :
    ∃ (cs : ℕ) (lp : ℕ → ℕ), W ≤ cs ∧ cs + i ≤ W + K ∧ cs + P2 ∉ G ∧
      (∀ j < D, H + 1 ≤ lp j ∧ lp j + i < H + 1 + D + K ∧ cs + lp j ∉ G) ∧
      (∀ j < D, ∀ j' < D, lp j = lp j' → j = j') := by
  classical
  set cs := Stage.grd G W (fun _ => P2) 0 with hcs
  have c0W : W ≤ cs := by simpa using Stage.grd_ge G W (fun _ => P2) 0
  have c0G : cs + P2 ∉ G := Stage.grd_avoid G W (fun _ => P2) 0
  have hcnt : cs ≤ W + 0 + #(G.filter (fun z => W + P2 ≤ z ∧ z < cs + P2)) :=
    Stage.grd_cnt G W (c := fun _ => P2) (fun _ _ _ => le_rfl) 0
  set L := (Ico (H + 1) (H + 1 + D + (K - i))).filter (fun y => cs + y ∉ G) with hL
  have hbad : #((Ico (H + 1) (H + 1 + D + (K - i))).filter (fun y => cs + y ∈ G)) + #L =
      D + (K - i) := by
    rw [hL, card_filter_add_card_filter_not, Nat.card_Ico]; omega
  have f0 := N2.filt_le G cs (H + 1) (H + 1 + D + (K - i))
  have k0 := OT.card3 G (a := W + P2) (b := cs + P2) (c := cs + (H + 1))
    (d := cs + (H + 1 + D + (K - i))) (by omega) (by omega)
  obtain ⟨lp, hlp, hli⟩ := N2.pickD (S := L) (D := D) (by omega)
  refine ⟨cs, lp, c0W, by omega, c0G, fun j hj => ?_, hli⟩
  have := hlp j hj
  simp only [hL, mem_filter, mem_Ico] at this
  exact ⟨this.1.1, by omega, this.2⟩

theorem getD_rep0 (n rr : ℕ) : (List.replicate n (0 : ℤ)).getD rr 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl

theorem getD_rep2 {l r rr : ℕ} (h : rr < l + r) :
    (List.replicate l (-1 : ℤ) ++ List.replicate r 1).getD rr 0 = if rr < l then -1 else 1 := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h1
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, if_pos h1]; rfl
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate, List.length_replicate,
      if_pos (by omega)]; rfl

/-- The list lemma on two groups of rows (`l` rows at shift `wa`, then `r` at `wc`). -/
theorem pickLR {l r : ℕ} {d : List ℤ} (hd : Scr.ListOK d) (hlen : d.length = l + r)
    (A C : Finset ℕ) (wa wc : ℕ) (hA : ∀ rr < l, ((l + r : ℕ) : ℤ) + d.getD rr 0 ≤ #A)
    (hC : ∀ rr < l + r, l ≤ rr → ((l + r : ℕ) : ℤ) + d.getD rr 0 ≤ #C) :
    ∃ x : ℕ → ℕ, (∀ rr < l + r, x rr ∈ (if rr < l then A else C)) ∧
      ∀ rr < l + r, ∀ rr' < l + r, rr ≠ rr' → x rr ≠ x rr' ∧
        x rr + (if rr < l then wa else wc) ≠ x rr' + (if rr' < l then wa else wc) := by
  obtain ⟨x, hx, hne⟩ := Stage.list_pick hd hlen (fun rr => if rr < l then A else C)
    (fun rr => if rr < l then wa else wc) (fun rr hr => by
      by_cases h : rr < l
      · simp only [if_pos h]; exact hA rr h
      · simp only [if_neg h]; exact hC rr hr (by omega))
  exact ⟨x, hx, hne⟩

set_option maxHeartbeats 4000000 in
/-- **[D] Lemma 9 rows**: lengths `(l + r + 3 + K, 3 + D + K)`. -/
theorem coreL9 {q K l r D : ℕ} {G : Finset ℕ} (hK : #G ≤ K) (hl1 : 1 ≤ l) (hlr : l ≤ r)
    (o0 : Scr.ListOK (List.replicate (l + r) 0))
    (o1 : Scr.ListOK (List.replicate l (-1) ++ List.replicate r 1)) :
    ∃ yp xp lp, Lay2 q G (l + r + 3 + K) (3 + D + K) 0 3 (l + r + 1) D (pp l (l + r))
      (fun _ => l + r) (fun _ => 0) yp xp lp := by
  classical
  set ys := Stage.grd G 0 (fun _ => 0) with hys
  have ysm : StrictMono ys := Stage.grd_mono G 0 _
  have ysG : ∀ j, ys j ∉ G := fun j => by simpa using Stage.grd_avoid G 0 (fun _ => 0) j
  have y01 : ys 0 < ys 1 := ysm (by norm_num)
  have y12 : ys 1 < ys 2 := ysm (by norm_num)
  have fc2 : ys 2 ≤ 2 + #(G.filter (· < ys 2)) := free_count G 2 (ys 2) le_rfl
  obtain ⟨i, hi, -⟩ := Stage.exists_fix (fun i => #(G.filter (· < q + (l + r) + 2 + i + ys 1)))
    (fun a b h => card_le_card fun z hz => by
      simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩) K
    (fun i => (card_filter_le _ _).trans hK)
  have hiK : i ≤ K := hi ▸ (card_filter_le _ _).trans hK
  have hcS : ys 2 < q + (l + r) + 2 + i + ys 1 := by
    by_contra h
    have := free_count G 2 (q + (l + r) + 2 + i + ys 1) (show _ ≤ ys 2 by omega)
    rw [hi] at this; omega
  have g2 : #(G.filter (· < ys 2)) ≤ #(G.filter (· < ys 2 + 1)) :=
    card_le_card fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
  have hzi : ys 2 ≤ 2 + i := by
    have : #(G.filter (· < ys 2)) ≤ #(G.filter (· < q + (l + r) + 2 + i + ys 1)) :=
      card_le_card fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
    omega
  set W := q + (l + r) + 2 + i with hW
  set LA := (Ico (q + 1) W).filter (fun x => ys 2 < ys 0 + x ∧ ys 0 + x ∉ G) with hLA
  set LC := (Ico (q + 1) (W + ys 1 - ys 2)).filter (fun x => ys 2 + x ∉ G) with hLC
  have cLA : l + r - 1 + (ys 2 - (ys 2 - ys 0 - q)) ≤ #LA := by
    set lo := q + 1 + (ys 2 - ys 0 - q) with hlo
    have cov : Ico lo W ⊆ LA ∪ (Ico lo W).filter (fun x => ys 0 + x ∈ G) := by
      intro x hx
      simp only [hLA, mem_union, mem_filter, mem_Ico] at hx ⊢
      by_cases h1 : ys 0 + x ∈ G
      · exact Or.inr ⟨hx, h1⟩
      · exact Or.inl ⟨⟨by omega, hx.2⟩, by omega, h1⟩
    have c1 := card_le_card cov
    have c3 := card_union_le LA ((Ico lo W).filter (fun x => ys 0 + x ∈ G))
    have c5 := N2.filt_le G (ys 0) lo W
    have c6 := OT.card2 G (a := ys 2 + 1) (b := ys 0 + lo) (c := ys 0 + W)
      (e := W + ys 1) (by omega) (by omega) (by omega)
    rw [Nat.card_Ico] at c1
    omega
  have cLC : l + r - 1 + ys 1 ≤ #LC := by
    have cov : Ico (q + 1) (W + ys 1 - ys 2) ⊆ LC ∪
        (Ico (q + 1) (W + ys 1 - ys 2)).filter (fun x => ys 2 + x ∈ G) := by
      intro x hx
      simp only [hLC, mem_union, mem_filter, mem_Ico] at hx ⊢
      by_cases h1 : ys 2 + x ∈ G
      · exact Or.inr ⟨hx, h1⟩
      · exact Or.inl ⟨hx, h1⟩
    have c1 := card_le_card cov
    have c3 := card_union_le LC ((Ico (q + 1) (W + ys 1 - ys 2)).filter (fun x => ys 2 + x ∈ G))
    have c5 := N2.filt_le G (ys 2) (q + 1) (W + ys 1 - ys 2)
    have c6 := OT.card2 G (a := ys 2 + 1) (b := ys 2 + (q + 1)) (c := ys 2 + (W + ys 1 - ys 2))
      (e := W + ys 1) (by omega) (by omega) (by omega)
    rw [Nat.card_Ico] at c1
    omega
  -- the list cases
  have fin : ∀ (P0 P1 P2 : ℕ) (x : ℕ → ℕ), P0 ≠ P1 → P0 ≠ P2 → P1 ≠ P2 → P0 ≤ 2 + i →
      P1 ≤ 2 + i → P2 ≤ 2 + i → P0 ∉ G → P1 ∉ G → P2 ∉ G →
      i ≤ #(G.filter (· < W + P2)) →
      (∀ rr < l + r, q + 1 ≤ x rr ∧ x rr < W) →
      (∀ rr < l + r, ∀ rr' < l + r, x rr = x rr' → rr = rr') →
      (∀ rr < l + r, x rr + (if rr < l then P0 else P1) ∉ G ∧
        x rr + (if rr < l then P0 else P1) ≠ P0 ∧ x rr + (if rr < l then P0 else P1) ≠ P1 ∧
        x rr + (if rr < l then P0 else P1) ≠ P2 ∧ x rr + (if rr < l then P0 else P1) < W + P2) →
      (∀ rr < l + r, ∀ rr' < l + r, x rr + (if rr < l then P0 else P1) =
        x rr' + (if rr' < l then P0 else P1) → rr = rr') →
      ∃ yp xp lp, Lay2 q G (l + r + 3 + K) (3 + D + K) 0 3 (l + r + 1) D (pp l (l + r))
        (fun _ => l + r) (fun _ => 0) yp xp lp := by
    intro P0 P1 P2 x d01 d02 d12 b0 b1 b2 g0 g1 g2' hiP hx hxi hs hsi
    obtain ⟨cs, lp, e1, e2, e3, e4, e5⟩ := cen (D := D) (H := 2 + i) hK hiP b2
    exact ⟨_, _, _, mk (by omega)
      ⟨d01, d02, d12, by omega, by omega, by omega, g0, g1, g2', by omega, by omega, by omega⟩
      (fun rr hr => ⟨(hx rr hr).1, by have := (hx rr hr).2; omega⟩) hxi
      (fun rr hr => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hs rr hr
        exact ⟨a1, a2, a3, a4, by omega⟩) hsi
      ⟨by omega, by omega, e3⟩
      (fun j hj => by have := e4 j hj; exact ⟨by omega, by omega, by omega, by omega, this.2.2⟩)
      e5⟩
  have hiW1 : i ≤ #(G.filter (· < W + ys 1)) := by rw [hi]
  have listCase : ∀ x : ℕ → ℕ, (∀ rr < l + r, x rr ∈ (if rr < l then LA else LC)) →
      (∀ rr < l + r, ∀ rr' < l + r, rr ≠ rr' → x rr ≠ x rr' ∧
        x rr + (if rr < l then ys 0 else ys 2) ≠ x rr' + (if rr' < l then ys 0 else ys 2)) →
      ∃ yp xp lp, Lay2 q G (l + r + 3 + K) (3 + D + K) 0 3 (l + r + 1) D (pp l (l + r))
        (fun _ => l + r) (fun _ => 0) yp xp lp := by
    intro x hx hne
    have mem : ∀ rr < l + r, q + 1 ≤ x rr ∧ x rr < W ∧ ys 2 < x rr + (if rr < l then ys 0 else ys 2) ∧
        x rr + (if rr < l then ys 0 else ys 2) ∉ G ∧
        x rr + (if rr < l then ys 0 else ys 2) < W + ys 1 := fun rr hr => by
      have h := hx rr hr
      by_cases hl : rr < l
      · simp only [if_pos hl, hLA, mem_filter, mem_Ico] at h ⊢
        exact ⟨h.1.1, h.1.2, by omega, by rw [Nat.add_comm]; exact h.2.2, by omega⟩
      · simp only [if_neg hl, hLC, mem_filter, mem_Ico] at h ⊢
        exact ⟨h.1.1, by omega, by omega, by rw [Nat.add_comm]; exact h.2, by omega⟩
    refine fin (ys 0) (ys 2) (ys 1) x (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (ysG 0) (ysG 2) (ysG 1) hiW1 (fun rr hr => ⟨(mem rr hr).1, (mem rr hr).2.1⟩)
      (fun rr hr rr' hr' e => by by_contra hn; exact (hne rr hr rr' hr' hn).1 e)
      (fun rr hr => ?_) (fun rr hr rr' hr' e => by by_contra hn; exact (hne rr hr rr' hr' hn).2 e)
    obtain ⟨m1, m2, m3, m4, m5⟩ := mem rr hr
    refine ⟨m4, ?_, ?_, ?_, m5⟩ <;> split_ifs at m3 ⊢ <;> omega
  by_cases hI : l + r ≤ #LA
  · obtain ⟨x, hx, hne⟩ := pickLR (l := l) (r := r) o0 (by simp) LA LC (ys 0) (ys 2)
      (fun rr hr => by rw [getD_rep0]; push_cast; omega)
      (fun rr hr _ => by rw [getD_rep0]; push_cast; omega)
    exact listCase x hx hne
  by_cases hII : l + r + 1 ≤ #LC
  · obtain ⟨x, hx, hne⟩ := pickLR (l := l) (r := r) o1 (by simp) LA LC (ys 0) (ys 2)
      (fun rr hr => by rw [getD_rep2 (by omega), if_pos hr]; push_cast; omega)
      (fun rr hr h => by rw [getD_rep2 hr, if_neg (by omega)]; push_cast; omega)
    exact listCase x hx hne
  -- the failure case: `q = 0`, `y₀ = 0`, `y₁ = 1`
  have hq0 : q = 0 ∧ ys 0 = 0 := by omega
  have hy1 : ys 1 = 1 := by omega
  obtain ⟨hq, h0⟩ := hq0
  have g0 : (0 : ℕ) ∉ G := h0 ▸ ysG 0
  have g1 : (1 : ℕ) ∉ G := hy1 ▸ ysG 1
  have hiW : i ≤ #(G.filter (· < W + 1)) := by rw [← hy1]; exact hiW1
  set U := (Ico (ys 2 + 1) (W + 1)).filter (· ∉ G) with hU
  have hUm : ∀ u ∈ U, ys 2 < u ∧ u ≤ W ∧ u ∉ G := fun u hu => by
    simp only [hU, mem_filter, mem_Ico] at hu; exact ⟨by omega, by omega, hu.2⟩
  have cU : l + r ≤ #U := by
    have cov : Ico (ys 2 + 1) (W + 1) ⊆ U ∪ (Ico (ys 2 + 1) (W + 1)).filter (· ∈ G) := by
      intro x hx
      by_cases h1 : x ∈ G
      · exact mem_union_right _ (mem_filter.2 ⟨hx, h1⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h1⟩)
    have c1 := card_le_card cov
    have c3 := card_union_le U ((Ico (ys 2 + 1) (W + 1)).filter (· ∈ G))
    have c5 : #((Ico (ys 2 + 1) (W + 1)).filter (· ∈ G)) ≤
        #(G.filter (fun z => ys 2 + 1 ≤ z ∧ z < W + 1)) :=
      card_le_card fun z hz => by
        simp only [mem_filter, mem_Ico] at hz ⊢; exact ⟨hz.2, hz.1.1, hz.1.2⟩
    have c6 := OT.card2 G (a := ys 2 + 1) (b := ys 2 + 1) (c := W + 1) (e := W + ys 1)
      (by omega) (by omega) (by omega)
    rw [Nat.card_Ico] at c1
    omega
  have cU2 : #U ≤ l + r := by
    have : #U ≤ #LC := card_le_card_of_injOn (fun u => u - ys 2) (fun u hu => by
        have := hUm u hu
        simp only [hLC, mem_filter, mem_Ico, coe_filter, Set.mem_setOf_eq]
        exact ⟨⟨by omega, by omega⟩, by rw [show ys 2 + (u - ys 2) = u by omega]; exact this.2.2⟩)
      (fun u hu v hv e => by
        have := hUm u hu; have := hUm v hv; simp only at e; omega)
    omega
  have hWU : W ∈ U := by
    by_contra hn
    have : #U ≤ #LA := card_le_card fun u hu => by
      have hm := hUm u hu
      have hne : u ≠ W := fun e => hn (e ▸ hu)
      simp only [hLA, mem_filter, mem_Ico]
      rw [h0, Nat.zero_add]
      exact ⟨⟨by omega, by omega⟩, by omega, hm.2.2⟩
    omega
  have hUc : #U = l + r := by omega
  rcases chainPart U (p := ys 2) (r := r) (by omega) hWU (by omega) (by omega) with
    ⟨U1, hU1, hU1c, hWU1, hcl⟩ | hch
  · set U0 := U \ U1 with hU0
    have hU0c : #U0 = l := by rw [hU0, card_sdiff_of_subset hU1]; omega
    obtain ⟨e0, he0, he0i⟩ := N2.pickD (S := U0) (D := l) (by omega)
    obtain ⟨e1, he1, he1i⟩ := N2.pickD (S := U1) (D := r) (by omega)
    have m0 : ∀ rr < l, e0 rr ∈ U ∧ e0 rr ∉ U1 := fun rr hr => by
      have := he0 rr hr; simp only [hU0, mem_sdiff] at this; exact this
    have m0' : ∀ rr < l, ys 2 < e0 rr ∧ e0 rr < W ∧ e0 rr ∉ G := fun rr hr => by
      have h := hUm _ (m0 rr hr).1
      have : e0 rr ≠ W := fun e => (m0 rr hr).2 (e ▸ hWU1)
      exact ⟨h.1, by omega, h.2.2⟩
    have m1 : ∀ j < r, ys 2 < e1 j ∧ e1 j ≤ W ∧ e1 j ∉ G := fun j hj => hUm _ (hU1 (he1 j hj))
    refine fin 0 (ys 2) 1 (fun rr => if rr < l then e0 rr else e1 (rr - l) - ys 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g0 (ysG 2) g1 hiW
      (fun rr hr => ?_) (fun rr hr rr' hr' e => ?_) (fun rr hr => ?_) (fun rr hr rr' hr' e => ?_)
    · by_cases h : rr < l
      · simp only [if_pos h]; have := m0' rr h; omega
      · simp only [if_neg h]; have := m1 (rr - l) (by omega); omega
    · by_cases h : rr < l <;> by_cases h' : rr' < l <;> simp only [h, h', if_true, if_false] at e
      · exact he0i rr h rr' h' e
      · have := m1 (rr' - l) (by omega)
        exact absurd (show e0 rr + ys 2 = e1 (rr' - l) by omega ▸ he1 (rr' - l) (by omega))
          (fun hm => hcl _ (m0 rr h).1 (m0 rr h).2 (by rw [show e0 rr + ys 2 = e1 (rr' - l) by omega]; exact he1 _ (by omega)))
      · have := m1 (rr - l) (by omega)
        exact absurd e (fun e' => hcl _ (m0 rr' h').1 (m0 rr' h').2
          (by rw [show e0 rr' + ys 2 = e1 (rr - l) by omega]; exact he1 _ (by omega)))
      · have := m1 (rr - l) (by omega); have := m1 (rr' - l) (by omega)
        have := he1i (rr - l) (by omega) (rr' - l) (by omega) (by omega); omega
    · by_cases h : rr < l
      · simp only [if_pos h]; have := m0' rr h
        exact ⟨by rw [Nat.add_zero]; exact this.2.2, by omega, by omega, by omega, by omega⟩
      · simp only [if_neg h]; have := m1 (rr - l) (by omega)
        refine ⟨by rw [show e1 (rr - l) - ys 2 + ys 2 = e1 (rr - l) by omega]; exact this.2.2,
          by omega, by omega, by omega, by omega⟩
    · by_cases h : rr < l <;> by_cases h' : rr' < l <;> simp only [h, h', if_true, if_false] at e
      · exact he0i rr h rr' h' (by omega)
      · have := m1 (rr' - l) (by omega)
        exact absurd (he1 (rr' - l) (by omega)) (by
          rw [show e1 (rr' - l) = e0 rr by omega]; exact (m0 rr h).2)
      · have := m1 (rr - l) (by omega)
        exact absurd (he1 (rr - l) (by omega)) (by
          rw [show e1 (rr - l) = e0 rr' by omega]; exact (m0 rr' h').2)
      · have := m1 (rr - l) (by omega); have := m1 (rr' - l) (by omega)
        have := he1i (rr - l) (by omega) (rr' - l) (by omega) (by omega); omega
  · set v : ℕ → ℕ := fun j => W - j * ys 2 with hv
    have hvU : ∀ j ≤ r, v j ∈ U := fun j hj => (hch j hj).2
    have hvm : ∀ j ≤ r, ys 2 < v j ∧ v j ≤ W ∧ v j ∉ G := fun j hj => hUm _ (hvU j hj)
    have hvs : ∀ j < r, v (j + 1) + ys 2 = v j := fun j hj => by
      have h1 := (hch (j + 1) (by omega)).1
      simp only [hv]; rw [Nat.succ_mul] at h1 ⊢; omega
    have hvi : ∀ j ≤ r, ∀ j' ≤ r, v j = v j' → j = j' := fun j hj j' hj' e => by
      have h1 := (hch j hj).1; have h2 := (hch j' hj').1
      have e' : W - j * ys 2 = W - j' * ys 2 := e
      have e2 : j * ys 2 = j' * ys 2 := by omega
      exact Nat.eq_of_mul_eq_mul_right (show 0 < ys 2 by omega) e2
    have hv0 : v 0 = W := by simp [hv]
    have hvr : v r ≤ 2 + i := by
      have h1 := (hch r le_rfl).1
      have h2 : r * 2 ≤ r * ys 2 := Nat.mul_le_mul_left r (by omega)
      simp only [hv]; omega
    set U1 := (range r).image v with hU1
    have hU1U : U1 ⊆ U := fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx; exact hvU j (by have := mem_range.1 hj; omega)
    have hU1c : #U1 = r := by
      rw [hU1, card_image_of_injOn, card_range]
      intro j hj j' hj' e
      simp only [coe_range, Set.mem_Iio] at hj hj'
      exact hvi j (by omega) j' (by omega) e
    have hvrU1 : v r ∉ U1 := fun h => by
      obtain ⟨j, hj, e⟩ := mem_image.1 h
      have := hvi j (by have := mem_range.1 hj; omega) r le_rfl e
      have := mem_range.1 hj; omega
    set U0 := (U \ U1).erase (v r) with hU0
    have hU0c : #U0 = l - 1 := by
      rw [hU0, card_erase_of_mem (mem_sdiff.2 ⟨hvU r le_rfl, hvrU1⟩), card_sdiff_of_subset hU1U]
      omega
    obtain ⟨e0, he0, he0i⟩ := N2.pickD (S := U0) (D := l - 1) (by omega)
    have m0 : ∀ k < l - 1, e0 k ∈ U ∧ (∀ j < r, e0 k ≠ v j) ∧ e0 k ≠ v r := fun k hk => by
      have := he0 k hk
      simp only [hU0, mem_erase, mem_sdiff] at this
      exact ⟨this.2.1, fun j hj e => this.2.2 (e ▸ mem_image.2 ⟨j, mem_range.2 hj, rfl⟩), this.1⟩
    have m0' : ∀ k < l - 1, ys 2 < e0 k ∧ e0 k < W ∧ e0 k ∉ G := fun k hk => by
      have h := hUm _ (m0 k hk).1
      have := (m0 k hk).2.1 0 (by omega)
      rw [hv0] at this
      exact ⟨h.1, by omega, h.2.2⟩
    have hvr1 := hvm r le_rfl
    refine fin 0 (ys 2) (v r) (fun rr => if rr = 0 then 1 else if rr < l then e0 (rr - 1)
        else v (rr - l + 1))
      (by omega) (by omega) (by omega) (by omega) (by omega) hvr g0 (ysG 2) hvr1.2.2
      (le_trans hiW (card_le_card fun z hz => by
        simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩))
      (fun rr hr => ?_) (fun rr hr rr' hr' e => ?_) (fun rr hr => ?_) (fun rr hr rr' hr' e => ?_)
    · by_cases h0' : rr = 0
      · simp only [if_pos h0']; omega
      · by_cases h : rr < l
        · simp only [if_neg h0', if_pos h]; have := m0' (rr - 1) (by omega); omega
        · simp only [if_neg h0', if_neg h]
          have := hvm (rr - l + 1) (by omega); have := hvs (rr - l) (by omega)
          have := hvm (rr - l) (by omega); omega
    · by_cases a0 : rr = 0 <;> by_cases a0' : rr' = 0 <;> by_cases h : rr < l <;>
        by_cases h' : rr' < l <;> simp only [a0, a0', h, h', if_true, if_false] at e <;>
        first
        | omega
        | (have := m0' (rr - 1) (by omega); omega)
        | (have := m0' (rr' - 1) (by omega); omega)
        | (have := hvm (rr - l + 1) (by omega); omega)
        | (have := hvm (rr' - l + 1) (by omega); omega)
        | (have := he0i (rr - 1) (by omega) (rr' - 1) (by omega) e; omega)
        | (have := hvi (rr - l + 1) (by omega) (rr' - l + 1) (by omega) e; omega)
        | skip
      · by_cases hj : rr' - l + 1 < r
        · exact absurd e ((m0 (rr - 1) (by omega)).2.1 _ hj)
        · exact absurd (show e0 (rr - 1) = v r by rw [e, show rr' - l + 1 = r by omega])
            (m0 (rr - 1) (by omega)).2.2
      · by_cases hj : rr - l + 1 < r
        · exact absurd e.symm ((m0 (rr' - 1) (by omega)).2.1 _ hj)
        · exact absurd (show e0 (rr' - 1) = v r by rw [← e, show rr - l + 1 = r by omega])
            (m0 (rr' - 1) (by omega)).2.2
    · by_cases h0' : rr = 0
      · simp only [if_pos h0', show rr < l by omega, if_true]
        exact ⟨by rw [Nat.add_zero]; exact g1, by omega, by omega, by omega, by omega⟩
      · by_cases h : rr < l
        · simp only [if_neg h0', if_pos h, Nat.add_zero]
          have := m0' (rr - 1) (by omega)
          exact ⟨this.2.2, by omega, by omega, (m0 (rr - 1) (by omega)).2.2, by omega⟩
        · simp only [if_neg h0', if_neg h]
          have e1 := hvs (rr - l) (by omega)
          have := hvm (rr - l) (by omega)
          rw [e1]
          refine ⟨this.2.2, by omega, by omega, fun e => ?_, by omega⟩
          have := hvi (rr - l) (by omega) r le_rfl e; omega
    · by_cases a0 : rr = 0 <;> by_cases a0' : rr' = 0 <;> by_cases h : rr < l <;>
        by_cases h' : rr' < l <;>
        simp only [a0, a0', h, h', if_true, if_false, Nat.add_zero, show (0 : ℕ) < l by omega] at e <;>
        first
        | omega
        | (have := m0' (rr - 1) (by omega); omega)
        | (have := m0' (rr' - 1) (by omega); omega)
        | (rw [hvs (rr - l) (by omega)] at e; have := hvm (rr - l) (by omega); omega)
        | (rw [hvs (rr' - l) (by omega)] at e; have := hvm (rr' - l) (by omega); omega)
        | (have := he0i (rr - 1) (by omega) (rr' - 1) (by omega) e; omega)
        | (rw [hvs (rr - l) (by omega), hvs (rr' - l) (by omega)] at e
           have := hvi (rr - l) (by omega) (rr' - l) (by omega) e; omega)
        | skip
      · rw [hvs (rr' - l) (by omega)] at e
        exact absurd e ((m0 (rr - 1) (by omega)).2.1 _ (by omega))
      · rw [hvs (rr - l) (by omega)] at e
        exact absurd e.symm ((m0 (rr' - 1) (by omega)).2.1 _ (by omega))

end L9

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

namespace L9

noncomputable def eP (u v : V) : ℕ :=
  if v ∈ hch T u then enumOf (hch T u) (fun c => #(T.ch c)) v else 2
noncomputable def B0 (u : V) : Finset V := (bareG T u).filter fun w => eP T u (T.par w) = 0
noncomputable def B1 (u : V) : Finset V := (bareG T u).filter fun w => eP T u (T.par w) ≠ 0
noncomputable def eG (u w : V) : ℕ :=
  if w ∈ bareG T u then
    (if eP T u (T.par w) = 0 then enumOf (B0 T u) (fun _ => (0 : ℕ)) w
      else #(B0 T u) + enumOf (B1 T u) (fun _ => (0 : ℕ)) w)
  else #(bareG T u)

theorem enum (u : V) (hh : #(hch T u) = 2) (hs : s2 T u = 1) (hP : #(cents T u) = 1)
    (hl : #(mixd T u) = 0) :
    1 ≤ #(B0 T u) ∧ #(B0 T u) ≤ #(B1 T u) ∧ #(B0 T u) + #(B1 T u) = #(bareG T u) ∧
    Enum T u (tLv T u) 3 (#(bareG T u) + 1) #(fLv T u) (pp #(B0 T u) #(bareG T u))
      (fun _ => #(bareG T u)) (oD T u) (eP T u) (eG T u)
      (enumOf (fLv T u) fun _ => (0 : ℕ)) := by
  have hmix : mixd T u = ∅ := card_eq_zero.1 hl
  have bpar : ∀ w ∈ bareG T u, T.par w ∈ hch T u := fun w hw => by
    rcases bare_par T hw with h | h
    · exact h
    · rw [hmix] at h; simp at h
  have hs' : #(sch T u) = 1 := hs
  have one : ∀ S : Finset V, #S = 1 → ∀ v ∈ S, ∀ w ∈ S, v = w := fun S h v hv w hw =>
    card_le_one.1 (by omega) v hv w hw
  have eH := enumOf_enum (hch T u) (fun c => #(T.ch c))
  have ePh : ∀ v ∈ hch T u, eP T u v = enumOf (hch T u) (fun c => #(T.ch c)) v := fun v h => by
    simp only [eP, if_pos h]
  have ePs : ∀ v ∈ sch T u, eP T u v = 2 := fun v h => by
    simp only [eP, if_neg (fun h' => disjoint_left.1 (hch_sch_disj T u) h' h)]
  obtain ⟨A, hA, hA0⟩ := eH.surj (show 0 < #(hch T u) by omega)
  obtain ⟨B, hB, hB1⟩ := eH.surj (show 1 < #(hch T u) by omega)
  have hB0 : B0 T u = T.ch A := by
    ext w
    simp only [B0, mem_filter]
    constructor
    · rintro ⟨hw, he⟩
      have hp := bpar w hw
      rw [ePh _ hp, ← hA0] at he
      rw [← eH.inj _ hp _ hA he]
      exact (gS_par T (bare_gS T hw)).2.1
    · intro hw
      refine ⟨ch_hch_bare T hA hw, ?_⟩
      rw [ch_par T hw, ePh _ hA, hA0]
  have hB1' : B1 T u = T.ch B := by
    ext w
    simp only [B1, mem_filter]
    constructor
    · rintro ⟨hw, he⟩
      have hp := bpar w hw
      have := eH.lt _ hp
      rw [ePh _ hp] at he
      have e1 : enumOf (hch T u) (fun c => #(T.ch c)) (T.par w) =
          enumOf (hch T u) (fun c => #(T.ch c)) B := by rw [hB1]; omega
      rw [← eH.inj _ hp _ hB e1]
      exact (gS_par T (bare_gS T hw)).2.1
    · intro hw
      refine ⟨ch_hch_bare T hB hw, ?_⟩
      rw [ch_par T hw, ePh _ hB, hB1]; omega
  have hle : #(T.ch A) ≤ #(T.ch B) :=
    enumOf_le (κ := fun c => #(T.ch c)) hA hB (by rw [hA0, hB1]; omega)
  have hA1 : 1 ≤ #(T.ch A) := by
    obtain ⟨-, h1, -⟩ := (mem_hch T).1 hA
    exact card_pos.2 (nonempty_iff_ne_empty.2 ((htGe_one T).1 h1))
  have hsum : #(B0 T u) + #(B1 T u) = #(bareG T u) := by
    rw [B0, B1, card_filter_add_card_filter_not]
  have e0 := enumOf_enum (B0 T u) (fun _ => (0 : ℕ))
  have e1 := enumOf_enum (B1 T u) (fun _ => (0 : ℕ))
  have eLE := enumOf_enum (fLv T u) (fun _ => (0 : ℕ))
  have eGb : ∀ w ∈ bareG T u, (eP T u (T.par w) = 0 ∧ w ∈ B0 T u ∧
      eG T u w = enumOf (B0 T u) (fun _ => (0 : ℕ)) w) ∨
      (eP T u (T.par w) ≠ 0 ∧ w ∈ B1 T u ∧
        eG T u w = #(B0 T u) + enumOf (B1 T u) (fun _ => (0 : ℕ)) w) := fun w hw => by
    by_cases h : eP T u (T.par w) = 0
    · exact Or.inl ⟨h, mem_filter.2 ⟨hw, h⟩, by simp only [eG, if_pos hw, if_pos h]⟩
    · exact Or.inr ⟨h, mem_filter.2 ⟨hw, h⟩, by simp only [eG, if_pos hw, if_neg h]⟩
  have eGc : ∀ w ∈ cents T u, eG T u w = #(bareG T u) := fun w hw => by
    simp only [eG, if_neg (cent_not_bare T hw)]
  refine ⟨by rw [hB0]; exact hA1, by rw [hB0, hB1']; exact hle, hsum, ?_⟩
  have hPi : ∀ v ∈ pars T u, ∀ w ∈ pars T u, eP T u v = eP T u w → v = w := fun v hv w hw h => by
    rcases mem_union.1 ((pars_eq T u) ▸ hv) with a | a <;>
      rcases mem_union.1 ((pars_eq T u) ▸ hw) with b | b
    · rw [ePh v a, ePh w b] at h; exact eH.inj v a w b h
    · rw [ePh v a, ePs w b] at h; have := eH.lt v a; omega
    · rw [ePs v a, ePh w b] at h; have := eH.lt w b; omega
    · exact one _ hs' v a w b
  exact {
    hD := fun v hv => (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
    hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
    hP := fun v hv => by
      rcases mem_union.1 ((pars_eq T u) ▸ hv) with a | a
      · rw [ePh v a]; have := eH.lt v a; omega
      · rw [ePs v a]; omega
    hPi := hPi
    hG := fun w hw => by
      by_cases hb : w ∈ bareG T u
      · have hp := bpar w hb
        have := eH.lt _ hp
        rcases eGb w hb with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h3]
        · have := e0.lt w h2
          refine ⟨by omega, ?_⟩
          unfold pp; rw [if_pos this, h1]
        · have := e1.lt w h2
          refine ⟨by omega, ?_⟩
          unfold pp; rw [if_neg (by omega), if_pos (by omega)]
          rw [ePh _ hp] at h1 ⊢; omega
      · have hc := bare_or_cent T hw hb
        rw [eGc w hc, ePs _ (par_cent T hc)]
        refine ⟨by omega, ?_⟩
        unfold pp; rw [if_neg (by omega), if_neg (by omega)]
    hGi := fun v hv w hw h => by
      by_cases hbv : v ∈ bareG T u <;> by_cases hbw : w ∈ bareG T u
      · rcases eGb v hbv with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
          rcases eGb w hbw with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;> rw [a3, b3] at h
        · exact e0.inj v a2 w b2 h
        · have := e0.lt v a2; omega
        · have := e0.lt w b2; omega
        · exact e1.inj v a2 w b2 (by omega)
      · rw [eGc w (bare_or_cent T hw hbw)] at h
        rcases eGb v hbv with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rw [a3] at h
        · have := e0.lt v a2; omega
        · have := e1.lt v a2; omega
      · rw [eGc v (bare_or_cent T hv hbv)] at h
        rcases eGb w hbw with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;> rw [b3] at h
        · have := e0.lt w b2; omega
        · have := e1.lt w b2; omega
      · exact one _ hP v (bare_or_cent T hv hbv) w (bare_or_cent T hw hbw)
    hL := fun x hx => ⟨eLE.lt x hx, by rw [eGc _ (fLv_cent T hx)]⟩
    hLi := eLE.inj }

end L9

/-- **The `[D]` Lemma 9 rows** (`h = 2`, `s = P = 1`, `ℓ = 0`, `ρ ∈ {1, 2}`): terminal
profile `(T + 3, t + 3 + D)`. -/
theorem l9T (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).l) = (2, 1, 1, 0))
    (hρ : 1 ≤ (tupOf T u).ρ ∧ (tupOf T u).ρ ≤ 2) :
    UProf T.par col (shortT T u) u ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ + 3)
      ((tupOf T u).t + 3 + ((tupOf T u).P + (tupOf T u).e)) := by
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h1, h2, h3, h5⟩ := hτ
  have eT := card_bareG T u
  have eD := card_fLv T u
  unfold Tup.T at eT; unfold Tup.D at eD
  obtain ⟨hl1, hlr, hsum, he⟩ := L9.enum T u (by exact h1) (by exact h2) (by exact h3) (by exact h5)
  set l := #(L9.B0 T u) with hl
  set r := #(L9.B1 T u) with hr
  have ok : Scr.ListOK (List.replicate (l + r) 0) ∧
      Scr.ListOK (List.replicate l (-1) ++ List.replicate r 1) := by
    have : (l = 1 ∧ r = 2) ∨ (l = 1 ∧ r = 3) ∨ (l = 2 ∧ r = 2) := by omega
    rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;>
      exact ⟨okB_sound (by decide), okB_sound (by decide)⟩
  refine fun q Z _ => ?_
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
  have hc := card_downG Z a
  obtain ⟨yp, xp, lp, hlay⟩ := L9.coreL9 (q := q) (G := downG Z a) (K := #(downG Z a))
    (D := #(fLv T u)) le_rfl hl1 hlr ok.1 ok.2
  rw [hsum] at hlay
  have hs := hlay.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hlay.yp_G i hi))
    (fun r hr => not_mem_of_downG (hlay.row_G r hr))
    (fun l hl' => not_mem_of_downG (hlay.lf_G l hl'))
  have hm := hs.mono (X' := (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ + 3 + #Z)
    (Y' := (tupOf T u).t + 3 + ((tupOf T u).P + (tupOf T u).e) + #Z) (by omega)
    (by have : tLv T u = (tupOf T u).t := rfl; omega)
  obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm (oD T u) (L9.eP T u) (L9.eG T u)
    (enumOf (fLv T u) fun _ => (0 : ℕ)) he.hD he.hDi he.hP he.hPi he.hG he.hGi he.hL he.hLi
  exact ⟨pos, hfit⟩

end Tree

end SevenFifths
