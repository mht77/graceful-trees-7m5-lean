import SFScOT

/-!
# [A] Theorem `twoextended` at `h = 2` (`source-18b/arc/proof.tex` l.879–932)

Tuple `(2, 2, 2, 0, 0, 0, t)`: four parents with one child each, two of them centres with one
leaf. Profile `(7, 6 + t)` (saving two, `b = 1`). Proved as [D] Lemma 7 with `b = g = 1`,
`c = 0` (parents `y₀, y₃` bare, `y₁, y₂` centres) and, when the bare lists fail
(`y₀ = 0`, `y₁ = 1`), the fallback of `otherterminal`: bare at `w` and `U − 1` under `0, 1`,
centres under `y₂, y₃`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace TE

/-- Two centres at parents `pc₀ ≤ pc₁` from `U` on (skipping guarded sums), their leaves from
`R` (the first from `R + δ` plus the skip difference), leaves below `H + K`. -/
theorem ctrLeaf2 {q K U pc0 pc1 R i δ H X0 : ℕ} {G : Finset ℕ} (hK : #G ≤ K)
    (hi : i ≤ #(G.filter (· < U + pc0))) (hRi : R + δ + 2 ≤ H + i) (hpc : pc1 + 2 ≤ R + δ)
    (hpR : pc1 < R) (h01 : pc0 ≤ pc1) (hU : U + 2 ≤ q + X0 + i) :
    ∃ c0 c1 l0 l1, U ≤ c0 ∧ c0 < c1 ∧ c1 < q + X0 + K ∧ c0 + pc0 ∉ G ∧ c1 + pc1 ∉ G ∧
      R ≤ l0 ∧ R ≤ l1 ∧ l0 < H + K ∧ l1 < H + K ∧ l0 ≠ l1 ∧ c0 + l0 ≠ c1 + l1 ∧ c0 + l0 ∉ G ∧
      c1 + l1 ∉ G ∧ c1 + pc1 < c0 + l0 ∧ c1 + pc1 < c1 + l1 := by
  classical
  set cs := Stage.grd G U (fun j => if j = 0 then pc0 else pc1) with hcs
  have hmono : Monotone (fun j : ℕ => if j = 0 then pc0 else pc1) := fun a b h => by
    simp only; split_ifs <;> omega
  have c0U : U ≤ cs 0 := by simpa using Stage.grd_ge G U (fun j => if j = 0 then pc0 else pc1) 0
  have c01 : cs 0 < cs 1 := Stage.grd_succ G U _ 0
  have c0G : cs 0 + pc0 ∉ G := by simpa using Stage.grd_avoid G U (fun j => if j = 0 then pc0 else pc1) 0
  have c1G : cs 1 + pc1 ∉ G := by simpa using Stage.grd_avoid G U (fun j => if j = 0 then pc0 else pc1) 1
  have hcnt : cs 1 ≤ U + 1 + #(G.filter (fun z => U + pc0 ≤ z ∧ z < cs 1 + pc1)) := by
    simpa using Stage.grd_cnt G U hmono 1
  set lo := R + δ + (cs 1 - 1) - cs 0 with hlo
  set L0 := (Ico lo (H + K)).filter (fun y => cs 0 + y ∉ G) with hL0
  set L1 := (Ico R (H + K)).filter (fun y => cs 1 + y ∉ G) with hL1
  have hbad0 : #((Ico lo (H + K)).filter (fun y => cs 0 + y ∈ G)) + #L0 = H + K - lo := by
    rw [hL0, card_filter_add_card_filter_not, Nat.card_Ico]
  have hbad1 : #((Ico R (H + K)).filter (fun y => cs 1 + y ∈ G)) + #L1 = H + K - R := by
    rw [hL1, card_filter_add_card_filter_not, Nat.card_Ico]
  have f0 := N2.filt_le G (cs 0) lo (H + K)
  have f1 := N2.filt_le G (cs 1) R (H + K)
  have k0 := OT.card3 G (a := U + pc0) (b := cs 1 + pc1) (c := cs 0 + lo) (d := cs 0 + (H + K))
    (by omega) (by omega)
  have k1 := OT.card3 G (a := U + pc0) (b := cs 1 + pc1) (c := cs 1 + R) (d := cs 1 + (H + K))
    (by omega) (by omega)
  have hA : 2 ≤ #L0 := by omega
  have hB : 2 ≤ #L1 := by omega
  obtain ⟨l0, hl0, l1, hl1, hne, hsne⟩ := OT.pick2 hA hB (cs 0) (cs 1)
  simp only [hL0, hL1, mem_filter, mem_Ico] at hl0 hl1
  refine ⟨cs 0, cs 1, l0, l1, c0U, c01, by omega, c0G, c1G, by omega, hl1.1.1, hl0.1.2, hl1.1.2,
    hne, by omega, hl0.2, hl1.2, by omega, by omega⟩

def lc (l : ℕ) : ℕ := 2 + l

theorem mk {q : ℕ} {G : Finset ℕ} {X Y R P0 P1 P2 P3 x0 x1 c0 c1 l0 l1 : ℕ}
    (hP : P0 ≠ P1 ∧ P0 ≠ P2 ∧ P0 ≠ P3 ∧ P1 ≠ P2 ∧ P1 ≠ P3 ∧ P2 < P3 ∧ P0 < R ∧ P1 < R ∧
      P3 < R ∧ P0 ∉ G ∧ P1 ∉ G ∧ P2 ∉ G ∧ P3 ∉ G)
    (hx : q + 1 ≤ x0 ∧ q + 1 ≤ x1 ∧ x0 ≠ x1 ∧ x0 < c0 ∧ x1 < c0 ∧ c0 < c1 ∧ c1 < q + X)
    (hb : x0 + P0 ∉ G ∧ x1 + P1 ∉ G ∧ x0 + P0 ≠ x1 + P1 ∧ x0 + P0 ≠ P1 ∧ x0 + P0 ≠ P2 ∧
      x0 + P0 ≠ P3 ∧ x1 + P1 ≠ P0 ∧ x1 + P1 ≠ P2 ∧ x1 + P1 ≠ P3 ∧ x0 + P0 < c0 + P2 ∧
      x1 + P1 < c0 + P2 ∧ R ≤ c0 + P2)
    (hc : c0 + P2 ∉ G ∧ c1 + P3 ∉ G)
    (hl : R ≤ l0 ∧ R ≤ l1 ∧ l0 < Y ∧ l1 < Y ∧ l0 ≠ l1 ∧ c0 + l0 ≠ c1 + l1 ∧ c0 + l0 ∉ G ∧
      c1 + l1 ∉ G ∧ c1 + P3 < c0 + l0 ∧ c1 + P3 < c1 + l1) (hRY : R ≤ Y) :
    Lay2 q G X Y 0 4 4 2 (fun r => r) lc (fun _ => 0)
      (fun i => if i = 0 then P0 else if i = 1 then P1 else if i = 2 then P2 else P3)
      (fun r => if r = 0 then x0 else if r = 1 then x1 else if r = 2 then c0 else c1)
      (fun l => if l = 0 then l0 else l1) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := hP
  obtain ⟨x1', x2', x3', x4', x5', x6', x7'⟩ := hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hb
  obtain ⟨c1', c2'⟩ := hc
  obtain ⟨l1', l2', l3', l4', l5', l6', l7', l8', l9', l10'⟩ := hl
  refine
    { pp_lt := fun r hr => hr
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
  all_goals try simp only [lc] at *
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

set_option maxHeartbeats 1000000 in
/-- **[A] Theorem `twoextended`, `h = 2`**: lengths `(7 + K, 6 + K)`. -/
theorem coreTE {q K : ℕ} {G : Finset ℕ} (hK : #G ≤ K) :
    ∃ yp xp lp, Lay2 q G (7 + K) (6 + K) 0 4 4 2 (fun r => r) lc (fun _ => 0) yp xp lp := by
  classical
  set ys := Stage.grd G 0 (fun _ => 0) with hys
  have ysm : StrictMono ys := Stage.grd_mono G 0 _
  have ysG : ∀ j, ys j ∉ G := fun j => by simpa using Stage.grd_avoid G 0 (fun _ => 0) j
  have y01 : ys 0 < ys 1 := ysm (by norm_num)
  have y12 : ys 1 < ys 2 := ysm (by norm_num)
  have y23 : ys 2 < ys 3 := ysm (by norm_num)
  have fc3 : ys 3 ≤ 3 + #(G.filter (· < ys 3)) := free_count G 3 (ys 3) le_rfl
  obtain ⟨l, hi, -⟩ := Stage.exists_fix (fun l => #(G.filter (· < q + 5 + l + ys 1)))
    (fun a b h => card_le_card fun z hz => by
      simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩) K
    (fun i => (card_filter_le _ _).trans hK)
  have hiK : l ≤ K := hi ▸ (card_filter_le _ _).trans hK
  have hUR : ys 3 + 1 ≤ q + 5 + l + ys 1 := by
    by_contra h
    have := free_count G 3 (q + 5 + l + ys 1) (show _ ≤ ys 3 by omega)
    rw [hi] at this; omega
  have g3 : #(G.filter (· < ys 3)) ≤ #(G.filter (· < ys 3 + 1)) :=
    card_le_card fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
  have hzl : ys 3 ≤ 3 + l := by
    have : #(G.filter (· < ys 3)) ≤ #(G.filter (· < q + 5 + l + ys 1)) :=
      card_le_card fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
    omega
  set A := (Ico (q + 1) (q + 5 + l)).filter (fun x => q + (ys 3 + 1) ≤ ys 0 + x ∧
    ys 0 + x ∉ G) with hAd
  set B := (Ico (q + 1) (q + 5 + l)).filter (fun x => q + (ys 3 + 1) ≤ ys 3 + x ∧
    ys 3 + x < q + 5 + l + ys 1 ∧ ys 3 + x ∉ G) with hBd
  have hA : 1 + ys 0 ≤ #A := by
    have cov : Ico (q + ys 3 + 1 - ys 0) (q + 5 + l) ⊆ A ∪
        (Ico (q + ys 3 + 1 - ys 0) (q + 5 + l)).filter (fun x => ys 0 + x ∈ G) := by
      intro x hx
      simp only [hAd, mem_union, mem_filter, mem_Ico] at hx ⊢
      by_cases h1 : ys 0 + x ∈ G
      · exact Or.inr ⟨hx, h1⟩
      · exact Or.inl ⟨⟨by omega, hx.2⟩, by omega, h1⟩
    have c1 := card_le_card cov
    have c3 := card_union_le A ((Ico (q + ys 3 + 1 - ys 0) (q + 5 + l)).filter
      (fun x => ys 0 + x ∈ G))
    have c5 := N2.filt_le G (ys 0) (q + ys 3 + 1 - ys 0) (q + 5 + l)
    have c6 := OT.card2 G (a := ys 3 + 1) (b := ys 0 + (q + ys 3 + 1 - ys 0))
      (c := ys 0 + (q + 5 + l)) (e := q + 5 + l + ys 1) (by omega) (by omega) (by omega)
    rw [Nat.card_Ico] at c1
    omega
  have hB : 1 + ys 1 ≤ #B := by
    have cov : Ico (q + 1) (q + 5 + l + ys 1 - ys 3) ⊆ B ∪
        (Ico (q + 1) (q + 5 + l + ys 1 - ys 3)).filter (fun x => ys 3 + x ∈ G) := by
      intro x hx
      simp only [hBd, mem_union, mem_filter, mem_Ico] at hx ⊢
      by_cases h1 : ys 3 + x ∈ G
      · exact Or.inr ⟨hx, h1⟩
      · exact Or.inl ⟨⟨hx.1, by omega⟩, by omega, by omega, h1⟩
    have c1 := card_le_card cov
    have c3 := card_union_le B ((Ico (q + 1) (q + 5 + l + ys 1 - ys 3)).filter
      (fun x => ys 3 + x ∈ G))
    have c5 := N2.filt_le G (ys 3) (q + 1) (q + 5 + l + ys 1 - ys 3)
    have c6 := OT.card2 G (a := ys 3 + 1) (b := ys 3 + (q + 1))
      (c := ys 3 + (q + 5 + l + ys 1 - ys 3)) (e := q + 5 + l + ys 1) (by omega) (by omega)
      (by omega)
    rw [Nat.card_Ico] at c1
    omega
  have hRY : ys 3 + 1 ≤ 6 + K := by omega
  by_cases hp : ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a + ys 0 ≠ b + ys 3
  · obtain ⟨a, ha, b, hb, hab, hsab⟩ := hp
    simp only [hAd, hBd, mem_filter, mem_Ico] at ha hb
    obtain ⟨d0, d1, m0, m1, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ :=
      ctrLeaf2 (q := q) (K := K) (U := q + 5 + l) (pc0 := ys 1) (pc1 := ys 2) (R := ys 3 + 1)
        (i := l) (δ := 0) (H := 6) (X0 := 7) hK (by rw [hi]) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    exact ⟨_, _, _, mk (R := ys 3 + 1) (P0 := ys 0) (P1 := ys 3) (P2 := ys 1) (P3 := ys 2)
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        ysG 0, ysG 3, ysG 1, ysG 2⟩
      ⟨by omega, by omega, hab, by omega, by omega, e2, by omega⟩
      ⟨by rw [Nat.add_comm]; exact ha.2.2, by rw [Nat.add_comm]; exact hb.2.2.2, hsab, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      ⟨e4, e5⟩ ⟨e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ hRY⟩
  · have hy : ys 0 = 0 ∧ ys 1 = 1 := by
      by_contra h
      exact hp (OT.pick13 (by omega) (by omega) (ys 0) (ys 3))
    obtain ⟨w, hw⟩ := card_pos.1 (show 0 < #A by omega)
    have hpB : ∀ b ∈ B, b = w ∨ b + ys 3 = w + ys 0 := fun b hb => by
      by_contra h
      exact hp ⟨w, hw, b, hb, by omega, by omega⟩
    obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.1 (show 1 < #B by omega)
    have key : w ∈ B ∧ ∃ b' ∈ B, b' + ys 3 = w := by
      rcases hpB b1 hb1 with h1 | h1 <;> rcases hpB b2 hb2 with h2 | h2
      · omega
      · exact ⟨h1 ▸ hb1, b2, hb2, by omega⟩
      · exact ⟨h2 ▸ hb2, b1, hb1, by omega⟩
      · omega
    obtain ⟨hwB, b', hb'B, hb'w⟩ := key
    have hw' := hw
    simp only [hAd, hBd, mem_filter, mem_Ico] at hw' hwB hb'B
    rw [hy.1, Nat.zero_add] at hw'
    have hU : w + ys 3 = q + 5 + l := by
      by_contra h
      apply hp
      refine ⟨ys 3 + w, ?_, b', ?_, by omega, by omega⟩
      · simp only [hAd, mem_filter, mem_Ico]
        rw [hy.1, Nat.zero_add]
        exact ⟨⟨by omega, by omega⟩, by omega, hwB.2.2.2⟩
      · simp only [hBd, mem_filter, mem_Ico]; exact hb'B
    have hUG : q + 4 + l + ys 1 ∉ G := by
      rw [show q + 4 + l + ys 1 = ys 3 + w by omega]; exact hwB.2.2.2
    have hi2 : l ≤ #(G.filter (· < q + 5 + l + ys 2)) := by
      rw [← hi]; exact card_le_card fun z hz => by
        simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
    obtain ⟨d0, d1, m0, m1, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ :=
      ctrLeaf2 (q := q) (K := K) (U := q + 5 + l) (pc0 := ys 2) (pc1 := ys 3) (R := ys 3 + 1)
        (i := l) (δ := 1) (H := 6) (X0 := 7) hK hi2 (by omega) (by omega) (by omega) (by omega)
        (by omega)
    exact ⟨_, _, _, mk (R := ys 3 + 1) (P0 := ys 0) (P1 := ys 1) (P2 := ys 2) (P3 := ys 3)
      (x0 := w) (x1 := q + 4 + l)
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        ysG 0, ysG 1, ysG 2, ysG 3⟩
      ⟨by omega, by omega, by omega, by omega, by omega, e2, by omega⟩
      ⟨by rw [hy.1, Nat.add_zero]; exact hw'.2.2, hUG, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega⟩
      ⟨e4, e5⟩ ⟨e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ hRY⟩

end TE

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

namespace TE

noncomputable def eP (u v : V) : ℕ :=
  if v ∈ hch T u then enumOf (hch T u) (fun _ => (0 : ℕ)) v
  else 2 + enumOf (sch T u) (fun _ => (0 : ℕ)) v
noncomputable def eL (u x : V) : ℕ := enumOf (sch T u) (fun _ => (0 : ℕ)) (T.par (T.par x))

theorem enum (u : V) (hh : #(hch T u) = 2) (hs : s2 T u = 2) (hP : #(cents T u) = 2)
    (hl : #(mixd T u) = 0) (hT : #(bareG T u) = 2) (hD : #(fLv T u) = 2) :
    Enum T u (tLv T u) 4 4 2 (fun r => r) lc (oD T u) (eP T u) (fun w => eP T u (T.par w))
      (eL T u) := by
  have hmix : mixd T u = ∅ := card_eq_zero.1 hl
  have bpar : ∀ w ∈ bareG T u, T.par w ∈ hch T u := fun w hw => by
    rcases bare_par T hw with h | h
    · exact h
    · rw [hmix] at h; simp at h
  have hs' : #(sch T u) = 2 := hs
  have eH := enumOf_enum (hch T u) (fun _ => (0 : ℕ))
  have eS := enumOf_enum (sch T u) (fun _ => (0 : ℕ))
  have ePh : ∀ v ∈ hch T u, eP T u v = enumOf (hch T u) (fun _ => (0 : ℕ)) v := fun v h => by
    simp only [eP, if_pos h]
  have ePs : ∀ v ∈ sch T u, eP T u v = 2 + enumOf (sch T u) (fun _ => (0 : ℕ)) v := fun v h => by
    simp only [eP, if_neg (fun h' => disjoint_left.1 (hch_sch_disj T u) h' h)]
  have injB : Set.InjOn T.par (bareG T u) := T9.injOn_of_onto T.par bpar (fun c hc => by
    obtain ⟨hcu, h1, -⟩ := (mem_hch T).1 hc
    obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 ((htGe_one T).1 h1)
    exact ⟨w, ch_hch_bare T hc hw, ch_par T hw⟩) (by rw [hT, hh])
  have injC : Set.InjOn T.par (cents T u) := T9.injOn_of_onto T.par (fun w hw => par_cent T hw)
    (fun c hc => T9.sch_cent T hc) (by rw [hP, hs'])
  have injL : Set.InjOn T.par (fLv T u) := T9.injOn_of_onto T.par (fun x hx => fLv_cent T hx)
    (fun w hw => by
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 (mem_filter.1 hw).2
      exact ⟨x, mem_biUnion.2 ⟨w, cent_gS T hw, hx⟩, ch_par T hx⟩) (by rw [hD, hP])
  have hPi : ∀ v ∈ pars T u, ∀ w ∈ pars T u, eP T u v = eP T u w → v = w := fun v hv w hw h => by
    rcases mem_union.1 ((pars_eq T u) ▸ hv) with a | a <;>
      rcases mem_union.1 ((pars_eq T u) ▸ hw) with b | b
    · rw [ePh v a, ePh w b] at h; exact eH.inj v a w b h
    · rw [ePh v a, ePs w b] at h; have := eH.lt v a; omega
    · rw [ePs v a, ePh w b] at h; have := eH.lt w b; omega
    · rw [ePs v a, ePs w b] at h; exact eS.inj v a w b (by omega)
  have gpar : ∀ w ∈ gS T u, T.par w ∈ pars T u := fun w hw => (gS_par T hw).1
  exact {
    hD := fun v hv => (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
    hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
    hP := fun v hv => by
      rcases mem_union.1 ((pars_eq T u) ▸ hv) with a | a
      · rw [ePh v a]; have := eH.lt v a; omega
      · rw [ePs v a]; have := eS.lt v a; omega
    hPi := hPi
    hG := fun w hw => ⟨by
      rcases mem_union.1 ((pars_eq T u) ▸ gpar w hw) with a | a
      · rw [ePh _ a]; have := eH.lt _ a; omega
      · rw [ePs _ a]; have := eS.lt _ a; omega, rfl⟩
    hGi := fun v hv w hw h => by
      have e := hPi _ (gpar v hv) _ (gpar w hw) h
      by_cases hbv : v ∈ bareG T u <;> by_cases hbw : w ∈ bareG T u
      · exact injB hbv hbw e
      · have := par_cent T (bare_or_cent T hw hbw); rw [← e] at this
        exact absurd this (fun h' => disjoint_left.1 (hch_sch_disj T u) (bpar v hbv) h')
      · have := par_cent T (bare_or_cent T hv hbv); rw [e] at this
        exact absurd this (fun h' => disjoint_left.1 (hch_sch_disj T u) (bpar w hbw) h')
      · exact injC (bare_or_cent T hv hbv) (bare_or_cent T hw hbw) e
    hL := fun x hx => by
      have hc := fLv_cent T hx
      have hs2 := par_cent T hc
      refine ⟨by have := eS.lt _ hs2; unfold eL; omega, ?_⟩
      show 2 + eL T u x = eP T u (T.par (T.par x))
      rw [ePs _ hs2]; rfl
    hLi := fun v hv w hw h => injL hv hw (injC (fLv_cent T hv) (fLv_cent T hw)
      (eS.inj _ (par_cent T (fLv_cent T hv)) _ (par_cent T (fLv_cent T hw)) h)) }

end TE

/-- **[A] Theorem `twoextended`** at `h = 2` (tuple `(2, 2, 2, 0, 0, 0, t)`): terminal profile
`(7, 6 + t)`. -/
theorem teT (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (2, 2, 2, 0, 0, 0)) :
    UProf T.par col (shortT T u) u 7 ((tupOf T u).t + 6) := by
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hτ
  have eT := card_bareG T u
  have eD := card_fLv T u
  unfold Tup.T at eT; unfold Tup.D at eD
  have he := TE.enum T u (by exact h1) (by exact h2) (by exact h3) (by exact h5) (by omega)
    (by omega)
  refine fun q Z _ => ?_
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
  have hc := card_downG Z a
  obtain ⟨yp, xp, lp, hl⟩ := TE.coreTE (q := q) (G := downG Z a) (K := #(downG Z a)) le_rfl
  have hs := hl.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hl.yp_G i hi))
    (fun r hr => not_mem_of_downG (hl.row_G r hr)) (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
  have hm := hs.mono (X' := 7 + #Z) (Y' := (tupOf T u).t + 6 + #Z) (by omega)
    (by have : tLv T u = (tupOf T u).t := rfl; omega)
  obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm (oD T u) (TE.eP T u)
    (fun w => TE.eP T u (T.par w)) (TE.eL T u) he.hD he.hDi he.hP he.hPi he.hG he.hGi he.hL
    he.hLi
  exact ⟨pos, hfit⟩

/-- `rates` V5 at `s = 2`: saving two. -/
theorem te_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (2, 2, 2, 0, 0, 0)) :
    ∃ A B, Sav T col u .term A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta =
      Scr.formula (tupOf T u) + 6 * ((2 : ℕ) : ℤ) := by
  refine ⟨_, _, teT T col hcol u hτ, ?_⟩
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hτ
  rw [sc_eq]
  have := scT_eq (tupOf T u) (b := 1) (S := 2) (by omega) (by omega)
  convert this using 2 <;> simp only [h1, h2, h3, h4, h5, h6] <;> omega

end Tree

end SevenFifths
