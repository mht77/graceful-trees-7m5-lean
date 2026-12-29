import SFScDM

/-!
# [A] Theorem `p2` case 2 (`source-18b/arc/proof.tex` l.808–832): `rates` V4

Tuple `(0, 2, 2, 0, 1, 0, t)`: a single parent with one centre, a mixed parent with a bare child
and a centre, one leaf at each centre. Profile `(4, t + 5)`. The placement is that of
`DM.place`; both leaves go above the parents, the one at the greatest first position from a
list of at least three, the other from a list of at least one.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace V4

set_option maxHeartbeats 2000000 in
/-- `DM.mk` with a second leaf `y₂` at the single parent's centre `c`. -/
theorem mk {q : ℕ} {G : Finset ℕ} {X Y v w a b c y y2 : ℕ}
    (hp : v ≠ w ∧ v < Y ∧ w < Y ∧ v ∉ G ∧ w ∉ G) (hy : y < Y ∧ y ≠ v ∧ y ≠ w)
    (hy2 : y2 < Y ∧ y2 ≠ v ∧ y2 ≠ w ∧ y2 ≠ y)
    (hx : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ q + 1 ≤ a ∧ q + 1 ≤ b ∧ q + 1 ≤ c ∧ a < q + X ∧ b < q + X ∧
      c < q + X)
    (hg : a + v ∉ G ∧ b + v ∉ G ∧ c + w ∉ G ∧ y + b ∉ G ∧ y2 + c ∉ G)
    (hs : a + v ≠ v ∧ a + v ≠ w ∧ b + v ≠ v ∧ b + v ≠ w ∧ c + w ≠ v ∧ c + w ≠ w ∧ y + b ≠ v ∧
      y + b ≠ w ∧ a + v ≠ b + v ∧ a + v ≠ c + w ∧ a + v ≠ y + b ∧ b + v ≠ c + w ∧
      b + v ≠ y + b ∧ c + w ≠ y + b)
    (hs2 : y2 + c ≠ v ∧ y2 + c ≠ w ∧ y2 + c ≠ a + v ∧ y2 + c ≠ b + v ∧ y2 + c ≠ c + w ∧
      y2 + c ≠ y + b) :
    Lay2 q G X Y 0 2 3 2 (fun r => if r = 0 then 0 else 1) (fun j => if j = 0 then 2 else 0)
      (fun _ => 0) (fun i => if i = 0 then w else v)
      (fun r => if r = 0 then c else if r = 1 then a else b) (fun j => if j = 0 then y else y2) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  obtain ⟨y1, y2', y3⟩ := hy
  obtain ⟨z1, z2, z3, z4⟩ := hy2
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := hx
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14⟩ := hs
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hs2
  refine
    { pp_lt := fun r hr => by split_ifs <;> omega
      lc_lt := fun j hj => by split_ifs <;> omega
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
  · interval_cases l <;> simp <;> assumption

/-- **[A] Theorem `p2` case 2**: lengths `(4 + K, 5 + K)`. -/
theorem coreV4 {q K : ℕ} {G : Finset ℕ} (hK : #G ≤ K) :
    ∃ yp xp lp, Lay2 q G (4 + K) (5 + K) 0 2 3 2 (fun r => if r = 0 then 0 else 1)
      (fun j => if j = 0 then 2 else 0) (fun _ => 0) yp xp lp := by
  classical
  rcases DM.place (q := q) hK with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hK0, rfl⟩ | ⟨v, w, a, b, c, m, hp⟩
  · exact ⟨_, _, _, mk (q := 0) (v := 3) (w := 0) (a := 2) (b := 3) (c := 1) (y := 4) (y2 := 1)
      ⟨by omega, by omega, by omega, by simp, by simp⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      ⟨by simp, by simp, by simp, by simp, by simp⟩
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  · exact ⟨_, _, _, mk (q := 0) (v := 0) (w := K + 2) (a := 1) (b := K + 3) (c := 3) (y := K + 4)
      (y2 := K + 3)
      ⟨by omega, by omega, by omega, by simp, by simp⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      ⟨by simp, by simp only [mem_Ico]; omega, by simp only [mem_Ico]; omega,
        by simp only [mem_Ico]; omega, by simp only [mem_Ico]; omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, hlow⟩ := hp
  have cB := DM.lcount (Y0 := 5) hK h1 h2 h3 h4 hlow b (by norm_num)
  set LC := ((Ico (m + 1) (5 + K)).filter (fun y => c + y ∉ G)).filter
    (fun y => c + y ≠ a + v ∧ c + y ≠ b + v) with hLC
  have cC : 1 ≤ #LC := by
    have cA := DM.lcount (Y0 := 5) hK h1 h2 h3 h4 hlow c (by norm_num)
    have : ((Ico (m + 1) (5 + K)).filter (fun y => c + y ∉ G)) ⊆
        LC ∪ (((Ico (m + 1) (5 + K)).filter (fun y => c + y = a + v ∨ c + y = b + v))) :=
      fun y hy => by
        by_cases h : c + y ≠ a + v ∧ c + y ≠ b + v
        · exact mem_union_left _ (mem_filter.2 ⟨hy, h⟩)
        · refine mem_union_right _ (mem_filter.2 ⟨(mem_filter.1 hy).1, by tauto⟩)
    have e1 := (card_le_card this).trans (card_union_le _ _)
    have e2 : #((Ico (m + 1) (5 + K)).filter (fun y => c + y = a + v ∨ c + y = b + v)) ≤ 2 := by
      have : (Ico (m + 1) (5 + K)).filter (fun y => c + y = a + v ∨ c + y = b + v) ⊆
          {a + v - c, b + v - c} := fun y hy => by
        simp only [mem_filter] at hy
        simp only [mem_insert, mem_singleton]; omega
      exact (card_le_card this).trans card_le_two
    omega
  obtain ⟨y2, hy2, y, hy, hne, hsum⟩ := OT.pick13 (A := LC)
    (B := (Ico (m + 1) (5 + K)).filter (fun y => b + y ∉ G)) cC (by omega) c b
  simp only [hLC, mem_filter, mem_Ico] at hy2 hy
  exact ⟨_, _, _, mk (q := q) (v := v) (w := w) (a := a) (b := b) (c := c) (y := y) (y2 := y2)
    ⟨h4, by omega, by omega, h5, h6⟩ ⟨by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega⟩
    ⟨by omega, h11, by omega, h7, by omega, h8, by omega, by omega, by omega⟩
    ⟨h16, h17, h18, by rw [Nat.add_comm]; exact hy.2, by rw [Nat.add_comm]; exact hy2.1.2⟩
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      h19, by omega, h20, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩

end V4

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

namespace V4

noncomputable def eP (u v : V) : ℕ := if v ∈ mixd T u then 1 else 0
noncomputable def eG (u w : V) : ℕ :=
  if w ∈ bareG T u then 1 else if T.par w ∈ mixd T u then 2 else 0
noncomputable def eL (u x : V) : ℕ := if T.par (T.par x) ∈ mixd T u then 0 else 1

theorem sch_cent {u c : V} (hc : c ∈ sch T u) : ∃ w ∈ cents T u, T.par w = c := by
  obtain ⟨hcu, h2, h3⟩ := (mem_sch T).1 hc
  obtain ⟨w, hw, h1⟩ := (htGe_succ T).1 h2
  refine ⟨w, mem_filter.2 ⟨(mem_gS T).2 ⟨c, hcu, h3, hw⟩, (htGe_one T).1 h1⟩, ch_par T hw⟩

theorem enum (u : V) (hh : #(hch T u) = 0) (hs : s2 T u = 2) (hP : #(cents T u) = 2)
    (hl : #(mixd T u) = 1) (hT : #(bareG T u) = 1) (hD : #(fLv T u) = 2) :
    Enum T u (tLv T u) 2 3 2 (fun r => if r = 0 then 0 else 1) (fun j => if j = 0 then 2 else 0)
      (oD T u) (eP T u) (eG T u) (eL T u) := by
  have hs' : #(sch T u) = 2 := hs
  have one : ∀ S : Finset V, #S ≤ 1 → ∀ v ∈ S, ∀ w ∈ S, v = w := fun S h v hv w hw =>
    card_le_one.1 h v hv w hw
  have hmS : mixd T u ⊆ sch T u := filter_subset _ _
  have hch0 : hch T u = ∅ := card_eq_zero.1 hh
  obtain ⟨Mx, hM⟩ := card_pos.1 (show 0 < #(mixd T u) by omega)
  have hSc : #((sch T u).filter (· ∉ mixd T u)) = 1 := by
    have := card_filter_add_card_filter_not (s := sch T u) (· ∈ mixd T u)
    rw [filter_mem_eq_inter, inter_eq_right.2 hmS] at this; omega
  obtain ⟨S, hS⟩ := card_pos.1 (show 0 < #((sch T u).filter (· ∉ mixd T u)) by omega)
  have hSs := (mem_filter.1 hS).1
  have hSm := (mem_filter.1 hS).2
  obtain ⟨w1, hw1, hw1p⟩ := sch_cent T (hmS hM)
  obtain ⟨w0, hw0, hw0p⟩ := sch_cent T hSs
  have C1 : #((cents T u).filter (fun w => T.par w ∈ mixd T u)) ≤ 1 := by
    have h1 := card_filter_add_card_filter_not (s := cents T u) (fun w => T.par w ∈ mixd T u)
    have := (card_pos (s := (cents T u).filter (fun w => ¬ T.par w ∈ mixd T u))).2
      ⟨w0, mem_filter.2 ⟨hw0, by rw [hw0p]; exact hSm⟩⟩
    omega
  have C0 : #((cents T u).filter (fun w => T.par w ∉ mixd T u)) ≤ 1 := by
    have h1 := card_filter_add_card_filter_not (s := cents T u) (fun w => T.par w ∈ mixd T u)
    have := (card_pos (s := (cents T u).filter (fun w => T.par w ∈ mixd T u))).2
      ⟨w1, mem_filter.2 ⟨hw1, by rw [hw1p]; exact hM⟩⟩
    omega
  have lv : ∀ w ∈ cents T u, ∃ x ∈ fLv T u, T.par x = w := fun w hw => by
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 (mem_filter.1 hw).2
    exact ⟨x, mem_biUnion.2 ⟨w, cent_gS T hw, hx⟩, ch_par T hx⟩
  obtain ⟨x1, hx1, hx1p⟩ := lv w1 hw1
  obtain ⟨x0, hx0, hx0p⟩ := lv w0 hw0
  have L1 : #((fLv T u).filter (fun x => T.par (T.par x) ∈ mixd T u)) ≤ 1 := by
    have h1 := card_filter_add_card_filter_not (s := fLv T u)
      (fun x => T.par (T.par x) ∈ mixd T u)
    have := (card_pos (s := (fLv T u).filter (fun x => ¬ T.par (T.par x) ∈ mixd T u))).2
      ⟨x0, mem_filter.2 ⟨hx0, by rw [hx0p, hw0p]; exact hSm⟩⟩
    omega
  have L0 : #((fLv T u).filter (fun x => T.par (T.par x) ∉ mixd T u)) ≤ 1 := by
    have h1 := card_filter_add_card_filter_not (s := fLv T u)
      (fun x => T.par (T.par x) ∈ mixd T u)
    have := (card_pos (s := (fLv T u).filter (fun x => T.par (T.par x) ∈ mixd T u))).2
      ⟨x1, mem_filter.2 ⟨hx1, by rw [hx1p, hw1p]; exact hM⟩⟩
    omega
  have bm : ∀ w ∈ bareG T u, T.par w ∈ mixd T u := fun w hw => by
    rcases bare_par T hw with h | h
    · rw [hch0] at h; simp at h
    · exact h
  exact {
    hD := fun v hv => (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
    hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
    hP := fun v hv => by unfold eP; split_ifs <;> omega
    hPi := fun v hv w hw h => by
      have pv : v ∈ sch T u := by
        rcases mem_union.1 ((pars_eq T u) ▸ hv) with a | a
        · rw [hch0] at a; simp at a
        · exact a
      have pw : w ∈ sch T u := by
        rcases mem_union.1 ((pars_eq T u) ▸ hw) with a | a
        · rw [hch0] at a; simp at a
        · exact a
      unfold eP at h
      by_cases a : v ∈ mixd T u <;> by_cases b : w ∈ mixd T u
      · exact one _ (by omega) v a w b
      · rw [if_pos a, if_neg b] at h; omega
      · rw [if_neg a, if_pos b] at h; omega
      · exact one ((sch T u).filter (· ∉ mixd T u)) hSc.le v (mem_filter.2 ⟨pv, a⟩) w
          (mem_filter.2 ⟨pw, b⟩)
    hG := fun w hw => by
      unfold eG eP
      by_cases hb : w ∈ bareG T u
      · simp [hb, bm w hb]
      · by_cases hp : T.par w ∈ mixd T u <;> simp [hb, hp]
    hGi := fun v hv w hw h => by
      unfold eG at h
      by_cases a : v ∈ bareG T u <;> by_cases b : w ∈ bareG T u
      · exact one _ (by omega) v a w b
      · rw [if_pos a, if_neg b] at h; split_ifs at h <;> omega
      · rw [if_neg a, if_pos b] at h; split_ifs at h <;> omega
      · have cv := bare_or_cent T hv a
        have cw := bare_or_cent T hw b
        rw [if_neg a, if_neg b] at h
        by_cases a' : T.par v ∈ mixd T u <;> by_cases b' : T.par w ∈ mixd T u
        · exact one _ C1 v (mem_filter.2 ⟨cv, a'⟩) w (mem_filter.2 ⟨cw, b'⟩)
        · rw [if_pos a', if_neg b'] at h; omega
        · rw [if_neg a', if_pos b'] at h; omega
        · exact one _ C0 v (mem_filter.2 ⟨cv, a'⟩) w (mem_filter.2 ⟨cw, b'⟩)
    hL := fun x hx => by
      have hc := fLv_cent T hx
      unfold eL eG
      rw [if_neg (cent_not_bare T hc)]
      by_cases h : T.par (T.par x) ∈ mixd T u <;> simp [h]
    hLi := fun v hv w hw h => by
      unfold eL at h
      by_cases a : T.par (T.par v) ∈ mixd T u <;> by_cases b : T.par (T.par w) ∈ mixd T u
      · exact one _ L1 v (mem_filter.2 ⟨hv, a⟩) w (mem_filter.2 ⟨hw, b⟩)
      · rw [if_pos a, if_neg b] at h; omega
      · rw [if_neg a, if_pos b] at h; omega
      · exact one _ L0 v (mem_filter.2 ⟨hv, a⟩) w (mem_filter.2 ⟨hw, b⟩) }

end V4

/-- **[A] Theorem `p2` case 2**: tuple `(0, 2, 2, 0, 1, 0, t)`, terminal profile `(4, t + 5)`. -/
theorem v4T (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (0, 2, 2, 0, 1, 0)) :
    UProf T.par col (shortT T u) u 4 ((tupOf T u).t + 5) := by
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hτ
  have eT := card_bareG T u
  have eD := card_fLv T u
  unfold Tup.T at eT; unfold Tup.D at eD
  have he := V4.enum T u (by exact h1) (by exact h2) (by exact h3) (by exact h5) (by omega)
    (by omega)
  refine fun q Z _ => ?_
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
  have hc := card_downG Z a
  obtain ⟨yp, xp, lp, hlay⟩ := V4.coreV4 (q := q) (G := downG Z a) (K := #(downG Z a)) le_rfl
  have hs := hlay.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hlay.yp_G i hi))
    (fun r hr => not_mem_of_downG (hlay.row_G r hr))
    (fun l hl' => not_mem_of_downG (hlay.lf_G l hl'))
  have hm := hs.mono (X' := 4 + #Z) (Y' := (tupOf T u).t + 5 + #Z) (by omega)
    (by have : tLv T u = (tupOf T u).t := rfl; omega)
  obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm (oD T u) (V4.eP T u) (V4.eG T u)
    (V4.eL T u) he.hD he.hDi he.hP he.hPi he.hG he.hGi he.hL he.hLi
  exact ⟨pos, hfit⟩

/-- `rates` V4: saving one. -/
theorem v4_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hc : (tupOf T u).s = 2 ∧ (tupOf T u).P = 2 ∧ (tupOf T u).h = 0 ∧ (tupOf T u).e = 0 ∧
      (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = 1) : TSav T col u 1 := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  have hl : (tupOf T u).l = 1 := by
    by_contra hn
    have hρ : (tupOf T u).ρ = 1 := by omega
    have eT := card_bareG T u
    unfold Tup.T at eT
    obtain ⟨w, hw⟩ := card_pos.1 (show 0 < #(bareG T u) by omega)
    have h0 : hch T u = ∅ := card_eq_zero.1 c3
    have m0 : mixd T u = ∅ := card_eq_zero.1 (show #(mixd T u) = 0 by
      have : (tupOf T u).l = #(mixd T u) := rfl; omega)
    rcases bare_par T hw with h | h
    · rw [h0] at h; simp at h
    · rw [m0] at h; simp at h
  have hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (0, 2, 2, 0, 1, 0) := by
    simp only [Prod.mk.injEq]; omega
  refine ⟨_, _, v4T T col hcol u hτ, ?_⟩
  rw [sc_eq]
  have := scT_eq (tupOf T u) (b := 1) (S := 1) (by omega) (by omega)
  convert this using 2 <;> (try simp only [c1, c2, c3, c4, hl]) <;> omega

/-- **`real_ratesV`** (SFScreen statement, `Real` unfolded), given V1 and the single branch. -/
theorem ratesV_glue2 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : (tupOf T u).s ≥ 1)
    (hV1 : (tupOf T u).P ≥ 3 ∧ (tupOf T u).e < (tupOf T u).P →
      TSav T col u ((Scr.earlyV (tupOf T u) : ℕ) : ℤ))
    (hS : Scr.singleC (tupOf T u) → TSav T col u (Scr.singleV (tupOf T u))) :
    ∃ A B, Sav T col u .term A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta =
      Scr.formula (tupOf T u) + 6 * (Scr.rates (tupOf T u)).2.2 ∧ (Kind.term = .virt → 1 ≤ A) :=
  ratesV_glue T col hcol u hs hV1 (v4_sav T col hcol u) hS


theorem tsav_max {u : V} {a b : ℤ} (ha : TSav T col u a) (hb : a < b → TSav T col u b) :
    TSav T col u (max a b) := by
  rcases le_or_gt b a with h | h
  · rw [max_eq_left h]; exact ha
  · rw [max_eq_right h.le]; exact hb h

/-- **`real_ratesV`**, asking V1 and the single branch only where they beat the chain. -/
theorem ratesV_glue3 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : (tupOf T u).s ≥ 1)
    (hV1 : (tupOf T u).P ≥ 3 ∧ (tupOf T u).e < (tupOf T u).P →
      (Scr.rates (tupOf T u)).1 < ((Scr.earlyV (tupOf T u) : ℕ) : ℤ) →
      TSav T col u ((Scr.earlyV (tupOf T u) : ℕ) : ℤ))
    (hS : Scr.singleC (tupOf T u) → Scr.vch5 (tupOf T u) < Scr.singleV (tupOf T u) →
      TSav T col u (Scr.singleV (tupOf T u))) :
    ∃ A B, Sav T col u .term A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta =
      Scr.formula (tupOf T u) + 6 * (Scr.rates (tupOf T u)).2.2 ∧ (Kind.term = .virt → 1 ≤ A) := by
  have hv := tup_valid' T u
  unfold Valid at hv
  suffices h : TSav T col u (Scr.rates (tupOf T u)).2.2 by
    obtain ⟨A, B, h1, h2⟩ := h
    exact ⟨A, B, h1, h2, by simp⟩
  have tF : TSav T col u (Scr.rates (tupOf T u)).1 := by
    obtain ⟨A, B, -, ht, hsc⟩ := ratesF_sav T col hcol u hs (le_refl (tupOf T u).t)
    rw [Scr.wt_self] at hsc
    exact ⟨A, B, ht, hsc⟩
  have t1 : TSav T col u (Scr.vch1 (tupOf T u)) := by
    unfold Scr.vch1
    refine TSav.ite T col (fun hc => ?_) (fun _ => tF)
    refine TSav.ite T col (fun hc' => TSav.max T col (tsav_max T col tF (hV1 hc)) ?_)
      (fun _ => tsav_max T col tF (hV1 hc))
    obtain ⟨A, B, h1, h2⟩ := early_sav T col hcol u hc'.1 hc'.2
    exact ⟨A, B, h1, by rw [h2]; norm_num⟩
  have t2 : TSav T col u (Scr.vch2 (tupOf T u)) := by
    unfold Scr.vch2
    refine TSav.ite T col (fun hc => TSav.max T col t1 ?_) (fun _ => t1)
    exact trail_sav T col hcol u hc.2.1 hc.2.2 hc.1
  have t3 : TSav T col u (Scr.vch3 (tupOf T u)) := by
    unfold Scr.vch3
    refine TSav.ite T col (fun hc => TSav.max T col t2 ?_) (fun _ => t2)
    obtain ⟨A, B, h1, h2⟩ := t9_sav T col hcol u (by
      simp only [Prod.mk.injEq]; omega)
    exact ⟨A, B, h1, by rw [h2]; norm_num⟩
  have t4 : TSav T col u (Scr.vch4 (tupOf T u)) := by
    unfold Scr.vch4
    exact TSav.ite T col (fun hc => TSav.max T col t3 (v4_sav T col hcol u hc)) (fun _ => t3)
  have t5 : TSav T col u (Scr.vch5 (tupOf T u)) := by
    unfold Scr.vch5
    refine TSav.ite T col (fun hc => TSav.max T col t4 ?_) (fun _ => t4)
    rcases (show (tupOf T u).s = 1 ∨ (tupOf T u).s = 2 by omega) with h1 | h1
    · obtain ⟨A, B, h1', h2⟩ := ot_sav T col hcol u (by simp only [Prod.mk.injEq]; omega)
      exact ⟨A, B, h1', by rw [h2]; norm_num⟩
    · obtain ⟨A, B, h1', h2⟩ := te_sav T col hcol u (by simp only [Prod.mk.injEq]; omega)
      exact ⟨A, B, h1', by rw [h2]; norm_num⟩
  rw [Scr.ratesV_eq]
  exact TSav.ite T col (fun hc => tsav_max T col t5 (hS hc)) (fun _ => t5)

/-- The `double` branch with the leaf at the double parent: saving one. -/
theorem dm_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (1, 1, 1, 0, 1, 0)) : TSav T col u 1 := by
  refine ⟨_, _, dmT T col hcol u hτ, ?_⟩
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hτ
  rw [sc_eq]
  have := scT_eq (tupOf T u) (b := 1) (S := 1) (by omega) (by omega)
  convert this using 2 <;> (try simp only [h1, h2, h3, h4, h5, h6]) <;> omega

/-- The `[D]` Lemma 9 rows: saving one. -/
theorem l9_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).l) = (2, 1, 1, 0))
    (hρ : 1 ≤ (tupOf T u).ρ ∧ (tupOf T u).ρ ≤ 2) : TSav T col u 1 := by
  refine ⟨_, _, l9T T col hcol u hτ hρ, ?_⟩
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h1, h2, h3, h5⟩ := hτ
  rw [sc_eq]
  have := scT_eq (tupOf T u) (b := 1) (S := 1) (by omega) (by omega)
  convert this using 2 <;> (try simp only [h1, h2, h3, h5]) <;> omega

end Tree

end SevenFifths
