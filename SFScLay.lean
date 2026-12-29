import SFRates

/-!
# Layouts without parent layering

`Lay2` is `Lay` (SFLay) with the comparisons of parent positions against final-leaf positions and
against grandchild sums weakened to `≠`; `bridge2` is `bridge` for it.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- A layout without layering of parents (`Lay` with `≠` for the parent comparisons) with `q` initial holes, guards `G`, lengths `(X, Y)`. -/
structure Lay2 (q : ℕ) (G : Finset ℕ) (X Y t L N D : ℕ) (pp lc dl yp xp lp : ℕ → ℕ) : Prop where
  pp_lt : ∀ r < N, pp r < L
  lc_lt : ∀ l < D, lc l < N
  dl_lt : ∀ j < t, dl j < Y
  dl_inj : ∀ j < t, ∀ j' < t, dl j = dl j' → j = j'
  dl_G : ∀ j < t, dl j ∉ G
  dl_yp : ∀ j < t, ∀ i < L, dl j < yp i
  dl_lp : ∀ j < t, ∀ l < D, dl j < lp l
  yp_lt : ∀ i < L, yp i < Y
  yp_inj : ∀ i < L, ∀ i' < L, yp i = yp i' → i = i'
  yp_G : ∀ i < L, yp i ∉ G
  yp_lp : ∀ i < L, ∀ l < D, yp i ≠ lp l
  yp_row : ∀ i < L, ∀ r < N, yp i ≠ xp r + yp (pp r)
  yp_lf : ∀ i < L, ∀ l < D, yp i ≠ lp l + xp (lc l)
  xp_rng : ∀ r < N, q + 1 ≤ xp r ∧ xp r < q + X
  xp_inj : ∀ r < N, ∀ r' < N, xp r = xp r' → r = r'
  row_inj : ∀ r < N, ∀ r' < N, xp r + yp (pp r) = xp r' + yp (pp r') → r = r'
  row_G : ∀ r < N, xp r + yp (pp r) ∉ G
  row_lf : ∀ r < N, ∀ l < D, xp r + yp (pp r) ≠ lp l + xp (lc l)
  lp_lt : ∀ l < D, lp l < Y
  lp_inj : ∀ l < D, ∀ l' < D, lp l = lp l' → l = l'
  lf_inj : ∀ l < D, ∀ l' < D, lp l + xp (lc l) = lp l' + xp (lc l') → l = l'
  lf_G : ∀ l < D, lp l + xp (lc l) ∉ G


theorem Lay.toLay2 {q : ℕ} {G : Finset ℕ} {X Y t L N D : ℕ} {pp lc dl yp xp lp : ℕ → ℕ}
    (h : Lay q G X Y t L N D pp lc dl yp xp lp) : Lay2 q G X Y t L N D pp lc dl yp xp lp :=
  { h with
    yp_lp := fun i hi l hl => (h.yp_lp i hi l hl).ne
    yp_row := fun i hi r hr => (h.yp_row i hi r hr).ne
    yp_lf := fun i hi l hl => ((h.yp_lp i hi l hl).trans_le (Nat.le_add_right _ _)).ne }

theorem Lay2.mono {q : ℕ} {G : Finset ℕ} {X Y X' Y' t L N D : ℕ} {pp lc dl yp xp lp : ℕ → ℕ}
    (h : Lay2 q G X Y t L N D pp lc dl yp xp lp) (hX : X ≤ X') (hY : Y ≤ Y') :
    Lay2 q G X' Y' t L N D pp lc dl yp xp lp :=
  { h with
    dl_lt := fun j hj => (h.dl_lt j hj).trans_le hY
    yp_lt := fun i hi => (h.yp_lt i hi).trans_le hY
    lp_lt := fun l hl => (h.lp_lt l hl).trans_le hY
    xp_rng := fun r hr => ⟨(h.xp_rng r hr).1, by have := (h.xp_rng r hr).2; omega⟩ }

/-- Direct-leaf reduction for `Lay2`. -/
theorem Lay2.shift {q : ℕ} {G G' : Finset ℕ} {X Y L N D : ℕ} {pp lc dl0 yp xp lp : ℕ → ℕ}
    (h : Lay2 q G' X Y 0 L N D pp lc dl0 yp xp lp) {t a : ℕ} {dl : ℕ → ℕ}
    (hdl : ∀ j < t, dl j < a) (hdli : ∀ j < t, ∀ j' < t, dl j = dl j' → j = j')
    (hdlG : ∀ j < t, dl j ∉ G) (hyG : ∀ i < L, yp i + a ∉ G)
    (hrG : ∀ r < N, xp r + yp (pp r) + a ∉ G) (hlG : ∀ l < D, lp l + xp (lc l) + a ∉ G) :
    Lay2 q G X (Y + a) t L N D pp lc dl (fun i => yp i + a) xp (fun l => lp l + a) where
  pp_lt := h.pp_lt
  lc_lt := h.lc_lt
  dl_lt j hj := by have := hdl j hj; omega
  dl_inj := hdli
  dl_G := hdlG
  dl_yp j hj i _ := by have := hdl j hj; omega
  dl_lp j hj l _ := by have := hdl j hj; omega
  yp_lt i hi := by have := h.yp_lt i hi; omega
  yp_inj i hi i' hi' e := h.yp_inj i hi i' hi' (by omega)
  yp_G := hyG
  yp_lp i hi l hl := by have := h.yp_lp i hi l hl; omega
  yp_row i hi r hr := by have := h.yp_row i hi r hr; omega
  yp_lf i hi l hl := by have := h.yp_lf i hi l hl; omega
  xp_rng := h.xp_rng
  xp_inj := h.xp_inj
  row_inj r hr r' hr' e := h.row_inj r hr r' hr' (by omega)
  row_G r hr := by rw [← Nat.add_assoc]; exact hrG r hr
  row_lf r hr l hl := by have := h.row_lf r hr l hl; omega
  lp_lt l hl := by have := h.lp_lt l hl; omega
  lp_inj l hl l' hl' e := h.lp_inj l hl l' hl' (by omega)
  lf_inj l hl l' hl' e := h.lf_inj l hl l' hl' (by omega)
  lf_G l hl := by rw [Nat.add_right_comm]; exact hlG l hl

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- **The bridge** for `Lay2`: a layout and injective enumerations of the classes compatible with the parent
maps give a placement of the short tree, with the transfer of `LayNe` and `LayLt`. -/
theorem bridge2 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {q : ℕ} {G : Finset ℕ} {X Y t L N D : ℕ} {pp lc dl yp xp lp : ℕ → ℕ}
    (hl : Lay2 q G X Y t L N D pp lc dl yp xp lp)
    (eD eP eG eL : V → ℕ)
    (hD : ∀ v ∈ dLv T u, eD v < t) (hDi : ∀ v ∈ dLv T u, ∀ w ∈ dLv T u, eD v = eD w → v = w)
    (hP : ∀ v ∈ pars T u, eP v < L) (hPi : ∀ v ∈ pars T u, ∀ w ∈ pars T u, eP v = eP w → v = w)
    (hG : ∀ w ∈ gS T u, eG w < N ∧ pp (eG w) = eP (T.par w))
    (hGi : ∀ v ∈ gS T u, ∀ w ∈ gS T u, eG v = eG w → v = w)
    (hL : ∀ x ∈ fLv T u, eL x < D ∧ lc (eL x) = eG (T.par x))
    (hLi : ∀ v ∈ fLv T u, ∀ w ∈ fLv T u, eL v = eL w → v = w) :
    ∃ pos, FitQ T.par col (shortT T u) u q G X Y pos ∧
      (∀ y, LayNe t L D dl yp lp y → ∀ v ∈ shortT T u, col v ≠ col u → pos v ≠ y) ∧
      (∀ M, LayLt t L N D pp lc dl yp xp lp M → ∀ v ∈ shortT T u, v ≠ u →
        pos v + pos (T.par v) < M) := by
  let pos : V → ℕ := fun v =>
    if v = u then 0 else if v ∈ dLv T u then dl (eD v) else if v ∈ pars T u then yp (eP v)
    else if v ∈ gS T u then xp (eG v) else lp (eL v)
  -- class facts
  have hDu : ∀ v ∈ dLv T u, v ≠ u := fun v h => ne_of_ch T (ch_of_dLv T h)
  have hPu : ∀ v ∈ pars T u, v ≠ u := fun v h => ne_of_ch T (ch_of_pars T h)
  have hDP : ∀ v ∈ pars T u, v ∉ dLv T u := fun v h h' =>
    (mem_filter.1 h).2.2 (mem_filter.1 h').2
  have hGu : ∀ w ∈ gS T u, w ≠ u := fun w h e => by
    subst e
    obtain ⟨hp, hw, -⟩ := gS_par T h
    have := ch_key T (ch_of_pars T hp); have := ch_key T hw; omega
  have hGc : ∀ w ∈ gS T u, w ∉ T.ch u := fun w h => by
    obtain ⟨hp, hw, -⟩ := gS_par T h
    exact not_ch_of_gch T (ch_of_pars T hp) hw
  have hFu : ∀ x ∈ fLv T u, x ≠ u := fun x h e => by
    subst e
    obtain ⟨hw, hx⟩ := fLv_par T h
    obtain ⟨hp, hw', -⟩ := gS_par T hw
    have := ch_key T (ch_of_pars T hp); have := ch_key T hw'; have := ch_key T hx
    omega
  have hFc : ∀ x ∈ fLv T u, x ∉ T.ch u := fun x h h' => by
    obtain ⟨hw, hx⟩ := fLv_par T h
    have e : u = T.par x := (ch_par T h').symm.trans (ch_par T hx)
    exact hGu _ hw e.symm
  have hFG : ∀ x ∈ fLv T u, x ∉ gS T u := fun x h h' =>
    hGc _ (fLv_par T h).1 (ch_of_pars T (gS_par T h').1)
  have pu : pos u = 0 := by simp only [pos, if_pos rfl]
  have pD : ∀ v ∈ dLv T u, pos v = dl (eD v) := fun v h => by
    simp only [pos, if_neg (hDu v h), if_pos h]
  have pP : ∀ v ∈ pars T u, pos v = yp (eP v) := fun v h => by
    simp only [pos, if_neg (hPu v h), if_neg (hDP v h), if_pos h]
  have pG : ∀ w ∈ gS T u, pos w = xp (eG w) := fun w h => by
    have h1 : w ∉ dLv T u := fun h' => hGc w h (ch_of_dLv T h')
    have h2 : w ∉ pars T u := fun h' => hGc w h (ch_of_pars T h')
    simp only [pos, if_neg (hGu w h), if_neg h1, if_neg h2, if_pos h]
  have pF : ∀ x ∈ fLv T u, pos x = lp (eL x) := fun x h => by
    have h1 : x ∉ dLv T u := fun h' => hFc x h (ch_of_dLv T h')
    have h2 : x ∉ pars T u := fun h' => hFc x h (ch_of_pars T h')
    simp only [pos, if_neg (hFu x h), if_neg h1, if_neg h2, if_neg (hFG x h)]
  -- colours
  have cD : ∀ v ∈ dLv T u, col v ≠ col u := fun v h => col_ch T col hcol (ch_of_dLv T h)
  have cP : ∀ v ∈ pars T u, col v ≠ col u := fun v h => col_ch T col hcol (ch_of_pars T h)
  have cG : ∀ w ∈ gS T u, col w = col u := fun w h => by
    obtain ⟨hp, hw, -⟩ := gS_par T h
    exact bool3 (col_ch T col hcol hw) (Ne.symm (cP _ hp))
  have cF : ∀ x ∈ fLv T u, col x ≠ col u := fun x h => by
    obtain ⟨hw, hx⟩ := fLv_par T h
    rw [← cG _ hw]; exact col_ch T col hcol hx
  -- sums
  have sD : ∀ v ∈ dLv T u, pos v + pos (T.par v) = dl (eD v) := fun v h => by
    rw [pD v h, ch_par T (ch_of_dLv T h), pu, Nat.add_zero]
  have sP : ∀ v ∈ pars T u, pos v + pos (T.par v) = yp (eP v) := fun v h => by
    rw [pP v h, ch_par T (ch_of_pars T h), pu, Nat.add_zero]
  have sG : ∀ w ∈ gS T u, pos w + pos (T.par w) = xp (eG w) + yp (pp (eG w)) := fun w h => by
    rw [pG w h, pP _ (gS_par T h).1, (hG w h).2]
  have sF : ∀ x ∈ fLv T u, pos x + pos (T.par x) = lp (eL x) + xp (lc (eL x)) := fun x h => by
    rw [pF x h, pG _ (fLv_par T h).1, (hL x h).2]
  -- the second side values, for injectivity
  have sec : ∀ v ∈ shortT T u, col v ≠ col u →
      (v ∈ dLv T u ∧ pos v = dl (eD v)) ∨ (v ∈ pars T u ∧ pos v = yp (eP v)) ∨
        (v ∈ fLv T u ∧ pos v = lp (eL v)) := fun v hv hc => by
    rcases shortT_cls T hv with rfl | h | h | h | h
    · exact absurd rfl hc
    · exact Or.inl ⟨h, pD v h⟩
    · exact Or.inr (Or.inl ⟨h, pP v h⟩)
    · exact absurd (cG v h) hc
    · exact Or.inr (Or.inr ⟨h, pF v h⟩)
  have nonroot : ∀ v ∈ shortT T u, v ≠ u →
      (v ∈ dLv T u ∧ pos v + pos (T.par v) = dl (eD v)) ∨
      (v ∈ pars T u ∧ pos v + pos (T.par v) = yp (eP v)) ∨
      (v ∈ gS T u ∧ pos v + pos (T.par v) = xp (eG v) + yp (pp (eG v))) ∨
      (v ∈ fLv T u ∧ pos v + pos (T.par v) = lp (eL v) + xp (lc (eL v))) := fun v hv hvu => by
    rcases shortT_cls T hv with rfl | h | h | h | h
    · exact absurd rfl hvu
    · exact Or.inl ⟨h, sD v h⟩
    · exact Or.inr (Or.inl ⟨h, sP v h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, sG v h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, sF v h⟩))
  refine ⟨pos, ⟨pu, fun v hv w hw hc hp => ?_, fun v hv hc hvu => ?_, fun v hv hc => ?_,
    fun v hv w hw hvu hwu hp => ?_, fun v hv hvu => ?_⟩, fun y hy v hv hc => ?_,
    fun M hM v hv hvu => ?_⟩
  · -- injectivity on each side
    by_cases hcu : col v = col u
    · have hcw : col w = col u := hc ▸ hcu
      have first : ∀ v ∈ shortT T u, col v = col u → v = u ∨ (v ∈ gS T u ∧ pos v = xp (eG v)) :=
        fun v hv hcv => by
          rcases shortT_cls T hv with rfl | h | h | h | h
          · exact Or.inl rfl
          · exact absurd hcv (cD v h)
          · exact absurd hcv (cP v h)
          · exact Or.inr ⟨h, pG v h⟩
          · exact absurd hcv (cF v h)
      rcases first v hv hcu with rfl | ⟨h1, e1⟩ <;> rcases first w hw hcw with rfl | ⟨h2, e2⟩
      · rfl
      · have := (hl.xp_rng _ (hG w h2).1).1; rw [pu, e2] at hp; omega
      · have := (hl.xp_rng _ (hG v h1).1).1; rw [pu, e1] at hp; omega
      · rw [e1, e2] at hp
        exact hGi v h1 w h2 (hl.xp_inj _ (hG v h1).1 _ (hG w h2).1 hp)
    · have hcw : col w ≠ col u := hc ▸ hcu
      rcases sec v hv hcu with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
        rcases sec w hw hcw with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ <;> rw [e1, e2] at hp
      · exact hDi v h1 w h2 (hl.dl_inj _ (hD v h1) _ (hD w h2) hp)
      · exact absurd hp (hl.dl_yp _ (hD v h1) _ (hP w h2)).ne
      · exact absurd hp (hl.dl_lp _ (hD v h1) _ (hL w h2).1).ne
      · exact absurd hp (hl.dl_yp _ (hD w h2) _ (hP v h1)).ne'
      · exact hPi v h1 w h2 (hl.yp_inj _ (hP v h1) _ (hP w h2) hp)
      · exact absurd hp (hl.yp_lp _ (hP v h1) _ (hL w h2).1)
      · exact absurd hp (hl.dl_lp _ (hD w h2) _ (hL v h1).1).ne'
      · exact absurd hp.symm (hl.yp_lp _ (hP w h2) _ (hL v h1).1)
      · exact hLi v h1 w h2 (hl.lp_inj _ (hL v h1).1 _ (hL w h2).1 hp)
  · rcases shortT_cls T hv with rfl | h | h | h | h
    · exact absurd rfl hvu
    · exact absurd hc (cD v h)
    · exact absurd hc (cP v h)
    · rw [pG v h]; exact hl.xp_rng _ (hG v h).1
    · exact absurd hc (cF v h)
  · rcases sec v hv hc with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rw [e1]
    · exact hl.dl_lt _ (hD v h1)
    · exact hl.yp_lt _ (hP v h1)
    · exact hl.lp_lt _ (hL v h1).1
  · -- sums injective
    have rowP : ∀ i < L, ∀ r < N, yp i ≠ xp r + yp (pp r) := hl.yp_row
    have dlrow : ∀ j < t, ∀ r < N, dl j ≠ xp r + yp (pp r) := fun j hj r hr =>
      ((hl.dl_yp j hj _ (hl.pp_lt r hr)).trans_le (Nat.le_add_left _ _)).ne
    have dllf : ∀ j < t, ∀ l < D, dl j ≠ lp l + xp (lc l) := fun j hj l hl' =>
      ((hl.dl_lp j hj l hl').trans_le (Nat.le_add_right _ _)).ne
    have yplf : ∀ i < L, ∀ l < D, yp i ≠ lp l + xp (lc l) := hl.yp_lf
    rcases nonroot v hv hvu with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
      rcases nonroot w hw hwu with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ <;> rw [e1, e2] at hp
    · exact hDi v h1 w h2 (hl.dl_inj _ (hD v h1) _ (hD w h2) hp)
    · exact absurd hp (hl.dl_yp _ (hD v h1) _ (hP w h2)).ne
    · exact absurd hp (dlrow _ (hD v h1) _ (hG w h2).1)
    · exact absurd hp (dllf _ (hD v h1) _ (hL w h2).1)
    · exact absurd hp (hl.dl_yp _ (hD w h2) _ (hP v h1)).ne'
    · exact hPi v h1 w h2 (hl.yp_inj _ (hP v h1) _ (hP w h2) hp)
    · exact absurd hp (rowP _ (hP v h1) _ (hG w h2).1)
    · exact absurd hp (yplf _ (hP v h1) _ (hL w h2).1)
    · exact absurd hp.symm (dlrow _ (hD w h2) _ (hG v h1).1)
    · exact absurd hp.symm (rowP _ (hP w h2) _ (hG v h1).1)
    · exact hGi v h1 w h2 (hl.row_inj _ (hG v h1).1 _ (hG w h2).1 hp)
    · exact absurd hp (hl.row_lf _ (hG v h1).1 _ (hL w h2).1)
    · exact absurd hp.symm (dllf _ (hD w h2) _ (hL v h1).1)
    · exact absurd hp.symm (yplf _ (hP w h2) _ (hL v h1).1)
    · exact absurd hp.symm (hl.row_lf _ (hG w h2).1 _ (hL v h1).1)
    · exact hLi v h1 w h2 (hl.lf_inj _ (hL v h1).1 _ (hL w h2).1 hp)
  · rcases nonroot v hv hvu with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rw [e1]
    · exact hl.dl_G _ (hD v h1)
    · exact hl.yp_G _ (hP v h1)
    · exact hl.row_G _ (hG v h1).1
    · exact hl.lf_G _ (hL v h1).1
  · rcases sec v hv hc with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rw [e1]
    · exact hy.1 _ (hD v h1)
    · exact hy.2.1 _ (hP v h1)
    · exact hy.2.2 _ (hL v h1).1
  · rcases nonroot v hv hvu with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rw [e1]
    · exact hM.1 _ (hD v h1)
    · exact hM.2.1 _ (hP v h1)
    · exact hM.2.2.1 _ (hG v h1).1
    · exact hM.2.2.2 _ (hL v h1).1

end Tree

end SevenFifths
