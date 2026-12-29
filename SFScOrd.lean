import SFScLay

/-!
# Ordinary continuation slots

`CorePO` is `CoreP` for the ordinary slot of `source-18b/arc/proof.tex` Theorem 5 ("further
child"): `y = max([0, H+1) ∖ Z)`, so `[y, H] ⊆ G` and `λ = H - y ≥ 0`; layouts are `Lay2`.
`slotCO`, `lemma1_coreO` are `slotC`, `lemma1_core` for it.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- An ordinary core: for every guard set with `[y, H] ⊆ G`, `#G ≤ K`, `H = B + K`, a layout of
lengths `(X0 + K, H + 1)` avoiding `y`, with all sums below `q + X0 + K + y`. -/
def CorePO (X0 B L N D : ℕ) (pp lc : ℕ → ℕ) : Prop :=
  ∀ (q : ℕ) (G : Finset ℕ) (K H y : ℕ), #G ≤ K → H = B + K → y ≤ H →
    (∀ z, y ≤ z → z ≤ H → z ∈ G) →
    ∃ yp xp lp, Lay2 q G (X0 + K) (H + 1) 0 L N D pp lc (fun _ => 0) yp xp lp ∧
      LayNe 0 L D (fun _ => 0) yp lp y ∧
      LayLt 0 L N D pp lc (fun _ => 0) yp xp lp (q + (X0 + K) + y)

/-- Ordinary continuation slot from an ordinary core. -/
theorem slotCO {X0 B L N D : ℕ} {pp lc : ℕ → ℕ} (hC : CorePO X0 B L N D pp lc) (hX : 1 ≤ X0)
    (t q : ℕ) (Z : Finset ℕ) :
    ∃ dl yp xp lp y W lam, Lay2 q (insert y Z) (W - q) (y + lam + 1) t L N D pp lc dl yp xp lp ∧
      LayNe t L D dl yp lp y ∧ LayLt t L N D pp lc dl yp xp lp (W + y) ∧
      q + 1 ≤ W ∧ y ∉ Z ∧ W ≤ q + (X0 + 1) + #(Z.filter (· < W + y)) ∧
      y + lam ≤ t + B + 1 + #(Z.filter (· < W + y)) := by
  classical
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z t
  set Z' := downG Z a with hZ'
  let yf : ℕ → ℕ := fun i => Nat.findGreatest (· ∉ Z') (B + i + 1)
  let f : ℕ → ℕ := fun i => #(Z'.filter (· < q + X0 + i + 1 + yf i))
  have hfm : Monotone f := fun i i' hii => card_le_card fun z hz => by
    simp only [mem_filter] at hz ⊢
    have : yf i ≤ yf i' := Nat.findGreatest_mono_right _ (by omega)
    exact ⟨hz.1, by omega⟩
  obtain ⟨i, hfi, -⟩ := Stage.exists_fix f hfm #Z' (fun _ => card_filter_le _ _)
  set y := yf i with hy
  set W := q + X0 + i + 1 with hW
  have hfi' : #(Z'.filter (· < W + y)) = i := hfi
  have hex : ∃ m ≤ B + i + 1, m ∉ Z' := by
    by_contra hne
    push Not at hne
    have : range (min (B + i + 2) (W + y)) ⊆ Z'.filter (· < W + y) := fun m hm => by
      simp only [mem_range] at hm
      exact mem_filter.2 ⟨hne m (by omega), by omega⟩
    have := card_le_card this
    rw [card_range] at this
    omega
  obtain ⟨m, hm, hmZ⟩ := hex
  have hyZ : y ∉ Z' := Nat.findGreatest_spec (P := (· ∉ Z')) hm hmZ
  have hyle : y ≤ B + i + 1 := Nat.findGreatest_le _
  have hgt : ∀ z, y < z → z ≤ B + i + 1 → z ∈ Z' := fun z h1 h2 => by
    by_contra hz; exact Nat.findGreatest_is_greatest (P := (· ∉ Z')) h1 h2 hz
  have hHW : B + i + 1 < W + y := by
    by_contra hge
    have : Ioo y (W + y) ⊆ Z'.filter (· < W + y) := fun z hz => by
      simp only [mem_Ioo] at hz
      exact mem_filter.2 ⟨hgt z hz.1 (by omega), hz.2⟩
    have := card_le_card this
    rw [Nat.card_Ioo] at this
    omega
  set G' := insert y (Z'.filter (· < W + y)) with hG'
  have hK : #G' ≤ i + 1 := (card_insert_le _ _).trans (by omega)
  obtain ⟨yp, xp, lp, hl, hne, hlt⟩ := hC q G' (i + 1) (B + i + 1) y hK (by omega) hyle
    (fun z h1 h2 => by
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.2 ⟨hgt z h1 (by omega), by omega⟩))
  have hWy : q + (X0 + (i + 1)) + y = W + y := by omega
  rw [hWy] at hlt
  have av : ∀ s, s ∉ G' → s < W + y → s + a ∉ insert (y + a) Z := fun s hs hsW h => by
    rcases mem_insert.1 h with h | h
    · exact hs (by rw [show s = y by omega]; exact mem_insert_self _ _)
    · exact hs (mem_insert_of_mem (mem_filter.2 ⟨mem_downG h, hsW⟩))
  have hs := hl.shift (G := insert (y + a) Z) hdl hdli
    (fun j hj => by
      rw [mem_insert, not_or]; exact ⟨by have := hdl j hj; omega, hdlG j hj⟩)
    (fun i' hi' => av _ (hl.yp_G i' hi') (hlt.2.1 i' hi'))
    (fun r hr => av _ (hl.row_G r hr) (hlt.2.2.1 r hr))
    (fun l hl' => av _ (hl.lf_G l hl') (hlt.2.2.2 l hl'))
  have c1 := card_downG_lt Z a (W + y)
  rw [← hZ', hfi'] at c1
  refine ⟨dl, _, xp, _, y + a, W, B + i + 1 - y, hs.mono (by omega) (by omega),
    ⟨fun j hj => by have := hdl j hj; beta_reduce at this ⊢; omega, fun i' hi' => by have := hne.2.1 i' hi'; beta_reduce at this ⊢; omega,
      fun l hl' => by have := hne.2.2 l hl'; beta_reduce at this ⊢; omega⟩,
    ⟨fun j hj => by have := hdl j hj; beta_reduce at this ⊢; omega, fun i' hi' => by have := hlt.2.1 i' hi'; beta_reduce at this ⊢; omega,
      fun r hr => by have := hlt.2.2.1 r hr; beta_reduce at this ⊢; omega, fun l hl' => by have := hlt.2.2.2 l hl'; beta_reduce at this ⊢; omega⟩,
    by omega, not_mem_of_downG hyZ, ?_, ?_⟩
  · rw [show W + (y + a) = W + y + a by omega]; omega
  · rw [show W + (y + a) = W + y + a by omega]; omega

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- An ordinary slot at `(X0 + 1, t + B + 1)` from an ordinary core. -/
theorem lemma1_coreO (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {X0 B L N D t : ℕ} {pp lc : ℕ → ℕ} (hC : CorePO X0 B L N D pp lc) (hX : 1 ≤ X0)
    {eD eP eG eL : V → ℕ} (he : Enum T u t L N D pp lc eD eP eG eL) :
    Slot T.par col (shortT T u) u (X0 + 1) (t + B + 1) false := by
  intro q Z
  obtain ⟨dl, yp, xp, lp, y, W, lam, hl, hne, hlt, hW, hyZ, hWa, hyb⟩ := slotCO hC hX t q Z
  obtain ⟨pos, hfit, hne', hlt'⟩ := bridge2 T col hcol u hl eD eP eG eL he.hD he.hDi he.hP he.hPi
    he.hG he.hGi he.hL he.hLi
  exact ⟨pos, y, W, lam, hW, hfit, hne' y hne, hlt' _ hlt, hyZ, hWa, hyb, fun h => absurd h (by simp)⟩

/-- `Sav .ord` at `(X0, t + B)` from an ordinary core. -/
theorem ord_of_core (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {X0 B L N D t : ℕ} {pp lc : ℕ → ℕ} (hC : CorePO X0 B L N D pp lc) (hX : 1 ≤ X0)
    {eD eP eG eL : V → ℕ} (he : Enum T u t L N D pp lc eD eP eG eL) :
    Sav T col u .ord X0 (t + B) :=
  cont_of_slot' T col hcol u (lemma1_coreO T col hcol u hC hX he)

end Tree

end SevenFifths
