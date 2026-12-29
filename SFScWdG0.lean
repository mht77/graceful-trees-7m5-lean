import SFScWdG
import SFScZero

/-!
# `wd_G` for `s = 0` (`source-18b/zero/scores.tex` l.205–206, [F] l.1634–1637)

The four `G6` tuples `(h, 0, …, 0)`, `h = 2, 5, 8, 11`, at `b = ⌊h/3⌋ + 1`. For `h ≥ 5` the forced
construction `s0_sav` already works (half lists). For `h = 2` the vector `[-1, 0]` fails, and
`twoCore` gives the ordinary slot `(4, 2)` directly (cf. [D] Lemma 9).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

theorem lay2_two {q : ℕ} {G : Finset ℕ} {X Y M y : ℕ} {pp lc dl lp yp xp : ℕ → ℕ}
    (hy01 : yp 0 ≠ yp 1) (hyY : ∀ i < 2, yp i < Y ∧ yp i ∉ G ∧ yp i ≠ y ∧ yp i < M)
    (hpp : ∀ r < 2, pp r < 2)
    (hx0 : q + 1 ≤ xp 0 ∧ xp 0 < q + X ∧ xp 0 + yp (pp 0) ∉ G ∧ xp 0 + yp (pp 0) < M)
    (hx1 : q + 1 ≤ xp 1 ∧ xp 1 < q + X ∧ xp 1 + yp (pp 1) ∉ G ∧ xp 1 + yp (pp 1) < M)
    (hrow : ∀ i < 2, yp i ≠ xp 0 + yp (pp 0) ∧ yp i ≠ xp 1 + yp (pp 1))
    (hx01 : xp 0 ≠ xp 1) (hs01 : xp 0 + yp (pp 0) ≠ xp 1 + yp (pp 1)) :
    Lay2 q G X Y 0 2 2 0 pp lc dl yp xp lp ∧ LayNe 0 2 0 dl yp lp y ∧
      LayLt 0 2 2 0 pp lc dl yp xp lp M := by
  have two : ∀ (P : ℕ → Prop), P 0 → P 1 → ∀ r < 2, P r := fun P h0 h1 r hr => by
    interval_cases r <;> assumption
  refine ⟨{
      pp_lt := hpp
      lc_lt := fun l hl => absurd hl (Nat.not_lt_zero _)
      dl_lt := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_inj := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_G := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_yp := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_lp := fun j hj => absurd hj (Nat.not_lt_zero _)
      yp_lt := fun i hi => (hyY i hi).1
      yp_inj := fun i hi i' hi' e => by
        interval_cases i <;> interval_cases i' <;> first | rfl | exact absurd e hy01 | exact absurd e.symm hy01
      yp_G := fun i hi => (hyY i hi).2.1
      yp_lp := fun i hi l hl => absurd hl (Nat.not_lt_zero _)
      yp_row := fun i hi => two (fun r => yp i ≠ xp r + yp (pp r)) (hrow i hi).1 (hrow i hi).2
      yp_lf := fun i hi l hl => absurd hl (Nat.not_lt_zero _)
      xp_rng := two (fun r => q + 1 ≤ xp r ∧ xp r < q + X) ⟨hx0.1, hx0.2.1⟩ ⟨hx1.1, hx1.2.1⟩
      xp_inj := fun r hr r' hr' e => by
        interval_cases r <;> interval_cases r' <;> first | rfl | exact absurd e hx01 | exact absurd e.symm hx01
      row_inj := fun r hr r' hr' e => by
        interval_cases r <;> interval_cases r' <;> first | rfl | exact absurd e hs01 | exact absurd e.symm hs01
      row_G := two (fun r => xp r + yp (pp r) ∉ G) hx0.2.2.1 hx1.2.2.1
      row_lf := fun r hr l hl => absurd hl (Nat.not_lt_zero _)
      lp_lt := fun l hl => absurd hl (Nat.not_lt_zero _)
      lp_inj := fun l hl => absurd hl (Nat.not_lt_zero _)
      lf_inj := fun l hl => absurd hl (Nat.not_lt_zero _)
      lf_G := fun l hl => absurd hl (Nat.not_lt_zero _) },
    ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => (hyY i hi).2.2.1,
      fun l hl => absurd hl (Nat.not_lt_zero _)⟩,
    ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => (hyY i hi).2.2.2,
      two (fun r => xp r + yp (pp r) < M) hx0.2.2.2 hx1.2.2.2,
      fun l hl => absurd hl (Nat.not_lt_zero _)⟩⟩

theorem next_free (Z : Finset ℕ) (m : ℕ) : ∃ n, m ≤ n ∧ n ∉ Z ∧ ∀ k, m ≤ k → k < n → k ∈ Z := by
  classical
  have hex : ∃ n, m ≤ n ∧ n ∉ Z := ⟨m + Z.sup id + 1, by omega, fun h => by
    have := Finset.le_sup (f := id) h; dsimp only [id] at this; omega⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k h1 h2 => by
    by_contra hk; exact Nat.find_min hex h2 ⟨h1, hk⟩⟩

theorem nins {a b : ℕ} {Z : Finset ℕ} (h1 : a ≠ b) (h2 : a ∉ Z) : a ∉ insert b Z := fun h =>
  (mem_insert.1 h).elim h1 h2

/-- **Two parents with one bare grandchild each, ordinary slot `(4, 2)`**: parents at the first
and third non-guards `f0 < f2` (`pp 1` at `f2`), marker `f1`, `W = q + 4 + m` with
`m = #(Z < W + f1)`. If the grandchild under `f0` has a single choice `f` (then `q = f0 = 0` and
`W ∉ Z`), the other takes the sum `W`, and when `f = W - f2` the marker moves to `f`. -/
theorem twoCore (q : ℕ) (Z : Finset ℕ) {t L N D : ℕ} (ht : t = 0) (hL : L = 2) (hN : N = 2)
    (hD : D = 0) {pp : ℕ → ℕ} (hpp : ∀ r < 2, pp r < 2) (lc dl lp : ℕ → ℕ) :
    ∃ yp xp y W lam, Lay2 q (insert y Z) (W - q) (y + lam + 1) t L N D pp lc dl yp xp lp ∧
      LayNe t L D dl yp lp y ∧ LayLt t L N D pp lc dl yp xp lp (W + y) ∧
      q + 1 ≤ W ∧ y ∉ Z ∧ W ≤ q + 4 + #(Z.filter (· < W + y)) ∧
      y + lam ≤ 2 + #(Z.filter (· < W + y)) := by
  classical
  subst ht hL hN hD
  obtain ⟨f0, -, h0Z, h0m⟩ := next_free Z 0
  obtain ⟨f1, h01, h1Z, h1m⟩ := next_free Z (f0 + 1)
  obtain ⟨f2, h12, h2Z, h2m⟩ := next_free Z (f1 + 1)
  have hcnt : f2 - 2 ≤ #(Z.filter (· < f2)) := by
    have hsub : ((range f2).erase f0).erase f1 ⊆ Z.filter (· < f2) := fun n hn => by
      simp only [mem_erase, mem_range] at hn
      refine mem_filter.2 ⟨?_, hn.2.2⟩
      rcases Nat.lt_or_ge n f0 with h | h
      · exact h0m n (Nat.zero_le _) h
      rcases Nat.lt_or_ge n f1 with h' | h'
      · exact h1m n (by omega) h'
      · exact h2m n (by omega) hn.2.2
    have := card_le_card hsub
    rw [card_erase_of_mem (by simp only [mem_erase, mem_range]; omega),
      card_erase_of_mem (by simp only [mem_range]; omega), card_range] at this
    omega
  set fz : ℕ → ℕ := fun i => #(Z.filter (· < q + 4 + i + f1)) with hfz
  have hmono : Monotone fz := fun i i' h => card_le_card fun z hz => by
    simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
  obtain ⟨m, hm, -⟩ := Stage.exists_fix fz hmono #Z (fun _ => card_filter_le _ _)
  set W := q + 4 + m with hW
  have hiS : #(Z.filter (· < W + f1)) = m := hm
  have hf2S : f2 < W + f1 := by
    by_contra hc
    have : Ioo f1 (W + f1) ⊆ Z.filter (· < W + f1) := fun n hn => by
      rw [mem_Ioo] at hn; exact mem_filter.2 ⟨h2m n (by omega) (by omega), hn.2⟩
    have := card_le_card this; rw [Nat.card_Ioo] at this; omega
  set F := Z.filter (fun z => f2 < z ∧ z < W + f1) with hFdef
  have hF : #F + #(Z.filter (· < f2)) ≤ m := by
    have hd : Disjoint F (Z.filter (· < f2)) := disjoint_left.2 fun z h1 h2 => by
      simp only [hFdef, mem_filter] at h1 h2; omega
    rw [← card_union_of_disjoint hd, ← hiS]
    exact card_le_card (union_subset (fun z hz => by
      simp only [hFdef, mem_filter] at hz; exact mem_filter.2 ⟨hz.1, hz.2.2⟩) (fun z hz => by
      simp only [mem_filter] at hz; exact mem_filter.2 ⟨hz.1, by omega⟩))
  set C := (Ico (q + 1) (W + f1 - f2)).filter (fun x => x + f2 ∉ Z) with hCdef
  have hC : W + f1 - f2 - (q + 1) ≤ #C + #F := Stage.card_list (q + 1) (W + f1 - f2) f2 Z F
    (fun x h1 h2 h3 => mem_filter.2 ⟨h3, by omega, by omega⟩)
  have hC2 : 2 ≤ #C := by omega
  have hCm : ∀ x ∈ C, q + 1 ≤ x ∧ x + f2 < W + f1 ∧ x + f2 ∉ Z := fun x hx => by
    simp only [hCdef, mem_filter, mem_Ico] at hx; exact ⟨hx.1.1, by omega, hx.2⟩
  set A := (Ico (max (q + 1) (f2 + 1 - f0)) W).filter (fun x => x + f0 ∉ Z) with hAdef
  set F0 := Z.filter (fun z => f2 < z ∧ z < W + f0) with hF0def
  have hA : W - max (q + 1) (f2 + 1 - f0) ≤ #A + #F0 :=
    Stage.card_list (max (q + 1) (f2 + 1 - f0)) W f0 Z F0
      (fun x h1 h2 h3 => mem_filter.2 ⟨h3, by omega, by omega⟩)
  have hF0 : #F0 ≤ #F := card_le_card fun z hz => by
    simp only [hF0def, hFdef, mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1, by omega⟩
  have hAm : ∀ x ∈ A, q + 1 ≤ x ∧ f2 + 1 ≤ x + f0 ∧ x < W ∧ x + f0 ∉ Z := fun x hx => by
    simp only [hAdef, mem_filter, mem_Ico] at hx; exact ⟨by omega, by omega, hx.1.2, hx.2⟩
  set yp : ℕ → ℕ := fun j => if j = pp 1 then f2 else f0 with hypdef
  have hp1 : pp 1 < 2 := hpp 1 (by norm_num)
  have hyv : ∀ j, yp j = f0 ∨ yp j = f2 := fun j => by
    simp only [hypdef]; split_ifs <;> simp
  have hy01 : yp 0 ≠ yp 1 := by
    rcases (show pp 1 = 0 ∨ pp 1 = 1 by omega) with h | h <;> simp [hypdef, h] <;> omega
  have hyp1 : yp (pp 1) = f2 := by simp [hypdef]
  have ylt : ∀ j, yp j ≤ f2 := fun j => by rcases hyv j with h | h <;> omega
  have ynZ : ∀ j, yp j ∉ Z := fun j => by rcases hyv j with h | h <;> rw [h] <;> assumption
  have common : ∀ xp : ℕ → ℕ, xp 0 ≠ xp 1 → xp 0 + yp (pp 0) ≠ xp 1 + yp (pp 1) →
      (∀ r < 2, q + 1 ≤ xp r ∧ f2 + 1 ≤ xp r + yp (pp r) ∧ xp r < W ∧
        xp r + yp (pp r) < W + f1 ∧ xp r + yp (pp r) ∉ Z) →
      ∃ yp xp y W lam, Lay2 q (insert y Z) (W - q) (y + lam + 1) 0 2 2 0 pp lc dl yp xp lp ∧
        LayNe 0 2 0 dl yp lp y ∧ LayLt 0 2 2 0 pp lc dl yp xp lp (W + y) ∧
        q + 1 ≤ W ∧ y ∉ Z ∧ W ≤ q + 4 + #(Z.filter (· < W + y)) ∧
        y + lam ≤ 2 + #(Z.filter (· < W + y)) := by
    intro xp hx01 hs01 hx
    have hx0 := hx 0 (by norm_num)
    have hx1 := hx 1 (by norm_num)
    obtain ⟨hl, hn, ht⟩ := lay2_two (q := q) (G := insert f1 Z) (X := W - q)
      (Y := f1 + (2 + m - f1) + 1) (M := W + f1) (y := f1) (lc := lc) (dl := dl) (lp := lp)
      hy01 (fun j _ => ⟨by have := ylt j; omega, nins (by rcases hyv j with h | h <;> omega)
        (ynZ j), by rcases hyv j with h | h <;> omega, by have := ylt j; omega⟩) hpp
      ⟨hx0.1, by omega, nins (by omega) hx0.2.2.2.2, hx0.2.2.2.1⟩
      ⟨hx1.1, by omega, nins (by omega) hx1.2.2.2.2, hx1.2.2.2.1⟩
      (fun j _ => ⟨by have := ylt j; omega, by have := ylt j; omega⟩) hx01 hs01
    exact ⟨yp, xp, f1, W, 2 + m - f1, hl, hn, ht, by omega, h1Z, by omega, by omega⟩
  by_cases hsame : pp 0 = pp 1
  · have hyp0 : yp (pp 0) = f2 := by rw [hsame]; exact hyp1
    obtain ⟨x, hx, hxi⟩ := Stage.list_pick (n := 2) (d := [0, 0]) (Scr.listOK_nonneg (by simp)) rfl
      (fun _ => C) (fun r => yp (pp r)) (fun r hr => by interval_cases r <;> simp <;> omega)
    have hx0 := hCm _ (hx 0 (by norm_num))
    have hx1 := hCm _ (hx 1 (by norm_num))
    have hi := hxi 0 (by norm_num) 1 (by norm_num) (by norm_num)
    refine common x hi.1 hi.2 (fun r hr => ?_)
    interval_cases r
    · rw [hyp0]; exact ⟨hx0.1, by omega, by omega, hx0.2.1, hx0.2.2⟩
    · rw [hyp1]; exact ⟨hx1.1, by omega, by omega, hx1.2.1, hx1.2.2⟩
  have hyp0 : yp (pp 0) = f0 := by simp [hypdef, hsame]
  by_cases hA2 : 2 ≤ #A
  · obtain ⟨x, hx, hxi⟩ := Stage.list_pick (n := 2) (d := [0, 0]) (Scr.listOK_nonneg (by simp)) rfl
      (fun r => if r = 0 then A else C) (fun r => yp (pp r))
      (fun r hr => by interval_cases r <;> simp <;> omega)
    have hx0 := hAm _ (by simpa using hx 0 (by norm_num))
    have hx1 := hCm _ (by simpa using hx 1 (by norm_num))
    have hi := hxi 0 (by norm_num) 1 (by norm_num) (by norm_num)
    refine common x hi.1 hi.2 (fun r hr => ?_)
    interval_cases r
    · rw [hyp0]; exact ⟨hx0.1, hx0.2.1, hx0.2.2.1, by omega, hx0.2.2.2⟩
    · rw [hyp1]; exact ⟨hx1.1, by omega, by omega, hx1.2.1, hx1.2.2⟩
  have hq : q = 0 ∧ f0 = 0 := by omega
  obtain ⟨rfl, hf00⟩ := hq
  have hWZ : W + f0 ∉ Z := by
    intro hWz
    have hsub : insert (W + f0) F0 ⊆ F := insert_subset (mem_filter.2 ⟨hWz, by omega, by omega⟩)
      fun z hz => by
        simp only [hF0def, hFdef, mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1, by omega⟩
    have hnot : W + f0 ∉ F0 := fun h => by simp only [hF0def, mem_filter] at h; omega
    have := card_le_card hsub
    rw [card_insert_of_notMem hnot] at this
    omega
  rw [hf00, Nat.add_zero] at hWZ
  obtain ⟨f, hf⟩ := card_pos.1 (show 0 < #A by omega)
  have hfA := hAm f hf
  rw [hf00, Nat.add_zero] at hfA
  have hW2 : W - f2 + f2 = W := by omega
  by_cases hch : f ≠ W - f2
  · refine common (fun r => if r = 0 then f else W - f2) (by simpa using hch) ?_ (fun r hr => ?_)
    · simp only [if_true, hyp0, hyp1, hf00, Nat.add_zero, one_ne_zero, if_false]; omega
    · interval_cases r
      · simp only [if_true, hyp0, hf00, Nat.add_zero]; exact ⟨hfA.1, by omega, hfA.2.2.1, by omega, hfA.2.2.2⟩
      · simp only [one_ne_zero, if_false, hyp1, hW2]; exact ⟨by omega, by omega, by omega, by omega, hWZ⟩
  push Not at hch
  set k := #(Z.filter (· < W + f)) with hkdef
  have hk : m ≤ k := hiS ▸ card_le_card fun z hz => by
    simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
  obtain ⟨hl, hn, ht⟩ := lay2_two (q := 0) (G := insert f Z) (X := W - 0)
    (Y := f + (2 + k - f) + 1) (M := W + f) (y := f) (lc := lc) (dl := dl) (lp := lp)
    (xp := fun r => if r = 0 then f1 else W - f2)
    hy01 (fun j _ => ⟨by have := ylt j; omega, nins (by have := ylt j; omega) (ynZ j),
      by have := ylt j; omega, by have := ylt j; omega⟩) hpp
    (by simp only [if_true, hyp0, hf00, Nat.add_zero]
        exact ⟨by omega, by omega, nins (by omega) h1Z, by omega⟩)
    (by simp only [one_ne_zero, if_false, hyp1, hW2]
        exact ⟨by omega, by omega, nins (by omega) hWZ, by omega⟩)
    (fun j _ => by
      simp only [if_true, one_ne_zero, if_false, hyp0, hyp1, hW2, hf00, Nat.add_zero]
      rcases hyv j with h | h <;> rw [h] <;> omega)
    (by simp only [if_true, one_ne_zero, if_false]; omega)
    (by simp only [if_true, one_ne_zero, if_false, hyp0, hyp1, hW2, hf00, Nat.add_zero]; omega)
  exact ⟨yp, _, f, W, 2 + k - f, hl, hn, ht, by omega, hfA.2.2.2, by omega, by omega⟩

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- `h = 2`: the ordinary slot `(4, 2)`, score six. -/
theorem two_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : tupOf T u = ⟨2, 0, 0, 0, 0, 0, 0⟩) :
    Cont T col u (fun _ => True) false 4 2 ∧ sc T u 4 2 (tupOf T u).eta = 6 := by
  have eT : #(bareG T u) = 2 := by rw [card_bareG T u, hτ]; rfl
  have eh : #(hch T u) = 2 := by
    have : #(hch T u) = (tupOf T u).h := rfl
    rw [this, hτ]
  have es : s2 T u = 0 := by
    have : s2 T u = (tupOf T u).s := rfl
    rw [this, hτ]
  have ec : #(cents T u) = 0 := by
    have : #(cents T u) = (tupOf T u).P := rfl
    rw [this, hτ]
  have eF : #(fLv T u) = 0 := by rw [card_fLv T u, hτ]; rfl
  have et : tLv T u = 0 := by
    have : tLv T u = (tupOf T u).t := rfl
    rw [this, hτ]
  have he := enum_gen T u 0
  have hsl : Slot T.par col (shortT T u) u 4 2 false := by
    intro q Z
    have hpp : ∀ r < 2, (fun r => if r < #(bareG T u) then opb T u 0 r else
        opc T u 0 (r - #(bareG T u))) r < 2 := by
      intro r hr
      have hr' : r < #(bareG T u) := by omega
      have hw := (finv_spec (S := bareG T u) (e := oB T u) (enumOf_enum _ _) u hr')
      simp only [if_pos hr']
      exact (oP_lt T 0 (gS_par T (bare_gS T hw.1)).1).trans_eq (by rw [eh, es])
    obtain ⟨yp, xp, y, W, lam, hl, hne, hlt, hW, hyZ, hWa, hyb⟩ :=
      twoCore q Z (t := tLv T u) (L := #(hch T u) + s2 T u)
        (N := #(bareG T u) + #(cents T u)) (D := #(fLv T u)) et (by rw [eh, es]) (by rw [eT, ec]) eF hpp
        (fun l => #(bareG T u) + olc T u 0 l) (fun _ => 0) (fun _ => 0)
    obtain ⟨pos, hfit, hne', hlt'⟩ := bridge2 T col hcol u hl (oD T u) (oP T u 0) (oG T u 0)
      (oL T u 0) he.hD he.hDi he.hP he.hPi he.hG he.hGi he.hL he.hLi
    exact ⟨pos, y, W, lam, hW, hfit, hne' y hne, hlt' _ hlt, hyZ, hWa, hyb,
      fun h => absurd h (by decide)⟩
  refine ⟨cont_of_slot' T col hcol u hsl, ?_⟩
  unfold sc
  rw [tup_n0' T u, es, hτ]
  norm_num [Tup.n0, Tup.M, Tup.E, Tup.eta, Tup.T]

/-- `h = 5, 8, 11`: `s0_sav` at `b = ⌊h/3⌋ + 1`, made ordinary. -/
theorem s0g_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {h b : ℕ}
    (hτ : tupOf T u = ⟨h, 0, 0, 0, 0, 0, 0⟩) (hb : b + 1 ≤ h)
    (hl : Scr.ListOK ((Scr.cutV h h h true).map (· - (b : ℤ))))
    (hd : 4 - 2 * (h : ℤ) + 6 * b = 6) :
    Cont T col u (fun _ => True) false (2 * h - b + 1) h ∧
      sc T u (2 * h - b + 1) h (tupOf T u).eta = 6 := by
  have hs : (tupOf T u).s = 0 := by rw [hτ]
  obtain ⟨h1, h2⟩ := s0_sav T col hcol u hs (b := b) (by rw [hτ]; exact hb) (by rw [hτ]; exact hl)
  have hh : (tupOf T u).h = h := by rw [hτ]
  have hl0 : (tupOf T u).l = 0 := by rw [hτ]
  have hρ0 : (tupOf T u).ρ = 0 := by rw [hτ]
  have ht0 : (tupOf T u).t = 0 := by rw [hτ]
  have hf : Scr.formula (tupOf T u) = 4 - 2 * (h : ℤ) := by
    rw [hτ]; unfold Scr.formula; simp only
    rw [if_pos (Or.inl (by omega))]; push_cast; ring
  rw [hh, hl0, hρ0, ht0] at h1 h2
  have e1 : h + (h + 0 + 0) - b + 1 = 2 * h - b + 1 := by omega
  have e2 : 0 + (h - 1) + 1 = h := by omega
  rw [e1, e2, hf, hd] at h2
  refine ⟨?_, h2⟩
  have h1' := forced_ord' T col h1
  rw [show h + (h + 0 + 0) - b = 2 * h - b by omega, show 0 + (h - 1) = h - 1 by omega] at h1'
  have h1'' : Cont T col u (fun _ => True) false (2 * h - b + 1) (h - 1 + 1) := h1'
  rwa [show h - 1 + 1 = h by omega] at h1''

/-- `wd_G` of SFScreen for `s = 0` (`clsOf`, `wdTab` unfolded). -/
theorem wdG_zero (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {c : GD}
    (hc : (tab.find? fun e => e.τ == tupOf T u).map Ent.c = some c) (hg : c.g = .G)
    (hs : (tupOf T u).s = 0) {a b : ℕ}
    (hab : (a, b) ∈ ((tab.find? fun e => e.τ == tupOf T u).map Ent.w).getD []) :
    Cont T col u (fun _ => True) false a b ∧ sc T u a b (tupOf T u).eta = c.d := by
  cases hf : tab.find? (fun e => e.τ == tupOf T u) with
  | none => simp [hf] at hc
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hτ : e.τ = tupOf T u := by simpa using List.find?_some hf
    simp only [hf, Option.map_some, Option.some.injEq, Option.getD_some] at hc hab
    subst hc
    have hm := tab_gmem he hg
    have fin : ∀ {a b : ℕ}, Cont T col u (fun _ => True) false a b ∧
        sc T u a b (tupOf T u).eta = 6 → e.c = .G6 →
        Cont T col u (fun _ => True) false a b ∧ sc T u a b (tupOf T u).eta = e.c.d :=
      fun h h2 => ⟨h.1, h.2.trans (by rw [h2]; rfl)⟩
    simp only [gTabList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rw [h3] at hab <;> simp only [List.mem_singleton, Prod.mk.injEq] at hab <;>
      obtain ⟨rfl, rfl⟩ := hab <;> rw [h1] at hτ
    all_goals first
      | (exfalso; rw [← hτ] at hs; simp at hs; done)
      | exact fin (two_sav T col hcol u hτ.symm) h2
      | exact fin (s0g_sav T col hcol u (h := 5) (b := 2) hτ.symm (by norm_num)
          (Scr.listOK_half (by decide)) (by norm_num)) h2
      | exact fin (s0g_sav T col hcol u (h := 8) (b := 3) hτ.symm (by norm_num)
          (Scr.listOK_half (by decide)) (by norm_num)) h2
      | exact fin (s0g_sav T col hcol u (h := 11) (b := 4) hτ.symm (by norm_num)
          (Scr.listOK_half (by decide)) (by norm_num)) h2

/-- `wd_G` of SFScreen (`clsOf`, `wdTab` unfolded; `wd = wdTab` off group `F`). -/
theorem wdG_all (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {c : GD}
    (hc : (tab.find? fun e => e.τ == tupOf T u).map Ent.c = some c) (hg : c.g = .G) {a b : ℕ}
    (hab : (a, b) ∈ ((tab.find? fun e => e.τ == tupOf T u).map Ent.w).getD []) :
    Cont T col u (fun _ => True) false a b ∧ sc T u a b (tupOf T u).eta = c.d := by
  rcases Nat.eq_zero_or_pos (tupOf T u).s with hs | hs
  · exact wdG_zero T col hcol u hc hg hs hab
  · exact wdG_pos T col hcol u hc hg hs hab

end Tree

end SevenFifths
