import SFScLay
import SFTable

/-!
# No height-two parent (`source-18b/zero/scores.tex` l.197–212)

Bare-only core (profiles.tex Lemma 1 case O with `P = 0`): the stage of [D] Lemma 7 is run with
one phantom centre at the last parent position, which only lies above the bare rows.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-- **Bare core in slot mode**: `T` bare rows under parents `pp r < L`, first list test
`d_r ≤ pp r - b`; slot value `y ∈ G` with `L - 1 ≤ y`. Lengths `(L + T - b + K, L + K)`, all sums
below `q + (L + T - b + K) + y`. -/
theorem coreBare {L T b : ℕ} {pp : ℕ → ℕ} {d1 : List ℤ} (hd1 : Scr.ListOK d1) (hd1l : d1.length = T)
    (hd1b : ∀ r < T, d1.getD r 0 ≤ (pp r : ℤ) - b) (hpb : ∀ r < T, pp r < L) (hb : b + 1 ≤ L)
    (hL : 1 ≤ L) (q : ℕ) (G : Finset ℕ) (K y : ℕ) (hK : #G ≤ K) (hyG : y ∈ G) (hyL : L - 1 ≤ y) :
    ∃ yp xp, Lay q G (L + T - b + K) (L + K) 0 L T 0 pp (fun _ => 0) (fun _ => 0) yp xp
        (fun _ => 0) ∧
      LayNe 0 L 0 (fun _ => 0) yp (fun _ => 0) y ∧
      LayLt 0 L T 0 pp (fun _ => 0) (fun _ => 0) yp xp (fun _ => 0) (q + (L + T - b + K) + y) := by
  classical
  set ys := Stage.grd G 0 (fun _ => 0) with hys
  have ys_ge : ∀ i, i ≤ ys i := fun i => by simpa using Stage.grd_ge G 0 (fun _ => 0) i
  have ys_mono : StrictMono ys := Stage.grd_mono G 0 _
  have ys_G : ∀ i, ys i ∉ G := fun i => by simpa using Stage.grd_avoid G 0 (fun _ => 0) i
  set R := ys (L - 1) + 1 with hR
  have ys_R : ∀ i < L, ys i < R := fun i hi => by
    have := ys_mono.monotone (show i ≤ L - 1 by omega); omega
  have hz : R ≤ L + #(G.filter (· < R)) := by
    have h1 : ys (L - 1) ≤ 0 + (L - 1) + #(G.filter fun z => 0 ≤ z ∧ z < ys (L - 1)) :=
      Stage.grd0_cnt G 0 (L - 1)
    have h2 : #(G.filter fun z => 0 ≤ z ∧ z < ys (L - 1)) ≤ #(G.filter (· < R)) :=
      card_le_card fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
    omega
  set gk := #(G.filter (q + R ≤ ·)) with hgk
  have gkle : R + gk ≤ L + K := by
    have : Disjoint (G.filter (· < R)) (G.filter (q + R ≤ ·)) := disjoint_left.2 fun z h1 h2 => by
      simp only [mem_filter] at h1 h2; omega
    have := card_union_of_disjoint this
    have := card_le_card (union_subset (filter_subset (· < R) G) (filter_subset (q + R ≤ ·) G))
    omega
  have hRH : R ≤ L + K := by omega
  set X := L + T - b + K with hX
  set M := q + X + y with hM
  set p : ℕ → ℕ := fun r => ys (pp r) with hp
  let Λ : ℕ → Finset ℕ := fun r =>
    (Ico (q + R - p r) (min (q + X) (M - p r))).filter (fun x => x + p r ∉ G)
  have hcnt : ∀ r < T, (T : ℤ) + d1.getD r 0 ≤ #(Λ r) := by
    intro r hr
    have hpr := ys_R _ (hpb r hr)
    have hpp := ys_ge (pp r)
    have pE : p r = ys (pp r) := rfl
    have := Stage.card_list (q + R - p r) (min (q + X) (M - p r)) (p r) G (G.filter (q + R ≤ ·))
      (fun x h1 _ h3 => mem_filter.2 ⟨h3, by omega⟩)
    have hd := hd1b r hr
    have key : T + pp r - b ≤ #(Λ r) := by
      have hpL := hpb r hr
      simp only [Λ]
      by_cases hpy : p r ≤ y
      · rw [min_eq_left (by omega)] at this ⊢; omega
      · rw [min_eq_right (by omega)] at this ⊢; omega
    have : ((T + pp r - b : ℕ) : ℤ) ≥ (T : ℤ) + pp r - b := by omega
    omega
  obtain ⟨x, hx, hxi⟩ := Stage.list_pick hd1 hd1l Λ p hcnt
  have hΛ : ∀ r < T, q + R ≤ x r + p r ∧ x r + p r < M ∧ x r < q + X ∧ x r + p r ∉ G := by
    intro r hr
    have := hx r hr
    have hpr := ys_R _ (hpb r hr)
    have pE : p r = ys (pp r) := rfl
    simp only [Λ, mem_filter, mem_Ico, lt_min_iff] at this
    exact ⟨by omega, by omega, this.1.2.1, this.2⟩
  refine ⟨ys, x, ?_, ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_,
    fun l hl => absurd hl (Nat.not_lt_zero _)⟩, ⟨fun j hj => absurd hj (Nat.not_lt_zero _),
    fun i hi => ?_, fun r hr => (hΛ r hr).2.1, fun l hl => absurd hl (Nat.not_lt_zero _)⟩⟩
  · refine ⟨fun r hr => hpb r hr, fun l hl => absurd hl (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_,
      fun i hi i' hi' e' => ys_mono.injective e', fun i _ => ys_G i,
      fun i hi l hl => absurd hl (Nat.not_lt_zero _), fun i hi r hr => ?_,
      fun r hr => ?_, fun r hr r' hr' e' => ?_,
      fun r hr r' hr' e' => ?_, fun r hr => (hΛ r hr).2.2.2,
      fun r hr l hl => absurd hl (Nat.not_lt_zero _), fun l hl => absurd hl (Nat.not_lt_zero _),
      fun l hl => absurd hl (Nat.not_lt_zero _), fun l hl => absurd hl (Nat.not_lt_zero _),
      fun l hl => absurd hl (Nat.not_lt_zero _)⟩
    · have := ys_R i hi; omega
    · have := (hΛ r hr).1; have := ys_R i hi; have pE : p r = ys (pp r) := rfl
      show ys i < x r + ys (pp r); omega
    · have h1 := (hΛ r hr).1; have h2 := (hΛ r hr).2.2.1; have := ys_R _ (hpb r hr)
      have pE : p r = ys (pp r) := rfl
      exact ⟨by omega, h2⟩
    · by_contra hne; exact (hxi r hr r' hr' hne).1 e'
    · by_contra hne; exact (hxi r hr r' hr' hne).2 e'
  · exact fun e => ys_G i (e ▸ hyG)
  · have := ys_R i hi; omega

/-- **Slot from the bare core** (`slotC` for `P = 0`, `B = L - 1`). -/
theorem slotBare {L T b : ℕ} {pp : ℕ → ℕ} {d1 : List ℤ} (hd1 : Scr.ListOK d1) (hd1l : d1.length = T)
    (hd1b : ∀ r < T, d1.getD r 0 ≤ (pp r : ℤ) - b) (hpb : ∀ r < T, pp r < L) (hb : b + 1 ≤ L)
    (hL : 1 ≤ L) (t q : ℕ) (Z : Finset ℕ) :
    ∃ dl yp xp lp y W lam, Lay q (insert y Z) (W - q) (y + lam + 1) t L T 0 pp (fun _ => 0) dl yp
        xp lp ∧
      LayNe t L 0 dl yp lp y ∧ LayLt t L T 0 pp (fun _ => 0) dl yp xp lp (W + y) ∧
      q + 1 ≤ W ∧ y ∉ Z ∧ W ≤ q + (L + T - b + 1) + #(Z.filter (· < W + y)) ∧
      y + lam ≤ t + (L - 1) + 1 + #(Z.filter (· < W + y)) ∧ 1 ≤ lam := by
  classical
  set X0 := L + T - b
  set B := L - 1
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z t
  set Z' := downG Z a with hZ'
  let yf : ℕ → ℕ := fun i => Nat.findGreatest (· ∉ Z') (B + i)
  let f : ℕ → ℕ := fun i => #(Z'.filter (· < q + X0 + i + 1 + yf i))
  have hfm : Monotone f := fun i i' hii => card_le_card fun z hz => by
    simp only [mem_filter] at hz ⊢
    have : yf i ≤ yf i' := Nat.findGreatest_mono_right _ (by omega)
    exact ⟨hz.1, by omega⟩
  obtain ⟨i, hfi, -⟩ := Stage.exists_fix f hfm #Z' (fun _ => card_filter_le _ _)
  set y := yf i with hy
  set W := q + X0 + i + 1 with hW
  have hfi' : #(Z'.filter (· < W + y)) = i := hfi
  have hex : ∃ m ≤ B + i, m ∉ Z' := by
    by_contra hne
    push Not at hne
    have : range (min (B + i + 1) (W + y)) ⊆ Z'.filter (· < W + y) := fun m hm => by
      simp only [mem_range] at hm
      exact mem_filter.2 ⟨hne m (by omega), by omega⟩
    have := card_le_card this
    rw [card_range] at this
    omega
  obtain ⟨m, hm, hmZ⟩ := hex
  have hyZ : y ∉ Z' := Nat.findGreatest_spec (P := (· ∉ Z')) hm hmZ
  have hyle : y ≤ B + i := Nat.findGreatest_le _
  have hgt : ∀ z, y < z → z ≤ B + i → z ∈ Z' := fun z h1 h2 => by
    by_contra hz; exact Nat.findGreatest_is_greatest (P := (· ∉ Z')) h1 h2 hz
  have hHW : B + i < W + y := by
    by_contra hge
    have : Ioo y (W + y) ⊆ Z'.filter (· < W + y) := fun z hz => by
      simp only [mem_Ioo] at hz
      exact mem_filter.2 ⟨hgt z hz.1 (by omega), hz.2⟩
    have := card_le_card this
    rw [Nat.card_Ioo] at this
    omega
  have hyL : L - 1 ≤ y := by
    by_contra hlt
    have : Ioc y (B + i) ⊆ Z'.filter (· < W + y) := fun z hz => by
      simp only [mem_Ioc] at hz
      exact mem_filter.2 ⟨hgt z hz.1 hz.2, by omega⟩
    have := card_le_card this
    rw [Nat.card_Ioc] at this
    omega
  set G' := insert y (Z'.filter (· < W + y)) with hG'
  have hK : #G' ≤ i + 1 := (card_insert_le _ _).trans (by omega)
  obtain ⟨yp, xp, hl, hne, hlt⟩ := coreBare hd1 hd1l hd1b hpb hb hL q G' (i + 1) y hK
    (mem_insert_self _ _) hyL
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
    (fun l hl' => absurd hl' (Nat.not_lt_zero _))
  have c1 := card_downG_lt Z a (W + y)
  rw [← hZ', hfi'] at c1
  refine ⟨dl, fun i => yp i + a, xp, fun _ => 0 + a, y + a, W, L + i - y,
    hs.mono (X' := W - q) (Y' := y + a + (L + i - y) + 1) (by omega) (by omega),
    ⟨fun j hj => by have := hdl j hj; beta_reduce at this ⊢; omega, fun i' hi' => by have := hne.2.1 i' hi'; beta_reduce at this ⊢; omega,
      fun l hl' => absurd hl' (Nat.not_lt_zero _)⟩,
    ⟨fun j hj => by have := hdl j hj; beta_reduce at this ⊢; omega, fun i' hi' => by have := hlt.2.1 i' hi'; beta_reduce at this ⊢; omega,
      fun r hr => by have := hlt.2.2.1 r hr; beta_reduce at this ⊢; omega, fun l hl' => absurd hl' (Nat.not_lt_zero _)⟩,
    by omega, not_mem_of_downG hyZ, ?_, ?_, by omega⟩
  · rw [show W + (y + a) = W + y + a by omega]; omega
  · rw [show W + (y + a) = W + y + a by omega]; omega

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- Bare rows: the first list test with `g = 0` (any `s`), from `bare_rows`. -/
theorem bare_test (u : V) (hs : s2 T u = 0) {b : ℕ} {r : ℕ} (hr : r < #(bareG T u)) :
    ((Scr.cutV #(bareG T u) #(hch T u) #(hch T u) true).map (· - (b : ℤ))).getD r 0 ≤
      (opb T u 0 r : ℤ) - b := by
  rw [getD_map_sub _ _ (by rw [Scr.cutV_len]; exact hr), Scr.cutV_getD hr]
  simp only [↓reduceIte]
  have hI := bare_rows T u hr
  set w := finv (bareG T u) (oB T u) u r with hwdef
  have hw := (finv_spec (S := bareG T u) (e := oB T u) (enumOf_enum _ _) u hr)
  have hpb : opb T u 0 r = oP T u 0 (T.par w) := rfl
  have hp : T.par w ∈ hch T u := by
    rcases mem_union.1 ((pars_eq T u) ▸ (gS_par T (bare_gS T hw.1)).1) with h | h
    · exact h
    · have : #(sch T u) = 0 := hs
      rw [card_eq_zero] at this; rw [this] at h; simp at h
  have e1 : ogr T u w = oR1 T u (T.par w) := by unfold ogr; rw [if_pos hp]
  have e2 : opb T u 0 r = oR1 T u (T.par w) := by
    rw [hpb]; exact oP_hch_lt T hp (by have := oR1_lt T hp; omega)
  rw [e2]; rw [e1] at hI
  have : ((min #(hch T u) (((r + 1) * #(hch T u) - 1) / #(bareG T u)) : ℕ) : ℤ) ≤
      ((oR1 T u (T.par w) : ℕ) : ℤ) := by exact_mod_cast (min_le_right _ _).trans hI
  push_cast [Nat.cast_min] at this ⊢
  omega

/-- **`s = 0`, `h > 0`** ([F] l.1627–1637, [D] Lemma 7): a forced charge at widths
`(h + T - b, t + h - 1)`, score `formula + 6b`, for any `b < h` passing the bare list test. -/
theorem s0_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : (tupOf T u).s = 0) {b : ℕ} (hb : b + 1 ≤ (tupOf T u).h)
    (h1 : Scr.ListOK ((Scr.cutV ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) (tupOf T u).h
      (tupOf T u).h true).map (· - (b : ℤ)))) :
    Sav T col u .forced ((tupOf T u).h + ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) - b)
      ((tupOf T u).t + ((tupOf T u).h - 1)) ∧
    sc T u ((tupOf T u).h + ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) - b + 1)
      ((tupOf T u).t + ((tupOf T u).h - 1) + 1) (tupOf T u).eta =
        Scr.formula (tupOf T u) + 6 * (b : ℤ) := by
  have hv := tup_valid' T u
  have hP0 : (tupOf T u).P = 0 := (hv.2.2.1 hs).1
  have he0 : (tupOf T u).e = 0 := (hv.2.2.1 hs).2
  have hl0 : (tupOf T u).l = 0 := by have := hv.2.1; omega
  have eT : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = #(bareG T u) := (card_bareG T u).symm
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have ec : (tupOf T u).P = #(cents T u) := rfl
  have es : s2 T u = (tupOf T u).s := rfl
  have hF0 : #(fLv T u) = 0 := by omega
  have hC0 : #(cents T u) = 0 := by omega
  have hs2 : s2 T u = 0 := by omega
  rw [eT, eh] at h1
  set N := #(bareG T u) + #(cents T u) with hN
  set L := #(hch T u) + s2 T u with hL
  set pp : ℕ → ℕ := fun r => if r < #(bareG T u) then opb T u 0 r else opc T u 0 (r - #(bareG T u))
  have he := enum_gen T u 0
  have hsl : Slot T.par col (shortT T u) u (L + N - b + 1) (tLv T u + (L - 1) + 1) true := by
    intro q Z
    obtain ⟨dl, yp, xp, lp, y, W, lam, hl, hne, hlt, hW, hyZ, hWa, hyb, hlam⟩ :=
      slotBare (L := L) (T := N) (b := b) (pp := pp) h1 (by simp [Scr.cutV_len, hN, hC0])
        (fun r hr => by
          have hr' : r < #(bareG T u) := by omega
          simp only [pp, if_pos hr']
          exact bare_test T u hs2 hr')
        (fun r hr => by
          have hr' : r < #(bareG T u) := by omega
          have hw := (finv_spec (S := bareG T u) (e := oB T u) (enumOf_enum _ _) u hr')
          simp only [pp, if_pos hr']
          exact oP_lt T 0 (gS_par T (bare_gS T hw.1)).1)
        (by omega) (by omega) (tLv T u) q Z
    obtain ⟨pos, hfit, hne', hlt'⟩ := bridge T col hcol u hl (oD T u) (oP T u 0) (oG T u 0)
      (oL T u 0) he.hD he.hDi he.hP he.hPi he.hG he.hGi
      (fun x hx => absurd (he.hL x hx).1 (by omega)) he.hLi
    exact ⟨pos, y, W, lam, hW, hfit, hne' y hne, hlt' _ hlt, hyZ, hWa, hyb, fun _ => hlam⟩
  refine ⟨?_, ?_⟩
  · have := cont_of_slot' T col hcol u hsl
    show Cont T col u (fun _ => True) true _ _
    convert this using 2
    · rw [hN, hL, hs2, hC0, ← eh, ← eT]; omega
    · rw [hL, hs2, ← eh]; rfl
  · have hn := tup_n0' T u
    have hz : ((tupOf T u).eta : ℤ) = (if 0 < (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ ∨
        (tupOf T u).e < (tupOf T u).P then 1 else 0) := by
      unfold Tup.eta Tup.T; split_ifs <;> simp
    have zs : ((s2 T u : ℕ) : ℤ) = (tupOf T u).s := rfl
    have hbL : b ≤ (tupOf T u).h + ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) := by omega
    have h1h : 1 ≤ (tupOf T u).h := by omega
    unfold sc Scr.formula
    simp only
    rw [hn, ← hz, zs]
    unfold Tup.n0 Tup.M Tup.E
    push_cast [Nat.cast_sub hbL, Nat.cast_sub h1h]
    simp only [hs, hP0, he0, hl0]
    push_cast
    ring

theorem forced_ord' {u : V} {A B : ℕ} (h : Sav T col u .forced A B) : Sav T col u .ord A B :=
  fun x hx ok σ A1 B1 hσ hp => h x hx ok σ A1 B1 hσ (hp.mono (fun _ _ _ h => by simp at h)
    (fun _ => le_rfl) (fun _ => le_rfl))

end Tree

/-- The `s = 0` entries of `tab` (all in `tab11`) cover every tuple with `h ≤ 12` whose score is
below eight. -/
def s0chk : Bool := (List.range 13).all fun h => (List.range 6).all fun ρ => (List.range 6).all
  fun t => !(if h = 0 then ρ = 0 ∧ t ≤ 2 else 4 + 2 * (ρ + t) < 8 + 2 * (h % 3)) ||
    tab11.any fun e => e.τ == ⟨h, 0, 0, 0, 0, ρ, t⟩

theorem s0chk_ok : s0chk = true := by decide +kernel

theorem s0_tab (τ : Tup) (hs : τ.s = 0) (hP : τ.P = 0) (he : τ.e = 0) (hl : τ.l = 0)
    (hρ : τ.h = 0 → τ.ρ = 0) (hh : τ.h ≤ 12)
    (hc : (tab.find? fun e => e.τ == τ).map Ent.c = none) :
    (τ.h = 0 → 3 ≤ τ.t) ∧ (τ.h ≠ 0 → 8 + 2 * (τ.h % 3) ≤ 4 + 2 * (τ.ρ + τ.t)) := by
  have hn : tab.find? (fun e => e.τ == τ) = none := by
    cases h : tab.find? (fun e => e.τ == τ) with
    | none => rfl
    | some _ => rw [h] at hc; simp at hc
  have key : (if τ.h = 0 then τ.ρ = 0 ∧ τ.t ≤ 2 else
      4 + 2 * (τ.ρ + τ.t) < 8 + 2 * (τ.h % 3)) → τ.ρ < 6 → τ.t < 6 → False := by
    intro hcond hρ6 ht6
    have := s0chk_ok
    simp only [s0chk, List.all_eq_true, List.mem_range] at this
    have h1 := this τ.h (by omega) τ.ρ hρ6 τ.t ht6
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at h1
    rcases h1 with h1 | ⟨e, he1, he2⟩
    · split_ifs at hcond h1 <;> simp_all
    · have hτ : e.τ = τ := by
        rw [he2]; obtain ⟨h, s, P, e', l, ρ, t⟩ := τ
        simp only at hs hP he hl ⊢; subst hs hP he hl; rfl
      have hm : e ∈ tab := by
        simp only [tab, List.mem_append]; right; exact he1
      have := List.find?_eq_none.1 hn e hm
      simp [hτ] at this
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · by_contra ht
    exact key (by rw [if_pos h0]; exact ⟨hρ h0, by omega⟩) (by have := hρ h0; omega) (by omega)
  · by_contra hlt
    exact key (by rw [if_neg h0]; omega) (by omega) (by omega)

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- `s0_big` of SFScreen with `Real` and `clsOf` unfolded. -/
theorem s0_big_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hm : (memb T u).Nonempty) (hs : (tupOf T u).s = 0)
    (hc : (tab.find? fun e => e.τ == tupOf T u).map Ent.c = none) :
    ∃ d, 8 ≤ d ∧ ∃ A B, Sav T col u .ord A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta = d ∧
      (Kind.ord = .virt → 1 ≤ A) := by
  have hv := tup_valid' T u
  have hP0 : (tupOf T u).P = 0 := (hv.2.2.1 hs).1
  have he0 : (tupOf T u).e = 0 := (hv.2.2.1 hs).2
  have hl0 : (tupOf T u).l = 0 := by have := hv.2.1; omega
  have hρ : (tupOf T u).h = 0 → (tupOf T u).ρ = 0 := fun h0 => hv.2.2.2 (by omega)
  have hn := tup_n0' T u
  by_cases h0 : (tupOf T u).h = 0
  · have ht3 : 3 ≤ (tupOf T u).t := (s0_tab _ hs hP0 he0 hl0 hρ (by omega) hc).1 h0
    have hJ := tup_J' T u ⟨hs, h0⟩
    have hC := cont_of_slot' T col hcol u (slot_J T col hcol hJ)
    have et : tLv T u = (tupOf T u).t := rfl
    have e1 : (tupOf T u).t - 1 + 1 = (tupOf T u).t := by omega
    refine ⟨_, ?_, 0, (tupOf T u).t - 1, ?_, rfl, fun h => absurd h (by decide)⟩
    · have heta : (tupOf T u).eta = 0 := by unfold Tup.eta Tup.T; rw [if_neg]; omega
      rw [e1]
      unfold sc
      rw [hn, heta]
      unfold Tup.n0 Tup.M Tup.E
      have zs : ((s2 T u : ℕ) : ℤ) = (tupOf T u).s := rfl
      rw [zs, hs, h0, hP0, he0, hl0, hρ h0]
      push_cast
      omega
    · show Cont T col u (fun _ => True) false (0 + 1) ((tupOf T u).t - 1 + 1)
      rw [e1, ← et]; exact hC
  · have hf : Scr.formula (tupOf T u) =
        4 + 2 * (((tupOf T u).ρ : ℤ) + (tupOf T u).t) - 2 * (tupOf T u).h := by
      unfold Scr.formula
      simp only
      rw [if_pos (Or.inl (by omega)), hs, hP0, he0, hl0]
      push_cast
      ring
    by_cases hbig : 8 + 2 * ((tupOf T u).h % 3) ≤ 4 + 2 * ((tupOf T u).ρ + (tupOf T u).t)
    · obtain ⟨h1, h2⟩ := s0_sav T col hcol u hs (b := (tupOf T u).h / 3) (by omega)
        (Scr.ord_ok (by omega) (by omega) (by omega))
      refine ⟨_, ?_, _, _, forced_ord' T col h1, h2, fun h => absurd h (by decide)⟩
      rw [hf]
      have := Nat.div_add_mod (tupOf T u).h 3
      omega
    · have h13 : 13 ≤ (tupOf T u).h := by
        by_contra hlt
        exact hbig ((s0_tab _ hs hP0 he0 hl0 hρ (by omega) hc).2 h0)
      obtain ⟨h1, h2⟩ := s0_sav T col hcol u hs
        (b := ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ - 1) / 2 -
          ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ - (tupOf T u).h)) (by omega)
        (Scr.cutV_half (by omega) (by omega))
      refine ⟨_, ?_, _, _, forced_ord' T col h1, h2, fun h => absurd h (by decide)⟩
      rw [hf]
      omega

end Tree

end SevenFifths
