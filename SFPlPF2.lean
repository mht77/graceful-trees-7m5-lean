import SFPlPF

/-!
# [F] L16, one double parent (`source/fifth/proof.tex` l.1143–1162), `h ≥ 5`

`coreII`: the `h` parents and `x` at the first `h + 1` free values (`x` last), the `h + 1` rows
over the `h` parents by the list test `[pp r − b]`, then `b₁ ≥ W`, `c ≥ R`, `d > b₁` at the first
values with unguarded sums. `pathF_II`: profile `(N + L + 3 − b, L + 2)` of `piece T u {x}` for
`(h, 0, 0, 0, 0, 1, 0)` (`L = h`, `N = h + 1`), double parent last.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace PF

theorem nf_win (Z : Finset ℕ) (t : ℕ) : nf Z t ≤ t + #(Z.filter fun w => t ≤ w ∧ w < nf Z t) := by
  have hsub : Ico t (nf Z t) ⊆ Z.filter fun w => t ≤ w ∧ w < nf Z t := fun s hs => by
    rw [mem_Ico] at hs
    exact mem_filter.2 ⟨nf_min Z hs.1 hs.2, hs⟩
  have := card_le_card hsub
  rw [Nat.card_Ico] at this
  have := le_nf Z t
  omega

theorem coreII {L N b : ℕ} {pp : ℕ → ℕ} (hpp : ∀ r < N, pp r < L) (hb : b ≤ N + L)
    (hd : Scr.ListOK ((List.range N).map (fun r => (pp r : ℤ) - b))) (q : ℕ) (Z : Finset ℕ) :
    ∃ ys xs : ℕ → ℕ, ∃ b1 c d : ℕ,
      Lay q (gP Z (ys L) b1 c d) (b1 - q) (L + 2 + #Z) 0 L N 0 pp (fun _ => 0) (fun _ => 0) ys xs
        (fun _ => 0) ∧
      LayNe 0 L 0 (fun _ => 0) ys (fun _ => 0) (ys L) ∧ LayNe 0 L 0 (fun _ => 0) ys (fun _ => 0) c ∧
      ys L < c ∧ c < L + 2 + #Z ∧ q + 1 ≤ b1 ∧ b1 < d ∧ d < q + (N + L + 3 - b + #Z) ∧
      ys L ∉ Z ∧ ys L + b1 ∉ Z ∧ b1 + c ∉ Z ∧ c + d ∉ Z := by
  set k := #Z with hk
  set ys := Stage.grd Z 0 (fun _ => 0) with hys
  have ys_ge : ∀ i, i ≤ ys i := fun i => by simpa using Stage.grd_ge Z 0 (fun _ => 0) i
  have ys_mono : StrictMono ys := Stage.grd_mono Z 0 _
  have ys_Z : ∀ i, ys i ∉ Z := fun i => by simpa using Stage.grd_avoid Z 0 (fun _ => 0) i
  set yL := ys L with hyL
  set R := yL + 1 with hR
  have ys_L : ∀ i < L, ys i < yL := fun i hi => ys_mono hi
  set z := #(Z.filter (· < R)) with hz
  have hRz : R ≤ L + 1 + z := by
    have h1 : ys L ≤ 0 + L + #(Z.filter fun w => 0 ≤ w ∧ w < ys L) := Stage.grd0_cnt Z 0 L
    have h2 : #(Z.filter fun w => 0 ≤ w ∧ w < ys L) ≤ z :=
      card_le_card fun w hw => by simp only [mem_filter] at hw ⊢; exact ⟨hw.1, by omega⟩
    omega
  have split1 := cnt_split Z R
  set A := N + L + 1 - b with hA
  set f : ℕ → ℕ := fun i => #(Z.filter (· < q + A + i + yL)) with hf
  have hfm : Monotone f := fun i i' h =>
    card_le_card (monotone_filter_right _ fun w _ hw => by omega)
  obtain ⟨i, hfi, hik⟩ := Stage.exists_fix f hfm k (fun _ => card_filter_le _ _)
  set W := q + A + i with hW
  set M := W + yL with hM
  have hiM : #(Z.filter (· < M)) = i := hfi
  have split2 := cnt_split Z M
  set F := Z.filter (fun w => q + R ≤ w ∧ w < M) with hF
  have hFz : #F + z ≤ i := by
    have hdj : Disjoint F (Z.filter (· < R)) := disjoint_left.2 fun w h1 h2 => by
      simp only [hF, mem_filter] at h1 h2; omega
    have := card_union_of_disjoint hdj
    have hs : F ∪ Z.filter (· < R) ⊆ Z.filter (· < M) := union_subset
      (fun w hw => by simp only [hF, mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.2⟩)
      (fun w hw => by simp only [mem_filter] at hw ⊢; exact ⟨hw.1, by omega⟩)
    have := card_le_card hs
    omega
  obtain ⟨xs, hxS, hxd⟩ := Stage.list_pick (n := N) hd (by simp)
    (fun r => (Ico (q + R - ys (pp r)) W).filter (fun x => x + ys (pp r) ∉ Z)) (fun r => ys (pp r))
    (fun r hr => by
      have hp := ys_L _ (hpp r hr)
      have := Stage.card_list (q + R - ys (pp r)) W (ys (pp r)) Z F (fun x h1 h2 h3 => by
        simp only [hF, mem_filter]; exact ⟨h3, by omega, by omega⟩)
      have hg : ((List.range N).map (fun r => (pp r : ℤ) - b)).getD r 0 = (pp r : ℤ) - b := by
        simp [List.getD_eq_getElem?_getD, hr]
      rw [hg]
      have := ys_ge (pp r)
      omega)
  have hx : ∀ r < N, q + R ≤ xs r + ys (pp r) ∧ xs r < W ∧ xs r + ys (pp r) ∉ Z := fun r hr => by
    have h := hxS r hr
    simp only [mem_filter, mem_Ico] at h
    have := ys_L _ (hpp r hr)
    exact ⟨by omega, h.1.2, h.2⟩
  set b1 := nf Z M - yL with hb1
  have e1 := le_nf Z M
  have w1 := nf_win Z M
  have hb1Z : yL + b1 ∉ Z := by rw [show yL + b1 = nf Z M by omega]; exact nf_notMem Z _
  set c := nf Z (b1 + R) - b1 with hc
  have e2 := le_nf Z (b1 + R)
  have w2 := nf_win Z (b1 + R)
  have hcZ : b1 + c ∉ Z := by rw [show b1 + c = nf Z (b1 + R) by omega]; exact nf_notMem Z _
  set d := nf Z (b1 + 1 + c) - c with hdd
  have e3 := le_nf Z (b1 + 1 + c)
  have w3 := nf_win Z (b1 + 1 + c)
  have hdZ : c + d ∉ Z := by rw [show c + d = nf Z (b1 + 1 + c) by omega]; exact nf_notMem Z _
  have hg3 : #(Z.filter fun w => M ≤ w ∧ w < nf Z M) + #(Z.filter fun w => b1 + R ≤ w ∧ w < nf Z (b1 + R))
      + #(Z.filter fun w => b1 + 1 + c ≤ w ∧ w < nf Z (b1 + 1 + c)) ≤ #(Z.filter (M ≤ ·)) := by
    have d1 : Disjoint (Z.filter fun w => M ≤ w ∧ w < nf Z M)
        (Z.filter fun w => b1 + R ≤ w ∧ w < nf Z (b1 + R)) :=
      disjoint_left.2 fun w h1 h2 => by simp only [mem_filter] at h1 h2; omega
    have d2 : Disjoint ((Z.filter fun w => M ≤ w ∧ w < nf Z M) ∪
        (Z.filter fun w => b1 + R ≤ w ∧ w < nf Z (b1 + R)))
        (Z.filter fun w => b1 + 1 + c ≤ w ∧ w < nf Z (b1 + 1 + c)) :=
      disjoint_left.2 fun w h1 h2 => by simp only [mem_union, mem_filter] at h1 h2; omega
    have := card_union_of_disjoint d1
    have := card_union_of_disjoint d2
    have := card_le_card (show ((Z.filter fun w => M ≤ w ∧ w < nf Z M) ∪
        (Z.filter fun w => b1 + R ≤ w ∧ w < nf Z (b1 + R))) ∪
        (Z.filter fun w => b1 + 1 + c ≤ w ∧ w < nf Z (b1 + 1 + c)) ⊆ Z.filter (M ≤ ·) from
      fun w hw => by
        simp only [mem_union, mem_filter] at hw ⊢
        rcases hw with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩)
    omega
  have xs_lo : ∀ r < N, q + 1 ≤ xs r := fun r hr => by
    have := (hx r hr).1; have := ys_L _ (hpp r hr); omega
  refine ⟨ys, xs, b1, c, d,
    { pp_lt := hpp
      lc_lt := fun l hl => absurd hl (Nat.not_lt_zero _)
      dl_lt := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_inj := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_G := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_yp := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_lp := fun j hj => absurd hj (Nat.not_lt_zero _)
      yp_lt := fun i' hi' => by have := ys_L i' hi'; omega
      yp_inj := fun i' _ i'' _ e => ys_mono.injective e
      yp_G := fun i' hi' => by
        have := ys_L i' hi'
        exact not_mem_gP (by omega) (by omega) (by omega) (by omega) (ys_Z i')
      yp_lp := fun i' _ l hl => absurd hl (Nat.not_lt_zero _)
      yp_row := fun i' hi' r hr => by have := ys_L i' hi'; have := (hx r hr).1; omega
      xp_rng := fun r hr => ⟨xs_lo r hr, by have := (hx r hr).2.1; omega⟩
      xp_inj := fun r hr r' hr' e => by_contra fun hne => (hxd r hr r' hr' hne).1 e
      row_inj := fun r hr r' hr' e => by_contra fun hne => (hxd r hr r' hr' hne).2 e
      row_G := fun r hr => by
        have := (hx r hr); have := ys_L _ (hpp r hr)
        exact not_mem_gP (by omega) (by omega) (by omega) (by omega) (hx r hr).2.2
      row_lf := fun r _ l hl => absurd hl (Nat.not_lt_zero _)
      lp_lt := fun l hl => absurd hl (Nat.not_lt_zero _)
      lp_inj := fun l hl => absurd hl (Nat.not_lt_zero _)
      lf_inj := fun l hl => absurd hl (Nat.not_lt_zero _)
      lf_G := fun l hl => absurd hl (Nat.not_lt_zero _) },
    ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i' hi' => (ys_L i' hi').ne,
      fun l hl => absurd hl (Nat.not_lt_zero _)⟩,
    ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i' hi' => by have := ys_L i' hi'; omega,
      fun l hl => absurd hl (Nat.not_lt_zero _)⟩,
    by omega, by omega, by omega, by omega, by omega, ys_Z L, hb1Z, hcZ, hdZ⟩

end PF

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- Enumerations of the short tree of `(h, 0, 0, 0, 0, 1, t)`, the double parent last. -/
theorem enumF1 (u : V) {h t : ℕ} (htup : tupOf T u = ⟨h, 0, 0, 0, 0, 1, t⟩) (hh : 1 ≤ h) :
    ∃ eD eP eG eL : V → ℕ,
      Enum T u t h (h + 1) 0 (fun r => if r < h then r else h - 1) (fun _ => 0) eD eP eG eL := by
  have eh : #(hch T u) = h := congrArg Tup.h htup
  have es : s2 T u = 0 := congrArg Tup.s htup
  have eP : #(cents T u) = 0 := congrArg Tup.P htup
  have el : #(mixd T u) = 0 := congrArg Tup.l htup
  have et : tLv T u = t := congrArg Tup.t htup
  have eT : #(bareG T u) = h + 1 := by
    have := card_bareG T u; rw [htup] at this; simpa [Tup.T] using this
  have hsch : sch T u = ∅ := card_eq_zero.1 es
  have hpars : pars T u = hch T u := by rw [pars_eq, hsch, union_empty]
  have hcen : cents T u = ∅ := card_eq_zero.1 eP
  have hmix : mixd T u = ∅ := card_eq_zero.1 el
  have gbare : ∀ w ∈ gS T u, w ∈ bareG T u := fun w hw => by
    by_contra hb; have := bare_or_cent T hw hb; rw [hcen] at this; simp at this
  have bpar : ∀ w ∈ bareG T u, T.par w ∈ hch T u := fun w hw => by
    rcases bare_par T hw with h' | h'
    · exact h'
    · rw [hmix] at h'; simp at h'
  obtain ⟨w1, hw1, w2, hw2, hne, hpw⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show #(hch T u) < #(bareG T u) by omega) bpar
  set D0 := T.par w2 with hD0
  have hD0h : D0 ∈ hch T u := bpar w2 hw2
  have himg : ((bareG T u).erase w2).image T.par = hch T u := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
      exact bpar w (mem_of_mem_erase hw)
    · refine card_le_card fun c hc => ?_
      obtain ⟨hcu, h1, h2⟩ := (mem_hch T).1 hc
      obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 ((htGe_one T).1 h1)
      have hwb : w ∈ bareG T u := by
        simp only [bareG, mem_filter, mem_gS]
        refine ⟨⟨c, hcu, fun h3 => h2 (htGe_mono T h3), hw⟩, ?_⟩
        by_contra hne'
        exact h2 (htGe_of_ch T hw ((htGe_one T).2 hne'))
      by_cases hww : w = w2
      · refine mem_image.2 ⟨w1, mem_erase.2 ⟨hne, hw1⟩, ?_⟩
        rw [hpw, hD0, ← hww, ch_par T hw]
      · exact mem_image.2 ⟨w, mem_erase.2 ⟨hww, hwb⟩, ch_par T hw⟩
  have hinj : Set.InjOn T.par ((bareG T u).erase w2 : Finset V) := by
    rw [← card_image_iff, himg, card_erase_of_mem hw2, eT, eh]; rfl
  have hE := enumOf_enum ((hch T u).erase D0) fun _ => (0 : ℕ)
  have hEc : #((hch T u).erase D0) = h - 1 := by rw [card_erase_of_mem hD0h, eh]
  let ep : V → ℕ := fun v => if v = D0 then h - 1 else enumOf ((hch T u).erase D0) (fun _ => (0 : ℕ)) v
  have ep_lt : ∀ v ∈ hch T u, v ≠ D0 → ep v < h - 1 := fun v hv hvD => by
    simp only [ep, if_neg hvD]; exact hEc ▸ hE.lt v (mem_erase.2 ⟨hvD, hv⟩)
  have ep_D : ep D0 = h - 1 := if_pos rfl
  have epi : ∀ v ∈ hch T u, ∀ w ∈ hch T u, ep v = ep w → v = w := fun v hv w hw e => by
    by_cases hv0 : v = D0 <;> by_cases hw0 : w = D0
    · rw [hv0, hw0]
    · have := ep_lt w hw hw0; rw [hv0, ep_D] at e; omega
    · have := ep_lt v hv hv0; rw [hw0, ep_D] at e; omega
    · simp only [ep, if_neg hv0, if_neg hw0] at e
      exact hE.inj v (mem_erase.2 ⟨hv0, hv⟩) w (mem_erase.2 ⟨hw0, hw⟩) e
  have ep_lth : ∀ v ∈ hch T u, ep v < h := fun v hv => by
    by_cases hv0 : v = D0
    · rw [hv0, ep_D]; omega
    · have := ep_lt v hv hv0; omega
  refine ⟨enumOf (dLv T u) fun _ => (0 : ℕ), ep, fun w => if w = w2 then h else ep (T.par w),
    fun _ => 0, {
    hD := fun v hv => et ▸ (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
    hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
    hP := fun v hv => ep_lth v (hpars ▸ hv)
    hPi := fun v hv w hw e => epi v (hpars ▸ hv) w (hpars ▸ hw) e
    hG := fun w hw => by
      by_cases hw2' : w = w2
      · simp only [if_pos hw2', lt_irrefl, if_false]
        rw [hw2']; exact ⟨by omega, ep_D.symm⟩
      · have := ep_lth _ (bpar w (gbare w hw))
        rw [show (if w = w2 then h else ep (T.par w)) = ep (T.par w) from if_neg hw2']
        exact ⟨by omega, if_pos this⟩
    hGi := fun v hv w hw e => by
      by_cases hv2 : v = w2 <;> by_cases hw2' : w = w2
      · rw [hv2, hw2']
      · have := ep_lth _ (bpar w (gbare w hw)); simp only [if_pos hv2, if_neg hw2'] at e; omega
      · have := ep_lth _ (bpar v (gbare v hv)); simp only [if_neg hv2, if_pos hw2'] at e; omega
      · simp only [if_neg hv2, if_neg hw2'] at e
        exact hinj (mem_erase.2 ⟨hv2, gbare v hv⟩) (mem_erase.2 ⟨hw2', gbare w hw⟩)
          (epi _ (bpar v (gbare v hv)) _ (bpar w (gbare w hw)) e)
    hL := fun x hx => by
      obtain ⟨w, hw, hxw⟩ := mem_biUnion.1 hx
      have := (mem_filter.1 (gbare w hw)).2
      rw [this] at hxw; simp at hxw
    hLi := fun v hv => by
      obtain ⟨w, hw, hxw⟩ := mem_biUnion.1 hv
      have := (mem_filter.1 (gbare w hw)).2
      rw [this] at hxw; simp at hxw }⟩

/-- **One double parent** (`source/fifth/proof.tex` l.1143–1162) for `(h, 0, 0, 0, 0, 1, 0)`,
any `b` passing `[pp r − b]_{r ≤ h}` (double parent last). -/
theorem pathF_II (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {h b : ℕ}
    (htup : tupOf T u = ⟨h, 0, 0, 0, 0, 1, 0⟩) (hh : 1 ≤ h) (hb : b ≤ h + 1 + h)
    (hd : Scr.ListOK ((List.range (h + 1)).map
      (fun r => (((if r < h then r else h - 1 : ℕ)) : ℤ) - b))) {x : V}
    (hx : x ∈ memb T u) (hP : isP T x) :
    UProf T.par col (piece T u {x}) u (h + 1 + h + 3 - b) (h + 2) := by
  intro q Z _
  show ∃ pos, FitQ T.par col (piece T u {x}) u q Z (h + 1 + h + 3 - b + #Z) (h + 2 + #Z) pos
  obtain ⟨ys, xs, b1, c, d, hl, hne1, hne2, hyc, hcY, hb1, hbd, hdX, z1, z2, z3, z4⟩ :=
    PF.coreII (L := h) (N := h + 1) (pp := fun r => if r < h then r else h - 1)
      (fun r hr => by split_ifs <;> omega) hb hd q Z
  obtain ⟨eD, eP, eG, eL, he⟩ := enumF1 T u htup hh
  obtain ⟨p0, h0, hsec0, -⟩ := bridge T col hcol u hl eD eP eG eL he.hD he.hDi he.hP he.hPi he.hG
    he.hGi he.hL he.hLi
  obtain ⟨p1, h1, hcl2, hcls⟩ := path_fit T col hcol hx hP (q := b1 - 1)
    (X := q + (h + 1 + h + 3 - b + #Z) - (b1 - 1)) (Y := h + 2 + #Z) (Z := Z)
    (a := ys h) (c := b1) (b := c) (d := d) (by omega) (by omega) (by omega) hcY
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) z1 z2 z3 z4
  have hp0 : IsPiece T.par col (shortT T u) u := by
    have := piece_isPiece T col hcol u (empty_subset (memb T u)); rwa [piece_empty] at this
  have hpar : ∀ w ∈ T.desc x, T.par w ∈ insert u (T.desc x) := fun w hw => by
    by_cases hwx : w = x
    · rw [hwx, (memb_par T hx).1]; exact mem_insert_self _ _
    · exact mem_insert_of_mem ((RTree.desc_piece (T := T) col hcol x).par_mem w hw hwx)
  have hpc : piece T u {x} = shortT T u ∪ T.desc x := by
    rw [show ({x} : Finset V) = insert x ∅ from rfl, piece_insert, piece_empty]
  rw [hpc]
  refine fit_union h0 hp0 h1 (disj_short T hx) hpar (by omega) le_rfl (by omega) (by omega) le_rfl
    (fun z hz => by simp only [PF.gP, mem_insert]; exact Or.inr (Or.inr (Or.inr (Or.inr hz))))
    (fun z hz => hz) (fun v hv w hw hc => ?_) (fun v hv hvu w hw => ?_)
  · have hwu : w ≠ u := fun e => (RTree.not_mem_desc_ch ((mem_memb T).1 hx).1) (e ▸ hw)
    by_cases hcu : col w = col u
    · have hm := h1.mid w (mem_insert_of_mem hw) hcu hwu
      by_cases hvu : v = u
      · rw [hvu, h0.root]; omega
      · have := h0.mid v hv (hc.trans hcu) hvu; omega
    · rcases hcl2 w (mem_insert_of_mem hw) hcu with e | e <;> rw [e]
      · exact hsec0 _ hne1 v hv (fun e => hcu (hc.symm.trans e))
      · exact hsec0 _ hne2 v hv (fun e => hcu (hc.symm.trans e))
  · have hwu : w ≠ u := fun e => (RTree.not_mem_desc_ch ((mem_memb T).1 hx).1) (e ▸ hw)
    intro e
    apply h0.avoid v hv hvu
    rw [e]
    rcases hcls w (mem_insert_of_mem hw) hwu with e' | e' | e' | e' <;> rw [e'] <;>
      simp only [PF.gP, mem_insert, true_or, or_true]

end Tree

end SevenFifths
