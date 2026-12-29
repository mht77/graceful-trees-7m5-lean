import SFScTrail

/-!
# Case O with the bare grandchildren of mixed parents in the top group

`ordhyp_l`: the row data of `ordhyp_gen` with the sharper first-list vector `vecL`: the
`#bareG − #mixd` first bare rows get the average bound `I(T − l, h)`, the last `l` rows the top
group `h` (each mixed parent has a bare child, of group `h`). `lsav_uprof`: the terminal profile at
explicit widths.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- First-list vector: averages over `n` rows, then `l` rows at the cap, all minus `b`. -/
def vecL (n h l cap b : ℕ) : List ℤ :=
  (Scr.cutV n h cap true ++ List.replicate l (cap : ℤ)).map (· - (b : ℤ))

theorem vecL_len (n h l cap b : ℕ) : (vecL n h l cap b).length = n + l := by
  simp [vecL, Scr.cutV_len]

theorem vecL_getD {n h l cap b r : ℕ} (hr : r < n + l) :
    (vecL n h l cap b).getD r 0 =
      (if r < n then min (cap : ℤ) (((((r + 1) * h - 1) / n : ℕ) : ℤ)) else (cap : ℤ)) - b := by
  unfold vecL
  rw [getD_map_sub _ _ (by simp [Scr.cutV_len]; omega)]
  split_ifs with h1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [Scr.cutV_len]; exact h1),
      ← List.getD_eq_getElem?_getD, Scr.cutV_getD h1]
    simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [Scr.cutV_len]; omega),
      List.getElem?_replicate]
    simp only [Scr.cutV_len]
    rw [if_pos (by omega)]
    simp

/-- A sorted vector accepted by `okL`. -/
def okB (d : List ℤ) : Bool := decide (d.Pairwise (· ≤ ·)) && Scr.okL d

theorem okB_sound {d : List ℤ} (h : okB d = true) : Scr.ListOK d := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Scr.okL_sound h.1 h.2

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

theorem hch_sum_le (u : V) : ∑ c ∈ hch T u, #(T.ch c) + #(mixd T u) ≤ #(bareG T u) := by
  set A := (hch T u).biUnion T.ch
  set B := (mixd T u).biUnion fun c => (T.ch c).filter fun w => T.ch w = ∅
  have hA : #A = ∑ c ∈ hch T u, #(T.ch c) := card_biUnion_ch T _
  have hB : #(mixd T u) ≤ #B := card_le_biUnion T _ _
    (fun c hc => by
      obtain ⟨w, hw, h⟩ := ((mem_mixd T).1 hc).2
      exact ⟨w, mem_filter.2 ⟨hw, h⟩⟩)
    (fun _ _ => filter_subset _ _)
  have hAB : Disjoint A B := by
    refine disjoint_left.2 fun x hx1 hx2 => ?_
    simp only [A, B, mem_biUnion, mem_filter] at hx1 hx2
    obtain ⟨c, hc, hx⟩ := hx1
    obtain ⟨c', hc', hx', -⟩ := hx2
    have := (ch_par T hx).symm.trans (ch_par T hx'); subst this
    exact ((mem_hch T).1 hc).2.2 ((mem_sch T).1 ((mem_mixd T).1 hc').1).2.1
  have hsub : A ∪ B ⊆ bareG T u := by
    intro x hx
    simp only [A, B, mem_union, mem_biUnion, mem_filter] at hx
    simp only [bareG, mem_filter, mem_gS]
    rcases hx with ⟨c, hc, hx⟩ | ⟨c, hc, hx, h⟩
    · obtain ⟨hcu, h1, h2⟩ := (mem_hch T).1 hc
      refine ⟨⟨c, hcu, fun h3 => h2 (htGe_mono T h3), hx⟩, ?_⟩
      by_contra hne
      exact h2 (htGe_of_ch T hx ((htGe_one T).2 hne))
    · obtain ⟨hcu, -, h3⟩ := (mem_sch T).1 ((mem_mixd T).1 hc).1
      exact ⟨⟨c, hcu, h3, hx⟩, h⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hAB] at this
  omega

theorem bare_pre_n (u : V) {t n : ℕ} (ht : t ≤ #(hch T u))
    (hn : ∑ c ∈ hch T u, #(T.ch c) ≤ n) :
    #(hch T u) * #((bareG T u).filter (ogr T u · < t)) ≤ t * n := by
  have hset : (bareG T u).filter (ogr T u · < t) =
      ((hch T u).filter (oR1 T u · < t)).biUnion T.ch := by
    ext w
    simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hw, hg⟩
      unfold ogr at hg
      split_ifs at hg with hp
      · exact ⟨T.par w, ⟨hp, hg⟩, (gS_par T (bare_gS T hw)).2.1⟩
      · omega
    · rintro ⟨c, ⟨hc, hr⟩, hwc⟩
      refine ⟨ch_hch_bare T hc hwc, ?_⟩
      unfold ogr; rw [ch_par T hwc, if_pos hc]; exact hr
  rw [hset, card_biUnion_ch]
  have hd := downset_sum (hch T u) (oR1 T u) t (fun c => (#(T.ch c) : ℚ))
    (fun v hv w hw h1 h2 => by
      have := enumOf_le (κ := fun c => #(T.ch c)) hv hw (show oR1 T u v < oR1 T u w by omega)
      exact_mod_cast this)
  have hI : #((hch T u).filter (oR1 T u · < t)) = t :=
    (enumOf_enum (hch T u) fun c => #(T.ch c)).card_filter_lt ht
  rw [hI] at hd
  have hS' : (∑ c ∈ hch T u, (#(T.ch c) : ℚ)) ≤ (n : ℚ) := by exact_mod_cast hn
  have : (#(hch T u) : ℚ) * ∑ c ∈ (hch T u).filter (oR1 T u · < t), (#(T.ch c) : ℚ) ≤
      (t : ℚ) * n :=
    hd.trans (mul_le_mul_of_nonneg_left hS' (by positivity))
  exact_mod_cast this

/-- Bare row `r`: group at least `I(T − l, h)_r` among the first `T − l` rows, `h` after them. -/
theorem bare_rows_l (u : V) {r : ℕ} (hr : r < #(bareG T u)) :
    (r < #(bareG T u) - #(mixd T u) → ((r + 1) * #(hch T u) - 1) / (#(bareG T u) - #(mixd T u)) ≤
      ogr T u (finv (bareG T u) (oB T u) u r)) ∧
    (#(bareG T u) - #(mixd T u) ≤ r → #(hch T u) ≤ ogr T u (finv (bareG T u) (oB T u) u r)) := by
  set n := #(bareG T u) - #(mixd T u) with hn
  have hsum : ∑ c ∈ hch T u, #(T.ch c) ≤ n := by have := hch_sum_le T u; omega
  have hnb : n ≤ #(bareG T u) := by omega
  have mono : ∀ i i', i ≤ i' → i' < #(bareG T u) →
      ogr T u (finv (bareG T u) (oB T u) u i) ≤ ogr T u (finv (bareG T u) (oB T u) u i') :=
    fun _ _ h h' => rows_mono (S := bareG T u) (κ := ogr T u) u h h'
  have pre : ∀ t ≤ #(hch T u), #(hch T u) * #((range #(bareG T u)).filter
      (fun i => ogr T u (finv (bareG T u) (oB T u) u i) < t)) ≤ t * n := fun t ht => by
    unfold oB
    rw [card_rows (enumOf_enum (bareG T u) (ogr T u)) u (fun w => ogr T u w < t)]
    exact bare_pre_n T u ht hsum
  refine ⟨fun hrn => ?_, fun hrn => ?_⟩
  · refine Scr.group_index (n := n) (m := #(hch T u))
      (fun i => ogr T u (finv (bareG T u) (oB T u) u i))
      (fun i i' h h' => mono i i' h (by omega)) (fun t ht => ?_) hrn
    have hsub : (range n).filter (fun i => ogr T u (finv (bareG T u) (oB T u) u i) < t) ⊆
        (range #(bareG T u)).filter (fun i => ogr T u (finv (bareG T u) (oB T u) u i) < t) :=
      fun i hi => by simp only [mem_filter, mem_range] at hi ⊢; exact ⟨by omega, hi.2⟩
    exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans (pre t ht)
  · by_contra hlt
    push Not at hlt
    have hc : r + 1 ≤ #((range #(bareG T u)).filter
        (fun i => ogr T u (finv (bareG T u) (oB T u) u i) < #(hch T u))) := by
      have : range (r + 1) ⊆ (range #(bareG T u)).filter
          (fun i => ogr T u (finv (bareG T u) (oB T u) u i) < #(hch T u)) := fun i hi => by
        simp only [mem_range] at hi
        simp only [mem_filter, mem_range]
        exact ⟨by omega, (mono i r (by omega) hr).trans_lt hlt⟩
      simpa using card_le_card this
    have h1 := pre #(hch T u) le_rfl
    have hpos : 0 < #(hch T u) := by omega
    have h2 := Nat.le_of_mul_le_mul_left h1 hpos
    omega

/-- `ordhyp_gen` with the first-list vector `vecL`. -/
theorem ordhyp_l (u : V) {g b c : ℕ} (hgh : g ≤ #(hch T u)) (hgP : g + c + 1 ≤ #(cents T u))
    (hb : b ≤ #(hch T u) - g)
    (h1 : Scr.ListOK (vecL (#(bareG T u) - #(mixd T u)) #(hch T u) #(mixd T u) (#(hch T u) - g) b))
    (h2 : Scr.ListOK ((Scr.cutV #(fLv T u) #(cents T u) (#(cents T u) - 1 - g) true).map
      (· - (c : ℤ)))) :
    OrdHyp (#(hch T u) + s2 T u) #(hch T u) g b c #(bareG T u) #(cents T u) #(fLv T u)
      (opb T u g) (opc T u g) (olc T u g) where
  first := ⟨_, h1, by rw [vecL_len]; have := bare_ge T u; omega, fun r hr => by
    have hbg := bare_ge T u
    rw [vecL_getD (by omega)]
    have hI := bare_rows_l T u hr
    set w := finv (bareG T u) (oB T u) u r with hwdef
    have hw := (finv_spec (S := bareG T u) (e := oB T u) (enumOf_enum _ _) u hr)
    have hpb : opb T u g r = oP T u g (T.par w) := rfl
    have key : (ogr T u w < #(hch T u) - g → opb T u g r = ogr T u w) ∧
        (#(hch T u) - g ≤ ogr T u w → #(hch T u) - g ≤ opb T u g r) := by
      rw [hpb]
      unfold ogr
      by_cases hp : T.par w ∈ hch T u
      · rw [if_pos hp]
        refine ⟨fun h => oP_hch_lt T hp h, fun h => by rw [oP_hch_ge T hp h]; omega⟩
      · rw [if_neg hp]
        have hs : T.par w ∈ sch T u := by
          rcases mem_union.1 ((pars_eq T u) ▸ (gS_par T (bare_gS T hw.1)).1) with h | h
          · exact absurd h hp
          · exact h
        rw [oP_sch T hs]
        exact ⟨fun h => by omega, fun _ => by omega⟩
    split_ifs with hrn
    · have := hI.1 hrn
      push_cast [Nat.cast_min]
      omega
    · have := hI.2 (by omega)
      push_cast [Nat.cast_min]
      omega⟩
  last := ⟨_, h2, by simp [Scr.cutV_len], fun l hl => by
    rw [getD_map_sub _ _ (by rw [Scr.cutV_len]; exact hl), Scr.cutV_getD hl]
    simp only [↓reduceIte]
    have hI := leaf_rows T u g hl
    push_cast [Nat.cast_min]
    omega⟩
  hpb r hr := by
    have hw := (finv_spec (S := bareG T u) (e := oB T u) (enumOf_enum _ _) u hr)
    exact oP_lt T g (gS_par T (bare_gS T hw.1)).1
  hpc j hj := by
    have hw := (finv_spec (S := cents T u) (e := oC T u g) (enumOf_enum _ _) u hj)
    have hs := par_cent T hw.1
    have := oR2_lt T hs
    show _ ≤ oP T u g _ ∧ oP T u g _ + g + 1 ≤ _
    rw [oP_sch T hs]
    omega
  hmono j hj := by
    have := rows_mono (S := cents T u) (κ := fun w => toLex (oP T u g (T.par w), #(T.ch w))) u
      (Nat.le_succ j) hj
    rcases Prod.Lex.toLex_le_toLex.1 this with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  hlc l hl := by
    have hx := (finv_spec (S := fLv T u) (e := oL T u g) (enumOf_enum _ _) u hl)
    exact oC_lt T g (fLv_cent T hx.1)
  hbh := hb
  hgP := hgP

/-- **Case O with `vecL`** at the tree: terminal profile at widths
`(h + s + T + P − b, t + h + s + D + P − 1 − (g + c))`. -/
theorem lsav_uprof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {g b c : ℕ}
    (hgh : g ≤ (tupOf T u).h) (hgP : g + c + 1 ≤ (tupOf T u).P) (hb : b ≤ (tupOf T u).h - g)
    (h1 : Scr.ListOK (vecL ((tupOf T u).h + (tupOf T u).ρ) (tupOf T u).h (tupOf T u).l
      ((tupOf T u).h - g) b))
    (h2 : Scr.ListOK ((Scr.cutV ((tupOf T u).P + (tupOf T u).e) (tupOf T u).P
      ((tupOf T u).P - 1 - g) true).map (· - (c : ℤ)))) :
    UProf T.par col (shortT T u) u
      ((tupOf T u).h + (tupOf T u).s + ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ +
        (tupOf T u).P) - b)
      ((tupOf T u).t + ((tupOf T u).h + (tupOf T u).s + ((tupOf T u).P + (tupOf T u).e) +
        (tupOf T u).P - 1 - (g + c))) := by
  have eT : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = #(bareG T u) := (card_bareG T u).symm
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have eP : (tupOf T u).P = #(cents T u) := rfl
  have el : (tupOf T u).l = #(mixd T u) := rfl
  have es : (tupOf T u).s = s2 T u := rfl
  have et : (tupOf T u).t = tLv T u := rfl
  have hn : (tupOf T u).h + (tupOf T u).ρ = #(bareG T u) - #(mixd T u) := by omega
  rw [hn, el, eh] at h1
  rw [eD, eP] at h2
  have hO := ordhyp_l T u (g := g) (b := b) (c := c) (by omega) (by omega) (by omega) h1 h2
  obtain ⟨-, hU⟩ := lemma1_ord T col hcol u hO (enum_gen T u g)
  have eA : (tupOf T u).h + (tupOf T u).s + ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ +
      (tupOf T u).P) - b = #(hch T u) + s2 T u + (#(bareG T u) + #(cents T u)) - b := by omega
  have eB : (tupOf T u).t + ((tupOf T u).h + (tupOf T u).s + ((tupOf T u).P + (tupOf T u).e) +
      (tupOf T u).P - 1 - (g + c)) =
      tLv T u + (#(hch T u) + s2 T u + #(fLv T u) + #(cents T u) - 1 - (g + c)) := by omega
  rw [eA, eB]
  exact hU

end Tree

end SevenFifths
