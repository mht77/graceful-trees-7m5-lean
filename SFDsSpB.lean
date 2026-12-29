import SFDsSpA

/-!
# Special rows with a mixed parent or two centres under one parent

`[S]` row 3 (`ℓ = 1`), rows 6/7 (tuple `(1, 2, 3, 1, 0, 0)`), rows 8/9 (tuple `(2, 2, 4, 0, 0, 0)`)
of `source-18b/shiftswork/s2.tex`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

theorem ds_hlk_uni (u : V) {κ : V → ℕ} {H L m : ℕ} {rs rc lk : ℕ → ℕ} (hH : #(hch T u) = H)
    (hP' : ∀ v ∈ pars T u, ePk T u κ v < L)
    (hrc : ∀ c ∈ pars T u, #(T.ch c) ≤ rc (ePk T u κ c))
    (tab : ∀ p < L, H ≤ p → ∀ i < rc p, m ≤ lk (rs p + i))
    (hm : ∀ w ∈ cents T u, #(T.ch w) ≤ m) :
    ∀ w ∈ gS T u, #(T.ch w) ≤ lk (eGs T (ePk T u κ) rs w) := by
  refine hlk_of T fun w hw => ?_
  obtain ⟨hp, hwc, -⟩ := gS_par T (cent_gS T hw)
  have hs := par_cent T hw
  have e1 := ePk_sch T (κ := κ) hs
  exact (hm w hw).trans (tab _ (hP' _ hp) (by omega) _ ((rkS_lt T hwc).trans_le (hrc _ hp)))

/-- `[S]` row 3 (`ℓ = 1`): the mixed parent first, its bare child before its centre. -/
theorem sp3_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 2) (hs : (tupOf T u).s = 2) (hP : (tupOf T u).P = 2)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 1) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (5 + 4 - 1 + 1) ((tupOf T u).t + (4 + 2 + 2 - 1 - 1) + 1) ∧
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * ((1 + 1 : ℕ) : ℤ) := by
  set κ : V → ℕ := fun c => if c ∈ mixd T u then 0 else 1 with hκ
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have es : (tupOf T u).s = #(sch T u) := rfl
  have es2 : s2 T u = #(sch T u) := rfl
  have em : (tupOf T u).l = #(mixd T u) := rfl
  have eP : (tupOf T u).P = #(cents T u) := rfl
  have hsb := sum_bare T u
  have hsc := sum_cent T u
  have hsl := sum_leaf T u
  obtain ⟨m, hm⟩ := card_pos.1 (show 0 < #(mixd T u) by omega)
  have hmS : m ∈ sch T u := ((mem_mixd T).1 hm).1
  have mone : ∀ c ∈ mixd T u, c = m := fun c hc => card_le_one.1 (by omega) c hc m hm
  have g1 : ∀ x ∈ hch T u, 1 ≤ #(T.ch x) := fun x hx => (hch_ch T hx).1
  have shch : #(hch T u) ≤ ∑ c ∈ hch T u, #(T.ch c) := by
    rw [card_eq_sum_ones]; exact sum_le_sum g1
  have sm : #(bch T m) ≤ ∑ c ∈ sch T u, #(bch T c) :=
    single_le_sum (f := fun c => #(bch T c)) (fun _ _ => Nat.zero_le _) hmS
  have bm := mixd_bch T hm
  have fh : ∀ c ∈ hch T u, #(T.ch c) ≤ 1 := fun c hc => by
    have := excess1 (S := hch T u) (g := fun c => #(T.ch c)) g1 hc
    beta_reduce at this; omega
  have fcc : ∀ c ∈ sch T u, #(cch T c) ≤ 1 := fun c hc => by
    have := excess1 (S := sch T u) (g := fun c => #(cch T c)) (fun x hx => sch_cch T hx) hc
    beta_reduce at this; omega
  have fb : ∀ c ∈ sch T u, #(bch T c) ≤ 1 := fun c hc => by
    by_cases hcm : c ∈ mixd T u
    · rw [mone c hcm]; omega
    · rw [sch_bch T hc hcm]; omega
  have fw : ∀ w ∈ cents T u, #(T.ch w) ≤ 1 := fun w hw => by
    have := excess1 (S := cents T u) (g := fun w => #(T.ch w)) (fun x hx => cent_ch T hx) hw
    beta_reduce at this; omega
  have idx : ∀ c ∈ sch T u, enumOf (sch T u) κ c = if c ∈ mixd T u then 0 else 1 := fun c hc => by
    have hlt := (enumOf_enum (sch T u) κ).lt c hc
    split_ifs with hcm
    · by_contra hne
      obtain ⟨c', hc', e'⟩ := (enumOf_enum (sch T u) κ).surj (show 0 < #(sch T u) by omega)
      have hcc : c' ≠ c := fun h => by rw [h] at e'; omega
      have hc'm : c' ∉ mixd T u := fun h => hcc (by rw [mone c' h, mone c hcm])
      have := enumOf_lt (κ := κ) hc hc' (by simp only [hκ, if_pos hcm, if_neg hc'm]; omega)
      omega
    · have := enumOf_lt (κ := κ) hmS hc (by simp only [hκ, if_pos hm, if_neg hcm]; omega)
      omega
  have hP' : ∀ v ∈ pars T u, ePk T u κ v < 4 := fun v hv => by
    have := ePk_lt T u κ v hv; omega
  have hrc : ∀ c ∈ pars T u, #(T.ch c) ≤ Sp3.rc (ePk T u κ c) := hrc_of T
    (fun c hc => by
      rw [ePk_hch T hc]; have := oR1_lt T hc; have := fh c hc
      have hb : oR1 T u c < 2 := by omega
      interval_cases h : oR1 T u c
      · show _ ≤ 1; omega
      · show _ ≤ 1; omega)
    (fun c hc => by
      rw [ePk_sch T hc, idx c hc, ← eh, hh]
      have := ch_split T c; have := fcc c hc; have := fb c hc
      split_ifs with hcm
      · show _ ≤ 2; omega
      · have := sch_bch T hc hcm; show _ ≤ 1; omega)
  refine sp_of_core T col hcol u Sp3.core (enum_shape T u hP' (ePk_inj T u κ) hrc
    (hlk_of T fun w hw => ?_) Sp3.tP Sp3.tL) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num)
  obtain ⟨hp, hwc, -⟩ := gS_par T (cent_gS T hw)
  have hs' := par_cent T hw
  have hr := (rkS_lt T hwc).trans_le (hrc _ hp)
  have := fw w hw
  show #(T.ch w) ≤ Sp3.lk (Sp3.rs (ePk T u κ (T.par w)) + rkS T w)
  rw [ePk_sch T hs', idx _ hs', ← eh, hh] at hr
  rw [ePk_sch T hs', idx _ hs', ← eh, hh]
  by_cases hcm : T.par w ∈ mixd T u
  · rw [if_pos hcm] at hr ⊢
    obtain ⟨b, hb⟩ := card_pos.1 (lt_of_lt_of_le zero_lt_one (mixd_bch T hcm))
    have hbc := (mem_filter.1 hb).1
    have hbp : T.par b = T.par w := ch_par T hbc
    have := rkS_lt_rkS T hbp (by rw [hbp]; exact hbc) hwc
      (by rw [(mem_filter.1 hb).2, card_empty]; exact cent_ch T hw)
    have hr2 : rkS T w < 2 := hr
    have e1 : rkS T w = 1 := by omega
    rw [e1]; show _ ≤ 1; omega
  · rw [if_neg hcm] at hr ⊢
    have hr1 : rkS T w < 1 := hr
    have e1 : rkS T w = 0 := by omega
    rw [e1]; show _ ≤ 1; omega

/-- Facts for the tuple `(1, 2, 3, 1, 0, 0)`: the parent with two centres comes first. -/
theorem ds_t67 (u : V)
    (hh : (tupOf T u).h = 1) (hs : (tupOf T u).s = 2) (hP : (tupOf T u).P = 3)
    (he : (tupOf T u).e = 1) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    (∀ c ∈ sch T u, #(T.ch c) ≤ 2 ∧
      enumOf (sch T u) (fun c => if 2 ≤ #(T.ch c) then 0 else 1) c =
        if 2 ≤ #(T.ch c) then 0 else 1) ∧
    (∀ c ∈ sch T u, ∀ w ∈ T.ch c, w ∈ cents T u) := by
  set κ : V → ℕ := fun c => if 2 ≤ #(T.ch c) then 0 else 1 with hκ
  have es : (tupOf T u).s = #(sch T u) := rfl
  have hsc := sum_cent T u
  have nb := ds_nomix T u hl
  have chc : ∀ c ∈ sch T u, #(T.ch c) = #(cch T c) := fun c hc => by
    have := ch_split T c; have := nb c hc; omega
  have g1 : ∀ x ∈ sch T u, 1 ≤ #(cch T x) := fun x hx => sch_cch T hx
  refine ⟨fun c hc => ⟨?_, ?_⟩, fun c hc w hw => ?_⟩
  · have := excess1 (S := sch T u) (g := fun c => #(cch T c)) g1 hc
    beta_reduce at this; have := chc c hc; omega
  · have hlt := (enumOf_enum (sch T u) κ).lt c hc
    split_ifs with h2
    · by_contra hne
      obtain ⟨c', hc', e'⟩ := (enumOf_enum (sch T u) κ).surj (show 0 < #(sch T u) by omega)
      have hcc : c' ≠ c := fun h => by rw [h] at e'; omega
      have := excess2 (S := sch T u) (g := fun c => #(cch T c)) g1 hc hc' hcc.symm
      beta_reduce at this
      have := chc c hc; have := chc c' hc'
      have := enumOf_lt (κ := κ) hc hc' (by simp only [hκ, if_pos h2, if_neg (show ¬ 2 ≤ #(T.ch c') by omega)]; omega)
      omega
    · have hex : ∃ d ∈ sch T u, 2 ≤ #(T.ch d) := by
        by_contra hno
        push Not at hno
        have : ∑ c ∈ sch T u, #(cch T c) ≤ ∑ c ∈ sch T u, 1 :=
          sum_le_sum fun c hc => by have := hno c hc; have := chc c hc; omega
        simp at this; omega
      obtain ⟨d, hd, hd2⟩ := hex
      have := enumOf_lt (κ := κ) hd hc (by simp only [hκ, if_pos hd2, if_neg h2]; omega)
      omega
  · have := nb c hc
    have hne : T.ch w ≠ ∅ := fun h0 =>
      (card_pos.2 ⟨w, mem_filter.2 ⟨hw, h0⟩⟩).ne' this
    exact mem_filter.2 ⟨(mem_gS T).2 ⟨c, ((mem_sch T).1 hc).1, ((mem_sch T).1 hc).2.2, hw⟩, hne⟩

/-- `[S]` rows 6/7 (`0 12 1` and `0 11 2`). -/
theorem sp67_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 1) (hs : (tupOf T u).s = 2) (hP : (tupOf T u).P = 3)
    (he : (tupOf T u).e = 1) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (4 + 3 - 1 + 1) ((tupOf T u).t + (3 + 4 + 3 - 1 - 1) + 1) ∧
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * ((1 + 1 : ℕ) : ℤ) := by
  set κ : V → ℕ := fun c => if 2 ≤ #(T.ch c) then 0 else 1 with hκ
  obtain ⟨f2, fc⟩ := ds_t67 T u hh hs hP he hl hρ
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have eP : (tupOf T u).P = #(cents T u) := rfl
  have hsl := sum_leaf T u
  have gl : ∀ x ∈ cents T u, 1 ≤ #(T.ch x) := fun x hx => cent_ch T hx
  have w2 : ∀ w ∈ cents T u, #(T.ch w) ≤ 2 := fun w hw => by
    have := excess1 (S := cents T u) (g := fun w => #(T.ch w)) gl hw
    beta_reduce at this; omega
  have hP' : ∀ v ∈ pars T u, ePk T u κ v < 3 := fun v hv => by
    have := ePk_lt T u κ v hv; have : (tupOf T u).s = s2 T u := rfl; omega
  have fh : ∀ c ∈ hch T u, ePk T u κ c = 0 ∧ #(T.ch c) ≤ 1 := fun c hc => by
    rw [ePk_hch T hc]; have := oR1_lt T hc
    exact ⟨by omega, ds_hch1 T u hl hρ c hc⟩
  have fs : ∀ c ∈ sch T u, ePk T u κ c = 1 + (if 2 ≤ #(T.ch c) then 0 else 1) := fun c hc => by
    rw [ePk_sch T hc, (f2 c hc).2, ← eh, hh]
  have hrc6 : ∀ rc : ℕ → ℕ, rc 0 = 1 → rc 1 = 2 → rc 2 = 1 →
      ∀ c ∈ pars T u, #(T.ch c) ≤ rc (ePk T u κ c) := fun rc r0 r1 r2 => hrc_of T
    (fun c hc => by rw [(fh c hc).1, r0]; exact (fh c hc).2)
    (fun c hc => by
      rw [fs c hc]; have := (f2 c hc).1
      split_ifs with h
      · rw [r1]; exact this
      · rw [r2]; omega)
  -- a centre under the parent with two centres, and its sibling
  have sib : ∀ w ∈ cents T u, 2 ≤ #(T.ch (T.par w)) → ∀ i < 2, ∃ w' ∈ cents T u,
      T.par w' = T.par w ∧ rkS T w' = i := fun w hw h2 i hi => by
    have hs' := par_cent T hw
    obtain ⟨w', hw', e'⟩ := (enumOf_enum (T.ch (T.par w)) fun v => #(T.ch v)).surj
      (show i < #(T.ch (T.par w)) by omega)
    have hp' : T.par w' = T.par w := ch_par T hw'
    refine ⟨w', fc _ hs' w' hw', hp', ?_⟩
    unfold rkS; rw [hp']; exact e'
  have rk_lt : ∀ w ∈ cents T u, rkS T w < #(T.ch (T.par w)) := fun w hw =>
    rkS_lt T (gS_par T (cent_gS T hw)).2.1
  by_cases hcase : ∀ w ∈ cents T u, #(T.ch (T.par w)) = 1 → #(T.ch w) ≤ 1
  · refine sp_of_core T col hcol u Sp6.core (enum_shape T u hP' (ePk_inj T u κ)
      (hrc6 Sp6.rc rfl rfl rfl) (hlk_of T fun w hw => ?_) Sp6.tP Sp6.tL)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    have hs' := par_cent T hw
    show #(T.ch w) ≤ Sp6.lk (Sp6.rs (ePk T u κ (T.par w)) + rkS T w)
    have := rk_lt w hw; have := (f2 _ hs').1
    rw [fs _ hs']
    split_ifs with h2
    · have : rkS T w < 2 := by omega
      interval_cases h : rkS T w
      · obtain ⟨w', hw', hp', e'⟩ := sib w hw h2 1 (by norm_num)
        have hle := enumOf_le (S := T.ch (T.par w)) (κ := fun v => #(T.ch v))
          (gS_par T (cent_gS T hw)).2.1 (hp' ▸ (gS_par T (cent_gS T hw')).2.1)
          (by unfold rkS at h e'; rw [hp'] at e'; omega)
        beta_reduce at hle
        have hne : w ≠ w' := fun h' => by rw [← h'] at e'; omega
        have := excess2 (S := cents T u) (g := fun w => #(T.ch w)) gl hw hw' hne
        beta_reduce at this
        show _ ≤ 1; omega
      · show _ ≤ 2; exact w2 w hw
    · have h1 : #(T.ch (T.par w)) = 1 := by have := card_pos.2 ⟨w, (gS_par T (cent_gS T hw)).2.1⟩; omega
      have : rkS T w = 0 := by omega
      rw [this]; show _ ≤ 1; exact hcase w hw h1
  · push Not at hcase
    obtain ⟨w0, hw0, h01, h02⟩ := hcase
    refine sp_of_core T col hcol u Sp7.core (enum_shape T u hP' (ePk_inj T u κ)
      (hrc6 Sp7.rc rfl rfl rfl) (hlk_of T fun w hw => ?_) Sp7.tP Sp7.tL)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    have hs' := par_cent T hw
    show #(T.ch w) ≤ Sp7.lk (Sp7.rs (ePk T u κ (T.par w)) + rkS T w)
    have := rk_lt w hw; have := (f2 _ hs').1
    rw [fs _ hs']
    split_ifs with h2
    · have hne : w ≠ w0 := fun h' => by rw [h'] at h2; omega
      have := excess2 (S := cents T u) (g := fun w => #(T.ch w)) gl hw hw0 hne
      beta_reduce at this
      have : rkS T w < 2 := by omega
      interval_cases h : rkS T w
      · show _ ≤ 1; omega
      · show _ ≤ 1; omega
    · have h1 : #(T.ch (T.par w)) = 1 := by have := card_pos.2 ⟨w, (gS_par T (cent_gS T hw)).2.1⟩; omega
      have : rkS T w = 0 := by omega
      rw [this]; show _ ≤ 2; exact w2 w hw

/-- `[S]` rows 8/9 (`0 0 1 111` and `0 0 11 11`): height-two parents by centre count. -/
theorem sp89_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 2) (hs : (tupOf T u).s = 2) (hP : (tupOf T u).P = 4)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (6 + 4 - 1 + 1) ((tupOf T u).t + (4 + 4 + 4 - 1 - 2) + 1) ∧
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * ((1 + 2 : ℕ) : ℤ) := by
  set κ : V → ℕ := fun c => #(T.ch c) with hκ
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have es : (tupOf T u).s = #(sch T u) := rfl
  have eP : (tupOf T u).P = #(cents T u) := rfl
  have hsc := sum_cent T u
  have hsl := sum_leaf T u
  have nb := ds_nomix T u hl
  have chc : ∀ c ∈ sch T u, #(T.ch c) = #(cch T c) := fun c hc => by
    have := ch_split T c; have := nb c hc; omega
  have g1 : ∀ x ∈ sch T u, 1 ≤ #(cch T x) := fun x hx => sch_cch T hx
  have w1 : ∀ w ∈ cents T u, #(T.ch w) ≤ 1 := fun w hw => by
    have := excess1 (S := cents T u) (g := fun w => #(T.ch w)) (fun x hx => cent_ch T hx) hw
    beta_reduce at this; omega
  have hP' : ∀ v ∈ pars T u, ePk T u κ v < 4 := fun v hv => by
    have := ePk_lt T u κ v hv; have : (tupOf T u).s = s2 T u := rfl; omega
  have fh : ∀ c ∈ hch T u, ePk T u κ c < 2 ∧ #(T.ch c) ≤ 1 := fun c hc => by
    rw [ePk_hch T hc]; have := oR1_lt T hc
    exact ⟨by omega, ds_hch1 T u hl hρ c hc⟩
  have fs : ∀ c ∈ sch T u, ePk T u κ c = 2 + enumOf (sch T u) κ c ∧
      enumOf (sch T u) κ c < 2 := fun c hc => by
    rw [ePk_sch T hc, ← eh, hh]; exact ⟨rfl, by have := (enumOf_enum (sch T u) κ).lt c hc; omega⟩
  have up : ∀ c ∈ sch T u, #(T.ch c) ≤ 3 := fun c hc => by
    have := excess1 (S := sch T u) (g := fun c => #(cch T c)) g1 hc
    beta_reduce at this; have := chc c hc; omega
  have hrcB : ∀ rc : ℕ → ℕ, rc 0 = 1 → rc 1 = 1 → (∀ c ∈ sch T u, #(T.ch c) ≤ rc (ePk T u κ c)) →
      ∀ c ∈ pars T u, #(T.ch c) ≤ rc (ePk T u κ c) := fun rc r0 r1 h => hrc_of T
    (fun c hc => by
      have := fh c hc
      have : ePk T u κ c = 0 ∨ ePk T u κ c = 1 := by omega
      rcases this with e | e <;> rw [e] <;> simp only [r0, r1] <;> exact (fh c hc).2) h
  by_cases hcase : ∃ c1 ∈ sch T u, #(T.ch c1) = 1
  · obtain ⟨c1, hc1, h1⟩ := hcase
    have hrc := hrcB Sp8.rc rfl rfl fun c hc => by
      obtain ⟨e1, e2⟩ := fs c hc
      rw [e1]
      interval_cases h : enumOf (sch T u) κ c
      · show _ ≤ 1
        by_cases hcc : c = c1
        · rw [hcc, h1]
        · have hlt : enumOf (sch T u) κ c < enumOf (sch T u) κ c1 := by
            have hi := (enumOf_enum (sch T u) κ).inj c hc c1 hc1
            have := (fs c1 hc1).2
            by_contra hn; exact hcc (hi (by omega))
          have := enumOf_le hc hc1 hlt
          simp only [hκ] at this; omega
      · show _ ≤ 3; exact up c hc
    exact sp_of_core T col hcol u Sp8.core (enum_shape T u hP' (ePk_inj T u κ) hrc
      (ds_hlk_uni T u (H := 2) (m := 1) (by omega) hP' hrc (by decide) w1) Sp8.tP Sp8.tL)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  · push Not at hcase
    have hrc := hrcB Sp9.rc rfl rfl fun c hc => by
      obtain ⟨e1, e2⟩ := fs c hc
      obtain ⟨c', hc', e'⟩ := (enumOf_enum (sch T u) κ).surj
        (show 1 - enumOf (sch T u) κ c < #(sch T u) by omega)
      have hcc : c' ≠ c := fun h => by rw [h] at e'; omega
      have := excess2 (S := sch T u) (g := fun c => #(cch T c)) g1 hc hc' hcc.symm
      beta_reduce at this
      have := chc c hc; have := chc c' hc'
      have := hcase c' hc'; have := g1 c' hc'
      rw [e1]
      interval_cases h : enumOf (sch T u) κ c
      · show _ ≤ 2; omega
      · show _ ≤ 2; omega
    exact sp_of_core T col hcol u Sp9.core (enum_shape T u hP' (ePk_inj T u κ) hrc
      (ds_hlk_uni T u (H := 2) (m := 1) (by omega) hP' hrc (by decide) w1) Sp9.tP Sp9.tL)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)

end Tree

end SevenFifths
