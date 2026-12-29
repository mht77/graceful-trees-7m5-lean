import SFDsRows
import SFDsShp

/-!
# Special rows with one centre per height-two parent and `ℓ = 0`

`[S]` rows 2, 4, 5 and `[T]` rows 1–4 (`source-18b/shiftswork/s2.tex`, `s34.tex`): enumerations
of the short tree by `enum_shape`, then `sp_of_core`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

theorem exists_above {α : Type*} [DecidableEq α] {S : Finset α} {e : α → ℕ} (h : IsEnum S e) {c : α}
    (hc : c ∈ S) (hlt : e c + 1 < #S) : ∃ c' ∈ S, c' ≠ c ∧ e c < e c' := by
  obtain ⟨c', hc', e'⟩ := h.surj (show #S - 1 < #S by omega)
  exact ⟨c', hc', fun h' => by rw [h'] at e'; omega, by omega⟩

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

theorem ds_nomix (u : V) (hl : (tupOf T u).l = 0) : ∀ c ∈ sch T u, #(bch T c) = 0 := by
  have h0 : mixd T u = ∅ := card_eq_zero.1 hl
  exact fun c hc => sch_bch T hc (by simp [h0])

/-- Height-two parents have one centre and centres at most `1 + e` leaves. -/
theorem ds_one (u : V) (hl : (tupOf T u).l = 0) (hP : (tupOf T u).P = (tupOf T u).s) :
    (∀ c ∈ sch T u, #(T.ch c) ≤ 1) ∧
      ∀ w ∈ cents T u, #(T.ch w) ≤ 1 + (tupOf T u).e := by
  refine ⟨fun c hc => ?_, fun w hw => ?_⟩
  · have := excess1 (S := sch T u) (g := fun c => #(cch T c)) (fun x hx => sch_cch T hx) hc
    beta_reduce at this
    have := sum_cent T u; have es : (tupOf T u).s = #(sch T u) := rfl
    have := ch_split T c; have := ds_nomix T u hl c hc
    omega
  · have := excess1 (S := cents T u) (g := fun w => #(T.ch w)) (fun x hx => cent_ch T hx) hw
    beta_reduce at this
    have := sum_leaf T u; have eP : (tupOf T u).P = #(cents T u) := rfl
    omega

/-- Height-one parents have one child when `ℓ = ρ = 0`. -/
theorem ds_hch1 (u : V) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    ∀ c ∈ hch T u, #(T.ch c) ≤ 1 := by
  intro c hc
  have := excess1 (S := hch T u) (g := fun c => #(T.ch c)) (fun x hx => (hch_ch T hx).1) hc
  beta_reduce at this
  have := sum_bare T u
  have := sum_eq_zero (ds_nomix T u hl)
  have eh : (tupOf T u).h = #(hch T u) := rfl
  omega

/-- **Enumeration, one centre per height-two parent, `ℓ = 0`**: given the bound on height-one
parents and a bound `m` on the leaves of the centres under the parents of index `≥ H`. -/
theorem ds_enum1 (u : V) (κ : V → ℕ) (hl : (tupOf T u).l = 0)
    (hP : (tupOf T u).P = (tupOf T u).s) {L N D H : ℕ} {pp lc rs rc ls lk : ℕ → ℕ}
    (hL : (tupOf T u).h + (tupOf T u).s = L) (hH : (tupOf T u).h = H)
    (tP : ∀ p < L, ∀ i < rc p, rs p + i < N ∧ pp (rs p + i) = p)
    (tL : ∀ r < N, ∀ j < lk r, ls r + j < D ∧ lc (ls r + j) = r)
    (t1 : ∀ p < L, 1 ≤ rc p)
    (fh : ∀ c ∈ hch T u, #(T.ch c) ≤ rc (oR1 T u c))
    (fc : ∀ w ∈ cents T u, #(T.ch w) ≤ lk (rs (H + enumOf (sch T u) κ (T.par w)))) :
    Enum T u (tLv T u) L N D pp lc (oD T u) (ePk T u κ) (eGs T (ePk T u κ) rs)
      (eLs T (ePk T u κ) rs ls) := by
  obtain ⟨f2, -⟩ := ds_one T u hl hP
  have hP' : ∀ v ∈ pars T u, ePk T u κ v < L := fun v hv => by
    have := ePk_lt T u κ v hv
    have e1 : (tupOf T u).h = #(hch T u) := rfl
    have e2 : (tupOf T u).s = s2 T u := rfl
    omega
  have hrc : ∀ c ∈ pars T u, #(T.ch c) ≤ rc (ePk T u κ c) := hrc_of T
    (fun c hc => by rw [ePk_hch T hc]; exact fh c hc)
    (fun c hc => (f2 c hc).trans (t1 _ (hP' c (sch_pars T hc))))
  refine enum_shape T u hP' (ePk_inj T u κ) hrc (hlk_of T fun w hw => ?_) tP tL
  obtain ⟨hp, hwc, -⟩ := gS_par T (cent_gS T hw)
  have hs := par_cent T hw
  have hr := (rkS_lt T hwc).trans_le (f2 _ hs)
  have e0 : rkS T w = 0 := by omega
  have e1 := ePk_sch T (κ := κ) hs
  have e2 : #(hch T u) = H := hH
  show #(T.ch w) ≤ lk (rs (ePk T u κ (T.par w)) + rkS T w)
  rw [e0, e1, e2, Nat.add_zero]
  exact fc w hw

/-- Height-two parents sorted by the leaves of their centres (`e = 1`). -/
theorem ds_sorted (u : V) (hl : (tupOf T u).l = 0) (hP : (tupOf T u).P = (tupOf T u).s)
    (he : (tupOf T u).e = 1) {w : V} (hw : w ∈ cents T u)
    (htop : enumOf (sch T u) (fun c => ∑ x ∈ T.ch c, #(T.ch x)) (T.par w) + 1 < s2 T u) :
    #(T.ch w) ≤ 1 := by
  set κ := fun c => ∑ x ∈ T.ch c, #(T.ch x) with hκ
  obtain ⟨f2, f3⟩ := ds_one T u hl hP
  have hs := par_cent T hw
  obtain ⟨c', hc', hne, hlt⟩ := exists_above (enumOf_enum (sch T u) κ) hs htop
  have hle := enumOf_le hs hc' hlt
  have one : ∀ c ∈ sch T u, ∀ x ∈ T.ch c, κ c = #(T.ch x) := fun c hc x hx => by
    have h1 : #(T.ch c) = 1 := le_antisymm (f2 c hc) (card_pos.2 ⟨x, hx⟩)
    obtain ⟨y, hy⟩ := card_eq_one.1 h1
    have hx' : x = y := by rw [hy] at hx; exact mem_singleton.1 hx
    simp only [hκ, hy, sum_singleton, hx']
  obtain ⟨w', hw'⟩ := card_pos.1 (lt_of_lt_of_le zero_lt_one (sch_cch T hc'))
  have hw'c : w' ∈ cents T u := mem_filter.2 ⟨(mem_gS T).2 ⟨c', ((mem_sch T).1 hc').1,
    ((mem_sch T).1 hc').2.2, (mem_filter.1 hw').1⟩, (mem_filter.1 hw').2⟩
  have hww : w ≠ w' := fun h => hne (by
    rw [h, ch_par T (mem_filter.1 hw').1])
  have k1 := one _ hs w (gS_par T (cent_gS T hw)).2.1
  have k2 := one _ hc' w' (mem_filter.1 hw').1
  have := excess2 (S := cents T u) (g := fun w => #(T.ch w)) (fun x hx => cent_ch T hx) hw hw'c hww
  beta_reduce at this
  have := sum_leaf T u; have eP : (tupOf T u).P = #(cents T u) := rfl
  omega

/-! ### The shapes -/

/-- Group I: `ℓ = ρ = e = 0`, `P = s` (`[S]` row 5, `[T]` rows 2–4). -/
theorem ds_enumI (u : V) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) (he : (tupOf T u).e = 0)
    (hP : (tupOf T u).P = (tupOf T u).s) {L N D H : ℕ} {pp lc rs rc ls lk : ℕ → ℕ}
    (hL : (tupOf T u).h + (tupOf T u).s = L) (hH : (tupOf T u).h = H)
    (tP : ∀ p < L, ∀ i < rc p, rs p + i < N ∧ pp (rs p + i) = p)
    (tL : ∀ r < N, ∀ j < lk r, ls r + j < D ∧ lc (ls r + j) = r)
    (t1 : ∀ p < L, 1 ≤ rc p) (t2 : ∀ p < L, H ≤ p → 1 ≤ lk (rs p)) :
    Enum T u (tLv T u) L N D pp lc (oD T u) (ePk T u fun _ => 0) (eGs T (ePk T u fun _ => 0) rs)
      (eLs T (ePk T u fun _ => 0) rs ls) := by
  refine ds_enum1 T u _ hl hP hL hH tP tL t1 (fun c hc => (ds_hch1 T u hl hρ c hc).trans
    (t1 _ (by have := oR1_lt T hc; have : (tupOf T u).h = #(hch T u) := rfl; omega)))
    (fun w hw => ?_)
  have := (ds_one T u hl hP).2 w hw
  have hs := par_cent T hw
  have := (enumOf_enum (sch T u) fun _ => (0 : ℕ)).lt _ hs
  have : (tupOf T u).s = #(sch T u) := rfl
  exact le_trans (by omega) (t2 _ (by omega) (by omega))

theorem sp5_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 4) (hs : (tupOf T u).s = 2) (hP : (tupOf T u).P = 2)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (6 + 6 - 2 + 1) ((tupOf T u).t + (6 + 2 + 2 - 1 - 1) + 1) ∧
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * ((2 + 1 : ℕ) : ℤ) :=
  sp_of_core T col hcol u Sp5.core (ds_enumI T u hl hρ he (by omega) (by omega) hh Sp5.tP Sp5.tL
    (by decide) (by decide)) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)

theorem tp2_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 2) (hs : (tupOf T u).s = 3) (hP : (tupOf T u).P = 3)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (5 + 5 - 1 + 1) ((tupOf T u).t + (5 + 3 + 3 - 1 - 2) + 1) ∧
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * ((1 + 2 : ℕ) : ℤ) :=
  sp_of_core T col hcol u Tp2.core (ds_enumI T u hl hρ he (by omega) (by omega) hh Tp2.tP Tp2.tL
    (by decide) (by decide)) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)

theorem tp3_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 3) (hs : (tupOf T u).s = 4) (hP : (tupOf T u).P = 4)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (7 + 7 - 1 + 1) ((tupOf T u).t + (7 + 4 + 4 - 1 - 3) + 1) ∧
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * ((1 + 3 : ℕ) : ℤ) :=
  sp_of_core T col hcol u Tp3.core (ds_enumI T u hl hρ he (by omega) (by omega) hh Tp3.tP Tp3.tL
    (by decide) (by decide)) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)

theorem tp4_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 5) (hs : (tupOf T u).s = 3) (hP : (tupOf T u).P = 3)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (8 + 8 - 2 + 1) ((tupOf T u).t + (8 + 3 + 3 - 1 - 2) + 1) ∧
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * ((2 + 2 : ℕ) : ℤ) :=
  sp_of_core T col hcol u Tp4.core (ds_enumI T u hl hρ he (by omega) (by omega) hh Tp4.tP Tp4.tL
    (by decide) (by decide)) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)

/-- `[S]` row 2 (`ρ = 1`): height-one parents sorted by child count. -/
theorem sp2_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 2) (hs : (tupOf T u).s = 2) (hP : (tupOf T u).P = 2)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 1) :
    Cont T col u (fun _ => True) true (5 + 4 - 1 + 1) ((tupOf T u).t + (4 + 2 + 2 - 1 - 1) + 1) ∧
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * ((1 + 1 : ℕ) : ℤ) := by
  have fh : ∀ c ∈ hch T u, #(T.ch c) ≤ Sp2.rc (oR1 T u c) := by
    intro c hc
    have eh : (tupOf T u).h = #(hch T u) := rfl
    have hsum := sum_bare T u
    have := sum_eq_zero (ds_nomix T u hl)
    have hi := oR1_lt T hc
    have g1 := fun x hx => (hch_ch T (u := u) (c := x) hx).1
    have := excess1 (S := hch T u) (g := fun c => #(T.ch c)) g1 hc
    beta_reduce at this
    by_cases h0 : oR1 T u c = 0
    · obtain ⟨c', hc', hne, hlt⟩ := exists_above (enumOf_enum (hch T u) fun c => #(T.ch c)) hc
        (by unfold oR1 at h0; omega)
      have hle := enumOf_le hc hc' hlt
      beta_reduce at hle
      have := excess2 (S := hch T u) (g := fun c => #(T.ch c)) g1 hc hc' hne.symm
      beta_reduce at this
      rw [h0]; show #(T.ch c) ≤ 1; omega
    · have : oR1 T u c = 1 := by omega
      rw [this]; show #(T.ch c) ≤ 2; omega
  exact sp_of_core T col hcol u Sp2.core (ds_enum1 T u (fun _ => 0) hl (by omega) (by omega) hh
    Sp2.tP Sp2.tL (by decide) fh (fun w hw => by
      have := (ds_one T u hl (by omega)).2 w hw
      have := (enumOf_enum (sch T u) fun _ => (0 : ℕ)).lt _ (par_cent T hw)
      have : (tupOf T u).s = #(sch T u) := rfl
      have hb : enumOf (sch T u) (fun _ => (0 : ℕ)) (T.par w) < 2 := by omega
      interval_cases h : enumOf (sch T u) (fun _ => (0 : ℕ)) (T.par w)
      · show _ ≤ 1; omega
      · show _ ≤ 1; omega))
    (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)

/-- `[S]` row 4 (`e = 1`) and `[T]` row 1: height-two parents sorted by leaves. -/
theorem sp4_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 2) (hs : (tupOf T u).s = 2) (hP : (tupOf T u).P = 2)
    (he : (tupOf T u).e = 1) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (4 + 4 - 1 + 1) ((tupOf T u).t + (4 + 3 + 2 - 1 - 1) + 1) ∧
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * ((1 + 1 : ℕ) : ℤ) :=
  sp_of_core T col hcol u Sp4.core (ds_enum1 T u (fun c => ∑ x ∈ T.ch c, #(T.ch x)) hl (by omega)
    (by omega) hh Sp4.tP Sp4.tL (by decide)
    (fun c hc => (ds_hch1 T u hl hρ c hc).trans (by
      have := oR1_lt T hc; have : (tupOf T u).h = #(hch T u) := rfl
      have hb : oR1 T u c < 2 := by omega
      interval_cases h : oR1 T u c
      · show 1 ≤ 1; omega
      · show 1 ≤ 1; omega))
    (fun w hw => by
      have h2 := (ds_one T u hl (by omega)).2 w hw
      have := (enumOf_enum (sch T u) fun c => ∑ x ∈ T.ch c, #(T.ch x)).lt _ (par_cent T hw)
      have e2 : (tupOf T u).s = s2 T u := rfl
      have e3 : s2 T u = #(sch T u) := rfl
      have hb : enumOf (sch T u) (fun c => ∑ x ∈ T.ch c, #(T.ch x)) (T.par w) < 2 := by omega
      interval_cases h : enumOf (sch T u) (fun c => ∑ x ∈ T.ch c, #(T.ch x)) (T.par w)
      · have := ds_sorted T u hl (by omega) he hw (by rw [h]; omega)
        show _ ≤ 1; omega
      · show _ ≤ 2; omega))
    (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)

theorem tp1_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 0) (hs : (tupOf T u).s = 3) (hP : (tupOf T u).P = 3)
    (he : (tupOf T u).e = 1) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (3 + 3 - 1 + 1) ((tupOf T u).t + (3 + 4 + 3 - 1 - 1) + 1) ∧
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * ((1 + 1 : ℕ) : ℤ) :=
  sp_of_core T col hcol u Tp1.core (ds_enum1 T u (fun c => ∑ x ∈ T.ch c, #(T.ch x)) hl (by omega)
    (by omega) hh Tp1.tP Tp1.tL (by decide)
    (fun c hc => by have := oR1_lt T hc; have : (tupOf T u).h = #(hch T u) := rfl; omega)
    (fun w hw => by
      have h2 := (ds_one T u hl (by omega)).2 w hw
      have := (enumOf_enum (sch T u) fun c => ∑ x ∈ T.ch c, #(T.ch x)).lt _ (par_cent T hw)
      have e2 : (tupOf T u).s = s2 T u := rfl
      have e3 : s2 T u = #(sch T u) := rfl
      have hb : enumOf (sch T u) (fun c => ∑ x ∈ T.ch c, #(T.ch x)) (T.par w) < 3 := by omega
      interval_cases h : enumOf (sch T u) (fun c => ∑ x ∈ T.ch c, #(T.ch x)) (T.par w)
      · have := ds_sorted T u hl (by omega) he hw (by rw [h]; omega)
        show _ ≤ 1; omega
      · have := ds_sorted T u hl (by omega) he hw (by rw [h]; omega)
        show _ ≤ 1; omega
      · show _ ≤ 2; omega))
    (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)

end Tree

end SevenFifths
