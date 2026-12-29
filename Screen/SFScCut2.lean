import SFScCut
import SFScClip

/-!
# `P ≥ 40` (`source-18b/zerolists/proof.tex` Theorem 4), all cases

`SFScCut.cut_P_rates` covers `h ≥ P, E ≥ 5` and `12 ≤ h < P`. Here: `h ≥ P, E ≤ 4` (ordinary
refinement at `g = ⌊(P-1)/2⌋` with `clips` part 1), and `h ≤ 11` (mixed refinement, at `g = 0`
with the half lists, or at `g = ⌈h/2⌉` with `clips` part 2).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Scr

/-- `last_ranks` for any last saving `c` whose list passes. -/
theorem last_ranksC {D P e g c : ℕ} (hD : D = P + e) (hg : g + 1 ≤ P)
    (hwok : ListOK ((cutV D P (P - 1 - g) false).map (· - (c : ℤ)))) (rk : ℕ → ℕ)
    (hrk : ∀ i < D, rk i < P) (hne : ∀ a < P, ∃ i < D, rk i = a) :
    ∃ d2 : List ℤ, ListOK d2 ∧ d2.length = D ∧ ∀ i < D, d2.getD i 0 ≤
      ((min (rk i) (P - 1 - g) : ℕ) : ℤ) - c := by
  classical
  set w := (cutV D P (P - 1 - g) false).map (· - (c : ℤ)) with hw
  have hwl : w.length = D := by simp [hw, cutV_len]
  set σ := enumOf (range D) rk with hσ
  have hσE : IsEnum (range D) σ := enumOf_enum (range D) rk
  have hσE' : IsEnum (range w.length) σ := by rw [hwl]; exact hσE
  refine ⟨(List.range w.length).map (fun i => w.getD (σ i) 0), listOK_reindex hwok hσE', by simp [hwl],
    fun i hi => ?_⟩
  have hσi : σ i < D := by have := hσE.lt i (mem_range.2 hi); rwa [card_range] at this
  rw [hwl, getD_map_range _ hi, getD_map_sub _ _ (by rw [cutV_len]; exact hσi), cutV_getD hσi]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hA : #((range D).filter (σ · < σ i + 1)) = σ i + 1 := hσE.card_filter_lt (by
    rw [card_range]; omega)
  have hsub : (range D).filter (σ · < σ i + 1) ⊆ (range D).filter (fun i' => rk i' ≤ rk i) :=
    fun i' hi' => by
      simp only [mem_filter, mem_range] at hi' ⊢
      refine ⟨hi'.1, ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi'.2) with h | h
      · exact enumOf_le (S := range D) (κ := rk) (mem_range.2 hi'.1) (mem_range.2 hi) h
      · rw [hσE.inj i' (mem_range.2 hi'.1) i (mem_range.2 hi) h]
  have hup : P - 1 - rk i ≤ #((range D).filter (fun i' => ¬ rk i' ≤ rk i)) := by
    have : Ioo (rk i) P ⊆ ((range D).filter (fun i' => ¬ rk i' ≤ rk i)).image rk := fun a ha => by
      rw [mem_Ioo] at ha
      obtain ⟨i', hi', e'⟩ := hne a ha.2
      exact mem_image.2 ⟨i', mem_filter.2 ⟨mem_range.2 hi', by omega⟩, e'⟩
    have := (card_le_card this).trans card_image_le
    rw [Nat.card_Ioo] at this; omega
  have hpart := card_filter_add_card_filter_not (s := range D) (fun i' => rk i' ≤ rk i)
  rw [card_range] at hpart
  have := card_le_card hsub
  have := hrk i hi
  have key : σ i + P - D ≤ rk i := by omega
  have : ((σ i + P - D : ℕ) : ℤ) ≤ (rk i : ℤ) := by exact_mod_cast key
  push_cast [Nat.cast_min]
  omega

theorem avg_ge {n m z i : ℕ} (hn : n = m + z) (hi : i < n) : i - z ≤ ((i + 1) * m - 1) / n := by
  rcases Nat.lt_or_ge i z with h | h
  · rw [Nat.sub_eq_zero_of_le h.le]; exact Nat.zero_le _
  obtain ⟨j, rfl⟩ : ∃ j, i = z + j := ⟨i - z, by omega⟩
  have hj : j < m := by omega
  rw [show z + j - z = j by omega, Nat.le_div_iff_mul_le (by omega)]
  have e : (z + j + 1) * m = z * m + j * m + m := by ring
  have : j * z ≤ z * m := by nlinarith
  rw [hn]
  have e2 : j * (m + z) = j * m + j * z := by ring
  omega

/-- `clips` part 1 for the mean lists: `n = m + z`, `n ≥ 6a`, `3a ≤ cap + z`. -/
theorem clipA {n m cap a z : ℕ} (hn : n = m + z) (h6 : 6 * a ≤ n) (hcap : 3 * a ≤ cap + z) :
    ListOK ((cutV n m cap true).map (· - ((2 * a - z : ℕ) : ℤ))) := by
  rcases le_or_gt (2 * a) z with h | h
  · rw [show 2 * a - z = 0 by omega]
    refine listOK_nonneg fun x hx => ?_
    simp only [Nat.cast_zero, sub_zero, List.map_id'] at hx
    exact cutV_nonneg _ _ _ _ x hx
  refine Clip.clips1 (a := a) (by simp [cutV_len]; omega) fun i hi => ?_
  simp only [List.length_map, cutV_len] at hi
  rw [getD_map_sub _ _ (by rw [cutV_len]; exact hi), cutV_avg_getD hi]
  have := avg_ge hn hi
  generalize ((i + 1) * m - 1) / n = q at this ⊢
  push_cast [Nat.cast_min, Nat.cast_sub h.le]
  omega

end Scr

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical in
/-- The mixed refinement with any passing last saving `c`. -/
theorem mix_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) {g c : ℕ} (hg : g ≤ ((tupOf T u).h + 1) / 2)
    (hgP : g + c + 1 ≤ (tupOf T u).P)
    (hw : Scr.ListOK ((Scr.cutV ((tupOf T u).P + (tupOf T u).e) (tupOf T u).P
      ((tupOf T u).P - 1 - g) false).map (· - (c : ℤ)))) :
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) +
        6 * ((((tupOf T u).s - (tupOf T u).l) / 3 + g + c : ℕ) : ℤ) := by
  have hv := tup_valid' T u
  have hsP := hv.1
  have es : s2 T u = (tupOf T u).s := rfl
  have el : #(mixd T u) = (tupOf T u).l := rfl
  have eP : (tupOf T u).P = #(cents T u) := rfl
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have hcl : #(cents T u) ≤ #(fLv T u) := by rw [fLv_eq]; exact cents_le T u
  rw [eD, eP] at hw
  refine max_savc T col hcol u hg hgP (by omega) (by omega) ?_ (fun rk hrk hne => ?_)
  · refine ⟨_, firstA T u (by rw [es]; exact hs), by simp, fun j hj => ?_⟩
    rw [Scr.getD_map_range _ hj, es, el]
  · exact Scr.last_ranksC (e := #(fLv T u) - #(cents T u)) (by omega) (by rw [eP] at hgP; omega) hw
      rk hrk hne

/-- The conclusion of `cut_P` (SFScreen, `Real` unfolded). -/
def CutGoal (u : V) : Prop :=
  ∃ d, 8 ≤ d ∧
    (∃ A B, Sav T col u .forced A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta = d ∧
      (Kind.forced = .virt → 1 ≤ A)) ∧
    (∃ A B, Sav T col u .term A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta = d ∧
      (Kind.term = .virt → 1 ≤ A))

theorem cutGoal_of {u : V} {X : ℤ} (h : ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
    sc T u (A + 1) (B + 1) (tupOf T u).eta = X) (h8 : 8 ≤ X) : CutGoal T col u := by
  obtain ⟨A, B, hf, ht, hsc⟩ := h
  exact ⟨X, h8, ⟨A, B, hf, hsc, by simp⟩, ⟨A, B, ht, hsc, by simp⟩⟩

theorem formula_eta (τ : Tup) : ∃ η : ℕ, η ≤ 1 ∧ (τ.e < τ.P → η = 1) ∧ (0 < τ.h → η = 1) ∧
    Scr.formula τ = 2 + 2 * (η : ℤ) - 2 * τ.s + 2 * ((τ.e + τ.l + τ.ρ + τ.t : ℕ) : ℤ) -
      2 * ((τ.h + τ.P : ℕ) : ℤ) := by
  unfold Scr.formula
  simp only
  split_ifs with hc
  · exact ⟨1, le_rfl, fun _ => rfl, fun _ => rfl, by push_cast; ring⟩
  · exact ⟨0, by omega, fun h => absurd (Or.inr h) hc, fun h => absurd (Or.inl (by omega)) hc,
      by push_cast; ring⟩

/-- `h ≥ P`, `E ≤ 4`: ordinary refinement at `g = ⌊(P-1)/2⌋`, `clips` part 1 on both lists. -/
theorem cutP_A (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) (hP : 40 ≤ (tupOf T u).P) (hhP : (tupOf T u).P ≤ (tupOf T u).h)
    (hE : (tupOf T u).t + (tupOf T u).l + (tupOf T u).ρ + (tupOf T u).e ≤ 4) : CutGoal T col u := by
  obtain ⟨hsP, hls, -, -⟩ := tup_valid' T u
  obtain ⟨η, hη1, hηe, hηh, hf⟩ := formula_eta (tupOf T u)
  have h1 := Scr.clipA (n := (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) (m := (tupOf T u).h)
    (cap := (tupOf T u).h - ((tupOf T u).P - 1) / 2)
    (a := ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) / 6) (z := (tupOf T u).l + (tupOf T u).ρ)
    (by omega) (by omega) (by omega)
  have h2 := Scr.clipA (n := (tupOf T u).P + (tupOf T u).e) (m := (tupOf T u).P)
    (cap := (tupOf T u).P - 1 - ((tupOf T u).P - 1) / 2)
    (a := ((tupOf T u).P + (tupOf T u).e) / 6) (z := (tupOf T u).e)
    (by omega) (by omega) (by omega)
  refine cutGoal_of T col (gen_sav T col hcol u (g := ((tupOf T u).P - 1) / 2) (by omega) (by omega)
    (by omega) h1 h2) ?_
  rw [hf]
  have := hηh (by omega)
  push_cast
  omega

/-- `h ≤ 11`, `k = P - e ≥ 14 + 2h`: mixed refinement at `g = 0`, half lists. -/
theorem cutP_B (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) (hh : (tupOf T u).h ≤ 11)
    (hk : 14 + 2 * (tupOf T u).h + (tupOf T u).e ≤ (tupOf T u).P) : CutGoal T col u := by
  obtain ⟨hsP, hls, -, -⟩ := tup_valid' T u
  obtain ⟨η, hη1, hηe, hηh, hf⟩ := formula_eta (tupOf T u)
  have hw : Scr.ListOK ((Scr.cutV ((tupOf T u).P + (tupOf T u).e) (tupOf T u).P
      ((tupOf T u).P - 1 - 0) false).map (· - ((((tupOf T u).P - (tupOf T u).e - 1) / 2 : ℕ) : ℤ))) := by
    refine Scr.listOK_half fun j hj => ?_
    simp only [List.length_map, Scr.cutV_len] at hj ⊢
    rw [getD_map_sub _ _ (by rw [Scr.cutV_len]; exact hj), Scr.cutV_getD hj]
    simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast [Nat.cast_min]
    omega
  refine cutGoal_of T col (mix_sav T col hcol u hs (g := 0) (Nat.zero_le _) (by omega) hw) ?_
  rw [hf]
  have := hηe (by omega)
  push_cast
  omega

/-- `h ≤ 11`, `k ≤ 13 + 2h`: mixed refinement at `g = ⌈h/2⌉`, `clips` part 2. -/
theorem cutP_C (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) (hP : 40 ≤ (tupOf T u).P) (hh : (tupOf T u).h ≤ 11)
    (hk : (tupOf T u).P ≤ 13 + 2 * (tupOf T u).h + (tupOf T u).e) : CutGoal T col u := by
  obtain ⟨hsP, hls, -, -⟩ := tup_valid' T u
  obtain ⟨η, hη1, hηe, hηh, hf⟩ := formula_eta (tupOf T u)
  set H := ((tupOf T u).h + 1) / 2 with hH
  set w := ((tupOf T u).P + 7 + (tupOf T u).h - η - 3 * H - (tupOf T u).e) / 3 with hwdef
  have hw : Scr.ListOK ((Scr.cutV ((tupOf T u).P + (tupOf T u).e) (tupOf T u).P
      ((tupOf T u).P - 1 - H) false).map (· - (w : ℤ))) := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0]
      refine Scr.listOK_nonneg fun x hx => ?_
      simp only [Nat.cast_zero, sub_zero, List.map_id'] at hx
      exact Scr.cutV_nonneg _ _ _ _ x hx
    refine Clip.clips2 (P := (tupOf T u).P) (e := (tupOf T u).e) (C := (tupOf T u).P - 1 - H)
      (by simp [Scr.cutV_len]) h0 (by omega) (by omega) (by omega) fun i hi => ?_
    simp only [List.length_map, Scr.cutV_len] at hi
    rw [getD_map_sub _ _ (by rw [Scr.cutV_len]; exact hi), Scr.cutV_getD hi]
    simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast [Nat.cast_min]
    omega
  refine cutGoal_of T col (mix_sav T col hcol u hs (g := H) le_rfl (by omega) hw) ?_
  rw [hf]
  push_cast
  omega

/-- **`cut_P`** (SFScreen, `Real` unfolded): `P ≥ 40` gives forced and terminal scores `≥ 8`. -/
theorem cut_P_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) (hP : 40 ≤ (tupOf T u).P) :
    ∃ d, 8 ≤ d ∧
      (∃ A B, Sav T col u .forced A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta = d ∧
        (Kind.forced = .virt → 1 ≤ A)) ∧
      (∃ A B, Sav T col u .term A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta = d ∧
        (Kind.term = .virt → 1 ≤ A)) := by
  by_cases hc : ((tupOf T u).P ≤ (tupOf T u).h ∧
      5 ≤ (tupOf T u).t + (tupOf T u).l + (tupOf T u).ρ + (tupOf T u).e) ∨
      (12 ≤ (tupOf T u).h ∧ (tupOf T u).h < (tupOf T u).P)
  · exact cut_P_rates T col hcol u hs hP hc
  show CutGoal T col u
  by_cases hA : (tupOf T u).P ≤ (tupOf T u).h
  · exact cutP_A T col hcol u hs hP hA (by omega)
  by_cases hB : 14 + 2 * (tupOf T u).h + (tupOf T u).e ≤ (tupOf T u).P
  · exact cutP_B T col hcol u hs (by omega) hB
  · exact cutP_C T col hcol u hs hP (by omega) (by omega)

end Tree

end SevenFifths
