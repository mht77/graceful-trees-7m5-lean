import SFDsCore

/-!
# Generic tools for the special rows of `source-18b/shiftswork/s2.tex`, `s34.tex`

* `dist_of_word`: the row form of the distinctness in `coreW` from the slot-letter word `w`
  (only inversion pairs need checking); `inv_of_list` reduces those to an explicit list.
* `listOK_dom`: `ListOK` of a vector dominating a reindexed `ListOK` vector.
* `enum_shape`: an `Enum` from shape tables (parent `p` owns rows `[rs p, rs p + rc p)`, row
  `r` owns leaves `[ls r, ls r + lk r)`), siblings ranked by leaf count.
* `sp_of_core`: the forced and terminal savings at score `formula + 6 (b + u)`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

theorem dist_of_word {N L : ℕ} {f yv τ π pp w : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < L → yv j < yv i) (hwL : ∀ k < N, w k < L)
    (hτ : ∀ r < N, τ r < N) (hτi : ∀ r < N, ∀ r' < N, τ r = τ r' → r = r')
    (hw : ∀ r < N, w (τ r) = π (pp r))
    (hinv : ∀ k < N, ∀ k' < N, k < k' → w k' < w k → f k + yv (w k') ≠ f k' + yv (w k)) :
    ∀ r < N, ∀ r' < N, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro r hr r' hr' hne
  rw [← hw r hr, ← hw r' hr']
  have hk : τ r ≠ τ r' := fun e => hne (hτi r hr r' hr' e)
  have yle : ∀ i j, i ≤ j → j < L → yv j ≤ yv i := fun i j hij hj => by
    rcases eq_or_lt_of_le hij with e | e
    · rw [e]
    · exact (hy i j e hj).le
  rcases lt_or_gt_of_ne hk with h | h
  · by_cases hl : w (τ r') < w (τ r)
    · exact hinv _ (hτ r hr) _ (hτ r' hr') h hl
    · have := hf h; have := yle _ _ (not_lt.1 hl) (hwL _ (hτ r' hr')); omega
  · by_cases hl : w (τ r) < w (τ r')
    · exact fun e => hinv _ (hτ r' hr') _ (hτ r hr) h hl e.symm
    · have := hf h; have := yle _ _ (not_lt.1 hl) (hwL _ (hτ r hr)); omega

theorem inv_of_list {N : ℕ} {f yv w : ℕ → ℕ} (I : List (ℕ × ℕ))
    (hI : ∀ k < N, ∀ k' < N, k < k' → w k' < w k → (I.any fun p => p.1 == k && p.2 == k') = true)
    (h : ∀ p ∈ I, f p.1 + yv (w p.2) ≠ f p.2 + yv (w p.1)) :
    ∀ k < N, ∀ k' < N, k < k' → w k' < w k → f k + yv (w k') ≠ f k' + yv (w k) := by
  intro k hk k' hk' hkk hw
  obtain ⟨p, hp, e⟩ := List.any_eq_true.1 (hI k hk k' hk' hkk hw)
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  have := h p hp
  rwa [e.1, e.2] at this

/-- Word data from a letter word: the `WordOK` part and the distinctness. -/
theorem word_of {L N D P T b u : ℕ} {pp lc τ π w : ℕ → ℕ} {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < L → yv j < yv i) (hok : WordOK L N D P T b u pp lc τ π)
    (hwL : ∀ k < N, w k < L) (hw : ∀ r < N, w (τ r) = π (pp r)) (I : List (ℕ × ℕ))
    (hI : ∀ k < N, ∀ k' < N, k < k' → w k' < w k → (I.any fun p => p.1 == k && p.2 == k') = true)
    (h : ∀ p ∈ I, f p.1 + yv (w p.2) ≠ f p.2 + yv (w p.1)) :
    WordOK L N D P T b u pp lc τ π ∧
      ∀ r < N, ∀ r' < N, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) :=
  ⟨hok, dist_of_word hf hy hwL hok.1 hok.2.1 hw (inv_of_list I hI h)⟩

theorem listOK_dom {d0 d : List ℤ} (h0 : Scr.ListOK d0) {σ : ℕ → ℕ}
    (hσ : IsEnum (range d0.length) σ) (hl : d.length = d0.length)
    (hle : ∀ j < d0.length, d0.getD (σ j) 0 ≤ d.getD j 0) : Scr.ListOK d := by
  have h1 := Scr.listOK_reindex h0 hσ
  refine Scr.listOK_mono h1 (by simp [hl]) fun j hj => ?_
  simp only [List.length_map, List.length_range] at hj
  rw [Scr.getD_map_range _ hj]
  exact hle j hj

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- Rank of a grandchild among its siblings, by leaf count. -/
noncomputable def rkS (w : V) : ℕ := enumOf (T.ch (T.par w)) (fun v => #(T.ch v)) w

noncomputable def eGs (eP : V → ℕ) (rs : ℕ → ℕ) (w : V) : ℕ := rs (eP (T.par w)) + rkS T w

noncomputable def eLs (eP : V → ℕ) (rs ls : ℕ → ℕ) (x : V) : ℕ :=
  ls (eGs T eP rs (T.par x)) + enumOf (T.ch (T.par x)) (fun _ => (0 : ℕ)) x

theorem rkS_lt {w : V} (h : w ∈ T.ch (T.par w)) : rkS T w < #(T.ch (T.par w)) :=
  (enumOf_enum _ _).lt w h

/-- Siblings with fewer leaves come first. -/
theorem rkS_lt_rkS {v w : V} (hp : T.par v = T.par w) (hv : v ∈ T.ch (T.par v))
    (hw : w ∈ T.ch (T.par w)) (h : #(T.ch v) < #(T.ch w)) : rkS T v < rkS T w := by
  unfold rkS; rw [hp] at hv ⊢; exact enumOf_lt hv hw h

theorem shape_hG (u : V) {L N : ℕ} {pp rs rc : ℕ → ℕ} {eP : V → ℕ}
    (hP : ∀ v ∈ pars T u, eP v < L) (hrc : ∀ c ∈ pars T u, #(T.ch c) ≤ rc (eP c))
    (tP : ∀ p < L, ∀ i < rc p, rs p + i < N ∧ pp (rs p + i) = p) {w : V} (hw : w ∈ gS T u) :
    eGs T eP rs w < N ∧ pp (eGs T eP rs w) = eP (T.par w) := by
  obtain ⟨hp, hwc, -⟩ := gS_par T hw
  exact tP _ (hP _ hp) _ ((rkS_lt T hwc).trans_le (hrc _ hp))

theorem shape_hGi (u : V) {L N : ℕ} {pp rs rc : ℕ → ℕ} {eP : V → ℕ}
    (hP : ∀ v ∈ pars T u, eP v < L) (hPi : ∀ v ∈ pars T u, ∀ w ∈ pars T u, eP v = eP w → v = w)
    (hrc : ∀ c ∈ pars T u, #(T.ch c) ≤ rc (eP c))
    (tP : ∀ p < L, ∀ i < rc p, rs p + i < N ∧ pp (rs p + i) = p) :
    ∀ v ∈ gS T u, ∀ w ∈ gS T u, eGs T eP rs v = eGs T eP rs w → v = w := by
  intro v hv w hw h
  obtain ⟨hpv, hvc, -⟩ := gS_par T hv
  obtain ⟨hpw, hwc, -⟩ := gS_par T hw
  have t1 := shape_hG T u hP hrc tP hv
  have t2 := shape_hG T u hP hrc tP hw
  have e1 : eP (T.par v) = eP (T.par w) := by rw [← t1.2, ← t2.2, h]
  have e2 := hPi _ hpv _ hpw e1
  unfold eGs rkS at h
  rw [e1] at h
  rw [e2] at h hvc
  exact (enumOf_enum (T.ch (T.par w)) fun v => #(T.ch v)).inj v hvc w hwc (by omega)

/-- **Enumerations from shape tables.** -/
theorem enum_shape (u : V) {L N D : ℕ} {pp lc rs rc ls lk : ℕ → ℕ} {eP : V → ℕ}
    (hP : ∀ v ∈ pars T u, eP v < L) (hPi : ∀ v ∈ pars T u, ∀ w ∈ pars T u, eP v = eP w → v = w)
    (hrc : ∀ c ∈ pars T u, #(T.ch c) ≤ rc (eP c))
    (hlk : ∀ w ∈ gS T u, #(T.ch w) ≤ lk (eGs T eP rs w))
    (tP : ∀ p < L, ∀ i < rc p, rs p + i < N ∧ pp (rs p + i) = p)
    (tL : ∀ r < N, ∀ j < lk r, ls r + j < D ∧ lc (ls r + j) = r) :
    Enum T u (tLv T u) L N D pp lc (oD T u) eP (eGs T eP rs) (eLs T eP rs ls) where
  hD v hv := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
  hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
  hP := hP
  hPi := hPi
  hG w hw := shape_hG T u hP hrc tP hw
  hGi := shape_hGi T u hP hPi hrc tP
  hL x hx := by
    obtain ⟨hw, hxw⟩ := fLv_par T hx
    have a := (enumOf_enum (T.ch (T.par x)) fun _ => (0 : ℕ)).lt x hxw
    exact tL _ (shape_hG T u hP hrc tP hw).1 _ (a.trans_le (hlk _ hw))
  hLi v hv w hw h := by
    obtain ⟨hgv, hxv⟩ := fLv_par T hv
    obtain ⟨hgw, hxw⟩ := fLv_par T hw
    have av := (enumOf_enum (T.ch (T.par v)) fun _ => (0 : ℕ)).lt v hxv
    have aw := (enumOf_enum (T.ch (T.par w)) fun _ => (0 : ℕ)).lt w hxw
    have tv := tL _ (shape_hG T u hP hrc tP hgv).1 _ (av.trans_le (hlk _ hgv))
    have tw := tL _ (shape_hG T u hP hrc tP hgw).1 _ (aw.trans_le (hlk _ hgw))
    unfold eLs at h
    have e1 : eGs T eP rs (T.par v) = eGs T eP rs (T.par w) := by rw [← tv.2, ← tw.2, h]
    have e2 := shape_hGi T u hP hPi hrc tP _ hgv _ hgw e1
    rw [e1] at h
    rw [e2] at h hxv
    exact (enumOf_enum (T.ch (T.par w)) fun _ => (0 : ℕ)).inj v hxv w hxw (by omega)

/-- **Glue**: a core and an enumeration at the tuple's sizes give the forced continuation at
`(N + L - b + 1, t + B + 1)`, and forced and terminal savings at score `formula + 6 (b + u)`. -/
theorem sp_of_core (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {L N D P b u' : ℕ} {pp lc : ℕ → ℕ} (hC : CoreP (N + L - b) (L + D + P - 1 - u') L N D pp lc)
    {eD eP eG eL : V → ℕ} (he : Enum T u (tLv T u) L N D pp lc eD eP eG eL)
    (hL : L = (tupOf T u).h + (tupOf T u).s)
    (hN : N = (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ + (tupOf T u).P)
    (hD : D = (tupOf T u).P + (tupOf T u).e) (hP : P = (tupOf T u).P) (hb : b < L)
    (hu : u' < P) :
    Cont T col u (fun _ => True) true (N + L - b + 1) ((tupOf T u).t + (L + D + P - 1 - u') + 1) ∧
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * ((b + u' : ℕ) : ℤ) := by
  obtain ⟨hS, hU⟩ := lemma1_core T col hcol u hC (by omega) he
  refine ⟨cont_of_slot' T col hcol u hS, _, _, cont_of_slot' T col hcol u hS, hU, ?_⟩
  subst hL hN hD hP
  have hn := tup_n0' T u
  have hz : ((tupOf T u).eta : ℤ) = (if 0 < (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ ∨
      (tupOf T u).e < (tupOf T u).P then 1 else 0) := by
    unfold Tup.eta Tup.T; split_ifs <;> simp
  have es : ((s2 T u : ℕ) : ℤ) = (tupOf T u).s := rfl
  have et : ((tLv T u : ℕ) : ℤ) = (tupOf T u).t := rfl
  have h1 : b ≤ (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ + (tupOf T u).P +
      ((tupOf T u).h + (tupOf T u).s) := by omega
  have h2 : u' ≤ (tupOf T u).h + (tupOf T u).s + ((tupOf T u).P + (tupOf T u).e) +
      (tupOf T u).P - 1 := by omega
  have h3 : 1 ≤ (tupOf T u).h + (tupOf T u).s + ((tupOf T u).P + (tupOf T u).e) +
      (tupOf T u).P := by omega
  unfold sc Scr.formula
  simp only
  rw [hn, ← hz]
  unfold Tup.n0 Tup.M Tup.E
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
  rw [es, et]
  ring

end Tree

end SevenFifths
