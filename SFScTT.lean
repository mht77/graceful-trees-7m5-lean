import SFScWdRAll

/-!
# `term_two`: terminal unit profiles at explicit widths

The terminal halves of `avgW`, `arbW`, `excW` (the `UProf` component of `lemma1_ord`,
`lemma1_core`), and the certificate soundness `rc_soundT` for the widths of `ttab`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

theorem avgT (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {g b c : ℕ}
    (hgh : g ≤ (tupOf T u).h) (hgP : g + c + 1 ≤ (tupOf T u).P) (hb : b ≤ (tupOf T u).h - g)
    (h1 : Scr.ListOK ((Scr.cutV ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) (tupOf T u).h
      ((tupOf T u).h - g) true).map (· - (b : ℤ))))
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
  have es : (tupOf T u).s = s2 T u := rfl
  have et : (tupOf T u).t = tLv T u := rfl
  rw [eT, eh] at h1
  rw [eD, eP] at h2
  have hO := ordhyp_gen T u (g := g) (b := b) (c := c) hgh hgP hb h1 h2
  obtain ⟨-, hU⟩ := lemma1_ord T col hcol u hO (enum_gen T u g)
  rw [eT, eD, eh, eP, es, et]
  exact hU

theorem arbT (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {g b c : ℕ}
    (hs : 0 < (tupOf T u).s) (hg : g ≤ ((tupOf T u).h + 1) / 2)
    (hgP : g + c + 1 ≤ (tupOf T u).P) (hbm : b ≤ (tupOf T u).s - (tupOf T u).l)
    (hbP : b ≤ (tupOf T u).P)
    (h1 : b ≤ ((tupOf T u).s - (tupOf T u).l) / 3 ∨
      Scr.ListOK ((Scr.pureV (tupOf T u).s (tupOf T u).l (tupOf T u).P).map (· - (b : ℤ))))
    (h2 : Scr.ListOK ((Scr.cutV ((tupOf T u).P + (tupOf T u).e) (tupOf T u).P
      ((tupOf T u).P - 1 - g) false).map (· - (c : ℤ)))) :
    UProf T.par col (shortT T u) u
      ((tupOf T u).h + (tupOf T u).s + ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ +
        (tupOf T u).P) - b)
      ((tupOf T u).t + ((tupOf T u).h + (tupOf T u).s + ((tupOf T u).P + (tupOf T u).e) +
        (tupOf T u).P - 1 - (g + c))) := by
  have eT : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = #(bareG T u) := (card_bareG T u).symm
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have eP : (tupOf T u).P = #(cents T u) := rfl
  have es : (tupOf T u).s = s2 T u := rfl
  have el : (tupOf T u).l = #(mixd T u) := rfl
  have et : (tupOf T u).t = tLv T u := rfl
  have hcl : #(cents T u) ≤ #(fLv T u) := by rw [fLv_eq]; exact cents_le T u
  have hd1 : ∃ d1 : List ℤ, Scr.ListOK d1 ∧ d1.length = #(cents T u) ∧ ∀ j < #(cents T u),
      d1.getD j 0 ≤ ((min (mpc T u j) (s2 T u - #(mixd T u)) : ℕ) : ℤ) - b := by
    rcases h1 with h1 | h1
    · refine ⟨_, firstA T u (by rw [← es]; exact hs), by simp, fun j hj => ?_⟩
      rw [Scr.getD_map_range _ hj]
      have : ((b : ℕ) : ℤ) ≤ (((s2 T u - #(mixd T u)) / 3 : ℕ) : ℤ) := by
        rw [← es, ← el]; exact_mod_cast h1
      linarith
    · refine ⟨_, h1, by simp only [Scr.pureV, List.length_map, List.length_range]; rfl,
        fun j hj => ?_⟩
      rw [getD_map_sub _ _ (by simp [Scr.pureV]; exact hj)]
      have := firstB T u hj
      rw [← es, ← el, ← eP] at this
      rw [← es, ← el]
      linarith
  obtain ⟨d1, hd1ok, hd1l, hd1b⟩ := hd1
  rw [eD, eP] at h2
  have hC := coreM (L := #(hch T u) + s2 T u) (h := #(hch T u)) (s := s2 T u) (l := #(mixd T u))
    (g := g) (b := b) (c := c) (T := #(bareG T u)) (P := #(cents T u)) (D := #(fLv T u))
    (pb := mpb T u) (pc := mpc T u) (lc' := mlc T u) hd1ok hd1l hd1b
    (fun rk hrk hne => Scr.last_ranksC (e := #(fLv T u) - #(cents T u)) (by omega)
      (by omega) h2 rk hrk hne)
    (by omega) (fun r hr => mpb_rng T u hr) (fun r hr => mpb_mono T u hr) (fun j hj => mpc_lt T u hj)
    (fun i hi => mlc_lt T u hi) (fun j hj => mlc_surj T u hj) (by omega) (by omega) hg (by omega)
  obtain ⟨-, hU⟩ := lemma1_core T col hcol u hC (by omega) (enum_max T u)
  rw [eT, eD, eh, eP, es, et]
  exact hU

theorem excT (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) (hP : (tupOf T u).P = 1) (hh : (tupOf T u).h % 3 = 2)
    (hT : (tupOf T u).l + (tupOf T u).ρ = 0) (he : (tupOf T u).e = 0) :
    UProf T.par col (shortT T u) u
      (#(hch T u) + s2 T u + (#(bareG T u) + #(cents T u)) - ((tupOf T u).h / 3 + 1))
      (tLv T u + (#(hch T u) + s2 T u + #(fLv T u) + #(cents T u) - 1 - (0 + 0))) := by
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have eT : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = #(bareG T u) := (card_bareG T u).symm
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have eP' : (tupOf T u).P = #(cents T u) := rfl
  have es : s2 T u = (tupOf T u).s := rfl
  have el : #(mixd T u) = (tupOf T u).l := rfl
  have hv := tup_valid' T u
  have hsP := hv.1
  set b := (tupOf T u).h / 3 + 1 with hbdef
  have hb3 : 3 * b = #(hch T u) + 1 := by omega
  have hC := CoreP.congr (X0' := #(hch T u) + s2 T u + (#(bareG T u) + #(cents T u)) - b)
    (B' := #(hch T u) + s2 T u + #(fLv T u) + #(cents T u) - 1 - (0 + 0))
    (L' := #(hch T u) + s2 T u) (N' := #(bareG T u) + #(cents T u)) (D' := #(fLv T u))
    (lc' := fun _ => #(hch T u)) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by funext _; omega) (coreE (b := b) (by omega))
  obtain ⟨-, hU⟩ := lemma1_core T col hcol u hC (by omega)
    (enum_exc T u (by omega) (by omega) (by omega) (by omega) (by omega))
  exact hU

theorem exc_rowT (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : tupOf T u = ⟨2, 1, 1, 0, 0, 0, 0⟩) : UProf T.par col (shortT T u) u 5 4 := by
  have h := excT T col hcol u (by rw [hτ]; decide) (by rw [hτ]) (by rw [hτ]; rfl)
    (by rw [hτ]; rfl) (by rw [hτ])
  have eh : #(hch T u) = 2 := by
    have : #(hch T u) = (tupOf T u).h := rfl
    rw [this, hτ]
  have es : s2 T u = 1 := by
    have : s2 T u = (tupOf T u).s := rfl
    rw [this, hτ]
  have eT : #(bareG T u) = 2 := by rw [card_bareG T u, hτ]; rfl
  have eP : #(cents T u) = 1 := by
    have : #(cents T u) = (tupOf T u).P := rfl
    rw [this, hτ]
  have eF : #(fLv T u) = 1 := by rw [card_fLv T u, hτ]; rfl
  have et : tLv T u = 0 := by
    have : tLv T u = (tupOf T u).t := rfl
    rw [this, hτ]
  have e3 : (tupOf T u).h / 3 = 0 := by rw [hτ]; rfl
  rw [eh, es, eT, eP, eF, et, e3] at h
  exact h

theorem rc_soundT (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {exs : List (Tup × ℕ × ℕ)}
    (hex : ∀ x ∈ exs, tupOf T u = x.1 → UProf T.par col (shortT T u) u (x.2.1 - 1) (x.2.2 - 1))
    {r : RC} (h : rcOK exs r = true) (hτ : tupOf T u = r.τ) :
    UProf T.par col (shortT T u) u (r.a - 1) (r.b - 1) ∧
      sc T u r.a r.b (tupOf T u).eta = r.d := by
  unfold rcOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hsc, h⟩ := h
  refine ⟨?_, by rw [sc_eq, hτ]; exact of_decide_eq_true hsc⟩
  split_ifs at h with hk0 hk1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, hb, hgh, hgP, hfb⟩, h1⟩, h2⟩ := h
    rw [ha, hb, ← hτ]
    rw [← hτ] at hgh hgP hfb h1 h2
    unfold wA' wB'
    simp only [Nat.add_sub_cancel]
    exact avgT T col hcol u hgh hgP hfb (avgQ_sound h1) (avgQ_sound h2)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, hb, hs, hg, hgP, hbm, hbP⟩, h1⟩, h2⟩ := h
    rw [ha, hb, ← hτ]
    rw [← hτ] at hs hg hgP hbm hbP h1 h2
    unfold wA' wB'
    simp only [Nat.add_sub_cancel]
    refine arbT T col hcol u hs hg hgP hbm hbP ?_
      (okQ_sound (Scr.sub_mono (Scr.cutV_mono _ _ _ _) _) h2)
    rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
    · exact Or.inl (of_decide_eq_true h1)
    · exact Or.inr (okQ_sound (Scr.sub_mono (Scr.pureV_mono _ _ _) _) h1)
  · have hm : (r.τ, r.a, r.b) ∈ exs := of_decide_eq_true h
    exact hex _ hm hτ

end Tree

end SevenFifths
