import SFScV4

/-!
# The weakened terminal saving `ratesW` and the scores `scrW`

`ratesW` is the terminal saving of `Scr.rates` without the general early branch (only its
`P = 4`, `E = 0` value 2 is kept) and with the single branch only at the 24 tuples `singleN`
where the finite screen needs it (`work/sav/coord_need.py`). `scrW` is `Scr.scr` with `ratesW` in
place of `(rates τ).2.2`; its forced and ordinary components are those of `scr`.

`ratesW_real`: the terminal saving `ratesW` is realised, given the two unit profiles of
Lemma four `(3,1,1,0,0,0,0)` at `(6, 5)` and Lemma five `(4,1,1,0,0,1,0)` at `(9, 6)`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Scr

/-- The tuples where the terminal screen needs the single branch. -/
def singleN : List Tup :=
  [⟨1, 1, 1, 0, 0, 0, 0⟩, ⟨1, 1, 1, 0, 0, 0, 1⟩, ⟨1, 1, 1, 0, 1, 0, 0⟩, ⟨1, 1, 1, 1, 0, 0, 0⟩,
   ⟨2, 1, 1, 0, 0, 0, 1⟩, ⟨2, 1, 1, 0, 0, 0, 2⟩, ⟨2, 1, 1, 0, 0, 1, 0⟩, ⟨2, 1, 1, 0, 0, 1, 1⟩,
   ⟨2, 1, 1, 0, 0, 2, 0⟩, ⟨2, 1, 1, 0, 1, 0, 0⟩, ⟨2, 1, 1, 0, 1, 0, 1⟩, ⟨2, 1, 1, 0, 1, 1, 0⟩,
   ⟨2, 1, 1, 1, 0, 0, 0⟩, ⟨2, 1, 1, 1, 0, 0, 1⟩, ⟨2, 1, 1, 1, 0, 1, 0⟩, ⟨2, 1, 1, 1, 1, 0, 0⟩,
   ⟨2, 1, 1, 2, 0, 0, 0⟩, ⟨3, 1, 1, 0, 0, 0, 0⟩, ⟨4, 1, 1, 0, 0, 0, 0⟩, ⟨4, 1, 1, 0, 0, 0, 1⟩,
   ⟨4, 1, 1, 0, 0, 1, 0⟩, ⟨4, 1, 1, 0, 1, 0, 0⟩, ⟨4, 1, 1, 1, 0, 0, 0⟩, ⟨6, 1, 1, 0, 0, 0, 0⟩]

def wch1 (τ : Tup) : ℤ := if τ.P = 4 ∧ τ.e = 0 then max (rates τ).1 2 else (rates τ).1

def wch2 (τ : Tup) : ℤ :=
  if τ.h ≥ 1 ∧ τ.P = 3 ∧ τ.e = 0 then max (wch1 τ) ((τ.h / 3 + 2 : ℕ) : ℤ) else wch1 τ

def wch3 (τ : Tup) : ℤ :=
  if τ.s = 2 ∧ τ.P = 2 ∧ τ.h = 0 ∧ τ.h + τ.l + τ.ρ = 0 then max (wch2 τ) 1 else wch2 τ

def wch4 (τ : Tup) : ℤ :=
  if τ.s = 2 ∧ τ.P = 2 ∧ τ.h = 0 ∧ τ.e = 0 ∧ τ.h + τ.l + τ.ρ = 1 then max (wch3 τ) 1 else wch3 τ

def wch5 (τ : Tup) : ℤ :=
  if τ.P = 2 ∧ τ.h = 2 ∧ τ.h + τ.l + τ.ρ = 2 ∧ τ.e = 0 then max (wch4 τ) 2 else wch4 τ

/-- The weakened terminal saving. -/
def ratesW (τ : Tup) : ℤ := if τ ∈ singleN then max (wch5 τ) (singleV τ) else wch5 τ

/-- `scr` with the terminal saving `ratesW`. -/
def scrW (τ : Tup) : ℤ × ℤ × ℤ × ℤ :=
  let g := formula τ
  let f := fsc τ
  let v := max (g + 6 * ratesW τ) f
  let g0 := max (g + 6 * (rates τ).2.1) f
  if τ.s = 2 ∧ τ.P = 2 ∧ τ.h = 0 ∧ τ.h + τ.l + τ.ρ ≤ 2 ∧ τ.e ≤ 1 then
    (f, g0, max v (if τ.h + τ.l + τ.ρ = 0 ∧ τ.e = 0 ∨ τ.e = 1 ∧ τ.l = 1 then g + 6 else g + 12),
      g + 12)
  else if (τ.h, τ.s, τ.P, τ.e, τ.l, τ.ρ) = (1, 1, 1, 0, 0, 1) then (f, g0, v, g + 6)
  else (f, g0, v, v)

theorem scrW_fst (τ : Tup) : (scrW τ).1 = (scr τ).1 := by
  rw [scr_fst]; unfold scrW; split_ifs <;> rfl

theorem scrW_snd (τ : Tup) : (scrW τ).2.1 = (scr τ).2.1 := by
  rw [scr_snd]; unfold scrW; split_ifs <;> rfl

theorem scrW_trd_cases (σ : Tup) :
    (scrW σ).2.2.1 = formula σ + 6 * ratesW σ ∨ (scrW σ).2.2.1 = fsc σ ∨
    ((σ.s = 2 ∧ σ.P = 2 ∧ σ.h = 0 ∧ σ.h + σ.l + σ.ρ ≤ 2 ∧ σ.e ≤ 1) ∧
      (((σ.l + σ.ρ = 0 ∧ σ.e = 0 ∨ σ.e = 1 ∧ σ.l = 1) ∧ (scrW σ).2.2.1 = formula σ + 6) ∨
       (¬ (σ.l + σ.ρ = 0 ∧ σ.e = 0 ∨ σ.e = 1 ∧ σ.l = 1) ∧ (scrW σ).2.2.1 = formula σ + 12))) := by
  unfold scrW
  simp only
  split_ifs with h1 h2 h3
  · rcases max_cases (max (formula σ + 6 * ratesW σ) (fsc σ)) (formula σ + 6) with e | e <;>
      rw [e]
    · rcases max_cases (formula σ + 6 * ratesW σ) (fsc σ) with e' | e' <;> rw [e'] <;> simp
    · exact Or.inr (Or.inr ⟨h1, Or.inl ⟨by have := h1.2.2.1; omega, rfl⟩⟩)
  · rcases max_cases (max (formula σ + 6 * ratesW σ) (fsc σ)) (formula σ + 12) with e | e <;>
      rw [e]
    · rcases max_cases (formula σ + 6 * ratesW σ) (fsc σ) with e' | e' <;> rw [e'] <;> simp
    · exact Or.inr (Or.inr ⟨h1, Or.inr ⟨by have := h1.2.2.1; omega, rfl⟩⟩)
  · rcases max_cases (formula σ + 6 * ratesW σ) (fsc σ) with e' | e' <;> rw [e'] <;> simp
  · rcases max_cases (formula σ + 6 * ratesW σ) (fsc σ) with e' | e' <;> rw [e'] <;> simp

theorem scrW_fth_cases (σ : Tup) :
    ((σ.s = 2 ∧ σ.P = 2 ∧ σ.h = 0 ∧ σ.h + σ.l + σ.ρ ≤ 2 ∧ σ.e ≤ 1) ∧
      (scrW σ).2.2.2 = formula σ + 12) ∨
    ((σ.h, σ.s, σ.P, σ.e, σ.l, σ.ρ) = (1, 1, 1, 0, 0, 1) ∧ (scrW σ).2.2.2 = formula σ + 6) ∨
    ((scrW σ).2.2.2 = formula σ + 6 * ratesW σ ∨ (scrW σ).2.2.2 = fsc σ) := by
  unfold scrW
  simp only
  split_ifs
  all_goals first
    | exact Or.inl ⟨‹_›, rfl⟩
    | exact Or.inr (Or.inl ⟨‹_›, rfl⟩)
    | exact Or.inr (Or.inr (max_cases _ _))

end Scr

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem tsav_of {u : V} {A B : ℕ} {v : ℤ} (hU : UProf T.par col (shortT T u) u A B)
    (h : scT (tupOf T u) (A + 1) (B + 1) = Scr.formula (tupOf T u) + 6 * v) : TSav T col u v :=
  ⟨A, B, hU, by rw [sc_eq]; exact h⟩

/-- The single branch at the 24 tuples, given Lemmas four and five. -/
theorem single_tsav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (h4 : tupOf T u = ⟨3, 1, 1, 0, 0, 0, 0⟩ → UProf T.par col (shortT T u) u 6 5)
    (h5 : tupOf T u = ⟨4, 1, 1, 0, 0, 1, 0⟩ → UProf T.par col (shortT T u) u 9 6)
    (hm : tupOf T u ∈ Scr.singleN) : TSav T col u (Scr.singleV (tupOf T u)) := by
  simp only [Scr.singleN, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h
  · exact tsav_of T col (n2T T col hcol u (by rw [h] <;> decide)) (by rw [h] <;> decide)
  · exact tsav_of T col (n2T T col hcol u (by rw [h] <;> decide)) (by rw [h] <;> decide)
  · have := dm_sav T col hcol u (by rw [h] <;> decide)
    rwa [show Scr.singleV (tupOf T u) = 1 by rw [h] <;> decide]
  · exact tsav_of T col (n2T T col hcol u (by rw [h] <;> decide)) (by rw [h] <;> decide)
  · exact tsav_of T col (armsT T col hcol u (b := (tupOf T u).h / 2) (by rw [h] <;> decide) (by rw [h] <;> decide)
        (by rw [h] <;> decide) (by rw [h] <;> decide) (by rw [h] <;> decide) (okB_sound (by rw [h] <;> decide)))
        (by rw [h] <;> decide)
  · exact tsav_of T col (armsT T col hcol u (b := (tupOf T u).h / 2) (by rw [h] <;> decide) (by rw [h] <;> decide)
        (by rw [h] <;> decide) (by rw [h] <;> decide) (by rw [h] <;> decide) (okB_sound (by rw [h] <;> decide)))
        (by rw [h] <;> decide)
  · have := l9_sav T col hcol u (by rw [h] <;> decide) (by rw [h] <;> decide)
    rwa [show Scr.singleV (tupOf T u) = 1 by rw [h] <;> decide]
  · have := l9_sav T col hcol u (by rw [h] <;> decide) (by rw [h] <;> decide)
    rwa [show Scr.singleV (tupOf T u) = 1 by rw [h] <;> decide]
  · have := l9_sav T col hcol u (by rw [h] <;> decide) (by rw [h] <;> decide)
    rwa [show Scr.singleV (tupOf T u) = 1 by rw [h] <;> decide]
  · exact tsav_of T col (lsav_uprof T col hcol u (g := 0) (b := (tupOf T u).h / 2) (c := 0)
        (Nat.zero_le _) (by rw [h] <;> decide) (by rw [h] <;> decide) (okB_sound (by rw [h] <;> decide))
        (okB_sound (by rw [h] <;> decide))) (by rw [h] <;> decide)
  · exact tsav_of T col (lsav_uprof T col hcol u (g := 0) (b := (tupOf T u).h / 2) (c := 0)
        (Nat.zero_le _) (by rw [h] <;> decide) (by rw [h] <;> decide) (okB_sound (by rw [h] <;> decide))
        (okB_sound (by rw [h] <;> decide))) (by rw [h] <;> decide)
  · exact tsav_of T col (lsav_uprof T col hcol u (g := 0) (b := (tupOf T u).h / 2) (c := 0)
        (Nat.zero_le _) (by rw [h] <;> decide) (by rw [h] <;> decide) (okB_sound (by rw [h] <;> decide))
        (okB_sound (by rw [h] <;> decide))) (by rw [h] <;> decide)
  · exact tsav_of T col (armsT T col hcol u (b := (tupOf T u).h / 2) (by rw [h] <;> decide) (by rw [h] <;> decide)
        (by rw [h] <;> decide) (by rw [h] <;> decide) (by rw [h] <;> decide) (okB_sound (by rw [h] <;> decide)))
        (by rw [h] <;> decide)
  · exact tsav_of T col (armsT T col hcol u (b := (tupOf T u).h / 2) (by rw [h] <;> decide) (by rw [h] <;> decide)
        (by rw [h] <;> decide) (by rw [h] <;> decide) (by rw [h] <;> decide) (okB_sound (by rw [h] <;> decide)))
        (by rw [h] <;> decide)
  · have := l9_sav T col hcol u (by rw [h] <;> decide) (by rw [h] <;> decide)
    rwa [show Scr.singleV (tupOf T u) = 1 by rw [h] <;> decide]
  · exact tsav_of T col (lsav_uprof T col hcol u (g := 0) (b := (tupOf T u).h / 2) (c := 0)
        (Nat.zero_le _) (by rw [h] <;> decide) (by rw [h] <;> decide) (okB_sound (by rw [h] <;> decide))
        (okB_sound (by rw [h] <;> decide))) (by rw [h] <;> decide)
  · exact tsav_of T col (armsT T col hcol u (b := (tupOf T u).h / 2) (by rw [h] <;> decide) (by rw [h] <;> decide)
        (by rw [h] <;> decide) (by rw [h] <;> decide) (by rw [h] <;> decide) (okB_sound (by rw [h] <;> decide)))
        (by rw [h] <;> decide)
  · exact tsav_of T col (h4 h) (by rw [h] <;> decide)
  · exact tsav_of T col (armsT T col hcol u (b := (tupOf T u).h / 2) (by rw [h] <;> decide) (by rw [h] <;> decide)
        (by rw [h] <;> decide) (by rw [h] <;> decide) (by rw [h] <;> decide) (okB_sound (by rw [h] <;> decide)))
        (by rw [h] <;> decide)
  · exact tsav_of T col (armsT T col hcol u (b := (tupOf T u).h / 2) (by rw [h] <;> decide) (by rw [h] <;> decide)
        (by rw [h] <;> decide) (by rw [h] <;> decide) (by rw [h] <;> decide) (okB_sound (by rw [h] <;> decide)))
        (by rw [h] <;> decide)
  · exact tsav_of T col (h5 h) (by rw [h] <;> decide)
  · exact tsav_of T col (lsav_uprof T col hcol u (g := 0) (b := (tupOf T u).h / 2) (c := 0)
        (Nat.zero_le _) (by rw [h] <;> decide) (by rw [h] <;> decide) (okB_sound (by rw [h] <;> decide))
        (okB_sound (by rw [h] <;> decide))) (by rw [h] <;> decide)
  · exact tsav_of T col (armsT T col hcol u (b := (tupOf T u).h / 2) (by rw [h] <;> decide) (by rw [h] <;> decide)
        (by rw [h] <;> decide) (by rw [h] <;> decide) (by rw [h] <;> decide) (okB_sound (by rw [h] <;> decide)))
        (by rw [h] <;> decide)
  · exact tsav_of T col (armsT T col hcol u (b := (tupOf T u).h / 2) (by rw [h] <;> decide) (by rw [h] <;> decide)
        (by rw [h] <;> decide) (by rw [h] <;> decide) (by rw [h] <;> decide) (okB_sound (by rw [h] <;> decide)))
        (by rw [h] <;> decide)

/-- **The weakened `real_ratesV`**: the terminal saving `ratesW` is realised (`Real` unfolded),
given Lemmas four and five. -/
theorem ratesW_real (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : (tupOf T u).s ≥ 1)
    (h4 : tupOf T u = ⟨3, 1, 1, 0, 0, 0, 0⟩ → UProf T.par col (shortT T u) u 6 5)
    (h5 : tupOf T u = ⟨4, 1, 1, 0, 0, 1, 0⟩ → UProf T.par col (shortT T u) u 9 6) :
    ∃ A B, Sav T col u .term A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta =
      Scr.formula (tupOf T u) + 6 * Scr.ratesW (tupOf T u) ∧ (Kind.term = .virt → 1 ≤ A) := by
  have hv := tup_valid' T u
  unfold Valid at hv
  suffices h : TSav T col u (Scr.ratesW (tupOf T u)) by
    obtain ⟨A, B, h1, h2⟩ := h
    exact ⟨A, B, h1, h2, by simp⟩
  have tF : TSav T col u (Scr.rates (tupOf T u)).1 := by
    obtain ⟨A, B, -, ht, hsc⟩ := ratesF_sav T col hcol u hs (le_refl (tupOf T u).t)
    rw [Scr.wt_self] at hsc
    exact ⟨A, B, ht, hsc⟩
  have t1 : TSav T col u (Scr.wch1 (tupOf T u)) := by
    unfold Scr.wch1
    refine TSav.ite T col (fun hc => TSav.max T col tF ?_) (fun _ => tF)
    obtain ⟨A, B, h1, h2⟩ := early_sav T col hcol u hc.1 hc.2
    exact ⟨A, B, h1, by rw [h2]; norm_num⟩
  have t2 : TSav T col u (Scr.wch2 (tupOf T u)) := by
    unfold Scr.wch2
    refine TSav.ite T col (fun hc => TSav.max T col t1 ?_) (fun _ => t1)
    exact trail_sav T col hcol u hc.2.1 hc.2.2 hc.1
  have t3 : TSav T col u (Scr.wch3 (tupOf T u)) := by
    unfold Scr.wch3
    refine TSav.ite T col (fun hc => TSav.max T col t2 ?_) (fun _ => t2)
    obtain ⟨A, B, h1, h2⟩ := t9_sav T col hcol u (by
      simp only [Prod.mk.injEq]; omega)
    exact ⟨A, B, h1, by rw [h2]; norm_num⟩
  have t4 : TSav T col u (Scr.wch4 (tupOf T u)) := by
    unfold Scr.wch4
    exact TSav.ite T col (fun hc => TSav.max T col t3 (v4_sav T col hcol u hc)) (fun _ => t3)
  have t5 : TSav T col u (Scr.wch5 (tupOf T u)) := by
    unfold Scr.wch5
    refine TSav.ite T col (fun hc => TSav.max T col t4 ?_) (fun _ => t4)
    rcases (show (tupOf T u).s = 1 ∨ (tupOf T u).s = 2 by omega) with h1 | h1
    · obtain ⟨A, B, h1', h2⟩ := ot_sav T col hcol u (by simp only [Prod.mk.injEq]; omega)
      exact ⟨A, B, h1', by rw [h2]; norm_num⟩
    · obtain ⟨A, B, h1', h2⟩ := te_sav T col hcol u (by simp only [Prod.mk.injEq]; omega)
      exact ⟨A, B, h1', by rw [h2]; norm_num⟩
  unfold Scr.ratesW
  exact TSav.ite T col (fun hc => TSav.max T col t5 (single_tsav T col hcol u h4 h5 hc))
    (fun _ => t5)

end Tree

end SevenFifths
