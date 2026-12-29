import SFDsSp
import SFDsSpB

/-!
# The special savings `sp` (`real_sp`): forced and terminal savings at `formula + 6 sp`

The thirteen tuples of `Scr.sp`: eleven by the rows of `[S]`/`[T]`; the two five-centre rows of
`source-18b/shiftswork/s34.tex` are reached by the first generic refinement (`gen_sav` with
`g = b = 0`, `c = 2`), whose list test passes there.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

theorem ds_sp_cases (τ : Tup) (hp : 0 < Scr.sp τ) :
    (τ.h = 1 ∧ τ.s = 2 ∧ τ.P = 2 ∧ τ.e = 0 ∧ τ.l = 0 ∧ τ.ρ = 0 ∧ Scr.sp τ = 2) ∨
    (τ.h = 2 ∧ τ.s = 2 ∧ τ.P = 2 ∧ τ.e = 0 ∧ τ.l = 0 ∧ τ.ρ = 1 ∧ Scr.sp τ = 2) ∨
    (τ.h = 2 ∧ τ.s = 2 ∧ τ.P = 2 ∧ τ.e = 0 ∧ τ.l = 1 ∧ τ.ρ = 0 ∧ Scr.sp τ = 2) ∨
    (τ.h = 2 ∧ τ.s = 2 ∧ τ.P = 2 ∧ τ.e = 1 ∧ τ.l = 0 ∧ τ.ρ = 0 ∧ Scr.sp τ = 2) ∨
    (τ.h = 1 ∧ τ.s = 2 ∧ τ.P = 3 ∧ τ.e = 1 ∧ τ.l = 0 ∧ τ.ρ = 0 ∧ Scr.sp τ = 2) ∨
    (τ.h = 0 ∧ τ.s = 2 ∧ τ.P = 5 ∧ τ.e = 2 ∧ τ.l = 0 ∧ τ.ρ = 0 ∧ Scr.sp τ = 2) ∨
    (τ.h = 4 ∧ τ.s = 2 ∧ τ.P = 2 ∧ τ.e = 0 ∧ τ.l = 0 ∧ τ.ρ = 0 ∧ Scr.sp τ = 3) ∨
    (τ.h = 2 ∧ τ.s = 2 ∧ τ.P = 4 ∧ τ.e = 0 ∧ τ.l = 0 ∧ τ.ρ = 0 ∧ Scr.sp τ = 3) ∨
    (τ.h = 0 ∧ τ.s = 3 ∧ τ.P = 3 ∧ τ.e = 1 ∧ τ.l = 0 ∧ τ.ρ = 0 ∧ Scr.sp τ = 2) ∨
    (τ.h = 0 ∧ τ.s = 3 ∧ τ.P = 5 ∧ τ.e = 2 ∧ τ.l = 1 ∧ τ.ρ = 0 ∧ Scr.sp τ = 2) ∨
    (τ.h = 2 ∧ τ.s = 3 ∧ τ.P = 3 ∧ τ.e = 0 ∧ τ.l = 0 ∧ τ.ρ = 0 ∧ Scr.sp τ = 3) ∨
    (τ.h = 5 ∧ τ.s = 3 ∧ τ.P = 3 ∧ τ.e = 0 ∧ τ.l = 0 ∧ τ.ρ = 0 ∧ Scr.sp τ = 4) ∨
    (τ.h = 3 ∧ τ.s = 4 ∧ τ.P = 4 ∧ τ.e = 0 ∧ τ.l = 0 ∧ τ.ρ = 0 ∧ Scr.sp τ = 4) := by
  rcases τ with ⟨h, s, P, e, l, ρ, t⟩
  simp only [Scr.sp] at hp ⊢
  split_ifs at hp ⊢ with h1 h2 h3 h4 h5
  · obtain ⟨rfl, h1⟩ := h1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
    rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> simp
  · obtain ⟨rfl, h2⟩ := h2
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h2
    rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> simp
  · obtain ⟨rfl, h3⟩ := h3
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h3
    rcases h3 with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> simp
  · obtain ⟨rfl, h4⟩ := h4
    simp only [Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h4
    simp
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h5
    rcases h5 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> simp
  · simp at hp

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- `[S]` row 1 with its score. -/
theorem sp1_sav' (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 1) (hs : (tupOf T u).s = 2) (hP : (tupOf T u).P = 2)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * ((1 + 1 : ℕ) : ℤ) := by
  have eT := card_bareG T u
  have eD := card_fLv T u
  unfold Tup.T at eT; unfold Tup.D at eD
  exact (sp_of_core T col hcol u Sp1.core (Sp1.enum T u (by exact hh) (by exact hs) (by exact hP)
    (by exact hl) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by norm_num)
    (by norm_num)).2

/-- The two five-centre rows by the first generic refinement. -/
theorem ds_five (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 0) (hP : (tupOf T u).P = 5) (he : (tupOf T u).e = 2)
    (hl : (tupOf T u).l + (tupOf T u).ρ ≤ 1) :
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * ((0 + 0 + 2 : ℕ) : ℤ) := by
  refine gen_sav T col hcol u (g := 0) (b := 0) (c := 2) (by omega) (by omega) (by omega) ?_ ?_
  · rw [hh]
    rcases (show (tupOf T u).l + (tupOf T u).ρ = 0 ∨ (tupOf T u).l + (tupOf T u).ρ = 1 by omega)
      with e | e <;> rw [Nat.zero_add, e] <;> exact Scr.listOK_nonneg (by decide)
  · rw [hP, he]
    exact Scr.okL_sound (by decide) (by decide)

/-- **`real_sp`**: forced and terminal savings at `formula + 6 sp`. -/
theorem ds_sp_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hp : 0 < Scr.sp (tupOf T u)) :
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * (Scr.sp (tupOf T u) : ℤ) := by
  rcases ds_sp_cases _ hp with
    ⟨a1, a2, a3, a4, a5, a6, e⟩ | ⟨a1, a2, a3, a4, a5, a6, e⟩ | ⟨a1, a2, a3, a4, a5, a6, e⟩ |
    ⟨a1, a2, a3, a4, a5, a6, e⟩ | ⟨a1, a2, a3, a4, a5, a6, e⟩ | ⟨a1, a2, a3, a4, a5, a6, e⟩ |
    ⟨a1, a2, a3, a4, a5, a6, e⟩ | ⟨a1, a2, a3, a4, a5, a6, e⟩ | ⟨a1, a2, a3, a4, a5, a6, e⟩ |
    ⟨a1, a2, a3, a4, a5, a6, e⟩ | ⟨a1, a2, a3, a4, a5, a6, e⟩ | ⟨a1, a2, a3, a4, a5, a6, e⟩ |
    ⟨a1, a2, a3, a4, a5, a6, e⟩ <;> rw [e]
  · exact sp1_sav' T col hcol u a1 a2 a3 a4 a5 a6
  · exact (sp2_sav T col hcol u a1 a2 a3 a4 a5 a6).2
  · exact (sp3_sav T col hcol u a1 a2 a3 a4 a5 a6).2
  · exact (sp4_sav T col hcol u a1 a2 a3 a4 a5 a6).2
  · exact (sp67_sav T col hcol u a1 a2 a3 a4 a5 a6).2
  · exact ds_five T col hcol u a1 a3 a4 (by omega)
  · exact (sp5_sav T col hcol u a1 a2 a3 a4 a5 a6).2
  · exact (sp89_sav T col hcol u a1 a2 a3 a4 a5 a6).2
  · exact (tp1_sav T col hcol u a1 a2 a3 a4 a5 a6).2
  · exact ds_five T col hcol u a1 a3 a4 (by omega)
  · exact (tp2_sav T col hcol u a1 a2 a3 a4 a5 a6).2
  · exact (tp4_sav T col hcol u a1 a2 a3 a4 a5 a6).2
  · exact (tp3_sav T col hcol u a1 a2 a3 a4 a5 a6).2

end Tree

end SevenFifths
