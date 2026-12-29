import SFScW
import SFScF5

/-!
# Lemmas four and five discharged: `ratesW_full` (the weakened `real_ratesV`) and `wdV_full`
(`wd_V`) without hypotheses.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem four_uprof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (ht : tupOf T u = ⟨3, 1, 1, 0, 0, 0, 0⟩) : UProf T.par col (shortT T u) u 6 5 := by
  have := f4T T col hcol u (by rw [ht])
  rwa [ht] at this

theorem five_uprof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (ht : tupOf T u = ⟨4, 1, 1, 0, 0, 1, 0⟩) : UProf T.par col (shortT T u) u 9 6 := by
  have := f5T T col hcol u (by rw [ht])
  rwa [ht] at this

/-- **The weakened `real_ratesV`** (`Real` unfolded): the terminal saving `Scr.ratesW`. -/
theorem ratesW_full (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : (tupOf T u).s ≥ 1) :
    ∃ A B, Sav T col u .term A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta =
      Scr.formula (tupOf T u) + 6 * Scr.ratesW (tupOf T u) ∧ (Kind.term = .virt → 1 ≤ A) :=
  ratesW_real T col hcol u hs (four_uprof T col hcol u) (five_uprof T col hcol u)

/-- **`wd_V`** of SFScreen (`clsOf`, `wdTab` unfolded). -/
theorem wdV_full (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {c : GD} (hc : (tab.find? fun e => e.τ == tupOf T u).map Ent.c = some c) (hg : c.g = .V)
    {a b : ℕ} (hab : (a, b) ∈ ((tab.find? fun e => e.τ == tupOf T u).map Ent.w).getD []) :
    Virt T col u a b ∧ sc T u a b (tupOf T u).eta = c.d := by
  refine wdV_all4 T col hcol u (fun x hx ht => ?_) hc hg hab
  simp only [vEx4, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact (virt_of_uprof T col hcol (by rw [ht]; decide) (four_uprof T col hcol u ht)).1
  · exact (virt_of_uprof T col hcol (by rw [ht]; decide) (five_uprof T col hcol u ht)).1

end Tree

end SevenFifths
