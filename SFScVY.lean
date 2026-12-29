import SFScL9

/-!
# `wd_V` with the `[D]` Lemma 9 rows

`vEx3`: the virtual widths still without a construction. `wdV_all3`: `wdV_all` with `hV` over
`vEx3` only.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- The virtual widths still without a construction. -/
def vEx3 : List (Tup × ℕ × ℕ) :=
  [(⟨1, 1, 1, 0, 1, 0, 0⟩, 5, 4), (⟨3, 1, 1, 0, 0, 0, 0⟩, 7, 6), (⟨4, 1, 1, 0, 0, 1, 0⟩, 10, 7)]

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem vEx2_hV (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hV : ∀ x ∈ vEx3, tupOf T u = x.1 → Virt T col u x.2.1 x.2.2) :
    ∀ x ∈ vEx2, tupOf T u = x.1 → Virt T col u x.2.1 x.2.2 := by
  intro x hx ht
  by_cases hx3 : x ∈ vEx3
  · exact hV x hx3 ht
  simp only [vEx2, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h | h | h <;> subst h <;>
    try (simp [vEx3] at hx3; done)
  all_goals simp only at ht ⊢
  all_goals
    have hU := l9T T col hcol u (by rw [ht]) (by rw [ht]; decide)
    rw [ht] at hU
    exact (virt_of_uprof T col hcol (by rw [ht]; decide) hU).1

/-- **`wd_V`** of SFScreen (`clsOf`, `wdTab` unfolded), given the rows `vEx3`. -/
theorem wdV_all3 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hV : ∀ x ∈ vEx3, tupOf T u = x.1 → Virt T col u x.2.1 x.2.2)
    {c : GD} (hc : (tab.find? fun e => e.τ == tupOf T u).map Ent.c = some c) (hg : c.g = .V)
    {a b : ℕ} (hab : (a, b) ∈ ((tab.find? fun e => e.τ == tupOf T u).map Ent.w).getD []) :
    Virt T col u a b ∧ sc T u a b (tupOf T u).eta = c.d :=
  wdV_all2 T col hcol u (vEx2_hV T col hcol u hV) hc hg hab

end Tree

end SevenFifths
