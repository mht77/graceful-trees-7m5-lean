import SFScTE

/-!
# `wd_V` with the rows proved after SFScVW

`vEx2`: the virtual widths still without a construction. `wdV_all2`: `wdV_all` with `hV` over
`vEx2` only.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

def vExAll : List (Tup × ℕ × ℕ) :=
  [(⟨2, 1, 1, 0, 0, 1, 0⟩, 7, 5), (⟨2, 2, 2, 0, 0, 0, 0⟩, 8, 7), (⟨1, 1, 1, 0, 1, 0, 0⟩, 5, 4),
   (⟨2, 1, 1, 0, 0, 1, 1⟩, 7, 6), (⟨2, 1, 1, 0, 0, 2, 0⟩, 8, 5), (⟨2, 1, 1, 1, 0, 1, 0⟩, 7, 6),
   (⟨3, 1, 1, 0, 0, 0, 0⟩, 7, 6), (⟨4, 1, 1, 0, 0, 1, 0⟩, 10, 7), (⟨2, 1, 2, 0, 0, 0, 0⟩, 7, 6),
   (⟨2, 2, 2, 0, 0, 0, 1⟩, 8, 8)]

theorem vEx_eq : vEx = vExAll := by decide

/-- The virtual widths still without a construction. -/
def vEx2 : List (Tup × ℕ × ℕ) :=
  [(⟨2, 1, 1, 0, 0, 1, 0⟩, 7, 5), (⟨1, 1, 1, 0, 1, 0, 0⟩, 5, 4),
   (⟨2, 1, 1, 0, 0, 1, 1⟩, 7, 6), (⟨2, 1, 1, 0, 0, 2, 0⟩, 8, 5), (⟨2, 1, 1, 1, 0, 1, 0⟩, 7, 6),
   (⟨3, 1, 1, 0, 0, 0, 0⟩, 7, 6), (⟨4, 1, 1, 0, 0, 1, 0⟩, 10, 7)]

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem vEx_hV (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hV : ∀ x ∈ vEx2, tupOf T u = x.1 → Virt T col u x.2.1 x.2.2) :
    ∀ x ∈ vEx, tupOf T u = x.1 → Virt T col u x.2.1 x.2.2 := by
  intro x hx ht
  by_cases hx2 : x ∈ vEx2
  · exact hV x hx2 ht
  rw [vEx_eq] at hx
  simp only [vExAll, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    try (simp [vEx2] at hx2; done)
  all_goals simp only at ht ⊢
  · have hU := teT T col hcol u (by rw [ht])
    rw [ht] at hU
    exact (virt_of_uprof T col hcol (by rw [ht]; decide) hU).1
  · have hU := otT T col hcol u (by rw [ht])
    rw [ht] at hU
    exact (virt_of_uprof T col hcol (by rw [ht]; decide) hU).1
  · have hU := teT T col hcol u (by rw [ht])
    rw [ht] at hU
    exact (virt_of_uprof T col hcol (by rw [ht]; decide) hU).1

/-- **`wd_V`** of SFScreen (`clsOf`, `wdTab` unfolded), given the rows `vEx2`. -/
theorem wdV_all2 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hV : ∀ x ∈ vEx2, tupOf T u = x.1 → Virt T col u x.2.1 x.2.2)
    {c : GD} (hc : (tab.find? fun e => e.τ == tupOf T u).map Ent.c = some c) (hg : c.g = .V)
    {a b : ℕ} (hab : (a, b) ∈ ((tab.find? fun e => e.τ == tupOf T u).map Ent.w).getD []) :
    Virt T col u a b ∧ sc T u a b (tupOf T u).eta = c.d :=
  wdV_all T col hcol u (vEx_hV T col hcol u hV) hc hg hab

end Tree

end SevenFifths
