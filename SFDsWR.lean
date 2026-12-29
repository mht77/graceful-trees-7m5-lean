import SFScWdR
import SFDsSp
import SFDsSpB

/-!
# The eleven `special` widths of `wd_R` (`rEx.tail` = `rSp` of `SFScWdRAll`)
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- Every `special` width is a forced continuation (`[S]` Theorem 1, `[T]` Theorem 1 at `t = 0`). -/
theorem ds_rsp (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) :
    ∀ x ∈ rEx.tail, tupOf T u = x.1 → Cont T col u (fun _ => True) true x.2.1 x.2.2 := by
  intro x hx hτ
  simp only [rEx, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sp1_rsp T col hcol u hτ
  · have := (sp2_sav T col hcol u (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ])
      (by rw [hτ])).1
    rw [hτ] at this; exact this
  · have := (sp3_sav T col hcol u (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ])
      (by rw [hτ])).1
    rw [hτ] at this; exact this
  · have := (sp4_sav T col hcol u (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ])
      (by rw [hτ])).1
    rw [hτ] at this; exact this
  · have := (sp5_sav T col hcol u (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ])
      (by rw [hτ])).1
    rw [hτ] at this; exact this
  · have := (sp67_sav T col hcol u (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ])
      (by rw [hτ])).1
    rw [hτ] at this; exact this
  · have := (tp1_sav T col hcol u (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ])
      (by rw [hτ])).1
    rw [hτ] at this; exact this
  · have := (tp2_sav T col hcol u (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ])
      (by rw [hτ])).1
    rw [hτ] at this; exact this
  · have := (tp4_sav T col hcol u (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ])
      (by rw [hτ])).1
    rw [hτ] at this; exact this
  · have := (sp89_sav T col hcol u (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ])
      (by rw [hτ])).1
    rw [hτ] at this; exact this
  · have := (tp3_sav T col hcol u (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ])
      (by rw [hτ])).1
    rw [hτ] at this; exact this

end Tree

end SevenFifths
