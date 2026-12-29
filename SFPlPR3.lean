import SFPlPR2

/-!
# `P_pathF` of `SFPlace.lean` with both special rows proved

`P_pathF_of` (SFPlPFP) with `h100 := pathF_100` (SFPlPR1) and `h210 := pathF_210` (SFPlPR2).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- `P_pathF` of `SFPlace.lean`, without hypotheses on the rows `(1,0,0,0,0,0,0)`, `(2,0,0,0,0,1,0)`. -/
theorem P_pathF_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {c : GD}
    (hc : clsOf (tupOf T u) = some c) :
    c.g = .F → c.d = 2 → ∀ x ∈ memb T u, isP T x →
      ∃ ab ∈ wdT T u, UProf T.par col (piece T u {x}) u (ab.1 + 1) (ab.2 + 2) :=
  P_pathF_of T col hcol u hc (fun h _ hx hP => pathF_100 T col hcol u h hx hP)
    (fun h _ hx hP => pathF_210 T col hcol u h hx hP)

end Tree

end SevenFifths
