import SFDsHE
import SFDsHH2

/-!
# `real_high` without hypotheses

`HL.HandA` for S3..S10 (`SFDsHH2`), then `TermRest`, `VirtRest` (`SFDsHE`) and `real_highD`.
-/

open Finset PairedSurplus

namespace SevenFifths

namespace HH

theorem handA3 : HL.HandA 0 1 1 := handP0 1 1 (Or.inl rfl) (Or.inl rfl)
theorem handA4 : HL.HandA 1 1 1 := handBB 1 (Or.inl rfl)
theorem handA5 : HL.HandA 0 2 1 := handP0 2 1 (Or.inr rfl) (Or.inl rfl)
theorem handA6 : HL.HandA 0 1 2 := handP0 1 2 (Or.inl rfl) (Or.inr rfl)
theorem handA7 : HL.HandA 1 0 2 := handP1 1 2 (Or.inl rfl) (Or.inr rfl)
theorem handA8 : HL.HandA 1 1 2 := handBB 2 (Or.inr rfl)
theorem handA9 : HL.HandA 0 2 2 := handP0 2 2 (Or.inr rfl) (Or.inr rfl)
theorem handA10 : HL.HandA 2 0 2 := handP1 2 2 (Or.inr rfl) (Or.inr rfl)

end HH

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem termRest (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) : TermRest T col :=
  HE.termRest_of T col hcol HH.handA3 HH.handA4 HH.handA5 HH.handA6 HH.handA7 HH.handA8
    HH.handA9 HH.handA10

theorem virtRest (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) : VirtRest T col :=
  HE.virtRest_of T col hcol HH.handA3 HH.handA4 HH.handA5 HH.handA6 HH.handA7 HH.handA8
    HH.handA9 HH.handA10

/-- **`real_high`** (reduced, `RealD = SFScreen.Real`), no hypotheses beyond the colouring. -/
theorem real_highR (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hH : Scr.HighT (tupOf T u)) :
    (Scr.formula (tupOf T u) ≤ 0 → RealD T col u .virt (Scr.formula (tupOf T u) + 12)) ∧
      RealD T col u .term (Scr.formula (tupOf T u) + 6) :=
  real_highD T col (termRest T col hcol) (virtRest T col hcol) hcol u hu hH

end Tree

end SevenFifths
