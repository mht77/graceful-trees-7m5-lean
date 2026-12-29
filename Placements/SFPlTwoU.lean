import SFFinMemb

/-!
# The 26 units of `E` at their widths, `q = 0`, no guards (`source/zero/placements.tex` l.169–180)
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- Word placements of the rows of `Elist` (`work/place/two_units.py`). -/
def ePs : List (List ℕ) :=
  [[0, 0, 1, 1, 2],
   [0, 0, 1, 2, 1],
   [0, 0, 1, 1, 2],
   [0, 0, 1, 1, 3, 3, 4, 2],
   [0, 0, 1, 3, 4, 2, 5, 1],
   [0, 0, 1, 2, 2, 4, 1, 3],
   [0, 0, 1, 2, 2, 3, 4, 1],
   [0, 0, 1, 2, 1, 4, 2, 5],
   [0, 0, 1, 1, 2, 3, 3, 4],
   [0, 0, 1, 2, 3, 2, 4, 3],
   [0, 0, 1, 1, 3, 2, 4, 5],
   [0, 0, 1, 2, 2, 3, 3, 4],
   [0, 0, 1, 2, 2, 3, 4, 5],
   [0, 0, 1, 2, 3, 2, 4, 5],
   [0, 0, 1, 1, 3, 2, 2],
   [0, 0, 1, 3, 2, 4, 3, 2],
   [0, 0, 1, 4, 2, 5, 3, 3, 4, 6, 7],
   [0, 0, 1, 6, 2, 7, 3, 5, 4, 8, 5, 9, 6, 4],
   [0, 0, 1, 1, 2],
   [0, 0, 1, 2, 1, 3, 3, 4],
   [0, 0, 1, 1, 2, 4, 2, 3],
   [0, 0, 1, 1, 3, 2, 3, 4],
   [0, 0, 1, 3, 1, 3, 2, 4],
   [0, 0, 1, 1, 2, 4, 2, 3],
   [0, 0, 1, 1, 2, 4, 2, 3],
   [0, 0, 1, 1, 3, 2, 4, 2, 5, 6, 4, 5]]

def eChk (e : List ℕ × ℕ × ℕ) : Bool :=
  ePs.any fun ps => decide (SideOK e.1 (sidesOf e.1)) && wokChk e.1 (sidesOf e.1) 0 [] e.2.1 e.2.2 ps

theorem eChk_all : Elist.all eChk = true := by decide +kernel

theorem unitE {V : Type*} [Fintype V] [DecidableEq V] {T : RTree V} {col : V → Bool}
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {x : V} {A B : ℕ} (h : IsE T x A B) :
    ∃ p, FitQ T.par col (T.desc x) x 0 ∅ A B p := by
  obtain ⟨e, he, hs, rfl, rfl⟩ := h
  have := List.all_eq_true.1 eChk_all e he
  obtain ⟨ps, -, hps⟩ := List.any_eq_true.1 this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hps
  exact fit_of_wok hcol hs hps.1 (wok_of_chk hps.2 ∅ (by simp))

end SevenFifths
