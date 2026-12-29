import SFFinMemb

/-!
# One-guard certificates per `q`, and the `XX` conclusion

`oneQ`: placements at `q` with zero guards whose sum sets have no common element below
`q + X + Y + 1`; one such list for each `q ≤ Y` gives one guard at every `q` (`one_of_each`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

def oneQ (w : List ℕ) (sd : List Bool) (X Y q : ℕ) (cs : List (List ℕ)) : Bool :=
  cs.all (fun ps => wokF w sd q [] X Y ps) &&
    (List.range (q + X + Y + 1)).all fun z => cs.any fun ps => !((sumsL w ps).contains z)

theorem one_of_each {w : List ℕ} {sd : List Bool} {X Y : ℕ} (hsd : SideOK w sd)
    (hq : ∀ q ≤ Y, ∃ cs, oneQ w sd X Y q cs = true) (q : ℕ) (Z : Finset ℕ) (hZ : #Z ≤ 1) :
    ∃ ps, WOK w sd q Z X Y ps := by
  have hq1 : ∀ q ≤ Y, ∀ z, ∃ ps, WOK w sd q {z} X Y ps := by
    intro q hqY z
    obtain ⟨cs, h1⟩ := hq q hqY
    simp only [oneQ, Bool.and_eq_true, List.all_eq_true] at h1
    obtain ⟨hall, hz⟩ := h1
    by_cases hzr : z < q + X + Y + 1
    · obtain ⟨ps, hps, hn⟩ := List.any_eq_true.1 (hz z (List.mem_range.2 hzr))
      have hw := wok_of_F (hall ps hps) ∅ (by simp)
      refine ⟨ps, hw.add_guards fun z' hz' _ i hi e => ?_⟩
      rw [mem_singleton] at hz'
      subst hz'
      have := mem_sumsL (ps := ps) hi
      rw [e] at this
      simp [this] at hn
    · obtain ⟨ps, hps, -⟩ := List.any_eq_true.1 (hz 0 (List.mem_range.2 (by omega)))
      have hw := wok_of_F (hall ps hps) ∅ (by simp)
      refine ⟨ps, hw.add_guards fun z' hz' _ i hi e => ?_⟩
      rw [mem_singleton] at hz'
      have := hw.sum_lt hsd hi
      omega
  have hq' : ∀ q ≤ Y, ∀ Z : Finset ℕ, #Z ≤ 1 → ∃ ps, WOK w sd q Z X Y ps := by
    intro q hqY Z hZ
    rcases (show Z = ∅ ∨ ∃ z, Z = {z} by
      rcases Nat.lt_or_ge #Z 1 with h | h
      · exact Or.inl (card_eq_zero.1 (by omega))
      · exact Or.inr (card_eq_one.1 (by omega))) with rfl | ⟨z, rfl⟩
    · obtain ⟨ps, hps⟩ := hq1 q hqY 0
      exact ⟨ps, hps.anti (by simp)⟩
    · exact hq1 q hqY z
  by_cases h : q ≤ Y
  · exact hq' q h Z hZ
  · set d := q - Y
    have key : ∃ Z0 : Finset ℕ, #Z0 ≤ 1 ∧ ∀ z ∈ Z, (z < Y → z ∈ Z0) ∧ (Y + 1 + d ≤ z → z - d ∈ Z0) := by
      rcases (show Z = ∅ ∨ ∃ z, Z = {z} by
        rcases Nat.lt_or_ge #Z 1 with h | h
        · exact Or.inl (card_eq_zero.1 (by omega))
        · exact Or.inr (card_eq_one.1 (by omega))) with rfl | ⟨z, rfl⟩
      · exact ⟨∅, by simp, by simp⟩
      · by_cases hz : z < Y
        · exact ⟨{z}, by simp, by simp; omega⟩
        · exact ⟨{z - d}, by simp, by simp; omega⟩
    obtain ⟨Z0, hc0, hZ0⟩ := key
    obtain ⟨ps, hps⟩ := hq' Y le_rfl Z0 hc0
    have := hps.qshiftY hsd d (by omega) (Z' := Z) hZ0
    rw [show Y + d = q by omega] at this
    exact ⟨_, this⟩

/-- `XX` data on a word at `(X, Y)`: zero guards at `(X - 2, Y)`, one guard at `(X, Y + 1)`. -/
def XXW (w : List ℕ) (X Y : ℕ) : Prop :=
  (∃ c, zcChk w (X - 2) Y c = true) ∧ SideOK w (sidesOf w) ∧
    ∀ q ≤ Y + 1, ∃ cs, oneQ w (sidesOf w) X (Y + 1) q cs = true

theorem xx_of_W {V : Type*} [Fintype V] [DecidableEq V] {par : V → V} {col : V → Bool}
    {S : Finset V} {u : V} (hP : IsPiece par col S u) {w : List ℕ} (hs : IsShapeOn par S u w)
    {X Y : ℕ} (h : XXW w X Y) : Concl.XX.Holds par col S u X Y := by
  obtain ⟨⟨c, hz⟩, hsd, ho⟩ := h
  refine ⟨zero_of_zc hP hs hz, fun q Z hZ => ?_⟩
  obtain ⟨ps, hw⟩ := one_of_each hsd ho q Z hZ.le
  exact fit_of_shapeOn hP hs hsd hw

end SevenFifths
