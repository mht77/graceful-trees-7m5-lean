import SFDsFam

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-! New word families for the `F` tuples (`work/desc/fmin.py`). -/

theorem dsFamN0 {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < 4 → yv j < yv i) :
      (f 5 + yv 2 ≠ f 6 + yv 3) ∨
      (f 4 + yv 2 ≠ f 5 + yv 3 ∧ f 4 + yv 2 ≠ f 6 + yv 3) ∨
      (f 3 + yv 1 ≠ f 4 + yv 3 ∧ f 3 + yv 2 ≠ f 5 + yv 3 ∧ f 3 + yv 2 ≠ f 6 + yv 3) ∨
      (f 3 + yv 1 ≠ f 5 + yv 2 ∧ f 4 + yv 1 ≠ f 5 + yv 3 ∧ f 4 + yv 2 ≠ f 6 + yv 3) := by
  have f0 : f 0 < f 1 := hf (by norm_num)
  have f1 : f 1 < f 2 := hf (by norm_num)
  have f2 : f 2 < f 3 := hf (by norm_num)
  have f3 : f 3 < f 4 := hf (by norm_num)
  have f4 : f 4 < f 5 := hf (by norm_num)
  have f5 : f 5 < f 6 := hf (by norm_num)
  have y0 : yv 1 < yv 0 := hy 0 1 (by norm_num) (by norm_num)
  have y1 : yv 2 < yv 1 := hy 1 2 (by norm_num) (by norm_num)
  have y2 : yv 3 < yv 2 := hy 2 3 (by norm_num) (by norm_num)
  by_contra hc
  simp only [not_or, not_and_or, ne_eq, not_not] at hc
  obtain ⟨g0, g1, g2, g3⟩ := hc
  rcases g1 with e1 | e2
  · rcases g2 with e3 | e4 | e5
    · rcases g3 with e6 | e7 | e8
      · omega
      · omega
      · omega
    · clear g3; omega
    · clear g3; omega
  · clear g2 g3; omega

theorem dsFamN1 {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < 4 → yv j < yv i) :
      (f 4 + yv 2 ≠ f 6 + yv 3 ∧ f 5 + yv 2 ≠ f 6 + yv 3) ∨
      (f 3 + yv 2 ≠ f 4 + yv 3 ∧ f 3 + yv 2 ≠ f 6 + yv 3 ∧ f 5 + yv 2 ≠ f 6 + yv 3) ∨
      (f 2 + yv 1 ≠ f 6 + yv 2 ∧ f 3 + yv 1 ≠ f 6 + yv 2 ∧ f 4 + yv 1 ≠ f 6 + yv 3 ∧ f 5 + yv 1 ≠ f 6 + yv 3) ∨
      (f 3 + yv 2 ≠ f 5 + yv 3 ∧ f 3 + yv 2 ≠ f 6 + yv 3 ∧ f 4 + yv 2 ≠ f 5 + yv 3 ∧ f 4 + yv 2 ≠ f 6 + yv 3) ∨
      (f 2 + yv 1 ≠ f 3 + yv 3 ∧ f 2 + yv 2 ≠ f 5 + yv 3 ∧ f 2 + yv 2 ≠ f 6 + yv 3 ∧ f 4 + yv 2 ≠ f 5 + yv 3 ∧ f 4 + yv 2 ≠ f 6 + yv 3) ∨
      (f 2 + yv 1 ≠ f 5 + yv 2 ∧ f 3 + yv 1 ≠ f 5 + yv 3 ∧ f 3 + yv 2 ≠ f 6 + yv 3 ∧ f 4 + yv 1 ≠ f 5 + yv 3 ∧ f 4 + yv 2 ≠ f 6 + yv 3) ∨
      (f 2 + yv 1 ≠ f 4 + yv 3 ∧ f 2 + yv 2 ≠ f 5 + yv 3 ∧ f 2 + yv 2 ≠ f 6 + yv 3 ∧ f 3 + yv 1 ≠ f 4 + yv 3 ∧ f 3 + yv 2 ≠ f 5 + yv 3 ∧ f 3 + yv 2 ≠ f 6 + yv 3) ∨
      (f 1 + yv 1 ≠ f 3 + yv 2 ∧ f 1 + yv 1 ≠ f 6 + yv 2 ∧ f 2 + yv 1 ≠ f 3 + yv 3 ∧ f 2 + yv 2 ≠ f 4 + yv 3 ∧ f 2 + yv 1 ≠ f 6 + yv 3 ∧ f 4 + yv 1 ≠ f 6 + yv 2 ∧ f 5 + yv 1 ≠ f 6 + yv 3) ∨
      (f 1 + yv 1 ≠ f 2 + yv 3 ∧ f 1 + yv 1 ≠ f 4 + yv 3 ∧ f 1 + yv 2 ≠ f 5 + yv 3 ∧ f 1 + yv 2 ≠ f 6 + yv 3 ∧ f 3 + yv 1 ≠ f 4 + yv 3 ∧ f 3 + yv 2 ≠ f 5 + yv 3 ∧ f 3 + yv 2 ≠ f 6 + yv 3) := by
  have f0 : f 0 < f 1 := hf (by norm_num)
  have f1 : f 1 < f 2 := hf (by norm_num)
  have f2 : f 2 < f 3 := hf (by norm_num)
  have f3 : f 3 < f 4 := hf (by norm_num)
  have f4 : f 4 < f 5 := hf (by norm_num)
  have f5 : f 5 < f 6 := hf (by norm_num)
  have y0 : yv 1 < yv 0 := hy 0 1 (by norm_num) (by norm_num)
  have y1 : yv 2 < yv 1 := hy 1 2 (by norm_num) (by norm_num)
  have y2 : yv 3 < yv 2 := hy 2 3 (by norm_num) (by norm_num)
  by_contra hc
  simp only [not_or, not_and_or, ne_eq, not_not] at hc
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hc
  rcases g0 with e1 | e2
  · rcases g1 with e3 | e4 | e5
    · rcases g6 with e6 | e7 | e8 | e9 | e10 | e11
      · rcases g2 with e12 | e13 | e14 | e15
        · clear g3 g4 g5 g7 g8; omega
        · rcases g7 with e16 | e17 | e18 | e19 | e20 | e21 | e22
          · rcases g8 with e23 | e24 | e25 | e26 | e27 | e28 | e29
            · clear g3 g4 g5; omega
            · clear g3 g4 g5; omega
            · clear g3 g4 g5; omega
            · clear g3 g4 g5; omega
            · clear g3 g4 g5; omega
            · clear g3 g4 g5; omega
            · clear g3 g4 g5; omega
          · clear g3 g4 g5 g8; omega
          · clear g3 g4 g5 g8; omega
          · clear g3 g4 g5 g8; omega
          · clear g3 g4 g5 g8; omega
          · clear g3 g4 g5 g8; omega
          · clear g3 g4 g5 g8; omega
        · clear g3 g4 g5 g7 g8; omega
        · clear g3 g4 g5 g7 g8; omega
      · clear g2 g3 g4 g5 g7 g8; omega
      · clear g2 g3 g4 g5 g7 g8; omega
      · clear g2 g3 g4 g5 g7 g8; omega
      · clear g2 g3 g4 g5 g7 g8; omega
      · clear g2 g3 g4 g5 g7 g8; omega
    · clear g2 g3 g4 g5 g6 g7 g8; omega
    · clear g2 g3 g4 g5 g6 g7 g8; omega
  · rcases g3 with e30 | e31 | e32 | e33
    · rcases g4 with e34 | e35 | e36 | e37 | e38
      · rcases g5 with e39 | e40 | e41 | e42 | e43
        · clear g1 g2 g6 g7 g8; omega
        · clear g1 g2 g6 g7 g8; omega
        · clear g1 g2 g6 g7 g8; omega
        · clear g1 g2 g6 g7 g8; omega
        · clear g1 g2 g6 g7 g8; omega
      · clear g1 g2 g5 g6 g7 g8; omega
      · clear g1 g2 g5 g6 g7 g8; omega
      · clear g1 g2 g5 g6 g7 g8; omega
      · clear g1 g2 g5 g6 g7 g8; omega
    · clear g1 g2 g4 g5 g6 g7 g8; omega
    · rcases g5 with e44 | e45 | e46 | e47 | e48
      · rcases g6 with e49 | e50 | e51 | e52 | e53 | e54
        · clear g1 g2 g4 g7 g8; omega
        · clear g1 g2 g4 g7 g8; omega
        · clear g1 g2 g4 g7 g8; omega
        · clear g1 g2 g4 g7 g8; omega
        · clear g1 g2 g4 g7 g8; omega
        · clear g1 g2 g4 g7 g8; omega
      · rcases g2 with e55 | e56 | e57 | e58
        · clear g1 g4 g6 g7 g8; omega
        · clear g1 g4 g6 g7 g8; omega
        · rcases g6 with e59 | e60 | e61 | e62 | e63 | e64
          · rcases g7 with e65 | e66 | e67 | e68 | e69 | e70 | e71
            · rcases g8 with e72 | e73 | e74 | e75 | e76 | e77 | e78
              · clear g1 g4; omega
              · clear g1 g4; omega
              · clear g1 g4; omega
              · clear g1 g4; omega
              · clear g1 g4; omega
              · clear g1 g4; omega
              · clear g1 g4; omega
            · clear g1 g4 g8; omega
            · clear g1 g4 g8; omega
            · clear g1 g4 g8; omega
            · clear g1 g4 g8; omega
            · clear g1 g4 g8; omega
            · clear g1 g4 g8; omega
          · clear g1 g4 g7 g8; omega
          · clear g1 g4 g7 g8; omega
          · clear g1 g4 g7 g8; omega
          · clear g1 g4 g7 g8; omega
          · clear g1 g4 g7 g8; omega
        · clear g1 g4 g6 g7 g8; omega
      · clear g1 g2 g4 g6 g7 g8; omega
      · clear g1 g2 g4 g6 g7 g8; omega
      · clear g1 g2 g4 g6 g7 g8; omega
    · clear g1 g2 g4 g5 g6 g7 g8; omega

theorem dsFamN2 {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < 4 → yv j < yv i) :
      (f 5 + yv 2 ≠ f 6 + yv 3) ∨
      (f 4 + yv 1 ≠ f 6 + yv 2 ∧ f 5 + yv 1 ≠ f 6 + yv 3) ∨
      (f 4 + yv 1 ≠ f 5 + yv 3 ∧ f 4 + yv 2 ≠ f 6 + yv 3) := by
  have f0 : f 0 < f 1 := hf (by norm_num)
  have f1 : f 1 < f 2 := hf (by norm_num)
  have f2 : f 2 < f 3 := hf (by norm_num)
  have f3 : f 3 < f 4 := hf (by norm_num)
  have f4 : f 4 < f 5 := hf (by norm_num)
  have f5 : f 5 < f 6 := hf (by norm_num)
  have y0 : yv 1 < yv 0 := hy 0 1 (by norm_num) (by norm_num)
  have y1 : yv 2 < yv 1 := hy 1 2 (by norm_num) (by norm_num)
  have y2 : yv 3 < yv 2 := hy 2 3 (by norm_num) (by norm_num)
  by_contra hc
  simp only [not_or, not_and_or, ne_eq, not_not] at hc
  obtain ⟨g0, g1, g2⟩ := hc
  rcases g1 with e1 | e2
  · rcases g2 with e3 | e4
    · omega
    · omega
  · clear g2; omega

theorem dsFamN3 {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < 3 → yv j < yv i) :
      (f 5 + yv 1 ≠ f 6 + yv 2) ∨
      (f 4 + yv 1 ≠ f 5 + yv 2 ∧ f 4 + yv 1 ≠ f 6 + yv 2) ∨
      (f 3 + yv 0 ≠ f 5 + yv 1 ∧ f 4 + yv 0 ≠ f 5 + yv 2 ∧ f 4 + yv 1 ≠ f 6 + yv 2) ∨
      (f 3 + yv 0 ≠ f 4 + yv 2 ∧ f 3 + yv 1 ≠ f 5 + yv 2 ∧ f 3 + yv 1 ≠ f 6 + yv 2) := by
  have f0 : f 0 < f 1 := hf (by norm_num)
  have f1 : f 1 < f 2 := hf (by norm_num)
  have f2 : f 2 < f 3 := hf (by norm_num)
  have f3 : f 3 < f 4 := hf (by norm_num)
  have f4 : f 4 < f 5 := hf (by norm_num)
  have f5 : f 5 < f 6 := hf (by norm_num)
  have y0 : yv 1 < yv 0 := hy 0 1 (by norm_num) (by norm_num)
  have y1 : yv 2 < yv 1 := hy 1 2 (by norm_num) (by norm_num)
  by_contra hc
  simp only [not_or, not_and_or, ne_eq, not_not] at hc
  obtain ⟨g0, g1, g2, g3⟩ := hc
  rcases g1 with e1 | e2
  · rcases g2 with e3 | e4 | e5
    · rcases g3 with e6 | e7 | e8
      · omega
      · omega
      · omega
    · clear g3; omega
    · clear g3; omega
  · clear g2 g3; omega

theorem dsFamN4 {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < 3 → yv j < yv i) :
      (f 4 + yv 1 ≠ f 6 + yv 2 ∧ f 5 + yv 1 ≠ f 6 + yv 2) ∨
      (f 3 + yv 1 ≠ f 4 + yv 2 ∧ f 3 + yv 1 ≠ f 6 + yv 2 ∧ f 5 + yv 1 ≠ f 6 + yv 2) ∨
      (f 2 + yv 0 ≠ f 6 + yv 1 ∧ f 3 + yv 0 ≠ f 6 + yv 1 ∧ f 4 + yv 0 ≠ f 6 + yv 2 ∧ f 5 + yv 0 ≠ f 6 + yv 2) ∨
      (f 3 + yv 1 ≠ f 5 + yv 2 ∧ f 3 + yv 1 ≠ f 6 + yv 2 ∧ f 4 + yv 1 ≠ f 5 + yv 2 ∧ f 4 + yv 1 ≠ f 6 + yv 2) ∨
      (f 2 + yv 0 ≠ f 6 + yv 1 ∧ f 3 + yv 1 ≠ f 4 + yv 2 ∧ f 3 + yv 0 ≠ f 6 + yv 2 ∧ f 4 + yv 0 ≠ f 6 + yv 1 ∧ f 5 + yv 0 ≠ f 6 + yv 2) ∨
      (f 2 + yv 0 ≠ f 3 + yv 2 ∧ f 2 + yv 1 ≠ f 5 + yv 2 ∧ f 2 + yv 1 ≠ f 6 + yv 2 ∧ f 4 + yv 1 ≠ f 5 + yv 2 ∧ f 4 + yv 1 ≠ f 6 + yv 2) ∨
      (f 2 + yv 0 ≠ f 4 + yv 2 ∧ f 2 + yv 1 ≠ f 5 + yv 2 ∧ f 2 + yv 1 ≠ f 6 + yv 2 ∧ f 3 + yv 0 ≠ f 4 + yv 2 ∧ f 3 + yv 1 ≠ f 5 + yv 2 ∧ f 3 + yv 1 ≠ f 6 + yv 2) ∨
      (f 1 + yv 0 ≠ f 2 + yv 2 ∧ f 1 + yv 0 ≠ f 4 + yv 2 ∧ f 1 + yv 1 ≠ f 5 + yv 2 ∧ f 1 + yv 1 ≠ f 6 + yv 2 ∧ f 3 + yv 0 ≠ f 4 + yv 2 ∧ f 3 + yv 1 ≠ f 5 + yv 2 ∧ f 3 + yv 1 ≠ f 6 + yv 2) ∨
      (f 1 + yv 0 ≠ f 3 + yv 1 ∧ f 1 + yv 0 ≠ f 6 + yv 1 ∧ f 2 + yv 0 ≠ f 3 + yv 2 ∧ f 2 + yv 1 ≠ f 4 + yv 2 ∧ f 2 + yv 0 ≠ f 6 + yv 2 ∧ f 4 + yv 0 ≠ f 6 + yv 1 ∧ f 5 + yv 0 ≠ f 6 + yv 2) := by
  have f0 : f 0 < f 1 := hf (by norm_num)
  have f1 : f 1 < f 2 := hf (by norm_num)
  have f2 : f 2 < f 3 := hf (by norm_num)
  have f3 : f 3 < f 4 := hf (by norm_num)
  have f4 : f 4 < f 5 := hf (by norm_num)
  have f5 : f 5 < f 6 := hf (by norm_num)
  have y0 : yv 1 < yv 0 := hy 0 1 (by norm_num) (by norm_num)
  have y1 : yv 2 < yv 1 := hy 1 2 (by norm_num) (by norm_num)
  by_contra hc
  simp only [not_or, not_and_or, ne_eq, not_not] at hc
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hc
  rcases g0 with e1 | e2
  · rcases g1 with e3 | e4 | e5
    · rcases g6 with e6 | e7 | e8 | e9 | e10 | e11
      · rcases g2 with e12 | e13 | e14 | e15
        · clear g3 g4 g5 g7 g8; omega
        · rcases g7 with e16 | e17 | e18 | e19 | e20 | e21 | e22
          · rcases g8 with e23 | e24 | e25 | e26 | e27 | e28 | e29
            · clear g3 g4 g5; omega
            · clear g3 g4 g5; omega
            · clear g3 g4 g5; omega
            · clear g3 g4 g5; omega
            · clear g3 g4 g5; omega
            · clear g3 g4 g5; omega
            · clear g3 g4 g5; omega
          · clear g3 g4 g5 g8; omega
          · clear g3 g4 g5 g8; omega
          · clear g3 g4 g5 g8; omega
          · clear g3 g4 g5 g8; omega
          · clear g3 g4 g5 g8; omega
          · clear g3 g4 g5 g8; omega
        · clear g3 g4 g5 g7 g8; omega
        · clear g3 g4 g5 g7 g8; omega
      · clear g2 g3 g4 g5 g7 g8; omega
      · clear g2 g3 g4 g5 g7 g8; omega
      · clear g2 g3 g4 g5 g7 g8; omega
      · clear g2 g3 g4 g5 g7 g8; omega
      · clear g2 g3 g4 g5 g7 g8; omega
    · clear g2 g3 g4 g5 g6 g7 g8; omega
    · clear g2 g3 g4 g5 g6 g7 g8; omega
  · rcases g3 with e30 | e31 | e32 | e33
    · rcases g5 with e34 | e35 | e36 | e37 | e38
      · rcases g2 with e39 | e40 | e41 | e42
        · clear g1 g4 g6 g7 g8; omega
        · rcases g4 with e43 | e44 | e45 | e46 | e47
          · clear g1 g6 g7 g8; omega
          · clear g1 g6 g7 g8; omega
          · clear g1 g6 g7 g8; omega
          · clear g1 g6 g7 g8; omega
          · clear g1 g6 g7 g8; omega
        · rcases g4 with e48 | e49 | e50 | e51 | e52
          · clear g1 g6 g7 g8; omega
          · clear g1 g6 g7 g8; omega
          · clear g1 g6 g7 g8; omega
          · clear g1 g6 g7 g8; omega
          · clear g1 g6 g7 g8; omega
        · clear g1 g4 g6 g7 g8; omega
      · clear g1 g2 g4 g6 g7 g8; omega
      · clear g1 g2 g4 g6 g7 g8; omega
      · clear g1 g2 g4 g6 g7 g8; omega
      · clear g1 g2 g4 g6 g7 g8; omega
    · clear g1 g2 g4 g5 g6 g7 g8; omega
    · rcases g6 with e53 | e54 | e55 | e56 | e57 | e58
      · rcases g7 with e59 | e60 | e61 | e62 | e63 | e64 | e65
        · rcases g8 with e66 | e67 | e68 | e69 | e70 | e71 | e72
          · clear g1 g2 g4 g5; omega
          · clear g1 g2 g4 g5; omega
          · clear g1 g2 g4 g5; omega
          · clear g1 g2 g4 g5; omega
          · clear g1 g2 g4 g5; omega
          · rcases g2 with e73 | e74 | e75 | e76
            · clear g1 g4 g5; omega
            · clear g1 g4 g5; omega
            · clear g1 g4 g5; omega
            · clear g1 g4 g5; omega
          · clear g1 g2 g4 g5; omega
        · clear g1 g2 g4 g5 g8; omega
        · clear g1 g2 g4 g5 g8; omega
        · clear g1 g2 g4 g5 g8; omega
        · clear g1 g2 g4 g5 g8; omega
        · clear g1 g2 g4 g5 g8; omega
        · clear g1 g2 g4 g5 g8; omega
      · clear g1 g2 g4 g5 g7 g8; omega
      · clear g1 g2 g4 g5 g7 g8; omega
      · rcases g2 with e77 | e78 | e79 | e80
        · clear g1 g4 g5 g7 g8; omega
        · clear g1 g4 g5 g7 g8; omega
        · rcases g4 with e81 | e82 | e83 | e84 | e85
          · clear g1 g5 g7 g8; omega
          · clear g1 g5 g7 g8; omega
          · clear g1 g5 g7 g8; omega
          · clear g1 g5 g7 g8; omega
          · clear g1 g5 g7 g8; omega
        · clear g1 g4 g5 g7 g8; omega
      · clear g1 g2 g4 g5 g7 g8; omega
      · clear g1 g2 g4 g5 g7 g8; omega
    · clear g1 g2 g4 g5 g6 g7 g8; omega

theorem dsFamN5 {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < 3 → yv j < yv i) :
      (f 5 + yv 1 ≠ f 6 + yv 2) ∨
      (f 4 + yv 1 ≠ f 5 + yv 2 ∧ f 4 + yv 1 ≠ f 6 + yv 2) ∨
      (f 3 + yv 1 ≠ f 4 + yv 2 ∧ f 3 + yv 1 ≠ f 5 + yv 2 ∧ f 3 + yv 1 ≠ f 6 + yv 2) ∨
      (f 2 + yv 0 ≠ f 4 + yv 1 ∧ f 3 + yv 0 ≠ f 4 + yv 2 ∧ f 3 + yv 1 ≠ f 5 + yv 2 ∧ f 3 + yv 1 ≠ f 6 + yv 2) ∨
      (f 2 + yv 0 ≠ f 3 + yv 2 ∧ f 2 + yv 1 ≠ f 4 + yv 2 ∧ f 2 + yv 1 ≠ f 5 + yv 2 ∧ f 2 + yv 1 ≠ f 6 + yv 2) := by
  have f0 : f 0 < f 1 := hf (by norm_num)
  have f1 : f 1 < f 2 := hf (by norm_num)
  have f2 : f 2 < f 3 := hf (by norm_num)
  have f3 : f 3 < f 4 := hf (by norm_num)
  have f4 : f 4 < f 5 := hf (by norm_num)
  have f5 : f 5 < f 6 := hf (by norm_num)
  have y0 : yv 1 < yv 0 := hy 0 1 (by norm_num) (by norm_num)
  have y1 : yv 2 < yv 1 := hy 1 2 (by norm_num) (by norm_num)
  by_contra hc
  simp only [not_or, not_and_or, ne_eq, not_not] at hc
  obtain ⟨g0, g1, g2, g3, g4⟩ := hc
  rcases g1 with e1 | e2
  · rcases g2 with e3 | e4 | e5
    · rcases g3 with e6 | e7 | e8 | e9
      · rcases g4 with e10 | e11 | e12 | e13
        · omega
        · omega
        · omega
        · omega
      · clear g4; omega
      · clear g4; omega
      · clear g4; omega
    · clear g3 g4; omega
    · clear g3 g4; omega
  · clear g2 g3 g4; omega

theorem dsFamN6 {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < 3 → yv j < yv i) :
      (f 5 + yv 1 ≠ f 6 + yv 2) ∨
      (f 4 + yv 0 ≠ f 6 + yv 1 ∧ f 5 + yv 0 ≠ f 6 + yv 2) ∨
      (f 4 + yv 0 ≠ f 5 + yv 2 ∧ f 4 + yv 1 ≠ f 6 + yv 2) := by
  have f0 : f 0 < f 1 := hf (by norm_num)
  have f1 : f 1 < f 2 := hf (by norm_num)
  have f2 : f 2 < f 3 := hf (by norm_num)
  have f3 : f 3 < f 4 := hf (by norm_num)
  have f4 : f 4 < f 5 := hf (by norm_num)
  have f5 : f 5 < f 6 := hf (by norm_num)
  have y0 : yv 1 < yv 0 := hy 0 1 (by norm_num) (by norm_num)
  have y1 : yv 2 < yv 1 := hy 1 2 (by norm_num) (by norm_num)
  by_contra hc
  simp only [not_or, not_and_or, ne_eq, not_not] at hc
  obtain ⟨g0, g1, g2⟩ := hc
  rcases g1 with e1 | e2
  · rcases g2 with e3 | e4
    · omega
    · omega
  · clear g2; omega

end SevenFifths
