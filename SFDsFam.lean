import SFDsGen

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-! Word families of `s2.py` (letter words; the search tree of `impossible`). -/

theorem dsFamA {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < 3 → yv j < yv i) :
      (f 1 + yv 1 ≠ f 2 + yv 2) ∨
      (f 0 + yv 0 ≠ f 1 + yv 2 ∧ f 0 + yv 1 ≠ f 2 + yv 2) ∨
      (f 0 + yv 0 ≠ f 2 + yv 1 ∧ f 1 + yv 0 ≠ f 2 + yv 2) := by
  have f0 : f 0 < f 1 := hf (by norm_num)
  have f1 : f 1 < f 2 := hf (by norm_num)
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

theorem dsFamB {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < 4 → yv j < yv i) :
      (f 3 + yv 2 ≠ f 4 + yv 3) ∨
      (f 2 + yv 1 ≠ f 3 + yv 3 ∧ f 2 + yv 2 ≠ f 4 + yv 3) ∨
      (f 2 + yv 1 ≠ f 4 + yv 2 ∧ f 3 + yv 1 ≠ f 4 + yv 3) := by
  have f0 : f 0 < f 1 := hf (by norm_num)
  have f1 : f 1 < f 2 := hf (by norm_num)
  have f2 : f 2 < f 3 := hf (by norm_num)
  have f3 : f 3 < f 4 := hf (by norm_num)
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

theorem dsFamC {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < 4 → yv j < yv i) :
      (f 3 + yv 2 ≠ f 4 + yv 3) ∨
      (f 2 + yv 2 ≠ f 3 + yv 3 ∧ f 2 + yv 2 ≠ f 4 + yv 3) ∨
      (f 1 + yv 1 ≠ f 2 + yv 3 ∧ f 1 + yv 2 ≠ f 3 + yv 3 ∧ f 1 + yv 2 ≠ f 4 + yv 3) ∨
      (f 1 + yv 1 ≠ f 3 + yv 2 ∧ f 2 + yv 1 ≠ f 3 + yv 3 ∧ f 2 + yv 2 ≠ f 4 + yv 3) := by
  have f0 : f 0 < f 1 := hf (by norm_num)
  have f1 : f 1 < f 2 := hf (by norm_num)
  have f2 : f 2 < f 3 := hf (by norm_num)
  have f3 : f 3 < f 4 := hf (by norm_num)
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

theorem dsFamD {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < 4 → yv j < yv i) :
      (f 2 + yv 2 ≠ f 3 + yv 3) ∨
      (f 1 + yv 1 ≠ f 2 + yv 3 ∧ f 1 + yv 2 ≠ f 3 + yv 3) ∨
      (f 0 + yv 0 ≠ f 1 + yv 3 ∧ f 0 + yv 1 ≠ f 2 + yv 3 ∧ f 0 + yv 2 ≠ f 3 + yv 3) ∨
      (f 0 + yv 0 ≠ f 2 + yv 1 ∧ f 1 + yv 0 ≠ f 2 + yv 3 ∧ f 1 + yv 2 ≠ f 3 + yv 3) := by
  have f0 : f 0 < f 1 := hf (by norm_num)
  have f1 : f 1 < f 2 := hf (by norm_num)
  have f2 : f 2 < f 3 := hf (by norm_num)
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

set_option maxHeartbeats 2000000 in
theorem dsFamE {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < 6 → yv j < yv i) :
      (f 2 + yv 2 ≠ f 3 + yv 5 ∧ f 2 + yv 4 ≠ f 4 + yv 5 ∧ f 2 + yv 3 ≠ f 5 + yv 5 ∧ f 4 + yv 3 ≠ f 5 + yv 4) ∨
      (f 2 + yv 2 ≠ f 4 + yv 4 ∧ f 2 + yv 3 ≠ f 5 + yv 4 ∧ f 3 + yv 2 ≠ f 4 + yv 5 ∧ f 3 + yv 3 ≠ f 5 + yv 5) ∨
      (f 2 + yv 2 ≠ f 5 + yv 3 ∧ f 3 + yv 4 ≠ f 4 + yv 5 ∧ f 3 + yv 2 ≠ f 5 + yv 5 ∧ f 4 + yv 2 ≠ f 5 + yv 4) ∨
      (f 1 + yv 1 ≠ f 2 + yv 5 ∧ f 1 + yv 2 ≠ f 3 + yv 5 ∧ f 1 + yv 4 ≠ f 4 + yv 5 ∧ f 1 + yv 3 ≠ f 5 + yv 5 ∧ f 4 + yv 3 ≠ f 5 + yv 4) ∨
      (f 1 + yv 1 ≠ f 2 + yv 4 ∧ f 1 + yv 2 ≠ f 4 + yv 4 ∧ f 1 + yv 3 ≠ f 5 + yv 4 ∧ f 3 + yv 2 ≠ f 4 + yv 5 ∧ f 3 + yv 3 ≠ f 5 + yv 5) ∨
      (f 2 + yv 4 ≠ f 3 + yv 5 ∧ f 2 + yv 2 ≠ f 4 + yv 5 ∧ f 2 + yv 3 ≠ f 5 + yv 5 ∧ f 3 + yv 2 ≠ f 4 + yv 4 ∧ f 3 + yv 3 ≠ f 5 + yv 4) ∨
      (f 2 + yv 3 ≠ f 3 + yv 5 ∧ f 2 + yv 4 ≠ f 4 + yv 5 ∧ f 2 + yv 2 ≠ f 5 + yv 5 ∧ f 3 + yv 2 ≠ f 5 + yv 3 ∧ f 4 + yv 2 ≠ f 5 + yv 4) ∨
      (f 1 + yv 1 ≠ f 2 + yv 5 ∧ f 1 + yv 4 ≠ f 3 + yv 5 ∧ f 1 + yv 2 ≠ f 4 + yv 5 ∧ f 1 + yv 3 ≠ f 5 + yv 5 ∧ f 3 + yv 2 ≠ f 4 + yv 4 ∧ f 3 + yv 3 ≠ f 5 + yv 4) ∨
      (f 1 + yv 1 ≠ f 3 + yv 4 ∧ f 1 + yv 2 ≠ f 4 + yv 4 ∧ f 1 + yv 3 ≠ f 5 + yv 4 ∧ f 2 + yv 1 ≠ f 3 + yv 5 ∧ f 2 + yv 2 ≠ f 4 + yv 5 ∧ f 2 + yv 3 ≠ f 5 + yv 5) ∨
      (f 1 + yv 1 ≠ f 4 + yv 2 ∧ f 2 + yv 4 ≠ f 3 + yv 5 ∧ f 2 + yv 1 ≠ f 4 + yv 5 ∧ f 2 + yv 3 ≠ f 5 + yv 5 ∧ f 3 + yv 1 ≠ f 4 + yv 4 ∧ f 3 + yv 3 ≠ f 5 + yv 4) ∨
      (f 1 + yv 1 ≠ f 3 + yv 3 ∧ f 1 + yv 2 ≠ f 5 + yv 3 ∧ f 2 + yv 1 ≠ f 3 + yv 5 ∧ f 2 + yv 4 ≠ f 4 + yv 5 ∧ f 2 + yv 2 ≠ f 5 + yv 5 ∧ f 4 + yv 2 ≠ f 5 + yv 4) ∨
      (f 0 + yv 0 ≠ f 3 + yv 1 ∧ f 1 + yv 0 ≠ f 3 + yv 4 ∧ f 1 + yv 2 ≠ f 4 + yv 4 ∧ f 1 + yv 3 ≠ f 5 + yv 4 ∧ f 2 + yv 0 ≠ f 3 + yv 5 ∧ f 2 + yv 2 ≠ f 4 + yv 5 ∧ f 2 + yv 3 ≠ f 5 + yv 5) ∨
      (f 1 + yv 3 ≠ f 2 + yv 5 ∧ f 1 + yv 1 ≠ f 3 + yv 5 ∧ f 1 + yv 4 ≠ f 4 + yv 5 ∧ f 1 + yv 2 ≠ f 5 + yv 5 ∧ f 2 + yv 1 ≠ f 3 + yv 3 ∧ f 2 + yv 2 ≠ f 5 + yv 3 ∧ f 4 + yv 2 ≠ f 5 + yv 4) ∨
      (f 0 + yv 0 ≠ f 3 + yv 2 ∧ f 0 + yv 1 ≠ f 4 + yv 2 ∧ f 1 + yv 0 ≠ f 3 + yv 4 ∧ f 1 + yv 1 ≠ f 4 + yv 4 ∧ f 1 + yv 3 ≠ f 5 + yv 4 ∧ f 2 + yv 0 ≠ f 3 + yv 5 ∧ f 2 + yv 1 ≠ f 4 + yv 5 ∧ f 2 + yv 3 ≠ f 5 + yv 5) := by
  have f0 : f 0 < f 1 := hf (by norm_num)
  have f1 : f 1 < f 2 := hf (by norm_num)
  have f2 : f 2 < f 3 := hf (by norm_num)
  have f3 : f 3 < f 4 := hf (by norm_num)
  have f4 : f 4 < f 5 := hf (by norm_num)
  have y0 : yv 1 < yv 0 := hy 0 1 (by norm_num) (by norm_num)
  have y1 : yv 2 < yv 1 := hy 1 2 (by norm_num) (by norm_num)
  have y2 : yv 3 < yv 2 := hy 2 3 (by norm_num) (by norm_num)
  have y3 : yv 4 < yv 3 := hy 3 4 (by norm_num) (by norm_num)
  have y4 : yv 5 < yv 4 := hy 4 5 (by norm_num) (by norm_num)
  by_contra hc
  simp only [not_or, not_and_or, ne_eq, not_not] at hc
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := hc
  rcases g0 with e1 | e2 | e3 | e4
  · rcases g8 with e5 | e6 | e7 | e8 | e9 | e10
    · rcases g3 with e11 | e12 | e13 | e14 | e15
      · clear g1 g2 g4 g5 g6 g7 g9 g10 g11 g12 g13; omega
      · clear g1 g2 g4 g5 g6 g7 g9 g10 g11 g12 g13; omega
      · clear g1 g2 g4 g5 g6 g7 g9 g10 g11 g12 g13; omega
      · clear g1 g2 g4 g5 g6 g7 g9 g10 g11 g12 g13; omega
      · rcases g10 with e16 | e17 | e18 | e19 | e20 | e21
        · clear g1 g2 g4 g5 g6 g7 g9 g11 g12 g13; omega
        · clear g1 g2 g4 g5 g6 g7 g9 g11 g12 g13; omega
        · clear g1 g2 g4 g5 g6 g7 g9 g11 g12 g13; omega
        · clear g1 g2 g4 g5 g6 g7 g9 g11 g12 g13; omega
        · clear g1 g2 g4 g5 g6 g7 g9 g11 g12 g13; omega
        · clear g1 g2 g4 g5 g6 g7 g9 g11 g12 g13; omega
    · clear g1 g2 g3 g4 g5 g6 g7 g9 g10 g11 g12 g13; omega
    · clear g1 g2 g3 g4 g5 g6 g7 g9 g10 g11 g12 g13; omega
    · clear g1 g2 g3 g4 g5 g6 g7 g9 g10 g11 g12 g13; omega
    · clear g1 g2 g3 g4 g5 g6 g7 g9 g10 g11 g12 g13; omega
    · clear g1 g2 g3 g4 g5 g6 g7 g9 g10 g11 g12 g13; omega
  · rcases g1 with e22 | e23 | e24 | e25
    · rcases g2 with e26 | e27 | e28 | e29
      · clear g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · rcases g5 with e30 | e31 | e32 | e33 | e34
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · rcases g5 with e35 | e36 | e37 | e38 | e39
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · rcases g4 with e40 | e41 | e42 | e43 | e44
          · rcases g3 with e45 | e46 | e47 | e48 | e49
            · clear g6 g7 g8 g9 g10 g11 g12 g13; omega
            · rcases g7 with e50 | e51 | e52 | e53 | e54 | e55
              · clear g6 g8 g9 g10 g11 g12 g13; omega
              · clear g6 g8 g9 g10 g11 g12 g13; omega
              · clear g6 g8 g9 g10 g11 g12 g13; omega
              · clear g6 g8 g9 g10 g11 g12 g13; omega
              · clear g6 g8 g9 g10 g11 g12 g13; omega
              · clear g6 g8 g9 g10 g11 g12 g13; omega
            · clear g6 g7 g8 g9 g10 g11 g12 g13; omega
            · clear g6 g7 g8 g9 g10 g11 g12 g13; omega
            · clear g6 g7 g8 g9 g10 g11 g12 g13; omega
          · clear g3 g6 g7 g8 g9 g10 g11 g12 g13; omega
          · clear g3 g6 g7 g8 g9 g10 g11 g12 g13; omega
          · clear g3 g6 g7 g8 g9 g10 g11 g12 g13; omega
          · clear g3 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
    · rcases g5 with e56 | e57 | e58 | e59 | e60
      · clear g2 g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g2 g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g2 g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g2 g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g2 g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
    · clear g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
    · rcases g5 with e61 | e62 | e63 | e64 | e65
      · clear g2 g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g2 g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g2 g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · rcases g2 with e66 | e67 | e68 | e69
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · rcases g8 with e70 | e71 | e72 | e73 | e74 | e75
          · rcases g9 with e76 | e77 | e78 | e79 | e80 | e81
            · clear g3 g4 g6 g7 g10 g11 g12 g13; omega
            · clear g3 g4 g6 g7 g10 g11 g12 g13; omega
            · clear g3 g4 g6 g7 g10 g11 g12 g13; omega
            · clear g3 g4 g6 g7 g10 g11 g12 g13; omega
            · clear g3 g4 g6 g7 g10 g11 g12 g13; omega
            · clear g3 g4 g6 g7 g10 g11 g12 g13; omega
          · clear g3 g4 g6 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g4 g6 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g4 g6 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g4 g6 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g4 g6 g7 g9 g10 g11 g12 g13; omega
      · clear g2 g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
  · rcases g1 with e82 | e83 | e84 | e85
    · rcases g4 with e86 | e87 | e88 | e89 | e90
      · rcases g2 with e91 | e92 | e93 | e94
        · clear g3 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · rcases g10 with e95 | e96 | e97 | e98 | e99 | e100
          · clear g3 g5 g6 g7 g8 g9 g11 g12 g13; omega
          · clear g3 g5 g6 g7 g8 g9 g11 g12 g13; omega
          · clear g3 g5 g6 g7 g8 g9 g11 g12 g13; omega
          · clear g3 g5 g6 g7 g8 g9 g11 g12 g13; omega
          · clear g3 g5 g6 g7 g8 g9 g11 g12 g13; omega
          · rcases g3 with e101 | e102 | e103 | e104 | e105
            · clear g5 g6 g7 g8 g9 g11 g12 g13; omega
            · rcases g7 with e106 | e107 | e108 | e109 | e110 | e111
              · clear g5 g6 g8 g9 g11 g12 g13; omega
              · clear g5 g6 g8 g9 g11 g12 g13; omega
              · clear g5 g6 g8 g9 g11 g12 g13; omega
              · clear g5 g6 g8 g9 g11 g12 g13; omega
              · clear g5 g6 g8 g9 g11 g12 g13; omega
              · clear g5 g6 g8 g9 g11 g12 g13; omega
            · clear g5 g6 g7 g8 g9 g11 g12 g13; omega
            · clear g5 g6 g7 g8 g9 g11 g12 g13; omega
            · clear g5 g6 g7 g8 g9 g11 g12 g13; omega
        · clear g3 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · rcases g3 with e112 | e113 | e114 | e115 | e116
          · clear g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
          · rcases g7 with e117 | e118 | e119 | e120 | e121 | e122
            · clear g5 g6 g8 g9 g10 g11 g12 g13; omega
            · clear g5 g6 g8 g9 g10 g11 g12 g13; omega
            · clear g5 g6 g8 g9 g10 g11 g12 g13; omega
            · clear g5 g6 g8 g9 g10 g11 g12 g13; omega
            · clear g5 g6 g8 g9 g10 g11 g12 g13; omega
            · clear g5 g6 g8 g9 g10 g11 g12 g13; omega
          · rcases g7 with e123 | e124 | e125 | e126 | e127 | e128
            · clear g5 g6 g8 g9 g10 g11 g12 g13; omega
            · clear g5 g6 g8 g9 g10 g11 g12 g13; omega
            · clear g5 g6 g8 g9 g10 g11 g12 g13; omega
            · clear g5 g6 g8 g9 g10 g11 g12 g13; omega
            · clear g5 g6 g8 g9 g10 g11 g12 g13; omega
            · clear g5 g6 g8 g9 g10 g11 g12 g13; omega
          · clear g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
          · clear g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g2 g3 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g2 g3 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g2 g3 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g2 g3 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
    · clear g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
    · clear g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
    · clear g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
  · rcases g1 with e129 | e130 | e131 | e132
    · rcases g2 with e133 | e134 | e135 | e136
      · clear g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · rcases g4 with e137 | e138 | e139 | e140 | e141
        · rcases g8 with e142 | e143 | e144 | e145 | e146 | e147
          · clear g3 g5 g6 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g5 g6 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g5 g6 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g5 g6 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g5 g6 g7 g9 g10 g11 g12 g13; omega
          · rcases g10 with e148 | e149 | e150 | e151 | e152 | e153
            · clear g3 g5 g6 g7 g9 g11 g12 g13; omega
            · clear g3 g5 g6 g7 g9 g11 g12 g13; omega
            · clear g3 g5 g6 g7 g9 g11 g12 g13; omega
            · clear g3 g5 g6 g7 g9 g11 g12 g13; omega
            · clear g3 g5 g6 g7 g9 g11 g12 g13; omega
            · clear g3 g5 g6 g7 g9 g11 g12 g13; omega
        · clear g3 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · rcases g5 with e154 | e155 | e156 | e157 | e158
          · rcases g8 with e159 | e160 | e161 | e162 | e163 | e164
            · rcases g7 with e165 | e166 | e167 | e168 | e169 | e170
              · clear g3 g6 g9 g10 g11 g12 g13; omega
              · clear g3 g6 g9 g10 g11 g12 g13; omega
              · rcases g10 with e171 | e172 | e173 | e174 | e175 | e176
                · clear g3 g6 g9 g11 g12 g13; omega
                · clear g3 g6 g9 g11 g12 g13; omega
                · clear g3 g6 g9 g11 g12 g13; omega
                · clear g3 g6 g9 g11 g12 g13; omega
                · rcases g11 with e177 | e178 | e179 | e180 | e181 | e182 | e183
                  · rcases g13 with e184 | e185 | e186 | e187 | e188 | e189 | e190 | e191
                    · clear g3 g6 g9 g12; omega
                    · clear g3 g6 g9 g12; omega
                    · clear g3 g6 g9 g12; omega
                    · clear g3 g6 g9 g12; omega
                    · clear g3 g6 g9 g12; omega
                    · clear g3 g6 g9 g12; omega
                    · clear g3 g6 g9 g12; omega
                    · clear g3 g6 g9 g12; omega
                  · clear g3 g6 g9 g12 g13; omega
                  · clear g3 g6 g9 g12 g13; omega
                  · clear g3 g6 g9 g12 g13; omega
                  · clear g3 g6 g9 g12 g13; omega
                  · clear g3 g6 g9 g12 g13; omega
                  · clear g3 g6 g9 g12 g13; omega
                · clear g3 g6 g9 g11 g12 g13; omega
              · clear g3 g6 g9 g10 g11 g12 g13; omega
              · clear g3 g6 g9 g10 g11 g12 g13; omega
              · clear g3 g6 g9 g10 g11 g12 g13; omega
            · clear g3 g6 g7 g9 g10 g11 g12 g13; omega
            · clear g3 g6 g7 g9 g10 g11 g12 g13; omega
            · clear g3 g6 g7 g9 g10 g11 g12 g13; omega
            · clear g3 g6 g7 g9 g10 g11 g12 g13; omega
            · clear g3 g6 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g6 g7 g8 g9 g10 g11 g12 g13; omega
          · clear g3 g6 g7 g8 g9 g10 g11 g12 g13; omega
          · clear g3 g6 g7 g8 g9 g10 g11 g12 g13; omega
          · clear g3 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · rcases g4 with e192 | e193 | e194 | e195 | e196
        · rcases g8 with e197 | e198 | e199 | e200 | e201 | e202
          · clear g3 g5 g6 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g5 g6 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g5 g6 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g5 g6 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g5 g6 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g5 g6 g7 g9 g10 g11 g12 g13; omega
        · clear g3 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
    · clear g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
    · rcases g2 with e203 | e204 | e205 | e206
      · clear g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
    · rcases g2 with e207 | e208 | e209 | e210
      · rcases g5 with e211 | e212 | e213 | e214 | e215
        · rcases g6 with e216 | e217 | e218 | e219 | e220
          · clear g3 g4 g7 g8 g9 g10 g11 g12 g13; omega
          · clear g3 g4 g7 g8 g9 g10 g11 g12 g13; omega
          · clear g3 g4 g7 g8 g9 g10 g11 g12 g13; omega
          · clear g3 g4 g7 g8 g9 g10 g11 g12 g13; omega
          · clear g3 g4 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · rcases g5 with e221 | e222 | e223 | e224 | e225
        · rcases g6 with e226 | e227 | e228 | e229 | e230
          · clear g3 g4 g7 g8 g9 g10 g11 g12 g13; omega
          · clear g3 g4 g7 g8 g9 g10 g11 g12 g13; omega
          · rcases g8 with e231 | e232 | e233 | e234 | e235 | e236
            · rcases g11 with e237 | e238 | e239 | e240 | e241 | e242 | e243
              · rcases g13 with e244 | e245 | e246 | e247 | e248 | e249 | e250 | e251
                · clear g3 g4 g7 g9 g10 g12; omega
                · clear g3 g4 g7 g9 g10 g12; omega
                · clear g3 g4 g7 g9 g10 g12; omega
                · clear g3 g4 g7 g9 g10 g12; omega
                · clear g3 g4 g7 g9 g10 g12; omega
                · clear g3 g4 g7 g9 g10 g12; omega
                · clear g3 g4 g7 g9 g10 g12; omega
                · clear g3 g4 g7 g9 g10 g12; omega
              · clear g3 g4 g7 g9 g10 g12 g13; omega
              · clear g3 g4 g7 g9 g10 g12 g13; omega
              · clear g3 g4 g7 g9 g10 g12 g13; omega
              · clear g3 g4 g7 g9 g10 g12 g13; omega
              · clear g3 g4 g7 g9 g10 g12 g13; omega
              · clear g3 g4 g7 g9 g10 g12 g13; omega
            · rcases g7 with e252 | e253 | e254 | e255 | e256 | e257
              · clear g3 g4 g9 g10 g11 g12 g13; omega
              · clear g3 g4 g9 g10 g11 g12 g13; omega
              · clear g3 g4 g9 g10 g11 g12 g13; omega
              · clear g3 g4 g9 g10 g11 g12 g13; omega
              · clear g3 g4 g9 g10 g11 g12 g13; omega
              · clear g3 g4 g9 g10 g11 g12 g13; omega
            · clear g3 g4 g7 g9 g10 g11 g12 g13; omega
            · clear g3 g4 g7 g9 g10 g11 g12 g13; omega
            · clear g3 g4 g7 g9 g10 g11 g12 g13; omega
            · clear g3 g4 g7 g9 g10 g11 g12 g13; omega
          · rcases g7 with e258 | e259 | e260 | e261 | e262 | e263
            · rcases g8 with e264 | e265 | e266 | e267 | e268 | e269
              · clear g3 g4 g9 g10 g11 g12 g13; omega
              · clear g3 g4 g9 g10 g11 g12 g13; omega
              · clear g3 g4 g9 g10 g11 g12 g13; omega
              · clear g3 g4 g9 g10 g11 g12 g13; omega
              · rcases g10 with e270 | e271 | e272 | e273 | e274 | e275
                · clear g3 g4 g9 g11 g12 g13; omega
                · clear g3 g4 g9 g11 g12 g13; omega
                · clear g3 g4 g9 g11 g12 g13; omega
                · clear g3 g4 g9 g11 g12 g13; omega
                · clear g3 g4 g9 g11 g12 g13; omega
                · clear g3 g4 g9 g11 g12 g13; omega
              · clear g3 g4 g9 g10 g11 g12 g13; omega
            · clear g3 g4 g8 g9 g10 g11 g12 g13; omega
            · rcases g8 with e276 | e277 | e278 | e279 | e280 | e281
              · rcases g10 with e282 | e283 | e284 | e285 | e286 | e287
                · clear g3 g4 g9 g11 g12 g13; omega
                · clear g3 g4 g9 g11 g12 g13; omega
                · clear g3 g4 g9 g11 g12 g13; omega
                · clear g3 g4 g9 g11 g12 g13; omega
                · rcases g11 with e288 | e289 | e290 | e291 | e292 | e293 | e294
                  · rcases g13 with e295 | e296 | e297 | e298 | e299 | e300 | e301 | e302
                    · clear g3 g4 g9 g12; omega
                    · clear g3 g4 g9 g12; omega
                    · clear g3 g4 g9 g12; omega
                    · clear g3 g4 g9 g12; omega
                    · clear g3 g4 g9 g12; omega
                    · clear g3 g4 g9 g12; omega
                    · clear g3 g4 g9 g12; omega
                    · clear g3 g4 g9 g12; omega
                  · clear g3 g4 g9 g12 g13; omega
                  · clear g3 g4 g9 g12 g13; omega
                  · clear g3 g4 g9 g12 g13; omega
                  · clear g3 g4 g9 g12 g13; omega
                  · clear g3 g4 g9 g12 g13; omega
                  · clear g3 g4 g9 g12 g13; omega
                · clear g3 g4 g9 g11 g12 g13; omega
              · clear g3 g4 g9 g10 g11 g12 g13; omega
              · clear g3 g4 g9 g10 g11 g12 g13; omega
              · clear g3 g4 g9 g10 g11 g12 g13; omega
              · clear g3 g4 g9 g10 g11 g12 g13; omega
              · clear g3 g4 g9 g10 g11 g12 g13; omega
            · clear g3 g4 g8 g9 g10 g11 g12 g13; omega
            · clear g3 g4 g8 g9 g10 g11 g12 g13; omega
            · clear g3 g4 g8 g9 g10 g11 g12 g13; omega
          · clear g3 g4 g7 g8 g9 g10 g11 g12 g13; omega
        · rcases g10 with e303 | e304 | e305 | e306 | e307 | e308
          · rcases g12 with e309 | e310 | e311 | e312 | e313 | e314 | e315
            · rcases g7 with e316 | e317 | e318 | e319 | e320 | e321
              · clear g3 g4 g6 g8 g9 g11 g13; omega
              · clear g3 g4 g6 g8 g9 g11 g13; omega
              · clear g3 g4 g6 g8 g9 g11 g13; omega
              · clear g3 g4 g6 g8 g9 g11 g13; omega
              · rcases g6 with e322 | e323 | e324 | e325 | e326
                · rcases g9 with e327 | e328 | e329 | e330 | e331 | e332
                  · clear g3 g4 g8 g11 g13; omega
                  · clear g3 g4 g8 g11 g13; omega
                  · clear g3 g4 g8 g11 g13; omega
                  · clear g3 g4 g8 g11 g13; omega
                  · clear g3 g4 g8 g11 g13; omega
                  · clear g3 g4 g8 g11 g13; omega
                · clear g3 g4 g8 g9 g11 g13; omega
                · clear g3 g4 g8 g9 g11 g13; omega
                · clear g3 g4 g8 g9 g11 g13; omega
                · clear g3 g4 g8 g9 g11 g13; omega
              · clear g3 g4 g6 g8 g9 g11 g13; omega
            · clear g3 g4 g6 g7 g8 g9 g11 g13; omega
            · clear g3 g4 g6 g7 g8 g9 g11 g13; omega
            · clear g3 g4 g6 g7 g8 g9 g11 g13; omega
            · clear g3 g4 g6 g7 g8 g9 g11 g13; omega
            · clear g3 g4 g6 g7 g8 g9 g11 g13; omega
            · clear g3 g4 g6 g7 g8 g9 g11 g13; omega
          · clear g3 g4 g6 g7 g8 g9 g11 g12 g13; omega
          · clear g3 g4 g6 g7 g8 g9 g11 g12 g13; omega
          · clear g3 g4 g6 g7 g8 g9 g11 g12 g13; omega
          · clear g3 g4 g6 g7 g8 g9 g11 g12 g13; omega
          · clear g3 g4 g6 g7 g8 g9 g11 g12 g13; omega
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
        · rcases g6 with e333 | e334 | e335 | e336 | e337
          · rcases g8 with e338 | e339 | e340 | e341 | e342 | e343
            · rcases g9 with e344 | e345 | e346 | e347 | e348 | e349
              · clear g3 g4 g7 g10 g11 g12 g13; omega
              · clear g3 g4 g7 g10 g11 g12 g13; omega
              · rcases g10 with e350 | e351 | e352 | e353 | e354 | e355
                · clear g3 g4 g7 g11 g12 g13; omega
                · clear g3 g4 g7 g11 g12 g13; omega
                · clear g3 g4 g7 g11 g12 g13; omega
                · clear g3 g4 g7 g11 g12 g13; omega
                · clear g3 g4 g7 g11 g12 g13; omega
                · clear g3 g4 g7 g11 g12 g13; omega
              · clear g3 g4 g7 g10 g11 g12 g13; omega
              · clear g3 g4 g7 g10 g11 g12 g13; omega
              · clear g3 g4 g7 g10 g11 g12 g13; omega
            · clear g3 g4 g7 g9 g10 g11 g12 g13; omega
            · clear g3 g4 g7 g9 g10 g11 g12 g13; omega
            · clear g3 g4 g7 g9 g10 g11 g12 g13; omega
            · rcases g9 with e356 | e357 | e358 | e359 | e360 | e361
              · rcases g10 with e362 | e363 | e364 | e365 | e366 | e367
                · clear g3 g4 g7 g11 g12 g13; omega
                · clear g3 g4 g7 g11 g12 g13; omega
                · clear g3 g4 g7 g11 g12 g13; omega
                · clear g3 g4 g7 g11 g12 g13; omega
                · clear g3 g4 g7 g11 g12 g13; omega
                · clear g3 g4 g7 g11 g12 g13; omega
              · clear g3 g4 g7 g10 g11 g12 g13; omega
              · clear g3 g4 g7 g10 g11 g12 g13; omega
              · clear g3 g4 g7 g10 g11 g12 g13; omega
              · clear g3 g4 g7 g10 g11 g12 g13; omega
              · clear g3 g4 g7 g10 g11 g12 g13; omega
            · clear g3 g4 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g4 g7 g8 g9 g10 g11 g12 g13; omega
          · rcases g8 with e368 | e369 | e370 | e371 | e372 | e373
            · rcases g9 with e374 | e375 | e376 | e377 | e378 | e379
              · clear g3 g4 g7 g10 g11 g12 g13; omega
              · rcases g11 with e380 | e381 | e382 | e383 | e384 | e385 | e386
                · rcases g13 with e387 | e388 | e389 | e390 | e391 | e392 | e393 | e394
                  · clear g3 g4 g7 g10 g12; omega
                  · clear g3 g4 g7 g10 g12; omega
                  · clear g3 g4 g7 g10 g12; omega
                  · clear g3 g4 g7 g10 g12; omega
                  · clear g3 g4 g7 g10 g12; omega
                  · clear g3 g4 g7 g10 g12; omega
                  · clear g3 g4 g7 g10 g12; omega
                  · clear g3 g4 g7 g10 g12; omega
                · clear g3 g4 g7 g10 g12 g13; omega
                · clear g3 g4 g7 g10 g12 g13; omega
                · clear g3 g4 g7 g10 g12 g13; omega
                · clear g3 g4 g7 g10 g12 g13; omega
                · clear g3 g4 g7 g10 g12 g13; omega
                · clear g3 g4 g7 g10 g12 g13; omega
              · clear g3 g4 g7 g10 g11 g12 g13; omega
              · clear g3 g4 g7 g10 g11 g12 g13; omega
              · clear g3 g4 g7 g10 g11 g12 g13; omega
              · clear g3 g4 g7 g10 g11 g12 g13; omega
            · clear g3 g4 g7 g9 g10 g11 g12 g13; omega
            · clear g3 g4 g7 g9 g10 g11 g12 g13; omega
            · clear g3 g4 g7 g9 g10 g11 g12 g13; omega
            · clear g3 g4 g7 g9 g10 g11 g12 g13; omega
            · clear g3 g4 g7 g9 g10 g11 g12 g13; omega
          · clear g3 g4 g7 g8 g9 g10 g11 g12 g13; omega
          · clear g3 g4 g7 g8 g9 g10 g11 g12 g13; omega
        · clear g3 g4 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega
      · clear g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13; omega

theorem dsFamF {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < 3 → yv j < yv i) :
      (f 2 + yv 1 ≠ f 3 + yv 2) ∨
      (f 1 + yv 1 ≠ f 2 + yv 2 ∧ f 1 + yv 1 ≠ f 3 + yv 2) ∨
      (f 0 + yv 0 ≠ f 1 + yv 2 ∧ f 0 + yv 1 ≠ f 2 + yv 2 ∧ f 0 + yv 1 ≠ f 3 + yv 2) ∨
      (f 0 + yv 0 ≠ f 2 + yv 1 ∧ f 1 + yv 0 ≠ f 2 + yv 2 ∧ f 1 + yv 1 ≠ f 3 + yv 2) := by
  have f0 : f 0 < f 1 := hf (by norm_num)
  have f1 : f 1 < f 2 := hf (by norm_num)
  have f2 : f 2 < f 3 := hf (by norm_num)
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

theorem dsFamG {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < 4 → yv j < yv i) :
      (f 2 + yv 2 ≠ f 5 + yv 3 ∧ f 3 + yv 2 ≠ f 5 + yv 3 ∧ f 4 + yv 2 ≠ f 5 + yv 3) ∨
      (f 1 + yv 1 ≠ f 5 + yv 2 ∧ f 2 + yv 1 ≠ f 5 + yv 3 ∧ f 3 + yv 1 ≠ f 5 + yv 3 ∧ f 4 + yv 1 ≠ f 5 + yv 3) ∨
      (f 1 + yv 1 ≠ f 3 + yv 3 ∧ f 1 + yv 2 ≠ f 5 + yv 3 ∧ f 2 + yv 1 ≠ f 3 + yv 3 ∧ f 2 + yv 2 ≠ f 5 + yv 3 ∧ f 4 + yv 2 ≠ f 5 + yv 3) ∨
      (f 1 + yv 2 ≠ f 2 + yv 3 ∧ f 1 + yv 1 ≠ f 5 + yv 3 ∧ f 2 + yv 1 ≠ f 5 + yv 2 ∧ f 3 + yv 1 ≠ f 5 + yv 3 ∧ f 4 + yv 1 ≠ f 5 + yv 3) ∨
      (f 0 + yv 0 ≠ f 3 + yv 1 ∧ f 1 + yv 0 ≠ f 3 + yv 3 ∧ f 1 + yv 2 ≠ f 5 + yv 3 ∧ f 2 + yv 0 ≠ f 3 + yv 3 ∧ f 2 + yv 2 ≠ f 5 + yv 3 ∧ f 4 + yv 2 ≠ f 5 + yv 3) ∨
      (f 1 + yv 1 ≠ f 4 + yv 3 ∧ f 1 + yv 2 ≠ f 5 + yv 3 ∧ f 2 + yv 1 ≠ f 4 + yv 3 ∧ f 2 + yv 2 ≠ f 5 + yv 3 ∧ f 3 + yv 1 ≠ f 4 + yv 3 ∧ f 3 + yv 2 ≠ f 5 + yv 3) ∨
      (f 0 + yv 0 ≠ f 1 + yv 3 ∧ f 0 + yv 2 ≠ f 2 + yv 3 ∧ f 0 + yv 1 ≠ f 5 + yv 3 ∧ f 2 + yv 1 ≠ f 5 + yv 2 ∧ f 3 + yv 1 ≠ f 5 + yv 3 ∧ f 4 + yv 1 ≠ f 5 + yv 3) ∨
      (f 0 + yv 0 ≠ f 4 + yv 1 ∧ f 1 + yv 0 ≠ f 4 + yv 3 ∧ f 1 + yv 2 ≠ f 5 + yv 3 ∧ f 2 + yv 0 ≠ f 4 + yv 3 ∧ f 2 + yv 2 ≠ f 5 + yv 3 ∧ f 3 + yv 0 ≠ f 4 + yv 3 ∧ f 3 + yv 2 ≠ f 5 + yv 3) ∨
      (f 0 + yv 0 ≠ f 3 + yv 2 ∧ f 0 + yv 1 ≠ f 5 + yv 2 ∧ f 1 + yv 0 ≠ f 3 + yv 3 ∧ f 1 + yv 1 ≠ f 5 + yv 3 ∧ f 2 + yv 0 ≠ f 3 + yv 3 ∧ f 2 + yv 1 ≠ f 5 + yv 3 ∧ f 4 + yv 1 ≠ f 5 + yv 3) ∨
      (f 0 + yv 0 ≠ f 2 + yv 3 ∧ f 0 + yv 1 ≠ f 4 + yv 3 ∧ f 0 + yv 2 ≠ f 5 + yv 3 ∧ f 1 + yv 0 ≠ f 2 + yv 3 ∧ f 1 + yv 1 ≠ f 4 + yv 3 ∧ f 1 + yv 2 ≠ f 5 + yv 3 ∧ f 3 + yv 1 ≠ f 4 + yv 3 ∧ f 3 + yv 2 ≠ f 5 + yv 3) := by
  have f0 : f 0 < f 1 := hf (by norm_num)
  have f1 : f 1 < f 2 := hf (by norm_num)
  have f2 : f 2 < f 3 := hf (by norm_num)
  have f3 : f 3 < f 4 := hf (by norm_num)
  have f4 : f 4 < f 5 := hf (by norm_num)
  have y0 : yv 1 < yv 0 := hy 0 1 (by norm_num) (by norm_num)
  have y1 : yv 2 < yv 1 := hy 1 2 (by norm_num) (by norm_num)
  have y2 : yv 3 < yv 2 := hy 2 3 (by norm_num) (by norm_num)
  by_contra hc
  simp only [not_or, not_and_or, ne_eq, not_not] at hc
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hc
  rcases g0 with e1 | e2 | e3
  · rcases g1 with e4 | e5 | e6 | e7
    · rcases g3 with e8 | e9 | e10 | e11 | e12
      · rcases g8 with e13 | e14 | e15 | e16 | e17 | e18 | e19
        · rcases g6 with e20 | e21 | e22 | e23 | e24 | e25
          · clear g2 g4 g5 g7 g9; omega
          · clear g2 g4 g5 g7 g9; omega
          · rcases g9 with e26 | e27 | e28 | e29 | e30 | e31 | e32 | e33
            · clear g2 g4 g5 g7; omega
            · clear g2 g4 g5 g7; omega
            · clear g2 g4 g5 g7; omega
            · clear g2 g4 g5 g7; omega
            · clear g2 g4 g5 g7; omega
            · clear g2 g4 g5 g7; omega
            · clear g2 g4 g5 g7; omega
            · clear g2 g4 g5 g7; omega
          · clear g2 g4 g5 g7 g9; omega
          · clear g2 g4 g5 g7 g9; omega
          · clear g2 g4 g5 g7 g9; omega
        · clear g2 g4 g5 g6 g7 g9; omega
        · clear g2 g4 g5 g6 g7 g9; omega
        · clear g2 g4 g5 g6 g7 g9; omega
        · clear g2 g4 g5 g6 g7 g9; omega
        · clear g2 g4 g5 g6 g7 g9; omega
        · clear g2 g4 g5 g6 g7 g9; omega
      · clear g2 g4 g5 g6 g7 g8 g9; omega
      · clear g2 g4 g5 g6 g7 g8 g9; omega
      · clear g2 g4 g5 g6 g7 g8 g9; omega
      · clear g2 g4 g5 g6 g7 g8 g9; omega
    · clear g2 g3 g4 g5 g6 g7 g8 g9; omega
    · clear g2 g3 g4 g5 g6 g7 g8 g9; omega
    · clear g2 g3 g4 g5 g6 g7 g8 g9; omega
  · rcases g1 with e34 | e35 | e36 | e37
    · rcases g2 with e38 | e39 | e40 | e41 | e42
      · clear g3 g4 g5 g6 g7 g8 g9; omega
      · clear g3 g4 g5 g6 g7 g8 g9; omega
      · clear g3 g4 g5 g6 g7 g8 g9; omega
      · clear g3 g4 g5 g6 g7 g8 g9; omega
      · clear g3 g4 g5 g6 g7 g8 g9; omega
    · rcases g2 with e43 | e44 | e45 | e46 | e47
      · rcases g3 with e48 | e49 | e50 | e51 | e52
        · rcases g4 with e53 | e54 | e55 | e56 | e57 | e58
          · rcases g6 with e59 | e60 | e61 | e62 | e63 | e64
            · clear g5 g7 g8 g9; omega
            · clear g5 g7 g8 g9; omega
            · clear g5 g7 g8 g9; omega
            · clear g5 g7 g8 g9; omega
            · clear g5 g7 g8 g9; omega
            · clear g5 g7 g8 g9; omega
          · clear g5 g6 g7 g8 g9; omega
          · clear g5 g6 g7 g8 g9; omega
          · clear g5 g6 g7 g8 g9; omega
          · clear g5 g6 g7 g8 g9; omega
          · clear g5 g6 g7 g8 g9; omega
        · clear g4 g5 g6 g7 g8 g9; omega
        · clear g4 g5 g6 g7 g8 g9; omega
        · clear g4 g5 g6 g7 g8 g9; omega
        · clear g4 g5 g6 g7 g8 g9; omega
      · clear g3 g4 g5 g6 g7 g8 g9; omega
      · clear g3 g4 g5 g6 g7 g8 g9; omega
      · clear g3 g4 g5 g6 g7 g8 g9; omega
      · clear g3 g4 g5 g6 g7 g8 g9; omega
    · clear g2 g3 g4 g5 g6 g7 g8 g9; omega
    · clear g2 g3 g4 g5 g6 g7 g8 g9; omega
  · rcases g1 with e65 | e66 | e67 | e68
    · rcases g5 with e69 | e70 | e71 | e72 | e73 | e74
      · clear g2 g3 g4 g6 g7 g8 g9; omega
      · clear g2 g3 g4 g6 g7 g8 g9; omega
      · clear g2 g3 g4 g6 g7 g8 g9; omega
      · clear g2 g3 g4 g6 g7 g8 g9; omega
      · clear g2 g3 g4 g6 g7 g8 g9; omega
      · clear g2 g3 g4 g6 g7 g8 g9; omega
    · rcases g3 with e75 | e76 | e77 | e78 | e79
      · rcases g5 with e80 | e81 | e82 | e83 | e84 | e85
        · rcases g6 with e86 | e87 | e88 | e89 | e90 | e91
          · rcases g7 with e92 | e93 | e94 | e95 | e96 | e97 | e98
            · clear g2 g4 g8 g9; omega
            · clear g2 g4 g8 g9; omega
            · clear g2 g4 g8 g9; omega
            · clear g2 g4 g8 g9; omega
            · clear g2 g4 g8 g9; omega
            · clear g2 g4 g8 g9; omega
            · clear g2 g4 g8 g9; omega
          · clear g2 g4 g7 g8 g9; omega
          · clear g2 g4 g7 g8 g9; omega
          · clear g2 g4 g7 g8 g9; omega
          · clear g2 g4 g7 g8 g9; omega
          · clear g2 g4 g7 g8 g9; omega
        · clear g2 g4 g6 g7 g8 g9; omega
        · clear g2 g4 g6 g7 g8 g9; omega
        · clear g2 g4 g6 g7 g8 g9; omega
        · clear g2 g4 g6 g7 g8 g9; omega
        · clear g2 g4 g6 g7 g8 g9; omega
      · clear g2 g4 g5 g6 g7 g8 g9; omega
      · clear g2 g4 g5 g6 g7 g8 g9; omega
      · clear g2 g4 g5 g6 g7 g8 g9; omega
      · clear g2 g4 g5 g6 g7 g8 g9; omega
    · rcases g5 with e99 | e100 | e101 | e102 | e103 | e104
      · rcases g7 with e105 | e106 | e107 | e108 | e109 | e110 | e111
        · rcases g8 with e112 | e113 | e114 | e115 | e116 | e117 | e118
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
        · clear g2 g3 g4 g6 g8 g9; omega
        · clear g2 g3 g4 g6 g8 g9; omega
        · clear g2 g3 g4 g6 g8 g9; omega
        · clear g2 g3 g4 g6 g8 g9; omega
        · clear g2 g3 g4 g6 g8 g9; omega
        · clear g2 g3 g4 g6 g8 g9; omega
      · clear g2 g3 g4 g6 g7 g8 g9; omega
      · rcases g7 with e119 | e120 | e121 | e122 | e123 | e124 | e125
        · rcases g8 with e126 | e127 | e128 | e129 | e130 | e131 | e132
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
        · rcases g8 with e133 | e134 | e135 | e136 | e137 | e138 | e139
          · rcases g9 with e140 | e141 | e142 | e143 | e144 | e145 | e146 | e147
            · clear g2 g3 g4 g6; omega
            · clear g2 g3 g4 g6; omega
            · clear g2 g3 g4 g6; omega
            · clear g2 g3 g4 g6; omega
            · clear g2 g3 g4 g6; omega
            · clear g2 g3 g4 g6; omega
            · clear g2 g3 g4 g6; omega
            · clear g2 g3 g4 g6; omega
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
          · clear g2 g3 g4 g6 g9; omega
        · clear g2 g3 g4 g6 g8 g9; omega
        · clear g2 g3 g4 g6 g8 g9; omega
        · clear g2 g3 g4 g6 g8 g9; omega
        · clear g2 g3 g4 g6 g8 g9; omega
        · clear g2 g3 g4 g6 g8 g9; omega
      · clear g2 g3 g4 g6 g7 g8 g9; omega
      · clear g2 g3 g4 g6 g7 g8 g9; omega
      · clear g2 g3 g4 g6 g7 g8 g9; omega
    · clear g2 g3 g4 g5 g6 g7 g8 g9; omega

theorem dsFamH {f yv : ℕ → ℕ} (hf : StrictMono f)
    (hy : ∀ i j, i < j → j < 4 → yv j < yv i) :
      (f 3 + yv 2 ≠ f 5 + yv 3 ∧ f 4 + yv 2 ≠ f 5 + yv 3) ∨
      (f 2 + yv 2 ≠ f 3 + yv 3 ∧ f 2 + yv 2 ≠ f 5 + yv 3 ∧ f 4 + yv 2 ≠ f 5 + yv 3) ∨
      (f 2 + yv 2 ≠ f 4 + yv 3 ∧ f 2 + yv 2 ≠ f 5 + yv 3 ∧ f 3 + yv 2 ≠ f 4 + yv 3 ∧ f 3 + yv 2 ≠ f 5 + yv 3) ∨
      (f 1 + yv 1 ≠ f 2 + yv 3 ∧ f 1 + yv 2 ≠ f 4 + yv 3 ∧ f 1 + yv 2 ≠ f 5 + yv 3 ∧ f 3 + yv 2 ≠ f 4 + yv 3 ∧ f 3 + yv 2 ≠ f 5 + yv 3) ∨
      (f 1 + yv 1 ≠ f 4 + yv 2 ∧ f 2 + yv 1 ≠ f 4 + yv 3 ∧ f 2 + yv 2 ≠ f 5 + yv 3 ∧ f 3 + yv 1 ≠ f 4 + yv 3 ∧ f 3 + yv 2 ≠ f 5 + yv 3) ∨
      (f 1 + yv 1 ≠ f 3 + yv 3 ∧ f 1 + yv 2 ≠ f 4 + yv 3 ∧ f 1 + yv 2 ≠ f 5 + yv 3 ∧ f 2 + yv 1 ≠ f 3 + yv 3 ∧ f 2 + yv 2 ≠ f 4 + yv 3 ∧ f 2 + yv 2 ≠ f 5 + yv 3) ∨
      (f 0 + yv 0 ≠ f 1 + yv 3 ∧ f 0 + yv 1 ≠ f 3 + yv 3 ∧ f 0 + yv 2 ≠ f 4 + yv 3 ∧ f 0 + yv 2 ≠ f 5 + yv 3 ∧ f 2 + yv 1 ≠ f 3 + yv 3 ∧ f 2 + yv 2 ≠ f 4 + yv 3 ∧ f 2 + yv 2 ≠ f 5 + yv 3) ∨
      (f 0 + yv 0 ≠ f 3 + yv 1 ∧ f 1 + yv 0 ≠ f 3 + yv 3 ∧ f 1 + yv 2 ≠ f 4 + yv 3 ∧ f 1 + yv 2 ≠ f 5 + yv 3 ∧ f 2 + yv 0 ≠ f 3 + yv 3 ∧ f 2 + yv 2 ≠ f 4 + yv 3 ∧ f 2 + yv 2 ≠ f 5 + yv 3) := by
  have f0 : f 0 < f 1 := hf (by norm_num)
  have f1 : f 1 < f 2 := hf (by norm_num)
  have f2 : f 2 < f 3 := hf (by norm_num)
  have f3 : f 3 < f 4 := hf (by norm_num)
  have f4 : f 4 < f 5 := hf (by norm_num)
  have y0 : yv 1 < yv 0 := hy 0 1 (by norm_num) (by norm_num)
  have y1 : yv 2 < yv 1 := hy 1 2 (by norm_num) (by norm_num)
  have y2 : yv 3 < yv 2 := hy 2 3 (by norm_num) (by norm_num)
  by_contra hc
  simp only [not_or, not_and_or, ne_eq, not_not] at hc
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := hc
  rcases g0 with e1 | e2
  · rcases g1 with e3 | e4 | e5
    · rcases g5 with e6 | e7 | e8 | e9 | e10 | e11
      · rcases g6 with e12 | e13 | e14 | e15 | e16 | e17 | e18
        · rcases g7 with e19 | e20 | e21 | e22 | e23 | e24 | e25
          · clear g2 g3 g4; omega
          · clear g2 g3 g4; omega
          · clear g2 g3 g4; omega
          · clear g2 g3 g4; omega
          · clear g2 g3 g4; omega
          · clear g2 g3 g4; omega
          · clear g2 g3 g4; omega
        · clear g2 g3 g4 g7; omega
        · clear g2 g3 g4 g7; omega
        · clear g2 g3 g4 g7; omega
        · clear g2 g3 g4 g7; omega
        · clear g2 g3 g4 g7; omega
        · clear g2 g3 g4 g7; omega
      · clear g2 g3 g4 g6 g7; omega
      · clear g2 g3 g4 g6 g7; omega
      · clear g2 g3 g4 g6 g7; omega
      · clear g2 g3 g4 g6 g7; omega
      · clear g2 g3 g4 g6 g7; omega
    · clear g2 g3 g4 g5 g6 g7; omega
    · clear g2 g3 g4 g5 g6 g7; omega
  · rcases g2 with e26 | e27 | e28 | e29
    · rcases g3 with e30 | e31 | e32 | e33 | e34
      · rcases g4 with e35 | e36 | e37 | e38 | e39
        · clear g1 g5 g6 g7; omega
        · clear g1 g5 g6 g7; omega
        · clear g1 g5 g6 g7; omega
        · clear g1 g5 g6 g7; omega
        · clear g1 g5 g6 g7; omega
      · clear g1 g4 g5 g6 g7; omega
      · clear g1 g4 g5 g6 g7; omega
      · clear g1 g4 g5 g6 g7; omega
      · clear g1 g4 g5 g6 g7; omega
    · clear g1 g3 g4 g5 g6 g7; omega
    · rcases g4 with e40 | e41 | e42 | e43 | e44
      · rcases g5 with e45 | e46 | e47 | e48 | e49 | e50
        · clear g1 g3 g6 g7; omega
        · clear g1 g3 g6 g7; omega
        · clear g1 g3 g6 g7; omega
        · clear g1 g3 g6 g7; omega
        · clear g1 g3 g6 g7; omega
        · clear g1 g3 g6 g7; omega
      · rcases g5 with e51 | e52 | e53 | e54 | e55 | e56
        · rcases g6 with e57 | e58 | e59 | e60 | e61 | e62 | e63
          · rcases g7 with e64 | e65 | e66 | e67 | e68 | e69 | e70
            · clear g1 g3; omega
            · clear g1 g3; omega
            · clear g1 g3; omega
            · clear g1 g3; omega
            · clear g1 g3; omega
            · clear g1 g3; omega
            · clear g1 g3; omega
          · clear g1 g3 g7; omega
          · clear g1 g3 g7; omega
          · clear g1 g3 g7; omega
          · clear g1 g3 g7; omega
          · clear g1 g3 g7; omega
          · clear g1 g3 g7; omega
        · clear g1 g3 g6 g7; omega
        · clear g1 g3 g6 g7; omega
        · clear g1 g3 g6 g7; omega
        · clear g1 g3 g6 g7; omega
        · clear g1 g3 g6 g7; omega
      · clear g1 g3 g5 g6 g7; omega
      · clear g1 g3 g5 g6 g7; omega
      · clear g1 g3 g5 g6 g7; omega
    · clear g1 g3 g4 g5 g6 g7; omega

end SevenFifths
