import SFDsFam

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace Sp2

def pp (r : ℕ) : ℕ := [0, 1, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [3, 4].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 3, 4].getD p 0
def rc (p : ℕ) : ℕ := [1, 2, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 0, 1].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 0, 1, 1].getD r 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 5 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 5, ∀ j < lk r, ls r + j < 2 ∧ lc (ls r + j) = r := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 4, 3].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 5 2 2 3 1 1 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 3, 4, 2].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 5 2 2 3 1 1 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 4, 2, 3].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 5 2 2 3 1 1 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 5 2 2 3 1 1 pp lc τ π ∧
      ∀ r < 5, ∀ r' < 5, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamB hf hy with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(3, 4)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(2, 3), (2, 4)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(2, 4), (3, 4)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (5 + 4 - 1) (4 + 2 + 2 - 1 - 1) 4 5 2 pp lc :=
  coreW (T := 3) (P := 2) (b := 1) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Sp2

namespace Sp3

def pp (r : ℕ) : ℕ := [0, 1, 2, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [3, 4].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 4].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 2, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 0, 1].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 0, 1, 1].getD r 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 5 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 5, ∀ j < lk r, ls r + j < 2 ∧ lc (ls r + j) = r := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 4, 3].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 3, 2].getD k 0
theorem ok0 : WordOK 4 5 2 2 3 1 1 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 3, 4, 2].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 3, 2, 2].getD k 0
theorem ok1 : WordOK 4 5 2 2 3 1 1 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 2, 3, 4, 1].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 3, 1, 2, 2].getD k 0
theorem ok2 : WordOK 4 5 2 2 3 1 1 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 3, 1, 4, 2].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w3 (k : ℕ) : ℕ := [0, 2, 3, 1, 2].getD k 0
theorem ok3 : WordOK 4 5 2 2 3 1 1 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 5 2 2 3 1 1 pp lc τ π ∧
      ∀ r < 5, ∀ r' < 5, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamC hf hy with c | c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(3, 4)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(2, 3), (2, 4)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(1, 2), (1, 3), (1, 4)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(1, 3), (2, 3), (2, 4)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2

theorem core : CoreP (5 + 4 - 1) (4 + 2 + 2 - 1 - 1) 4 5 2 pp lc :=
  coreW (T := 3) (P := 2) (b := 1) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Sp3

namespace Sp4

def pp (r : ℕ) : ℕ := [0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [2, 3, 3].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 1].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 1, 2].getD r 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 4 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 4, ∀ j < lk r, ls r + j < 3 ∧ lc (ls r + j) = r := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 3, 2].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 4 3 2 2 1 1 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 2, 3, 1].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 4 3 2 2 1 1 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [1, 2, 3, 0].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [3, 0, 1, 2].getD k 0
theorem ok2 : WordOK 4 4 3 2 2 1 1 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t3 (r : ℕ) : ℕ := [2, 0, 3, 1].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w3 (k : ℕ) : ℕ := [1, 3, 0, 2].getD k 0
theorem ok3 : WordOK 4 4 3 2 2 1 1 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 4 3 2 2 1 1 pp lc τ π ∧
      ∀ r < 4, ∀ r' < 4, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamD hf hy with c | c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(2, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(1, 2), (1, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(0, 1), (0, 2), (0, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(0, 2), (1, 2), (1, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2

theorem core : CoreP (4 + 4 - 1) (4 + 3 + 2 - 1 - 1) 4 4 3 pp lc :=
  coreW (T := 2) (P := 2) (b := 1) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Sp4

namespace Sp5

def pp (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD r 0
def lc (l : ℕ) : ℕ := [4, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 0, 0, 1].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 0, 0, 1, 1].getD r 0
theorem tP : ∀ p < 6, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 2 ∧ lc (ls r + j) = r := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 3, 5, 4, 2].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 5, 2, 4, 3].getD k 0
theorem ok0 : WordOK 6 6 2 2 4 2 1 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 4, 5, 2, 3].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 4, 5, 2, 3].getD k 0
theorem ok1 : WordOK 6 6 2 2 4 2 1 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 5, 2, 4, 3].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 3, 5, 4, 2].getD k 0
theorem ok2 : WordOK 6 6 2 2 4 2 1 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 2, 3, 5, 4, 1].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w3 (k : ℕ) : ℕ := [0, 5, 1, 2, 4, 3].getD k 0
theorem ok3 : WordOK 6 6 2 2 4 2 1 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t4 (r : ℕ) : ℕ := [0, 2, 4, 5, 1, 3].getD r 0
def p4 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w4 (k : ℕ) : ℕ := [0, 4, 1, 5, 2, 3].getD k 0
theorem ok4 : WordOK 6 6 2 2 4 2 1 pp lc t4 p4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t5 (r : ℕ) : ℕ := [0, 1, 4, 5, 3, 2].getD r 0
def p5 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w5 (k : ℕ) : ℕ := [0, 1, 5, 4, 2, 3].getD k 0
theorem ok5 : WordOK 6 6 2 2 4 2 1 pp lc t5 p5 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t6 (r : ℕ) : ℕ := [0, 1, 5, 3, 4, 2].getD r 0
def p6 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w6 (k : ℕ) : ℕ := [0, 1, 5, 3, 4, 2].getD k 0
theorem ok6 : WordOK 6 6 2 2 4 2 1 pp lc t6 p6 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t7 (r : ℕ) : ℕ := [0, 2, 4, 5, 3, 1].getD r 0
def p7 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w7 (k : ℕ) : ℕ := [0, 5, 1, 4, 2, 3].getD k 0
theorem ok7 : WordOK 6 6 2 2 4 2 1 pp lc t7 p7 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t8 (r : ℕ) : ℕ := [0, 3, 4, 5, 1, 2].getD r 0
def p8 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w8 (k : ℕ) : ℕ := [0, 4, 5, 1, 2, 3].getD k 0
theorem ok8 : WordOK 6 6 2 2 4 2 1 pp lc t8 p8 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t9 (r : ℕ) : ℕ := [0, 4, 1, 5, 3, 2].getD r 0
def p9 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w9 (k : ℕ) : ℕ := [0, 2, 5, 4, 1, 3].getD k 0
theorem ok9 : WordOK 6 6 2 2 4 2 1 pp lc t9 p9 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t10 (r : ℕ) : ℕ := [0, 3, 5, 1, 4, 2].getD r 0
def p10 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w10 (k : ℕ) : ℕ := [0, 3, 5, 1, 4, 2].getD k 0
theorem ok10 : WordOK 6 6 2 2 4 2 1 pp lc t10 p10 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t11 (r : ℕ) : ℕ := [3, 0, 4, 5, 1, 2].getD r 0
def p11 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w11 (k : ℕ) : ℕ := [1, 4, 5, 0, 2, 3].getD k 0
theorem ok11 : WordOK 6 6 2 2 4 2 1 pp lc t11 p11 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t12 (r : ℕ) : ℕ := [0, 3, 5, 2, 4, 1].getD r 0
def p12 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w12 (k : ℕ) : ℕ := [0, 5, 3, 1, 4, 2].getD k 0
theorem ok12 : WordOK 6 6 2 2 4 2 1 pp lc t12 p12 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t13 (r : ℕ) : ℕ := [3, 4, 0, 5, 1, 2].getD r 0
def p13 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w13 (k : ℕ) : ℕ := [2, 4, 5, 0, 1, 3].getD k 0
theorem ok13 : WordOK 6 6 2 2 4 2 1 pp lc t13 p13 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 6 → yv j < yv i) →
    ∃ τ π, WordOK 6 6 2 2 4 2 1 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamE hf hy with c | c | c | c | c | c | c | c | c | c | c | c | c | c
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(2, 3), (2, 4), (2, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(2, 4), (2, 5), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(2, 5), (3, 4), (3, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(1, 2), (1, 3), (1, 4), (1, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t4, p4, word_of hf hy ok4 (w := w4) (by decide) (by decide) [(1, 2), (1, 4), (1, 5), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t5, p5, word_of hf hy ok5 (w := w5) (by decide) (by decide) [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t6, p6, word_of hf hy ok6 (w := w6) (by decide) (by decide) [(2, 3), (2, 4), (2, 5), (3, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    refine ⟨t7, p7, word_of hf hy ok7 (w := w7) (by decide) (by decide) [(1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    refine ⟨t8, p8, word_of hf hy ok8 (w := w8) (by decide) (by decide) [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    refine ⟨t9, p9, word_of hf hy ok9 (w := w9) (by decide) (by decide) [(1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    refine ⟨t10, p10, word_of hf hy ok10 (w := w10) (by decide) (by decide) [(1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
  · obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := c
    refine ⟨t11, p11, word_of hf hy ok11 (w := w11) (by decide) (by decide) [(0, 3), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
  · obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := c
    refine ⟨t12, p12, word_of hf hy ok12 (w := w12) (by decide) (by decide) [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
  · obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := c
    refine ⟨t13, p13, word_of hf hy ok13 (w := w13) (by decide) (by decide) [(0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7

theorem core : CoreP (6 + 6 - 2) (6 + 2 + 2 - 1 - 1) 6 6 2 pp lc :=
  coreW (T := 4) (P := 2) (b := 2) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Sp5

namespace Sp6

def pp (r : ℕ) : ℕ := [0, 1, 1, 2].getD r 0
def lc (l : ℕ) : ℕ := [1, 2, 2, 3].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 3].getD p 0
def rc (p : ℕ) : ℕ := [1, 2, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 1, 3].getD r 0
def lk (r : ℕ) : ℕ := [0, 1, 2, 1].getD r 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 4 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 4, ∀ j < lk r, ls r + j < 4 ∧ lc (ls r + j) = r := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 3, 2].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 1].getD k 0
theorem ok0 : WordOK 3 4 4 3 1 1 1 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 2, 3, 1].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w1 (k : ℕ) : ℕ := [0, 2, 1, 1].getD k 0
theorem ok1 : WordOK 3 4 4 3 1 1 1 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [1, 2, 3, 0].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w2 (k : ℕ) : ℕ := [2, 0, 1, 1].getD k 0
theorem ok2 : WordOK 3 4 4 3 1 1 1 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t3 (r : ℕ) : ℕ := [2, 0, 3, 1].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w3 (k : ℕ) : ℕ := [1, 2, 0, 1].getD k 0
theorem ok3 : WordOK 3 4 4 3 1 1 1 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 4 4 3 1 1 1 pp lc τ π ∧
      ∀ r < 4, ∀ r' < 4, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamF hf hy with c | c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(2, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(1, 2), (1, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(0, 1), (0, 2), (0, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(0, 2), (1, 2), (1, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2

theorem core : CoreP (4 + 3 - 1) (3 + 4 + 3 - 1 - 1) 3 4 4 pp lc :=
  coreW (T := 1) (P := 3) (b := 1) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Sp6

namespace Sp7

def pp (r : ℕ) : ℕ := [0, 1, 1, 2].getD r 0
def lc (l : ℕ) : ℕ := [1, 2, 3, 3].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 3].getD p 0
def rc (p : ℕ) : ℕ := [1, 2, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 1, 2].getD r 0
def lk (r : ℕ) : ℕ := [0, 1, 1, 2].getD r 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 4 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 4, ∀ j < lk r, ls r + j < 4 ∧ lc (ls r + j) = r := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 3, 2].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 1].getD k 0
theorem ok0 : WordOK 3 4 4 3 1 1 1 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 2, 3, 1].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w1 (k : ℕ) : ℕ := [0, 2, 1, 1].getD k 0
theorem ok1 : WordOK 3 4 4 3 1 1 1 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [1, 2, 3, 0].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w2 (k : ℕ) : ℕ := [2, 0, 1, 1].getD k 0
theorem ok2 : WordOK 3 4 4 3 1 1 1 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t3 (r : ℕ) : ℕ := [2, 0, 3, 1].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w3 (k : ℕ) : ℕ := [1, 2, 0, 1].getD k 0
theorem ok3 : WordOK 3 4 4 3 1 1 1 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 4 4 3 1 1 1 pp lc τ π ∧
      ∀ r < 4, ∀ r' < 4, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamF hf hy with c | c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(2, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(1, 2), (1, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(0, 1), (0, 2), (0, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(0, 2), (1, 2), (1, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2

theorem core : CoreP (4 + 3 - 1) (3 + 4 + 3 - 1 - 1) 3 4 4 pp lc :=
  coreW (T := 1) (P := 3) (b := 1) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Sp7

namespace Sp8

def pp (r : ℕ) : ℕ := [0, 1, 2, 3, 3, 3].getD r 0
def lc (l : ℕ) : ℕ := [2, 3, 4, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 3].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 1, 2, 3].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 1, 1, 1, 1].getD r 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 4 ∧ lc (ls r + j) = r := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 5, 2, 3, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 3, 3, 3, 2].getD k 0
theorem ok0 : WordOK 4 6 4 4 2 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 5, 1, 2, 3, 4].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 2, 3, 3, 3, 1].getD k 0
theorem ok1 : WordOK 4 6 4 4 2 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 3, 5, 1, 2, 4].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 3, 3, 1, 3, 2].getD k 0
theorem ok2 : WordOK 4 6 4 4 2 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 5, 2, 1, 3, 4].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w3 (k : ℕ) : ℕ := [0, 3, 2, 3, 3, 1].getD k 0
theorem ok3 : WordOK 4 6 4 4 2 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t4 (r : ℕ) : ℕ := [3, 0, 5, 1, 2, 4].getD r 0
def p4 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w4 (k : ℕ) : ℕ := [1, 3, 3, 0, 3, 2].getD k 0
theorem ok4 : WordOK 4 6 4 4 2 1 2 pp lc t4 p4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t5 (r : ℕ) : ℕ := [0, 4, 5, 1, 2, 3].getD r 0
def p5 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w5 (k : ℕ) : ℕ := [0, 3, 3, 3, 1, 2].getD k 0
theorem ok5 : WordOK 4 6 4 4 2 1 2 pp lc t5 p5 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t6 (r : ℕ) : ℕ := [1, 5, 2, 0, 3, 4].getD r 0
def p6 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w6 (k : ℕ) : ℕ := [3, 0, 2, 3, 3, 1].getD k 0
theorem ok6 : WordOK 4 6 4 4 2 1 2 pp lc t6 p6 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 0, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [1, 0, 2, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t7 (r : ℕ) : ℕ := [4, 0, 5, 1, 2, 3].getD r 0
def p7 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w7 (k : ℕ) : ℕ := [1, 3, 3, 3, 0, 2].getD k 0
theorem ok7 : WordOK 4 6 4 4 2 1 2 pp lc t7 p7 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t8 (r : ℕ) : ℕ := [3, 5, 0, 1, 2, 4].getD r 0
def p8 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w8 (k : ℕ) : ℕ := [2, 3, 3, 0, 3, 1].getD k 0
theorem ok8 : WordOK 4 6 4 4 2 1 2 pp lc t8 p8 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 0, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t9 (r : ℕ) : ℕ := [2, 4, 5, 0, 1, 3].getD r 0
def p9 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w9 (k : ℕ) : ℕ := [3, 3, 0, 3, 1, 2].getD k 0
theorem ok9 : WordOK 4 6 4 4 2 1 2 pp lc t9 p9 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 0, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [2, 0, 1, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 6 4 4 2 1 2 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamG hf hy with c | c | c | c | c | c | c | c | c | c
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(2, 5), (3, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(1, 5), (2, 5), (3, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(1, 3), (1, 5), (2, 3), (2, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(1, 2), (1, 5), (2, 5), (3, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    refine ⟨t4, p4, word_of hf hy ok4 (w := w4) (by decide) (by decide) [(0, 3), (1, 3), (1, 5), (2, 3), (2, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    refine ⟨t5, p5, word_of hf hy ok5 (w := w5) (by decide) (by decide) [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    refine ⟨t6, p6, word_of hf hy ok6 (w := w6) (by decide) (by decide) [(0, 1), (0, 2), (0, 5), (2, 5), (3, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
  · obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := c
    refine ⟨t7, p7, word_of hf hy ok7 (w := w7) (by decide) (by decide) [(0, 4), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
  · obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := c
    refine ⟨t8, p8, word_of hf hy ok8 (w := w8) (by decide) (by decide) [(0, 3), (0, 5), (1, 3), (1, 5), (2, 3), (2, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
  · obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := c
    refine ⟨t9, p9, word_of hf hy ok9 (w := w9) (by decide) (by decide) [(0, 2), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7

theorem core : CoreP (6 + 4 - 1) (4 + 4 + 4 - 1 - 2) 4 6 4 pp lc :=
  coreW (T := 2) (P := 4) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Sp8

namespace Sp9

def pp (r : ℕ) : ℕ := [0, 1, 2, 2, 3, 3].getD r 0
def lc (l : ℕ) : ℕ := [2, 3, 4, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 4].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 2, 2].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 1, 2, 3].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 1, 1, 1, 1].getD r 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 4 ∧ lc (ls r + j) = r := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 5, 3, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 3, 3, 2].getD k 0
theorem ok0 : WordOK 4 6 4 4 2 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 3, 5, 2, 4].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 3, 2, 3, 2].getD k 0
theorem ok1 : WordOK 4 6 4 4 2 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 4, 5, 2, 3].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 3, 3, 2, 2].getD k 0
theorem ok2 : WordOK 4 6 4 4 2 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 2, 4, 5, 1, 3].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w3 (k : ℕ) : ℕ := [0, 3, 1, 3, 2, 2].getD k 0
theorem ok3 : WordOK 4 6 4 4 2 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t4 (r : ℕ) : ℕ := [0, 4, 1, 5, 2, 3].getD r 0
def p4 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w4 (k : ℕ) : ℕ := [0, 2, 3, 3, 1, 2].getD k 0
theorem ok4 : WordOK 4 6 4 4 2 1 2 pp lc t4 p4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t5 (r : ℕ) : ℕ := [0, 3, 4, 5, 1, 2].getD r 0
def p5 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w5 (k : ℕ) : ℕ := [0, 3, 3, 1, 2, 2].getD k 0
theorem ok5 : WordOK 4 6 4 4 2 1 2 pp lc t5 p5 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t6 (r : ℕ) : ℕ := [1, 3, 4, 5, 0, 2].getD r 0
def p6 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w6 (k : ℕ) : ℕ := [3, 0, 3, 1, 2, 2].getD k 0
theorem ok6 : WordOK 4 6 4 4 2 1 2 pp lc t6 p6 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [1, 2, 0, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t7 (r : ℕ) : ℕ := [3, 0, 4, 5, 1, 2].getD r 0
def p7 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w7 (k : ℕ) : ℕ := [1, 3, 3, 0, 2, 2].getD k 0
theorem ok7 : WordOK 4 6 4 4 2 1 2 pp lc t7 p7 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 6 4 4 2 1 2 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamH hf hy with c | c | c | c | c | c | c | c
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(3, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(2, 3), (2, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(2, 4), (2, 5), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(1, 2), (1, 4), (1, 5), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t4, p4, word_of hf hy ok4 (w := w4) (by decide) (by decide) [(1, 4), (2, 4), (2, 5), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    refine ⟨t5, p5, word_of hf hy ok5 (w := w5) (by decide) (by decide) [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
  · obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := c
    refine ⟨t6, p6, word_of hf hy ok6 (w := w6) (by decide) (by decide) [(0, 1), (0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
  · obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := c
    refine ⟨t7, p7, word_of hf hy ok7 (w := w7) (by decide) (by decide) [(0, 3), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6

theorem core : CoreP (6 + 4 - 1) (4 + 4 + 4 - 1 - 2) 4 6 4 pp lc :=
  coreW (T := 2) (P := 4) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Sp9

namespace Tp1

def pp (r : ℕ) : ℕ := [0, 1, 2].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 2, 2].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 2].getD r 0
def lk (r : ℕ) : ℕ := [1, 1, 2].getD r 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 3 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 3, ∀ j < lk r, ls r + j < 4 ∧ lc (ls r + j) = r := by decide

def t0 (r : ℕ) : ℕ := [0, 2, 1].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 2, 1].getD k 0
theorem ok0 : WordOK 3 3 4 3 0 1 1 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [1, 2, 0].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w1 (k : ℕ) : ℕ := [2, 0, 1].getD k 0
theorem ok1 : WordOK 3 3 4 3 0 1 1 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [2, 0, 1].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w2 (k : ℕ) : ℕ := [1, 2, 0].getD k 0
theorem ok2 : WordOK 3 3 4 3 0 1 1 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 3 4 3 0 1 1 pp lc τ π ∧
      ∀ r < 3, ∀ r' < 3, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA hf hy with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(1, 2)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(0, 1), (0, 2)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(0, 2), (1, 2)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (3 + 3 - 1) (3 + 4 + 3 - 1 - 1) 3 3 4 pp lc :=
  coreW (T := 0) (P := 3) (b := 1) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Tp1

namespace Tp2

def pp (r : ℕ) : ℕ := [0, 1, 2, 3, 4].getD r 0
def lc (l : ℕ) : ℕ := [2, 3, 4].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3, 4].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 1, 2].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 1, 1, 1].getD r 0
theorem tP : ∀ p < 5, ∀ i < rc p, rs p + i < 5 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 5, ∀ j < lk r, ls r + j < 3 ∧ lc (ls r + j) = r := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 4, 3].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3, 4].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 4, 3].getD k 0
theorem ok0 : WordOK 5 5 3 3 2 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 3, 4, 2].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3, 4].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 4, 2, 3].getD k 0
theorem ok1 : WordOK 5 5 3 3 2 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 4, 2, 3].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3, 4].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 3, 4, 2].getD k 0
theorem ok2 : WordOK 5 5 3 3 2 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 5 → yv j < yv i) →
    ∃ τ π, WordOK 5 5 3 3 2 1 2 pp lc τ π ∧
      ∀ r < 5, ∀ r' < 5, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (2 + k)) (yv := fun i => yv (2 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(3, 4)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(2, 3), (2, 4)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(2, 4), (3, 4)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (5 + 5 - 1) (5 + 3 + 3 - 1 - 2) 5 5 3 pp lc :=
  coreW (T := 2) (P := 3) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Tp2

namespace Tp3

def pp (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD r 0
def lc (l : ℕ) : ℕ := [3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 0, 1, 2, 3].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 0, 1, 1, 1, 1].getD r 0
theorem tP : ∀ p < 7, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 4 ∧ lc (ls r + j) = r := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 5].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 5].getD k 0
theorem ok0 : WordOK 7 7 4 4 3 1 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 6, 4].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 2, 3, 6, 4, 5].getD k 0
theorem ok1 : WordOK 7 7 4 4 3 1 3 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 3, 6, 4, 5].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 2, 3, 5, 6, 4].getD k 0
theorem ok2 : WordOK 7 7 4 4 3 1 3 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 7 → yv j < yv i) →
    ∃ τ π, WordOK 7 7 4 4 3 1 3 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (4 + k)) (yv := fun i => yv (4 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(4, 5), (4, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(4, 6), (5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (7 + 7 - 1) (7 + 4 + 4 - 1 - 3) 7 7 4 pp lc :=
  coreW (T := 3) (P := 4) (b := 1) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Tp3

namespace Tp4

def pp (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD r 0
def lc (l : ℕ) : ℕ := [5, 6, 7].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1, 1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 0, 0, 0, 1, 2].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 0, 0, 0, 1, 1, 1].getD r 0
theorem tP : ∀ p < 8, ∀ i < rc p, rs p + i < 8 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 8, ∀ j < lk r, ls r + j < 3 ∧ lc (ls r + j) = r := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 7, 6, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 3, 7, 4, 6, 5].getD k 0
theorem ok0 : WordOK 8 8 3 3 5 2 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 6, 7, 4, 5].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 2, 3, 6, 7, 4, 5].getD k 0
theorem ok1 : WordOK 8 8 3 3 5 2 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 3, 7, 4, 6, 5].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 2, 3, 5, 7, 6, 4].getD k 0
theorem ok2 : WordOK 8 8 3 3 5 2 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 7, 6, 3].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w3 (k : ℕ) : ℕ := [0, 1, 2, 7, 3, 4, 6, 5].getD k 0
theorem ok3 : WordOK 8 8 3 3 5 2 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t4 (r : ℕ) : ℕ := [0, 1, 2, 4, 6, 7, 3, 5].getD r 0
def p4 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w4 (k : ℕ) : ℕ := [0, 1, 2, 6, 3, 7, 4, 5].getD k 0
theorem ok4 : WordOK 8 8 3 3 5 2 2 pp lc t4 p4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t5 (r : ℕ) : ℕ := [0, 1, 2, 3, 6, 7, 5, 4].getD r 0
def p5 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w5 (k : ℕ) : ℕ := [0, 1, 2, 3, 7, 6, 4, 5].getD k 0
theorem ok5 : WordOK 8 8 3 3 5 2 2 pp lc t5 p5 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t6 (r : ℕ) : ℕ := [0, 1, 2, 3, 7, 5, 6, 4].getD r 0
def p6 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w6 (k : ℕ) : ℕ := [0, 1, 2, 3, 7, 5, 6, 4].getD k 0
theorem ok6 : WordOK 8 8 3 3 5 2 2 pp lc t6 p6 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t7 (r : ℕ) : ℕ := [0, 1, 2, 4, 6, 7, 5, 3].getD r 0
def p7 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w7 (k : ℕ) : ℕ := [0, 1, 2, 7, 3, 6, 4, 5].getD k 0
theorem ok7 : WordOK 8 8 3 3 5 2 2 pp lc t7 p7 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t8 (r : ℕ) : ℕ := [0, 1, 2, 5, 6, 7, 3, 4].getD r 0
def p8 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w8 (k : ℕ) : ℕ := [0, 1, 2, 6, 7, 3, 4, 5].getD k 0
theorem ok8 : WordOK 8 8 3 3 5 2 2 pp lc t8 p8 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t9 (r : ℕ) : ℕ := [0, 1, 2, 6, 3, 7, 5, 4].getD r 0
def p9 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w9 (k : ℕ) : ℕ := [0, 1, 2, 4, 7, 6, 3, 5].getD k 0
theorem ok9 : WordOK 8 8 3 3 5 2 2 pp lc t9 p9 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t10 (r : ℕ) : ℕ := [0, 1, 2, 5, 7, 3, 6, 4].getD r 0
def p10 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w10 (k : ℕ) : ℕ := [0, 1, 2, 5, 7, 3, 6, 4].getD k 0
theorem ok10 : WordOK 8 8 3 3 5 2 2 pp lc t10 p10 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t11 (r : ℕ) : ℕ := [0, 1, 5, 2, 6, 7, 3, 4].getD r 0
def p11 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w11 (k : ℕ) : ℕ := [0, 1, 3, 6, 7, 2, 4, 5].getD k 0
theorem ok11 : WordOK 8 8 3 3 5 2 2 pp lc t11 p11 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t12 (r : ℕ) : ℕ := [0, 1, 2, 5, 7, 4, 6, 3].getD r 0
def p12 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w12 (k : ℕ) : ℕ := [0, 1, 2, 7, 5, 3, 6, 4].getD k 0
theorem ok12 : WordOK 8 8 3 3 5 2 2 pp lc t12 p12 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t13 (r : ℕ) : ℕ := [0, 1, 5, 6, 2, 7, 3, 4].getD r 0
def p13 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w13 (k : ℕ) : ℕ := [0, 1, 4, 6, 7, 2, 3, 5].getD k 0
theorem ok13 : WordOK 8 8 3 3 5 2 2 pp lc t13 p13 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 8 → yv j < yv i) →
    ∃ τ π, WordOK 8 8 3 3 5 2 2 pp lc τ π ∧
      ∀ r < 8, ∀ r' < 8, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamE (f := fun k => f (2 + k)) (yv := fun i => yv (2 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c | c | c | c | c | c | c | c | c | c | c | c
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 5), (4, 6), (4, 7), (6, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(4, 6), (4, 7), (5, 6), (5, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(4, 7), (5, 6), (5, 7), (6, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(3, 4), (3, 5), (3, 6), (3, 7), (6, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t4, p4, word_of hf hy ok4 (w := w4) (by decide) (by decide) [(3, 4), (3, 6), (3, 7), (5, 6), (5, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t5, p5, word_of hf hy ok5 (w := w5) (by decide) (by decide) [(4, 5), (4, 6), (4, 7), (5, 6), (5, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t6, p6, word_of hf hy ok6 (w := w6) (by decide) (by decide) [(4, 5), (4, 6), (4, 7), (5, 7), (6, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    refine ⟨t7, p7, word_of hf hy ok7 (w := w7) (by decide) (by decide) [(3, 4), (3, 5), (3, 6), (3, 7), (5, 6), (5, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    refine ⟨t8, p8, word_of hf hy ok8 (w := w8) (by decide) (by decide) [(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    refine ⟨t9, p9, word_of hf hy ok9 (w := w9) (by decide) (by decide) [(3, 6), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    refine ⟨t10, p10, word_of hf hy ok10 (w := w10) (by decide) (by decide) [(3, 5), (3, 7), (4, 5), (4, 6), (4, 7), (6, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
  · obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := c
    refine ⟨t11, p11, word_of hf hy ok11 (w := w11) (by decide) (by decide) [(2, 5), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
  · obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := c
    refine ⟨t12, p12, word_of hf hy ok12 (w := w12) (by decide) (by decide) [(3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 7), (6, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
  · obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := c
    refine ⟨t13, p13, word_of hf hy ok13 (w := w13) (by decide) (by decide) [(2, 5), (2, 6), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7

theorem core : CoreP (8 + 8 - 2) (8 + 3 + 3 - 1 - 2) 8 8 3 pp lc :=
  coreW (T := 5) (P := 3) (b := 2) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Tp4

end SevenFifths
