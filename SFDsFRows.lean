import SFDsFFam

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace Fr0

def pp (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD r 0
def lc (l : ℕ) : ℕ := [4, 5, 6, 7].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1, 1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 0, 0, 1, 2, 3].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 0, 0, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [0], [0], [0], [1], [1], [1], [1]]
def vs : List (List ℕ) := [[1], [1], [1], [1]]
def σ (j : ℕ) : ℕ := [0, 1, 2, 3].getD j 0
theorem tP : ∀ p < 8, ∀ i < rc p, rs p + i < 8 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 8, ∀ j < lk r, ls r + j < 4 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 4, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (4 + σ j) [] := by decide
theorem trc : ∀ p < 8, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 8, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 7, 6].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 7, 6].getD k 0
theorem ok0 : WordOK 8 8 4 4 4 1 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 7, 5].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 7, 5, 6].getD k 0
theorem ok1 : WordOK 8 8 4 4 4 1 3 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 7, 5, 6].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 7, 5].getD k 0
theorem ok2 : WordOK 8 8 4 4 4 1 3 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 8 → yv j < yv i) →
    ∃ τ π, WordOK 8 8 4 4 4 1 3 pp lc τ π ∧
      ∀ r < 8, ∀ r' < 8, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (5 + k)) (yv := fun i => yv (5 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(6, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(5, 6), (5, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(5, 7), (6, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (8 + 8 - 1) (8 + 4 + 4 - 1 - 3) 8 8 4 pp lc :=
  coreW (T := 4) (P := 4) (b := 1) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr0

namespace Fr1

def pp (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 4, 5, 6].getD r 0
def lc (l : ℕ) : ℕ := [4, 5, 6, 7].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 7].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1, 2, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 0, 0, 1, 2, 3].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 0, 0, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [0], [0], [0], [1, 1], [1], [1]]
def vs : List (List ℕ) := [[1], [1], [1, 1]]
def σ (j : ℕ) : ℕ := [1, 2, 0].getD j 0
theorem tP : ∀ p < 7, ∀ i < rc p, rs p + i < 8 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 8, ∀ j < lk r, ls r + j < 4 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 4, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (4 + σ j) [] := by decide
theorem trc : ∀ p < 7, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 7, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 7, 6].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 4, 6, 5].getD k 0
theorem ok0 : WordOK 7 8 4 4 4 1 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 7, 5].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 4, 5].getD k 0
theorem ok1 : WordOK 7 8 4 4 4 1 3 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 7, 5, 6].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 4].getD k 0
theorem ok2 : WordOK 7 8 4 4 4 1 3 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 7 → yv j < yv i) →
    ∃ τ π, WordOK 7 8 4 4 4 1 3 pp lc τ π ∧
      ∀ r < 8, ∀ r' < 8, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamB (f := fun k => f (3 + k)) (yv := fun i => yv (3 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(6, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(5, 6), (5, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(5, 7), (6, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (8 + 7 - 1) (7 + 4 + 4 - 1 - 3) 7 8 4 pp lc :=
  coreW (T := 4) (P := 4) (b := 1) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr1

namespace Fr2

def pp (r : ℕ) : ℕ := [0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 2, 3].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 2, 3].getD r 0
def lk (r : ℕ) : ℕ := [1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[1], [1], [1], [1]]
def vs : List (List ℕ) := [[1], [1], [1], [1]]
def σ (j : ℕ) : ℕ := [0, 1, 2, 3].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 4 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 4, ∀ j < lk r, ls r + j < 4 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 3, 2].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 4 4 4 0 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 0, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 2, 3, 1].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 4 4 4 0 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 3, 1, 2].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 4 4 4 0 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 4 4 4 0 1 2 pp lc τ π ∧
      ∀ r < 4, ∀ r' < 4, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (1 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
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
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(1, 3), (2, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (4 + 4 - 1) (4 + 4 + 4 - 1 - 2) 4 4 4 pp lc :=
  coreW (T := 0) (P := 4) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr2

namespace Fr3

def pp (r : ℕ) : ℕ := [0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 1, 1, 1, 2, 3].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 5, 6].getD r 0
def lk (r : ℕ) : ℕ := [1, 4, 1, 1].getD r 0
def ord : List (List ℕ) := [[1], [4], [1], [1]]
def vs : List (List ℕ) := [[1], [1], [1], [4]]
def σ (j : ℕ) : ℕ := [0, 2, 3, 1].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 4 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 4, ∀ j < lk r, ls r + j < 7 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 3, 2].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 4 7 4 0 1 1 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 1, 1, 1, 1, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 2, 3, 1].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 4 7 4 0 1 1 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 2, 2, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 3, 1, 2].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 4 7 4 0 1 1 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 2, 2, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 4 7 4 0 1 1 pp lc τ π ∧
      ∀ r < 4, ∀ r' < 4, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (1 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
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
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(1, 3), (2, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (4 + 4 - 1) (4 + 7 + 4 - 1 - 1) 4 4 7 pp lc :=
  coreW (T := 0) (P := 4) (b := 1) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr3

namespace Fr4

def pp (r : ℕ) : ℕ := [0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 1, 2, 3, 3, 3].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 3, 4].getD r 0
def lk (r : ℕ) : ℕ := [1, 2, 1, 3].getD r 0
def ord : List (List ℕ) := [[1], [2], [1], [3]]
def vs : List (List ℕ) := [[1], [1], [2], [3]]
def σ (j : ℕ) : ℕ := [0, 2, 1, 3].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 4 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 4, ∀ j < lk r, ls r + j < 7 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 3, 2].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 4 7 4 0 1 1 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 1, 1, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 2, 3, 1].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 4 7 4 0 1 1 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 2, 2, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 3, 1, 2].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 4 7 4 0 1 1 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 2, 2, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 4 7 4 0 1 1 pp lc τ π ∧
      ∀ r < 4, ∀ r' < 4, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (1 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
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
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(1, 3), (2, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (4 + 4 - 1) (4 + 7 + 4 - 1 - 1) 4 4 7 pp lc :=
  coreW (T := 0) (P := 4) (b := 1) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr4

namespace Fr5

def pp (r : ℕ) : ℕ := [0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 0, 1, 2, 2, 3, 3].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 2, 3, 5].getD r 0
def lk (r : ℕ) : ℕ := [2, 1, 2, 2].getD r 0
def ord : List (List ℕ) := [[2], [1], [2], [2]]
def vs : List (List ℕ) := [[1], [2], [2], [2]]
def σ (j : ℕ) : ℕ := [1, 0, 2, 3].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 4 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 4, ∀ j < lk r, ls r + j < 7 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 3, 2].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 4 7 4 0 1 1 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, -1, 1, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 2, 3, 1].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 4 7 4 0 1 1 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, -1, 2, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 3, 1, 2].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 4 7 4 0 1 1 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, -1, 2, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 4 7 4 0 1 1 pp lc τ π ∧
      ∀ r < 4, ∀ r' < 4, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (1 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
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
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(1, 3), (2, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (4 + 4 - 1) (4 + 7 + 4 - 1 - 1) 4 4 7 pp lc :=
  coreW (T := 0) (P := 4) (b := 1) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr5

namespace Fr6

def pp (r : ℕ) : ℕ := [0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 0, 0, 0, 0, 1, 2, 3].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 5, 6, 7].getD r 0
def lk (r : ℕ) : ℕ := [5, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[5], [1], [1], [1]]
def vs : List (List ℕ) := [[1], [1], [1], [5]]
def σ (j : ℕ) : ℕ := [1, 2, 3, 0].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 4 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 4, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 3, 2].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 4 8 4 0 1 1 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, -1, -1, -1, -1, 1, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 2, 3, 1].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 4 8 4 0 1 1 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, -1, -1, -1, -1, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 3, 1, 2].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 4 8 4 0 1 1 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, -1, -1, -1, -1, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 4 8 4 0 1 1 pp lc τ π ∧
      ∀ r < 4, ∀ r' < 4, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (1 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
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
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(1, 3), (2, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (4 + 4 - 1) (4 + 8 + 4 - 1 - 1) 4 4 8 pp lc :=
  coreW (T := 0) (P := 4) (b := 1) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr6

namespace Fr7

def pp (r : ℕ) : ℕ := [0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 1, 1, 1, 2, 2, 3].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 5, 7].getD r 0
def lk (r : ℕ) : ℕ := [1, 4, 2, 1].getD r 0
def ord : List (List ℕ) := [[1], [4], [2], [1]]
def vs : List (List ℕ) := [[1], [1], [2], [4]]
def σ (j : ℕ) : ℕ := [0, 3, 2, 1].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 4 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 4, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 3, 2].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 4 8 4 0 1 1 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 1, 1, 1, 1, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 2, 3, 1].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 4 8 4 0 1 1 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 2, 2, 2, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 3, 1, 2].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 4 8 4 0 1 1 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 2, 2, 2, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 4 8 4 0 1 1 pp lc τ π ∧
      ∀ r < 4, ∀ r' < 4, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (1 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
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
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(1, 3), (2, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (4 + 4 - 1) (4 + 8 + 4 - 1 - 1) 4 4 8 pp lc :=
  coreW (T := 0) (P := 4) (b := 1) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr7

namespace Fr8

def pp (r : ℕ) : ℕ := [0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 2, 2, 2, 3, 3, 3].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 2, 5].getD r 0
def lk (r : ℕ) : ℕ := [1, 1, 3, 3].getD r 0
def ord : List (List ℕ) := [[1], [1], [3], [3]]
def vs : List (List ℕ) := [[1], [1], [3], [3]]
def σ (j : ℕ) : ℕ := [0, 1, 2, 3].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 4 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 4, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 3, 2].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 4 8 4 0 1 1 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 1, 2, 2, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 2, 3, 1].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 4 8 4 0 1 1 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 2, 2, 2, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 3, 1, 2].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 4 8 4 0 1 1 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 2, 2, 2, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 4 8 4 0 1 1 pp lc τ π ∧
      ∀ r < 4, ∀ r' < 4, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (1 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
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
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(1, 3), (2, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (4 + 4 - 1) (4 + 8 + 4 - 1 - 1) 4 4 8 pp lc :=
  coreW (T := 0) (P := 4) (b := 1) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr8

namespace Fr9

def pp (r : ℕ) : ℕ := [0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 0, 1, 1, 2, 3, 3, 3].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 2, 4, 5].getD r 0
def lk (r : ℕ) : ℕ := [2, 2, 1, 3].getD r 0
def ord : List (List ℕ) := [[2], [2], [1], [3]]
def vs : List (List ℕ) := [[1], [2], [2], [3]]
def σ (j : ℕ) : ℕ := [2, 0, 1, 3].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 4 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 4, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 3, 2].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 4 8 4 0 1 1 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, -1, 1, 1, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 2, 3, 1].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 4 8 4 0 1 1 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, -1, 2, 2, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 3, 1, 2].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 4 8 4 0 1 1 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, -1, 2, 2, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 4 8 4 0 1 1 pp lc τ π ∧
      ∀ r < 4, ∀ r' < 4, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (1 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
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
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(1, 3), (2, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (4 + 4 - 1) (4 + 8 + 4 - 1 - 1) 4 4 8 pp lc :=
  coreW (T := 0) (P := 4) (b := 1) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr9

namespace Fr10

def pp (r : ℕ) : ℕ := [0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 0, 1, 1, 2, 2, 3, 3].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 2, 4, 6].getD r 0
def lk (r : ℕ) : ℕ := [2, 2, 2, 2].getD r 0
def ord : List (List ℕ) := [[2], [2], [2], [2]]
def vs : List (List ℕ) := [[2], [2], [2], [2]]
def σ (j : ℕ) : ℕ := [0, 1, 2, 3].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 4 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 4, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 3, 2].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 4 8 4 0 1 1 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, -1, 1, 1, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 2, 3, 1].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 4 8 4 0 1 1 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, -1, 2, 2, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 3, 1, 2].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 4 8 4 0 1 1 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, -1, 2, 2, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 4 8 4 0 1 1 pp lc τ π ∧
      ∀ r < 4, ∀ r' < 4, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (1 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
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
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(1, 3), (2, 3)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (4 + 4 - 1) (4 + 8 + 4 - 1 - 1) 4 4 8 pp lc :=
  coreW (T := 0) (P := 4) (b := 1) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr10

namespace Fr11

def pp (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD r 0
def lc (l : ℕ) : ℕ := [2, 3, 4, 5, 5, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 1, 2, 3].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 1, 1, 1, 3].getD r 0
def ord : List (List ℕ) := [[0], [0], [1], [1], [1], [3]]
def vs : List (List ℕ) := [[1], [1], [1], [3]]
def σ (j : ℕ) : ℕ := [0, 1, 2, 3].getD j 0
theorem tP : ∀ p < 6, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 2, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (2 + σ j) [] := by decide
theorem trc : ∀ p < 6, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 6, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 3, 5, 4].getD k 0
theorem ok0 : WordOK 6 6 6 4 2 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 3].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 2, 5, 3, 4].getD k 0
theorem ok1 : WordOK 6 6 6 4 2 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 5, 3, 4].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 2, 4, 5, 3].getD k 0
theorem ok2 : WordOK 6 6 6 4 2 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 6 → yv j < yv i) →
    ∃ τ π, WordOK 6 6 6 4 2 1 2 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (3 + k)) (yv := fun i => yv (3 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(3, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (6 + 6 - 1) (6 + 6 + 4 - 1 - 2) 6 6 6 pp lc :=
  coreW (T := 2) (P := 4) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr11

namespace Fr12

def pp (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD r 0
def lc (l : ℕ) : ℕ := [2, 2, 3, 4, 4, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 2, 3, 5].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 2, 1, 2, 1].getD r 0
def ord : List (List ℕ) := [[0], [0], [2], [1], [2], [1]]
def vs : List (List ℕ) := [[1], [1], [2], [2]]
def σ (j : ℕ) : ℕ := [1, 3, 0, 2].getD j 0
theorem tP : ∀ p < 6, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 2, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (2 + σ j) [] := by decide
theorem trc : ∀ p < 6, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 6, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 3, 5, 4].getD k 0
theorem ok0 : WordOK 6 6 6 4 2 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 3].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 2, 5, 3, 4].getD k 0
theorem ok1 : WordOK 6 6 6 4 2 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 5, 3, 4].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 2, 4, 5, 3].getD k 0
theorem ok2 : WordOK 6 6 6 4 2 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 6 → yv j < yv i) →
    ∃ τ π, WordOK 6 6 6 4 2 1 2 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (3 + k)) (yv := fun i => yv (3 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(3, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (6 + 6 - 1) (6 + 6 + 4 - 1 - 2) 6 6 6 pp lc :=
  coreW (T := 2) (P := 4) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr12

namespace Fr13

def pp (r : ℕ) : ℕ := [0, 1, 2, 3, 3, 4, 5, 6, 7].getD r 0
def lc (l : ℕ) : ℕ := [5, 6, 7, 8].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3, 5, 6, 7, 8].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 2, 1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 0, 0, 0, 1, 2, 3].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 0, 0, 0, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [0], [0], [0, 0], [1], [1], [1], [1]]
def vs : List (List ℕ) := [[1], [1], [1], [1]]
def σ (j : ℕ) : ℕ := [0, 1, 2, 3].getD j 0
theorem tP : ∀ p < 8, ∀ i < rc p, rs p + i < 9 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 9, ∀ j < lk r, ls r + j < 4 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tordH : ∀ p < 4, ord.getD p [] = if p = 4 - 1 then [0, 0] else [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (4 + σ j) [] := by decide
theorem trc : ∀ p < 8, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 8, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 8, 7].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 3, 3, 4, 5, 7, 6].getD k 0
theorem ok0 : WordOK 8 9 4 4 5 1 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 7, 8, 6].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 2, 3, 3, 4, 7, 5, 6].getD k 0
theorem ok1 : WordOK 8 9 4 4 5 1 3 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 8, 6, 7].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 2, 3, 3, 4, 6, 7, 5].getD k 0
theorem ok2 : WordOK 8 9 4 4 5 1 3 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 8 → yv j < yv i) →
    ∃ τ π, WordOK 8 9 4 4 5 1 3 pp lc τ π ∧
      ∀ r < 9, ∀ r' < 9, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (6 + k)) (yv := fun i => yv (5 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(7, 8)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(6, 7), (6, 8)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(6, 8), (7, 8)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (9 + 8 - 1) (8 + 4 + 4 - 1 - 3) 8 9 4 pp lc :=
  coreW (T := 5) (P := 4) (b := 1) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr13

namespace Fr14

def pp (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 4, 5, 6, 7].getD r 0
def lc (l : ℕ) : ℕ := [5, 6, 7, 8].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 7, 8].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1, 2, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 0, 0, 0, 1, 2, 3].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 0, 0, 0, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [0], [0], [0], [0, 1], [1], [1], [1]]
def vs : List (List ℕ) := [[1], [1], [1], [0, 1]]
def σ (j : ℕ) : ℕ := [1, 2, 3, 0].getD j 0
theorem tP : ∀ p < 8, ∀ i < rc p, rs p + i < 9 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 9, ∀ j < lk r, ls r + j < 4 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 4, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (4 + σ j) [] := by decide
theorem trc : ∀ p < 8, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 8, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 8, 7].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 4, 5, 7, 6].getD k 0
theorem ok0 : WordOK 8 9 4 4 5 1 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 7, 8, 6].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 4, 7, 5, 6].getD k 0
theorem ok1 : WordOK 8 9 4 4 5 1 3 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 8, 6, 7].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 4, 6, 7, 5].getD k 0
theorem ok2 : WordOK 8 9 4 4 5 1 3 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 8 → yv j < yv i) →
    ∃ τ π, WordOK 8 9 4 4 5 1 3 pp lc τ π ∧
      ∀ r < 9, ∀ r' < 9, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (6 + k)) (yv := fun i => yv (5 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(7, 8)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(6, 7), (6, 8)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(6, 8), (7, 8)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (9 + 8 - 1) (8 + 4 + 4 - 1 - 3) 8 9 4 pp lc :=
  coreW (T := 5) (P := 4) (b := 1) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr14

namespace Fr15

def pp (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD r 0
def lc (l : ℕ) : ℕ := [4, 5, 6, 6, 7].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1, 1, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 0, 0, 1, 2, 4].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 0, 0, 1, 1, 2, 1].getD r 0
def ord : List (List ℕ) := [[0], [0], [0], [0], [1], [1], [2], [1]]
def vs : List (List ℕ) := [[1], [1], [1], [2]]
def σ (j : ℕ) : ℕ := [0, 1, 3, 2].getD j 0
theorem tP : ∀ p < 8, ∀ i < rc p, rs p + i < 8 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 8, ∀ j < lk r, ls r + j < 5 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 4, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (4 + σ j) [] := by decide
theorem trc : ∀ p < 8, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 8, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 7, 6].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 7, 6].getD k 0
theorem ok0 : WordOK 8 8 5 4 4 1 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 7, 5].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 7, 5, 6].getD k 0
theorem ok1 : WordOK 8 8 5 4 4 1 3 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 7, 5, 6].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 7, 5].getD k 0
theorem ok2 : WordOK 8 8 5 4 4 1 3 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 8 → yv j < yv i) →
    ∃ τ π, WordOK 8 8 5 4 4 1 3 pp lc τ π ∧
      ∀ r < 8, ∀ r' < 8, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (5 + k)) (yv := fun i => yv (5 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(6, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(5, 6), (5, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(5, 7), (6, 7)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (8 + 8 - 1) (8 + 5 + 4 - 1 - 3) 8 8 5 pp lc :=
  coreW (T := 4) (P := 4) (b := 1) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr15

namespace Fr16

def pp (r : ℕ) : ℕ := [0, 1, 2, 2, 2, 2].getD r 0
def lc (l : ℕ) : ℕ := [1, 2, 3, 4, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 4].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 1, 2, 3, 4].getD r 0
def lk (r : ℕ) : ℕ := [0, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [1], [1, 1, 1, 1]]
def vs : List (List ℕ) := [[1], [1, 1, 1, 1]]
def σ (j : ℕ) : ℕ := [0, 1].getD j 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 5 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 2, σ j < 2 := by decide
theorem tσi : ∀ j < 2, ∀ j' < 2, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 1, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 2, vs.getD j [] = ord.getD (1 + σ j) [] := by decide
theorem trc : ∀ p < 3, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 3, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 2, 2, 2].getD k 0
theorem ok0 : WordOK 3 6 5 5 1 0 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 0, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 6 5 5 1 0 3 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  exact ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [] (by decide)
    fun p hp => by simp at hp⟩

theorem core : CoreP (6 + 3 - 0) (3 + 5 + 5 - 1 - 3) 3 6 5 pp lc :=
  coreW (T := 1) (P := 5) (b := 0) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr16

namespace Fr17

def pp (r : ℕ) : ℕ := [0, 1, 1, 2, 2, 2].getD r 0
def lc (l : ℕ) : ℕ := [1, 2, 3, 4, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 3].getD p 0
def rc (p : ℕ) : ℕ := [1, 2, 3].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 1, 2, 3, 4].getD r 0
def lk (r : ℕ) : ℕ := [0, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [1, 1], [1, 1, 1]]
def vs : List (List ℕ) := [[1, 1], [1, 1, 1]]
def σ (j : ℕ) : ℕ := [0, 1].getD j 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 5 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 2, σ j < 2 := by decide
theorem tσi : ∀ j < 2, ∀ j' < 2, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 1, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 2, vs.getD j [] = ord.getD (1 + σ j) [] := by decide
theorem trc : ∀ p < 3, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 3, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 1, 2, 2, 2].getD k 0
theorem ok0 : WordOK 3 6 5 5 1 0 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 6 5 5 1 0 3 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  exact ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [] (by decide)
    fun p hp => by simp at hp⟩

theorem core : CoreP (6 + 3 - 0) (3 + 5 + 5 - 1 - 3) 3 6 5 pp lc :=
  coreW (T := 1) (P := 5) (b := 0) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr17

namespace Fr18

def pp (r : ℕ) : ℕ := [0, 1, 1, 1, 2, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [1, 2, 3, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 4, 6].getD p 0
def rc (p : ℕ) : ℕ := [1, 3, 2, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 1, 2, 3, 3, 4].getD r 0
def lk (r : ℕ) : ℕ := [0, 1, 1, 1, 0, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [1, 1, 1], [0, 1], [1]]
def vs : List (List ℕ) := [[1], [0, 1], [1, 1, 1]]
def σ (j : ℕ) : ℕ := [2, 1, 0].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 5 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 1, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (1 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 5].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 1, 1, 2, 3, 2].getD k 0
theorem ok0 : WordOK 4 7 5 5 2 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 6, 4].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 1, 1, 3, 2, 2].getD k 0
theorem ok1 : WordOK 4 7 5 5 2 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 6, 3].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 1, 3, 1, 2, 2].getD k 0
theorem ok2 : WordOK 4 7 5 5 2 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 1, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 1, 2, 5, 3, 6, 4].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w3 (k : ℕ) : ℕ := [0, 1, 1, 2, 3, 1, 2].getD k 0
theorem ok3 : WordOK 4 7 5 5 2 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 7 5 5 2 1 2 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamN0 hf hy with c | c | c | c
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
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(3, 4), (3, 5), (3, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(3, 5), (4, 5), (4, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2

theorem core : CoreP (7 + 4 - 1) (4 + 5 + 5 - 1 - 2) 4 7 5 pp lc :=
  coreW (T := 2) (P := 5) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr18

namespace Fr19

def pp (r : ℕ) : ℕ := [0, 1, 1, 2, 2, 3, 3].getD r 0
def lc (l : ℕ) : ℕ := [2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 3, 5].getD p 0
def rc (p : ℕ) : ℕ := [1, 2, 2, 2].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 1, 2, 3, 4].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [0, 1], [1, 1], [1, 1]]
def vs : List (List ℕ) := [[0, 1], [1, 1], [1, 1]]
def σ (j : ℕ) : ℕ := [0, 1, 2].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 5 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 1, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (1 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 6, 4, 5].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 1, 2, 3, 3, 2].getD k 0
theorem ok0 : WordOK 4 7 5 5 2 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 1, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 6, 3, 5].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 1, 3, 2, 3, 2].getD k 0
theorem ok1 : WordOK 4 7 5 5 2 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 6, 2, 3, 4, 5].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 2, 2, 3, 3, 1].getD k 0
theorem ok2 : WordOK 4 7 5 5 2 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 1, 2, 5, 6, 3, 4].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w3 (k : ℕ) : ℕ := [0, 1, 1, 3, 3, 2, 2].getD k 0
theorem ok3 : WordOK 4 7 5 5 2 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t4 (r : ℕ) : ℕ := [0, 1, 3, 5, 6, 2, 4].getD r 0
def p4 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w4 (k : ℕ) : ℕ := [0, 1, 3, 1, 3, 2, 2].getD k 0
theorem ok4 : WordOK 4 7 5 5 2 1 2 pp lc t4 p4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t5 (r : ℕ) : ℕ := [0, 1, 5, 2, 6, 3, 4].getD r 0
def p5 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w5 (k : ℕ) : ℕ := [0, 1, 2, 3, 3, 1, 2].getD k 0
theorem ok5 : WordOK 4 7 5 5 2 1 2 pp lc t5 p5 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t6 (r : ℕ) : ℕ := [0, 1, 4, 5, 6, 2, 3].getD r 0
def p6 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w6 (k : ℕ) : ℕ := [0, 1, 3, 3, 1, 2, 2].getD k 0
theorem ok6 : WordOK 4 7 5 5 2 1 2 pp lc t6 p6 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t7 (r : ℕ) : ℕ := [0, 3, 6, 1, 4, 2, 5].getD r 0
def p7 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w7 (k : ℕ) : ℕ := [0, 2, 3, 1, 2, 3, 1].getD k 0
theorem ok7 : WordOK 4 7 5 5 2 1 2 pp lc t7 p7 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 1, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [2, 0, 3, 1, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t8 (r : ℕ) : ℕ := [0, 2, 4, 5, 6, 1, 3].getD r 0
def p8 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w8 (k : ℕ) : ℕ := [0, 3, 1, 3, 1, 2, 2].getD k 0
theorem ok8 : WordOK 4 7 5 5 2 1 2 pp lc t8 p8 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 7 5 5 2 1 2 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamN1 hf hy with c | c | c | c | c | c | c | c | c
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 6), (5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 6), (5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(2, 6), (3, 6), (4, 6), (5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(3, 5), (3, 6), (4, 5), (4, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t4, p4, word_of hf hy ok4 (w := w4) (by decide) (by decide) [(2, 3), (2, 5), (2, 6), (4, 5), (4, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t5, p5, word_of hf hy ok5 (w := w5) (by decide) (by decide) [(2, 5), (3, 5), (3, 6), (4, 5), (4, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    refine ⟨t6, p6, word_of hf hy ok6 (w := w6) (by decide) (by decide) [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)]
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
    refine ⟨t7, p7, word_of hf hy ok7 (w := w7) (by decide) (by decide) [(1, 3), (1, 6), (2, 3), (2, 4), (2, 6), (4, 6), (5, 6)]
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
    refine ⟨t8, p8, word_of hf hy ok8 (w := w8) (by decide) (by decide) [(1, 2), (1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (3, 6)]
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

theorem core : CoreP (7 + 4 - 1) (4 + 5 + 5 - 1 - 2) 4 7 5 pp lc :=
  coreW (T := 2) (P := 5) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr19

namespace Fr20

def pp (r : ℕ) : ℕ := [0, 1, 1, 1, 2, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 4, 6].getD p 0
def rc (p : ℕ) : ℕ := [1, 3, 2, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 1, 2, 3, 4].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [0, 1, 1], [1, 1], [1]]
def vs : List (List ℕ) := [[1], [1, 1], [0, 1, 1]]
def σ (j : ℕ) : ℕ := [2, 1, 0].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 5 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 1, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (1 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 5].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 1, 1, 2, 3, 2].getD k 0
theorem ok0 : WordOK 4 7 5 5 2 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 0, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 6, 4].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 1, 1, 3, 2, 2].getD k 0
theorem ok1 : WordOK 4 7 5 5 2 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 0, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 6, 3].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 1, 3, 1, 2, 2].getD k 0
theorem ok2 : WordOK 4 7 5 5 2 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 1, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 1, 2, 5, 3, 6, 4].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w3 (k : ℕ) : ℕ := [0, 1, 1, 2, 3, 1, 2].getD k 0
theorem ok3 : WordOK 4 7 5 5 2 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 1, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 2, 1, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 7 5 5 2 1 2 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamN0 hf hy with c | c | c | c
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
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(3, 4), (3, 5), (3, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(3, 5), (4, 5), (4, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2

theorem core : CoreP (7 + 4 - 1) (4 + 5 + 5 - 1 - 2) 4 7 5 pp lc :=
  coreW (T := 2) (P := 5) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr20

namespace Fr21

def pp (r : ℕ) : ℕ := [0, 1, 1, 1, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 5, 6].getD p 0
def rc (p : ℕ) : ℕ := [1, 4, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 1, 2, 3, 4].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [0, 1, 1, 1], [1], [1]]
def vs : List (List ℕ) := [[1], [1], [0, 1, 1, 1]]
def σ (j : ℕ) : ℕ := [1, 2, 0].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 5 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 1, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (1 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 5].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 1, 1, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 7 5 5 2 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 0, 1, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 6, 4, 5].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 1, 1, 2, 3, 1].getD k 0
theorem ok1 : WordOK 4 7 5 5 2 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 0, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 6, 4].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 1, 1, 3, 1, 2].getD k 0
theorem ok2 : WordOK 4 7 5 5 2 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 0, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 7 5 5 2 1 2 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamN2 hf hy with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(4, 6), (5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(4, 5), (4, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (7 + 4 - 1) (4 + 5 + 5 - 1 - 2) 4 7 5 pp lc :=
  coreW (T := 2) (P := 5) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr21

namespace Fr22

def pp (r : ℕ) : ℕ := [0, 1, 1, 2, 3, 3, 3].getD r 0
def lc (l : ℕ) : ℕ := [2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 3, 4].getD p 0
def rc (p : ℕ) : ℕ := [1, 2, 1, 3].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 1, 2, 3, 4].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [0, 1], [1], [1, 1, 1]]
def vs : List (List ℕ) := [[1], [0, 1], [1, 1, 1]]
def σ (j : ℕ) : ℕ := [1, 0, 2].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 5 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 1, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (1 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 1, 2, 3, 3, 3].getD k 0
theorem ok0 : WordOK 4 7 5 5 2 0 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 0, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 7 5 5 2 0 3 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  exact ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [] (by decide)
    fun p hp => by simp at hp⟩

theorem core : CoreP (7 + 4 - 0) (4 + 5 + 5 - 1 - 3) 4 7 5 pp lc :=
  coreW (T := 2) (P := 5) (b := 0) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr22

namespace Fr23

def pp (r : ℕ) : ℕ := [0, 1, 1, 2, 2, 3, 3].getD r 0
def lc (l : ℕ) : ℕ := [2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 3, 5].getD p 0
def rc (p : ℕ) : ℕ := [1, 2, 2, 2].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 1, 2, 3, 4].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [0, 1], [1, 1], [1, 1]]
def vs : List (List ℕ) := [[0, 1], [1, 1], [1, 1]]
def σ (j : ℕ) : ℕ := [0, 1, 2].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 5 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 1, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (1 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 1, 2, 2, 3, 3].getD k 0
theorem ok0 : WordOK 4 7 5 5 2 0 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 0, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 7 5 5 2 0 3 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  exact ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [] (by decide)
    fun p hp => by simp at hp⟩

theorem core : CoreP (7 + 4 - 0) (4 + 5 + 5 - 1 - 3) 4 7 5 pp lc :=
  coreW (T := 2) (P := 5) (b := 0) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr23

namespace Fr24

def pp (r : ℕ) : ℕ := [0, 1, 1, 1, 2, 3, 3].getD r 0
def lc (l : ℕ) : ℕ := [2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 4, 5].getD p 0
def rc (p : ℕ) : ℕ := [1, 3, 1, 2].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 1, 2, 3, 4].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [0, 1, 1], [1], [1, 1]]
def vs : List (List ℕ) := [[1], [1, 1], [0, 1, 1]]
def σ (j : ℕ) : ℕ := [1, 2, 0].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 5 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 1, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (1 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 1, 1, 2, 3, 3].getD k 0
theorem ok0 : WordOK 4 7 5 5 2 0 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 7 5 5 2 0 3 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  exact ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [] (by decide)
    fun p hp => by simp at hp⟩

theorem core : CoreP (7 + 4 - 0) (4 + 5 + 5 - 1 - 3) 4 7 5 pp lc :=
  coreW (T := 2) (P := 5) (b := 0) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr24

namespace Fr25

def pp (r : ℕ) : ℕ := [0, 1, 2, 2, 2, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [1, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 6].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 4, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 1, 1, 2, 3, 4].getD r 0
def lk (r : ℕ) : ℕ := [0, 1, 0, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [1], [0, 1, 1, 1], [1]]
def vs : List (List ℕ) := [[1], [1], [0, 1, 1, 1]]
def σ (j : ℕ) : ℕ := [0, 2, 1].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 5 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 1, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (1 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 2, 2, 2, 3].getD k 0
theorem ok0 : WordOK 4 7 5 5 2 0 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, 0, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 7 5 5 2 0 3 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  exact ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [] (by decide)
    fun p hp => by simp at hp⟩

theorem core : CoreP (7 + 4 - 0) (4 + 5 + 5 - 1 - 3) 4 7 5 pp lc :=
  coreW (T := 2) (P := 5) (b := 0) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr25

namespace Fr26

def pp (r : ℕ) : ℕ := [0, 1, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 2, 2, 3, 4].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 3, 4].getD p 0
def rc (p : ℕ) : ℕ := [1, 2, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 2, 4, 5].getD r 0
def lk (r : ℕ) : ℕ := [1, 1, 2, 1, 1].getD r 0
def ord : List (List ℕ) := [[1], [1, 2], [1], [1]]
def vs : List (List ℕ) := [[1], [1], [1], [1, 2]]
def σ (j : ℕ) : ℕ := [0, 2, 3, 1].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 5 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 5, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 4, 3].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 5 6 5 0 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 0, 1, 1, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 3, 4, 2].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 5 6 5 0 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 0, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 4, 2, 3].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 5 6 5 0 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 0, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 5 6 5 0 1 2 pp lc τ π ∧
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

theorem core : CoreP (5 + 4 - 1) (4 + 6 + 5 - 1 - 2) 4 5 6 pp lc :=
  coreW (T := 0) (P := 5) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr26

namespace Fr27

def pp (r : ℕ) : ℕ := [0, 0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 2, 3, 3, 4].getD l 0
def rs (p : ℕ) : ℕ := [0, 2, 3, 4].getD p 0
def rc (p : ℕ) : ℕ := [2, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 2, 3, 5].getD r 0
def lk (r : ℕ) : ℕ := [1, 1, 1, 2, 1].getD r 0
def ord : List (List ℕ) := [[1, 1], [1], [2], [1]]
def vs : List (List ℕ) := [[1], [1], [2], [1, 1]]
def σ (j : ℕ) : ℕ := [1, 3, 2, 0].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 5 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 5, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 4, 3].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 5 6 5 0 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 1, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 3, 4, 2].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 5 6 5 0 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 4, 2, 3].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 5 6 5 0 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 2, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 5 6 5 0 1 2 pp lc τ π ∧
      ∀ r < 5, ∀ r' < 5, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (2 + k)) (yv := fun i => yv (1 + i))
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

theorem core : CoreP (5 + 4 - 1) (4 + 6 + 5 - 1 - 2) 4 5 6 pp lc :=
  coreW (T := 0) (P := 5) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr27

namespace Fr28

def pp (r : ℕ) : ℕ := [0, 1, 2, 2, 3, 4, 5].getD r 0
def lc (l : ℕ) : ℕ := [2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 4, 5, 6].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 2, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 1, 2, 3, 4].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [0], [1, 1], [1], [1], [1]]
def vs : List (List ℕ) := [[1], [1], [1], [1, 1]]
def σ (j : ℕ) : ℕ := [1, 2, 3, 0].getD j 0
theorem tP : ∀ p < 6, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 5 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 2, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (2 + σ j) [] := by decide
theorem trc : ∀ p < 6, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 6, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 5].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 2, 3, 5, 4].getD k 0
theorem ok0 : WordOK 6 7 5 5 2 1 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 0, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 6, 4].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 2, 2, 5, 3, 4].getD k 0
theorem ok1 : WordOK 6 7 5 5 2 1 3 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 0, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 3, 6, 4, 5].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 2, 2, 4, 5, 3].getD k 0
theorem ok2 : WordOK 6 7 5 5 2 1 3 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 0, 1, 1, 1]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 6 → yv j < yv i) →
    ∃ τ π, WordOK 6 7 5 5 2 1 3 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (4 + k)) (yv := fun i => yv (3 + i))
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

theorem core : CoreP (7 + 6 - 1) (6 + 5 + 5 - 1 - 3) 6 7 5 pp lc :=
  coreW (T := 2) (P := 5) (b := 1) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr28

namespace Fr29

def pp (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8].getD r 0
def lc (l : ℕ) : ℕ := [5, 6, 7, 8, 9].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 7, 8, 9].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 1, 1, 1, 2, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 0, 0, 0, 0, 1, 2, 3, 4].getD r 0
def lk (r : ℕ) : ℕ := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0], [0], [0], [0], [0], [1, 1], [1], [1], [1]]
def vs : List (List ℕ) := [[1], [1], [1], [1, 1]]
def σ (j : ℕ) : ℕ := [1, 2, 3, 0].getD j 0
theorem tP : ∀ p < 9, ∀ i < rc p, rs p + i < 10 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 10, ∀ j < lk r, ls r + j < 5 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 5, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (5 + σ j) [] := by decide
theorem trc : ∀ p < 9, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 9, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 9, 8].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 5, 6, 8, 7].getD k 0
theorem ok0 : WordOK 9 10 5 5 5 1 4 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 8, 9, 7].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8].getD p 0
def w1 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 5, 8, 6, 7].getD k 0
theorem ok1 : WordOK 9 10 5 5 5 1 4 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 9, 7, 8].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8].getD p 0
def w2 (k : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 5, 7, 8, 6].getD k 0
theorem ok2 : WordOK 9 10 5 5 5 1 4 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 9 → yv j < yv i) →
    ∃ τ π, WordOK 9 10 5 5 5 1 4 pp lc τ π ∧
      ∀ r < 10, ∀ r' < 10, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (7 + k)) (yv := fun i => yv (6 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(8, 9)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(7, 8), (7, 9)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(7, 9), (8, 9)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (10 + 9 - 1) (9 + 5 + 5 - 1 - 4) 9 10 5 pp lc :=
  coreW (T := 5) (P := 5) (b := 1) (u := 4) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr29

namespace Fr30

def pp (r : ℕ) : ℕ := [0, 0, 0, 0, 1, 1, 2].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 2, 3, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 4, 6].getD p 0
def rc (p : ℕ) : ℕ := [4, 2, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 4, 5].getD r 0
def lk (r : ℕ) : ℕ := [1, 1, 1, 1, 0, 1, 1].getD r 0
def ord : List (List ℕ) := [[1, 1, 1, 1], [0, 1], [1]]
def vs : List (List ℕ) := [[1], [0, 1], [1, 1, 1, 1]]
def σ (j : ℕ) : ℕ := [2, 1, 0].getD j 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 3, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 3, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 5].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 0, 0, 1, 2, 1].getD k 0
theorem ok0 : WordOK 3 7 6 6 1 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, -2, -1, 0, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 6, 4].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 0, 0, 2, 1, 1].getD k 0
theorem ok1 : WordOK 3 7 6 6 1 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, -2, -1, 0, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 5, 3, 6, 4].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 0, 1, 2, 0, 1].getD k 0
theorem ok2 : WordOK 3 7 6 6 1 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, -2, -1, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 6, 3].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w3 (k : ℕ) : ℕ := [0, 0, 0, 2, 0, 1, 1].getD k 0
theorem ok3 : WordOK 3 7 6 6 1 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, -2, -1, 1, 2, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 5, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 7 6 6 1 1 2 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamN3 hf hy with c | c | c | c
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
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(3, 5), (4, 5), (4, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(3, 4), (3, 5), (3, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2

theorem core : CoreP (7 + 3 - 1) (3 + 6 + 6 - 1 - 2) 3 7 6 pp lc :=
  coreW (T := 1) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr30

namespace Fr31

def pp (r : ℕ) : ℕ := [0, 0, 0, 1, 1, 2, 2].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 2, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 3, 5].getD p 0
def rc (p : ℕ) : ℕ := [3, 2, 2].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 2, 3, 3, 4, 5].getD r 0
def lk (r : ℕ) : ℕ := [1, 1, 1, 0, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[1, 1, 1], [0, 1], [1, 1]]
def vs : List (List ℕ) := [[0, 1], [1, 1], [1, 1, 1]]
def σ (j : ℕ) : ℕ := [1, 2, 0].getD j 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 3, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 3, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 6, 4, 5].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 0, 1, 2, 2, 1].getD k 0
theorem ok0 : WordOK 3 7 6 6 1 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, -2, -1, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 6, 3, 5].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 0, 2, 1, 2, 1].getD k 0
theorem ok1 : WordOK 3 7 6 6 1 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, -2, -1, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 4, 3, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 6, 2, 3, 4, 5].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 1, 1, 2, 2, 0].getD k 0
theorem ok2 : WordOK 3 7 6 6 1 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, -2, 1, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 3, 2, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 1, 2, 5, 6, 3, 4].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w3 (k : ℕ) : ℕ := [0, 0, 0, 2, 2, 1, 1].getD k 0
theorem ok3 : WordOK 3 7 6 6 1 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, -2, -1, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 4, 3, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t4 (r : ℕ) : ℕ := [0, 1, 6, 2, 4, 3, 5].getD r 0
def p4 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w4 (k : ℕ) : ℕ := [0, 0, 1, 2, 1, 2, 0].getD k 0
theorem ok4 : WordOK 3 7 6 6 1 1 2 pp lc t4 p4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, -2, 2, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 4, 2, 3, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t5 (r : ℕ) : ℕ := [0, 1, 3, 5, 6, 2, 4].getD r 0
def p5 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w5 (k : ℕ) : ℕ := [0, 0, 2, 0, 2, 1, 1].getD k 0
theorem ok5 : WordOK 3 7 6 6 1 1 2 pp lc t5 p5 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, -2, 0, 1, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 4, 3, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t6 (r : ℕ) : ℕ := [0, 1, 4, 5, 6, 2, 3].getD r 0
def p6 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w6 (k : ℕ) : ℕ := [0, 0, 2, 2, 0, 1, 1].getD k 0
theorem ok6 : WordOK 3 7 6 6 1 1 2 pp lc t6 p6 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, -2, 1, 1, 2, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 5, 3, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t7 (r : ℕ) : ℕ := [0, 2, 4, 5, 6, 1, 3].getD r 0
def p7 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w7 (k : ℕ) : ℕ := [0, 2, 0, 2, 0, 1, 1].getD k 0
theorem ok7 : WordOK 3 7 6 6 1 1 2 pp lc t7 p7 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, -1, 0, 1, 2, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 3, 5, 2, 4].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t8 (r : ℕ) : ℕ := [0, 3, 6, 1, 4, 2, 5].getD r 0
def p8 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w8 (k : ℕ) : ℕ := [0, 1, 2, 0, 1, 2, 0].getD k 0
theorem ok8 : WordOK 3 7 6 6 1 1 2 pp lc t8 p8 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, 0, 1, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 4, 3, 2, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 7 6 6 1 1 2 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamN4 hf hy with c | c | c | c | c | c | c | c | c
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 6), (5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 6), (5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(2, 6), (3, 6), (4, 6), (5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(3, 5), (3, 6), (4, 5), (4, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t4, p4, word_of hf hy ok4 (w := w4) (by decide) (by decide) [(2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t5, p5, word_of hf hy ok5 (w := w5) (by decide) (by decide) [(2, 3), (2, 5), (2, 6), (4, 5), (4, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    refine ⟨t6, p6, word_of hf hy ok6 (w := w6) (by decide) (by decide) [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)]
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
    refine ⟨t7, p7, word_of hf hy ok7 (w := w7) (by decide) (by decide) [(1, 2), (1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (3, 6)]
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
    refine ⟨t8, p8, word_of hf hy ok8 (w := w8) (by decide) (by decide) [(1, 3), (1, 6), (2, 3), (2, 4), (2, 6), (4, 6), (5, 6)]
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

theorem core : CoreP (7 + 3 - 1) (3 + 6 + 6 - 1 - 2) 3 7 6 pp lc :=
  coreW (T := 1) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr31

namespace Fr32

def pp (r : ℕ) : ℕ := [0, 0, 0, 1, 1, 1, 2].getD r 0
def lc (l : ℕ) : ℕ := [1, 2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 3, 6].getD p 0
def rc (p : ℕ) : ℕ := [3, 3, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 1, 2, 3, 4, 5].getD r 0
def lk (r : ℕ) : ℕ := [0, 1, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0, 1, 1], [1, 1, 1], [1]]
def vs : List (List ℕ) := [[1], [0, 1, 1], [1, 1, 1]]
def σ (j : ℕ) : ℕ := [2, 0, 1].getD j 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 3, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 3, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 5].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 0, 1, 1, 2, 1].getD k 0
theorem ok0 : WordOK 3 7 6 6 1 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 1, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 6, 4].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 0, 1, 2, 1, 1].getD k 0
theorem ok1 : WordOK 3 7 6 6 1 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 1, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 6, 3].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 0, 2, 1, 1, 1].getD k 0
theorem ok2 : WordOK 3 7 6 6 1 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 2, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 4, 5, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 1, 4, 2, 5, 6, 3].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w3 (k : ℕ) : ℕ := [0, 0, 1, 2, 0, 1, 1].getD k 0
theorem ok3 : WordOK 3 7 6 6 1 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 0, 1, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 2, 1, 4, 5, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t4 (r : ℕ) : ℕ := [0, 1, 3, 4, 5, 6, 2].getD r 0
def p4 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w4 (k : ℕ) : ℕ := [0, 0, 2, 0, 1, 1, 1].getD k 0
theorem ok4 : WordOK 3 7 6 6 1 1 2 pp lc t4 p4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 0, 1, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 3, 4, 5, 2].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 7 6 6 1 1 2 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamN5 hf hy with c | c | c | c | c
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
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(3, 4), (3, 5), (3, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(2, 4), (3, 4), (3, 5), (3, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t4, p4, word_of hf hy ok4 (w := w4) (by decide) (by decide) [(2, 3), (2, 4), (2, 5), (2, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3

theorem core : CoreP (7 + 3 - 1) (3 + 6 + 6 - 1 - 2) 3 7 6 pp lc :=
  coreW (T := 1) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr32

namespace Fr33

def pp (r : ℕ) : ℕ := [0, 0, 0, 1, 1, 2, 2].getD r 0
def lc (l : ℕ) : ℕ := [1, 2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 3, 5].getD p 0
def rc (p : ℕ) : ℕ := [3, 2, 2].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 1, 2, 3, 4, 5].getD r 0
def lk (r : ℕ) : ℕ := [0, 1, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0, 1, 1], [1, 1], [1, 1]]
def vs : List (List ℕ) := [[1, 1], [1, 1], [0, 1, 1]]
def σ (j : ℕ) : ℕ := [1, 2, 0].getD j 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 3, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 3, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 6, 4, 5].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 0, 1, 2, 2, 1].getD k 0
theorem ok0 : WordOK 3 7 6 6 1 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 1, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 6, 3, 5].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 0, 2, 1, 2, 1].getD k 0
theorem ok1 : WordOK 3 7 6 6 1 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 2, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 4, 3, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 6, 2, 3, 4, 5].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 1, 1, 2, 2, 0].getD k 0
theorem ok2 : WordOK 3 7 6 6 1 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 0, 1, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 3, 1, 2, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 1, 2, 5, 6, 3, 4].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w3 (k : ℕ) : ℕ := [0, 0, 0, 2, 2, 1, 1].getD k 0
theorem ok3 : WordOK 3 7 6 6 1 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 2, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 3, 4, 2, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t4 (r : ℕ) : ℕ := [0, 1, 6, 2, 4, 3, 5].getD r 0
def p4 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w4 (k : ℕ) : ℕ := [0, 0, 1, 2, 1, 2, 0].getD k 0
theorem ok4 : WordOK 3 7 6 6 1 1 2 pp lc t4 p4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 0, 2, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 4, 1, 2, 3, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t5 (r : ℕ) : ℕ := [0, 1, 3, 5, 6, 2, 4].getD r 0
def p5 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w5 (k : ℕ) : ℕ := [0, 0, 2, 0, 2, 1, 1].getD k 0
theorem ok5 : WordOK 3 7 6 6 1 1 2 pp lc t5 p5 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 0, 1, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 3, 4, 2, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t6 (r : ℕ) : ℕ := [0, 1, 4, 5, 6, 2, 3].getD r 0
def p6 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w6 (k : ℕ) : ℕ := [0, 0, 2, 2, 0, 1, 1].getD k 0
theorem ok6 : WordOK 3 7 6 6 1 1 2 pp lc t6 p6 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, 1, 1, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 4, 5, 2, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t7 (r : ℕ) : ℕ := [0, 2, 4, 5, 6, 1, 3].getD r 0
def p7 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w7 (k : ℕ) : ℕ := [0, 2, 0, 2, 0, 1, 1].getD k 0
theorem ok7 : WordOK 3 7 6 6 1 1 2 pp lc t7 p7 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 0, 1, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 2, 4, 5, 1, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t8 (r : ℕ) : ℕ := [0, 3, 6, 1, 4, 2, 5].getD r 0
def p8 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w8 (k : ℕ) : ℕ := [0, 1, 2, 0, 1, 2, 0].getD k 0
theorem ok8 : WordOK 3 7 6 6 1 1 2 pp lc t8 p8 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-1, 0, 1, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [1, 4, 0, 3, 2, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 7 6 6 1 1 2 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamN4 hf hy with c | c | c | c | c | c | c | c | c
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 6), (5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 6), (5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(2, 6), (3, 6), (4, 6), (5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · obtain ⟨c0, c1, c2, c3⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(3, 5), (3, 6), (4, 5), (4, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t4, p4, word_of hf hy ok4 (w := w4) (by decide) (by decide) [(2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4⟩ := c
    refine ⟨t5, p5, word_of hf hy ok5 (w := w5) (by decide) (by decide) [(2, 3), (2, 5), (2, 6), (4, 5), (4, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := c
    refine ⟨t6, p6, word_of hf hy ok6 (w := w6) (by decide) (by decide) [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)]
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
    refine ⟨t7, p7, word_of hf hy ok7 (w := w7) (by decide) (by decide) [(1, 2), (1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (3, 6)]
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
    refine ⟨t8, p8, word_of hf hy ok8 (w := w8) (by decide) (by decide) [(1, 3), (1, 6), (2, 3), (2, 4), (2, 6), (4, 6), (5, 6)]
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

theorem core : CoreP (7 + 3 - 1) (3 + 6 + 6 - 1 - 2) 3 7 6 pp lc :=
  coreW (T := 1) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr33

namespace Fr34

def pp (r : ℕ) : ℕ := [0, 0, 0, 0, 1, 1, 2].getD r 0
def lc (l : ℕ) : ℕ := [1, 2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 4, 6].getD p 0
def rc (p : ℕ) : ℕ := [4, 2, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 1, 2, 3, 4, 5].getD r 0
def lk (r : ℕ) : ℕ := [0, 1, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0, 1, 1, 1], [1, 1], [1]]
def vs : List (List ℕ) := [[1], [1, 1], [0, 1, 1, 1]]
def σ (j : ℕ) : ℕ := [2, 1, 0].getD j 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 3, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 3, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 5].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 0, 0, 1, 2, 1].getD k 0
theorem ok0 : WordOK 3 7 6 6 1 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 6, 4].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 0, 0, 2, 1, 1].getD k 0
theorem ok1 : WordOK 3 7 6 6 1 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 5, 3, 6, 4].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 0, 1, 2, 0, 1].getD k 0
theorem ok2 : WordOK 3 7 6 6 1 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 1, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 3, 2, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 6, 3].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w3 (k : ℕ) : ℕ := [0, 0, 0, 2, 0, 1, 1].getD k 0
theorem ok3 : WordOK 3 7 6 6 1 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 1, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 4, 5, 3].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 7 6 6 1 1 2 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamN3 hf hy with c | c | c | c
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
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(3, 5), (4, 5), (4, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(3, 4), (3, 5), (3, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2

theorem core : CoreP (7 + 3 - 1) (3 + 6 + 6 - 1 - 2) 3 7 6 pp lc :=
  coreW (T := 1) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr34

namespace Fr35

def pp (r : ℕ) : ℕ := [0, 0, 0, 0, 0, 1, 2].getD r 0
def lc (l : ℕ) : ℕ := [1, 2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 5, 6].getD p 0
def rc (p : ℕ) : ℕ := [5, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 1, 2, 3, 4, 5].getD r 0
def lk (r : ℕ) : ℕ := [0, 1, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0, 1, 1, 1, 1], [1], [1]]
def vs : List (List ℕ) := [[1], [1], [0, 1, 1, 1, 1]]
def σ (j : ℕ) : ℕ := [1, 2, 0].getD j 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 3, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 3, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 6, 5].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 0, 0, 0, 2, 1].getD k 0
theorem ok0 : WordOK 3 7 6 6 1 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 1, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 3, 6, 4, 5].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 0, 0, 1, 2, 0].getD k 0
theorem ok1 : WordOK 3 7 6 6 1 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 4, 3, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 6, 4].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 0, 0, 2, 0, 1].getD k 0
theorem ok2 : WordOK 3 7 6 6 1 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 7 6 6 1 1 2 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamN6 hf hy with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(4, 6), (5, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(4, 5), (4, 6)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (7 + 3 - 1) (3 + 6 + 6 - 1 - 2) 3 7 6 pp lc :=
  coreW (T := 1) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr35

namespace Fr36

def pp (r : ℕ) : ℕ := [0, 0, 1, 2, 2, 2, 2].getD r 0
def lc (l : ℕ) : ℕ := [1, 2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 2, 3].getD p 0
def rc (p : ℕ) : ℕ := [2, 1, 4].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 1, 2, 3, 4, 5].getD r 0
def lk (r : ℕ) : ℕ := [0, 1, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0, 1], [1], [1, 1, 1, 1]]
def vs : List (List ℕ) := [[1], [0, 1], [1, 1, 1, 1]]
def σ (j : ℕ) : ℕ := [1, 0, 2].getD j 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 3, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 3, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 1, 2, 2, 2, 2].getD k 0
theorem ok0 : WordOK 3 7 6 6 1 0 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, -1, 1, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 7 6 6 1 0 3 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  exact ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [] (by decide)
    fun p hp => by simp at hp⟩

theorem core : CoreP (7 + 3 - 0) (3 + 6 + 6 - 1 - 3) 3 7 6 pp lc :=
  coreW (T := 1) (P := 6) (b := 0) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr36

namespace Fr37

def pp (r : ℕ) : ℕ := [0, 0, 1, 1, 1, 2, 2].getD r 0
def lc (l : ℕ) : ℕ := [1, 2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 2, 5].getD p 0
def rc (p : ℕ) : ℕ := [2, 3, 2].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 1, 2, 3, 4, 5].getD r 0
def lk (r : ℕ) : ℕ := [0, 1, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0, 1], [1, 1, 1], [1, 1]]
def vs : List (List ℕ) := [[0, 1], [1, 1], [1, 1, 1]]
def σ (j : ℕ) : ℕ := [0, 2, 1].getD j 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 3, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 3, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 1, 1, 1, 2, 2].getD k 0
theorem ok0 : WordOK 3 7 6 6 1 0 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, -1, 0, 1, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 7 6 6 1 0 3 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  exact ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [] (by decide)
    fun p hp => by simp at hp⟩

theorem core : CoreP (7 + 3 - 0) (3 + 6 + 6 - 1 - 3) 3 7 6 pp lc :=
  coreW (T := 1) (P := 6) (b := 0) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr37

namespace Fr38

def pp (r : ℕ) : ℕ := [0, 1, 1, 1, 2, 2, 2].getD r 0
def lc (l : ℕ) : ℕ := [0, 2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 4].getD p 0
def rc (p : ℕ) : ℕ := [1, 3, 3].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 1, 2, 3, 4, 5].getD r 0
def lk (r : ℕ) : ℕ := [1, 0, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[1], [0, 1, 1], [1, 1, 1]]
def vs : List (List ℕ) := [[1], [0, 1, 1], [1, 1, 1]]
def σ (j : ℕ) : ℕ := [0, 1, 2].getD j 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 3, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 3, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 1, 1, 2, 2, 2].getD k 0
theorem ok0 : WordOK 3 7 6 6 1 0 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-4, -1, 0, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 7 6 6 1 0 3 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  exact ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [] (by decide)
    fun p hp => by simp at hp⟩

theorem core : CoreP (7 + 3 - 0) (3 + 6 + 6 - 1 - 3) 3 7 6 pp lc :=
  coreW (T := 1) (P := 6) (b := 0) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr38

namespace Fr39

def pp (r : ℕ) : ℕ := [0, 0, 0, 1, 1, 2, 2].getD r 0
def lc (l : ℕ) : ℕ := [1, 2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 3, 5].getD p 0
def rc (p : ℕ) : ℕ := [3, 2, 2].getD p 0
def ls (r : ℕ) : ℕ := [0, 0, 1, 2, 3, 4, 5].getD r 0
def lk (r : ℕ) : ℕ := [0, 1, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[0, 1, 1], [1, 1], [1, 1]]
def vs : List (List ℕ) := [[1, 1], [1, 1], [0, 1, 1]]
def σ (j : ℕ) : ℕ := [1, 2, 0].getD j 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 3, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 3, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 0, 1, 1, 2, 2].getD k 0
theorem ok0 : WordOK 3 7 6 6 1 0 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-3, -2, 0, 1, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 7 6 6 1 0 3 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  exact ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [] (by decide)
    fun p hp => by simp at hp⟩

theorem core : CoreP (7 + 3 - 0) (3 + 6 + 6 - 1 - 3) 3 7 6 pp lc :=
  coreW (T := 1) (P := 6) (b := 0) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr39

namespace Fr40

def pp (r : ℕ) : ℕ := [0, 1, 1, 1, 1, 2, 2].getD r 0
def lc (l : ℕ) : ℕ := [0, 2, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 5].getD p 0
def rc (p : ℕ) : ℕ := [1, 4, 2].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 1, 2, 3, 4, 5].getD r 0
def lk (r : ℕ) : ℕ := [1, 0, 1, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[1], [0, 1, 1, 1], [1, 1]]
def vs : List (List ℕ) := [[1], [1, 1], [0, 1, 1, 1]]
def σ (j : ℕ) : ℕ := [0, 2, 1].getD j 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 3, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 3, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 1, 1, 1, 2, 2].getD k 0
theorem ok0 : WordOK 3 7 6 6 1 0 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-4, -1, 0, 1, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 7 6 6 1 0 3 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  exact ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [] (by decide)
    fun p hp => by simp at hp⟩

theorem core : CoreP (7 + 3 - 0) (3 + 6 + 6 - 1 - 3) 3 7 6 pp lc :=
  coreW (T := 1) (P := 6) (b := 0) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr40

namespace Fr41

def pp (r : ℕ) : ℕ := [0, 1, 2, 2, 2, 2, 2].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 3, 4, 5, 6].getD l 0
def rs (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def rc (p : ℕ) : ℕ := [1, 1, 5].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 2, 2, 3, 4, 5].getD r 0
def lk (r : ℕ) : ℕ := [1, 1, 0, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[1], [1], [0, 1, 1, 1, 1]]
def vs : List (List ℕ) := [[1], [1], [0, 1, 1, 1, 1]]
def σ (j : ℕ) : ℕ := [0, 1, 2].getD j 0
theorem tP : ∀ p < 3, ∀ i < rc p, rs p + i < 7 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 7, ∀ j < lk r, ls r + j < 6 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 3, σ j < 3 := by decide
theorem tσi : ∀ j < 3, ∀ j' < 3, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 3, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 3, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 3, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2].getD p 0
def w0 (k : ℕ) : ℕ := [0, 1, 2, 2, 2, 2, 2].getD k 0
theorem ok0 : WordOK 3 7 6 6 1 0 3 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-4, -2, 1, 2, 2, 2]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 7 6 6 1 0 3 pp lc τ π ∧
      ∀ r < 7, ∀ r' < 7, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  exact ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [] (by decide)
    fun p hp => by simp at hp⟩

theorem core : CoreP (7 + 3 - 0) (3 + 6 + 6 - 1 - 3) 3 7 6 pp lc :=
  coreW (T := 1) (P := 6) (b := 0) (u := 3) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr41

namespace Fr42

def pp (r : ℕ) : ℕ := [0, 0, 0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 2, 2, 2, 3, 4, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 3, 4, 5].getD p 0
def rc (p : ℕ) : ℕ := [3, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 2, 5, 6, 7].getD r 0
def lk (r : ℕ) : ℕ := [1, 1, 3, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[1, 1, 3], [1], [1], [1]]
def vs : List (List ℕ) := [[1], [1], [1], [1, 1, 3]]
def σ (j : ℕ) : ℕ := [1, 2, 3, 0].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 6 8 6 0 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 0, 0, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 3].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 6 8 6 0 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 0, 0, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 5, 3, 4].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 0, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 6 8 6 0 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 0, 0, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 6 8 6 0 1 2 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (3 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(3, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (6 + 4 - 1) (4 + 8 + 6 - 1 - 2) 4 6 8 pp lc :=
  coreW (T := 0) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr42

namespace Fr43

def pp (r : ℕ) : ℕ := [0, 0, 0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 1, 2, 2, 3, 4, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 3, 4, 5].getD p 0
def rc (p : ℕ) : ℕ := [3, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 3, 5, 6, 7].getD r 0
def lk (r : ℕ) : ℕ := [1, 2, 2, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[1, 2, 2], [1], [1], [1]]
def vs : List (List ℕ) := [[1], [1], [1], [1, 2, 2]]
def σ (j : ℕ) : ℕ := [1, 2, 3, 0].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 6 8 6 0 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, -1, 0, 0, 2, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 3].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 6 8 6 0 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, -1, 0, 0, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 5, 3, 4].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 0, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 6 8 6 0 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, -1, 0, 0, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 6 8 6 0 1 2 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (3 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(3, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (6 + 4 - 1) (4 + 8 + 6 - 1 - 2) 4 6 8 pp lc :=
  coreW (T := 0) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr43

namespace Fr44

def pp (r : ℕ) : ℕ := [0, 0, 1, 2, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 1, 1, 2, 3, 4, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 2, 3, 5].getD p 0
def rc (p : ℕ) : ℕ := [2, 1, 2, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 4, 5, 6, 7].getD r 0
def lk (r : ℕ) : ℕ := [1, 3, 1, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[1, 3], [1], [1, 1], [1]]
def vs : List (List ℕ) := [[1], [1], [1, 1], [1, 3]]
def σ (j : ℕ) : ℕ := [1, 3, 2, 0].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 1, 2, 3, 2].getD k 0
theorem ok0 : WordOK 4 6 8 6 0 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, -1, -1, 1, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 3].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 1, 3, 2, 2].getD k 0
theorem ok1 : WordOK 4 6 8 6 0 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, -1, -1, 1, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 3, 4, 5, 2].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 3, 1, 2, 2].getD k 0
theorem ok2 : WordOK 4 6 8 6 0 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, -1, -1, 2, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 1, 4, 2, 5, 3].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w3 (k : ℕ) : ℕ := [0, 0, 2, 3, 1, 2].getD k 0
theorem ok3 : WordOK 4 6 8 6 0 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, -1, -1, 2, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 5, 4, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 6 8 6 0 1 2 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamF (f := fun k => f (2 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(2, 3), (2, 4), (2, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(2, 4), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2

theorem core : CoreP (6 + 4 - 1) (4 + 8 + 6 - 1 - 2) 4 6 8 pp lc :=
  coreW (T := 0) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr44

namespace Fr45

def pp (r : ℕ) : ℕ := [0, 0, 1, 2, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 2, 3, 3, 4, 4, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 2, 3, 5].getD p 0
def rc (p : ℕ) : ℕ := [2, 1, 2, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 7].getD r 0
def lk (r : ℕ) : ℕ := [1, 1, 1, 2, 2, 1].getD r 0
def ord : List (List ℕ) := [[1, 1], [1], [2, 2], [1]]
def vs : List (List ℕ) := [[1], [1], [1, 1], [2, 2]]
def σ (j : ℕ) : ℕ := [1, 3, 0, 2].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 1, 2, 3, 2].getD k 0
theorem ok0 : WordOK 4 6 8 6 0 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 1, 3, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 3].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 1, 3, 2, 2].getD k 0
theorem ok1 : WordOK 4 6 8 6 0 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 1, 3, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 3, 4, 5, 2].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 3, 1, 2, 2].getD k 0
theorem ok2 : WordOK 4 6 8 6 0 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 2, 3, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 1, 4, 2, 5, 3].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w3 (k : ℕ) : ℕ := [0, 0, 2, 3, 1, 2].getD k 0
theorem ok3 : WordOK 4 6 8 6 0 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 2, 2, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 4, 2, 3, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 6 8 6 0 1 2 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamF (f := fun k => f (2 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(2, 3), (2, 4), (2, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(2, 4), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2

theorem core : CoreP (6 + 4 - 1) (4 + 8 + 6 - 1 - 2) 4 6 8 pp lc :=
  coreW (T := 0) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr45

namespace Fr46

def pp (r : ℕ) : ℕ := [0, 0, 0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 5, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 3, 4, 5].getD p 0
def rc (p : ℕ) : ℕ := [3, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 2, 3, 4, 5].getD r 0
def lk (r : ℕ) : ℕ := [1, 1, 1, 1, 1, 3].getD r 0
def ord : List (List ℕ) := [[1, 1, 1], [1], [1], [3]]
def vs : List (List ℕ) := [[1], [1], [3], [1, 1, 1]]
def σ (j : ℕ) : ℕ := [1, 2, 3, 0].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 6 8 6 0 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 2, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 3].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 6 8 6 0 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 3, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 5, 3, 4].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 0, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 6 8 6 0 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 3, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 6 8 6 0 1 2 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (3 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(3, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (6 + 4 - 1) (4 + 8 + 6 - 1 - 2) 4 6 8 pp lc :=
  coreW (T := 0) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr46

namespace Fr47

def pp (r : ℕ) : ℕ := [0, 0, 0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 2, 2, 3, 4, 5, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 3, 4, 5].getD p 0
def rc (p : ℕ) : ℕ := [3, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 6].getD r 0
def lk (r : ℕ) : ℕ := [1, 1, 2, 1, 1, 2].getD r 0
def ord : List (List ℕ) := [[1, 1, 2], [1], [1], [2]]
def vs : List (List ℕ) := [[1], [1], [2], [1, 1, 2]]
def σ (j : ℕ) : ℕ := [1, 2, 3, 0].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 6 8 6 0 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 0, 2, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 3].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 6 8 6 0 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 0, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 5, 3, 4].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 0, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 6 8 6 0 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 0, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 6 8 6 0 1 2 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (3 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(3, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (6 + 4 - 1) (4 + 8 + 6 - 1 - 2) 4 6 8 pp lc :=
  coreW (T := 0) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr47

namespace Fr48

def pp (r : ℕ) : ℕ := [0, 0, 1, 2, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 1, 2, 3, 4, 4, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 2, 3, 5].getD p 0
def rc (p : ℕ) : ℕ := [2, 1, 2, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 3, 4, 5, 7].getD r 0
def lk (r : ℕ) : ℕ := [1, 2, 1, 1, 2, 1].getD r 0
def ord : List (List ℕ) := [[1, 2], [1], [1, 2], [1]]
def vs : List (List ℕ) := [[1], [1], [1, 2], [1, 2]]
def σ (j : ℕ) : ℕ := [1, 3, 0, 2].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 1, 2, 3, 2].getD k 0
theorem ok0 : WordOK 4 6 8 6 0 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, -1, 1, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 3].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 1, 3, 2, 2].getD k 0
theorem ok1 : WordOK 4 6 8 6 0 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, -1, 1, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 3, 4, 5, 2].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 3, 1, 2, 2].getD k 0
theorem ok2 : WordOK 4 6 8 6 0 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, -1, 2, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 1, 4, 2, 5, 3].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w3 (k : ℕ) : ℕ := [0, 0, 2, 3, 1, 2].getD k 0
theorem ok3 : WordOK 4 6 8 6 0 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, -1, 2, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 4, 3, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 6 8 6 0 1 2 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamF (f := fun k => f (2 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(2, 3), (2, 4), (2, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(2, 4), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2

theorem core : CoreP (6 + 4 - 1) (4 + 8 + 6 - 1 - 2) 4 6 8 pp lc :=
  coreW (T := 0) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr48

namespace Fr49

def pp (r : ℕ) : ℕ := [0, 0, 1, 2, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 2, 2, 2, 3, 4, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 2, 3, 5].getD p 0
def rc (p : ℕ) : ℕ := [2, 1, 2, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 2, 5, 6, 7].getD r 0
def lk (r : ℕ) : ℕ := [1, 1, 3, 1, 1, 1].getD r 0
def ord : List (List ℕ) := [[1, 1], [3], [1, 1], [1]]
def vs : List (List ℕ) := [[1], [3], [1, 1], [1, 1]]
def σ (j : ℕ) : ℕ := [3, 1, 0, 2].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 1, 2, 3, 2].getD k 0
theorem ok0 : WordOK 4 6 8 6 0 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 1, 1, 1, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 3].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 1, 3, 2, 2].getD k 0
theorem ok1 : WordOK 4 6 8 6 0 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 1, 1, 1, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 3, 4, 5, 2].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 3, 1, 2, 2].getD k 0
theorem ok2 : WordOK 4 6 8 6 0 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 2, 2, 2, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 1, 4, 2, 5, 3].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w3 (k : ℕ) : ℕ := [0, 0, 2, 3, 1, 2].getD k 0
theorem ok3 : WordOK 4 6 8 6 0 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 2, 3, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 3, 4, 5, 2, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 6 8 6 0 1 2 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamF (f := fun k => f (2 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(2, 3), (2, 4), (2, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(2, 4), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2

theorem core : CoreP (6 + 4 - 1) (4 + 8 + 6 - 1 - 2) 4 6 8 pp lc :=
  coreW (T := 0) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr49

namespace Fr50

def pp (r : ℕ) : ℕ := [0, 0, 1, 2, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 1, 2, 3, 4, 5, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 2, 3, 5].getD p 0
def rc (p : ℕ) : ℕ := [2, 1, 2, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 3, 4, 5, 6].getD r 0
def lk (r : ℕ) : ℕ := [1, 2, 1, 1, 1, 2].getD r 0
def ord : List (List ℕ) := [[1, 2], [1], [1, 1], [2]]
def vs : List (List ℕ) := [[1], [2], [1, 1], [1, 2]]
def σ (j : ℕ) : ℕ := [1, 3, 2, 0].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 1, 2, 3, 2].getD k 0
theorem ok0 : WordOK 4 6 8 6 0 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, -1, 1, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 3].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 1, 3, 2, 2].getD k 0
theorem ok1 : WordOK 4 6 8 6 0 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, -1, 1, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 3, 4, 5, 2].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 3, 1, 2, 2].getD k 0
theorem ok2 : WordOK 4 6 8 6 0 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, -1, 2, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 1, 4, 2, 5, 3].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w3 (k : ℕ) : ℕ := [0, 0, 2, 3, 1, 2].getD k 0
theorem ok3 : WordOK 4 6 8 6 0 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, -1, 2, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 4, 3, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 6 8 6 0 1 2 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamF (f := fun k => f (2 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(2, 3), (2, 4), (2, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(2, 4), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2

theorem core : CoreP (6 + 4 - 1) (4 + 8 + 6 - 1 - 2) 4 6 8 pp lc :=
  coreW (T := 0) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr50

namespace Fr51

def pp (r : ℕ) : ℕ := [0, 0, 0, 1, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 2, 3, 3, 4, 4, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 3, 4, 5].getD p 0
def rc (p : ℕ) : ℕ := [3, 1, 1, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 7].getD r 0
def lk (r : ℕ) : ℕ := [1, 1, 1, 2, 2, 1].getD r 0
def ord : List (List ℕ) := [[1, 1, 1], [2], [2], [1]]
def vs : List (List ℕ) := [[1], [2], [2], [1, 1, 1]]
def σ (j : ℕ) : ℕ := [3, 1, 2, 0].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 0, 1, 3, 2].getD k 0
theorem ok0 : WordOK 4 6 8 6 0 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 2, 2, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 3].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 0, 3, 1, 2].getD k 0
theorem ok1 : WordOK 4 6 8 6 0 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 3, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 2, 5, 3, 4].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 0, 2, 3, 1].getD k 0
theorem ok2 : WordOK 4 6 8 6 0 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 0, 3, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 6 8 6 0 1 2 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamA (f := fun k => f (3 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(3, 5), (4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1

theorem core : CoreP (6 + 4 - 1) (4 + 8 + 6 - 1 - 2) 4 6 8 pp lc :=
  coreW (T := 0) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr51

namespace Fr52

def pp (r : ℕ) : ℕ := [0, 0, 1, 2, 2, 3].getD r 0
def lc (l : ℕ) : ℕ := [0, 1, 2, 2, 3, 4, 5, 5].getD l 0
def rs (p : ℕ) : ℕ := [0, 2, 3, 5].getD p 0
def rc (p : ℕ) : ℕ := [2, 1, 2, 1].getD p 0
def ls (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 6].getD r 0
def lk (r : ℕ) : ℕ := [1, 1, 2, 1, 1, 2].getD r 0
def ord : List (List ℕ) := [[1, 1], [2], [1, 1], [2]]
def vs : List (List ℕ) := [[2], [2], [1, 1], [1, 1]]
def σ (j : ℕ) : ℕ := [1, 3, 0, 2].getD j 0
theorem tP : ∀ p < 4, ∀ i < rc p, rs p + i < 6 ∧ pp (rs p + i) = p := by decide
theorem tL : ∀ r < 6, ∀ j < lk r, ls r + j < 8 ∧ lc (ls r + j) = r := by decide
theorem tσ : ∀ j < 4, σ j < 4 := by decide
theorem tσi : ∀ j < 4, ∀ j' < 4, σ j = σ j' → j = j' := by decide
theorem tord0 : ∀ p < 0, ord.getD p [] = [0] := by decide
theorem tordS : ∀ j < 4, vs.getD j [] = ord.getD (0 + σ j) [] := by decide
theorem trc : ∀ p < 4, (ord.getD p []).length ≤ rc p := by decide
theorem tlk : ∀ p < 4, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i) := by decide

def t0 (r : ℕ) : ℕ := [0, 1, 2, 3, 5, 4].getD r 0
def p0 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w0 (k : ℕ) : ℕ := [0, 0, 1, 2, 3, 2].getD k 0
theorem ok0 : WordOK 4 6 8 6 0 1 2 pp lc t0 p0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 1, 1, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t1 (r : ℕ) : ℕ := [0, 1, 2, 4, 5, 3].getD r 0
def p1 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w1 (k : ℕ) : ℕ := [0, 0, 1, 3, 2, 2].getD k 0
theorem ok1 : WordOK 4 6 8 6 0 1 2 pp lc t1 p1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 1, 1, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t2 (r : ℕ) : ℕ := [0, 1, 3, 4, 5, 2].getD r 0
def p2 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w2 (k : ℕ) : ℕ := [0, 0, 3, 1, 2, 2].getD k 0
theorem ok2 : WordOK 4 6 8 6 0 1 2 pp lc t2 p2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 2, 2, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 2, 3, 4, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩
def t3 (r : ℕ) : ℕ := [0, 1, 4, 2, 5, 3].getD r 0
def p3 (p : ℕ) : ℕ := [0, 1, 2, 3].getD p 0
def w3 (k : ℕ) : ℕ := [0, 0, 2, 3, 1, 2].getD k 0
theorem ok3 : WordOK 4 6 8 6 0 1 2 pp lc t3 p3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, listOK_dom (d0 := [-2, -1, 2, 3, 3, 3, 3, 3]) (Scr.okL_sound (by decide) (by decide))
      (σ := fun j => [0, 1, 3, 4, 2, 5, 6, 7].getD j 0) ⟨by decide, by decide⟩ (by simp) (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 4 → yv j < yv i) →
    ∃ τ π, WordOK 4 6 8 6 0 1 2 pp lc τ π ∧
      ∀ r < 6, ∀ r' < 6, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r)) := by
  intro f yv hf hy
  rcases dsFamF (f := fun k => f (2 + k)) (yv := fun i => yv (1 + i))
    (fun x y h => hf (by omega)) (fun i j h1 h2 => hy _ _ (by omega) (by omega)) with c | c | c | c
  · have c0 := c
    refine ⟨t0, p0, word_of hf hy ok0 (w := w0) (by decide) (by decide) [(4, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; exact c0
  · obtain ⟨c0, c1⟩ := c
    refine ⟨t1, p1, word_of hf hy ok1 (w := w1) (by decide) (by decide) [(3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact c0
    · exact c1
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t2, p2, word_of hf hy ok2 (w := w2) (by decide) (by decide) [(2, 3), (2, 4), (2, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
  · obtain ⟨c0, c1, c2⟩ := c
    refine ⟨t3, p3, word_of hf hy ok3 (w := w3) (by decide) (by decide) [(2, 4), (3, 4), (3, 5)]
      (by decide) fun p hp => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2

theorem core : CoreP (6 + 4 - 1) (4 + 8 + 6 - 1 - 2) 4 6 8 pp lc :=
  coreW (T := 0) (P := 6) (b := 1) (u := 2) rfl (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hW

end Fr52
end SevenFifths
