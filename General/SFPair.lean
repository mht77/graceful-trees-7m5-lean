import SFUnits

/-!
# A pair at the end of a list (`source/zeroforest/proof.tex` Theorem 2, l.74–182)

After a raw unit prefix two last members, placed together as a two-component forest, give the
outputs `(1, 2)` (column I, `P, C` or `C, C`) or `(2, 2*)` (column II, `K, C`). Large guard counts
come from two ordinary joins; `k = 0` (and `k = 1` in column II) from the forest words of
`source/zeroforest/proof.tex` l.122–163, checked here by the Boolean checker `fwChk` with `decide`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-! ## Forest words and their checker -/

/-- The edge sum at vertex `i + 1` of the word `w` with digits `p`. -/
def wsum (w p : List ℕ) (i : ℕ) : ℕ := p.getD (i + 1) 0 + p.getD (w.getD i 0) 0

/-- Two component words (`w₁, w₂` with sides and digits) placed together: roots below `R`,
distinct digits per side, root-side digits below `Ar`, other-side digits below `Br`, distinct
internal sums, all below `Sm` and outside `E`. -/
structure FW (w1 : List ℕ) (s1 : List Bool) (p1 : List ℕ) (w2 : List ℕ) (s2 : List Bool)
    (p2 : List ℕ) (Ar Br R Sm : ℕ) (E : List ℕ) : Prop where
  r1 : p1.getD 0 0 < R
  r2 : p2.getD 0 0 < R
  i11 : ∀ i ≤ w1.length, ∀ j ≤ w1.length, s1.getD i false = s1.getD j false →
    p1.getD i 0 = p1.getD j 0 → i = j
  i22 : ∀ i ≤ w2.length, ∀ j ≤ w2.length, s2.getD i false = s2.getD j false →
    p2.getD i 0 = p2.getD j 0 → i = j
  i12 : ∀ i ≤ w1.length, ∀ j ≤ w2.length, s1.getD i false = s2.getD j false →
    p1.getD i 0 ≠ p2.getD j 0
  b1 : ∀ i ≤ w1.length, p1.getD i 0 < if s1.getD i false then Br else Ar
  b2 : ∀ i ≤ w2.length, p2.getD i 0 < if s2.getD i false then Br else Ar
  s11 : ∀ i < w1.length, ∀ j < w1.length, wsum w1 p1 i = wsum w1 p1 j → i = j
  s22 : ∀ i < w2.length, ∀ j < w2.length, wsum w2 p2 i = wsum w2 p2 j → i = j
  s12 : ∀ i < w1.length, ∀ j < w2.length, wsum w1 p1 i ≠ wsum w2 p2 j
  e1 : ∀ i < w1.length, wsum w1 p1 i < Sm ∧ wsum w1 p1 i ∉ E
  e2 : ∀ i < w2.length, wsum w2 p2 i < Sm ∧ wsum w2 p2 i ∉ E

/-- Boolean version of `FW`. -/
def fwChk (w1 : List ℕ) (s1 : List Bool) (p1 : List ℕ) (w2 : List ℕ) (s2 : List Bool)
    (p2 : List ℕ) (Ar Br R Sm : ℕ) (E : List ℕ) : Bool :=
  decide (p1.getD 0 0 < R) && decide (p2.getD 0 0 < R) &&
  ((List.range (w1.length + 1)).all fun i => (List.range (w1.length + 1)).all fun j =>
    (i == j) || (s1.getD i false != s1.getD j false) || (p1.getD i 0 != p1.getD j 0)) &&
  ((List.range (w2.length + 1)).all fun i => (List.range (w2.length + 1)).all fun j =>
    (i == j) || (s2.getD i false != s2.getD j false) || (p2.getD i 0 != p2.getD j 0)) &&
  ((List.range (w1.length + 1)).all fun i => (List.range (w2.length + 1)).all fun j =>
    (s1.getD i false != s2.getD j false) || (p1.getD i 0 != p2.getD j 0)) &&
  ((List.range (w1.length + 1)).all fun i =>
    decide (p1.getD i 0 < if s1.getD i false then Br else Ar)) &&
  ((List.range (w2.length + 1)).all fun i =>
    decide (p2.getD i 0 < if s2.getD i false then Br else Ar)) &&
  ((List.range w1.length).all fun i => (List.range w1.length).all fun j =>
    (i == j) || (wsum w1 p1 i != wsum w1 p1 j)) &&
  ((List.range w2.length).all fun i => (List.range w2.length).all fun j =>
    (i == j) || (wsum w2 p2 i != wsum w2 p2 j)) &&
  ((List.range w1.length).all fun i => (List.range w2.length).all fun j =>
    wsum w1 p1 i != wsum w2 p2 j) &&
  ((List.range w1.length).all fun i => decide (wsum w1 p1 i < Sm) && !(E.contains (wsum w1 p1 i))) &&
  ((List.range w2.length).all fun i => decide (wsum w2 p2 i < Sm) && !(E.contains (wsum w2 p2 i)))

theorem fw_of_chk {w1 : List ℕ} {s1 : List Bool} {p1 : List ℕ} {w2 : List ℕ} {s2 : List Bool}
    {p2 : List ℕ} {Ar Br R Sm : ℕ} {E : List ℕ}
    (h : fwChk w1 s1 p1 w2 s2 p2 Ar Br R Sm E = true) : FW w1 s1 p1 w2 s2 p2 Ar Br R Sm E := by
  simp only [fwChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr1, hr2⟩, h11⟩, h22⟩, h12⟩, hb1⟩, hb2⟩, hs11⟩, hs22⟩, hs12⟩, he1⟩, he2⟩ := h
  refine ⟨hr1, hr2, fun i hi j hj hs hp => ?_, fun i hi j hj hs hp => ?_,
    fun i hi j hj hs => h12 i (by omega) j (by omega) |>.resolve_left (not_not.2 hs),
    fun i hi => hb1 i (by omega), fun i hi => hb2 i (by omega),
    fun i hi j hj hp => (hs11 i hi j hj).resolve_right (not_not.2 hp),
    fun i hi j hj hp => (hs22 i hi j hj).resolve_right (not_not.2 hp),
    fun i hi j hj => hs12 i hi j hj, fun i hi => he1 i hi, fun i hi => he2 i hi⟩
  · rcases h11 i (by omega) j (by omega) with (e | e) | e
    · exact e
    · exact absurd hs e
    · exact absurd hp e
  · rcases h22 i (by omega) j (by omega) with (e | e) | e
    · exact e
    · exact absurd hs e
    · exact absurd hp e

/-! ## The forest words (`source/zeroforest/proof.tex` l.122–163)

Column I (l.122–138) for every ordered pair `(κ₁, κ₂)` with `κ₁ ∈ {P} ∪ C`, `κ₂ ∈ C`: the printed
word for the unordered pair, its two component blocks swapped when needed. Column II (l.148–163):
`K` first, the member of `C` second, gap `m ∈ {2, 6, 10}`. Generated by `work/pair_words.py`. -/

/-- Column I digits of the two components. -/
def colI : Shp → Shp → List ℕ × List ℕ
  | .P, .Kt => ([0, 0, 1, 2], [2, 3, 4, 3, 4, 1, 5])
  | .P, .KT => ([0, 0, 1, 1], [3, 3, 4, 2, 5, 2, 4])
  | .P, .Ke => ([0, 0, 1, 1], [3, 3, 2, 4, 2, 4, 5])
  | .P, .B => ([0, 0, 1, 1], [3, 2, 4, 2, 4, 5, 3])
  | .P, .D => ([0, 0, 1, 3], [2, 1, 5, 2, 4, 3, 4])
  | .Kt, .Kt => ([3, 2, 5, 4, 6, 6, 7], [0, 0, 1, 1, 2, 3, 4])
  | .Kt, .KT => ([0, 0, 1, 1, 2, 3, 4], [3, 2, 5, 6, 7, 5, 6])
  | .Kt, .Ke => ([0, 0, 1, 1, 2, 3, 4], [3, 2, 5, 6, 5, 6, 7])
  | .Kt, .B => ([1, 3, 6, 5, 7, 4, 5], [0, 0, 1, 2, 3, 4, 2])
  | .Kt, .D => ([2, 3, 5, 5, 6, 4, 6], [0, 0, 1, 1, 2, 3, 4])
  | .KT, .Kt => ([3, 2, 5, 6, 7, 5, 6], [0, 0, 1, 1, 2, 3, 4])
  | .KT, .KT => ([3, 4, 5, 7, 8, 3, 5], [0, 0, 1, 2, 4, 1, 2])
  | .KT, .Ke => ([0, 0, 1, 2, 4, 1, 2], [3, 4, 5, 6, 3, 5, 6])
  | .KT, .B => ([1, 3, 5, 6, 8, 4, 5], [0, 0, 1, 2, 3, 4, 2])
  | .KT, .D => ([2, 3, 5, 6, 8, 4, 5], [0, 0, 1, 1, 2, 3, 4])
  | .Ke, .Kt => ([3, 2, 5, 6, 5, 6, 7], [0, 0, 1, 1, 2, 3, 4])
  | .Ke, .KT => ([3, 4, 5, 6, 3, 5, 6], [0, 0, 1, 2, 4, 1, 2])
  | .Ke, .Ke => ([3, 5, 4, 6, 6, 1, 7], [0, 0, 1, 2, 2, 3, 4])
  | .Ke, .B => ([1, 3, 5, 7, 4, 5, 6], [0, 0, 1, 2, 3, 4, 2])
  | .Ke, .D => ([2, 3, 5, 7, 4, 5, 6], [0, 0, 1, 1, 2, 3, 4])
  | .B, .Kt => ([0, 0, 1, 2, 3, 4, 2], [1, 3, 6, 5, 7, 4, 5])
  | .B, .KT => ([0, 0, 1, 2, 3, 4, 2], [1, 3, 5, 6, 8, 4, 5])
  | .B, .Ke => ([0, 0, 1, 2, 3, 4, 2], [1, 3, 5, 7, 4, 5, 6])
  | .B, .B => ([1, 3, 5, 6, 8, 5, 2], [0, 0, 1, 2, 3, 4, 4])
  | .B, .D => ([0, 0, 1, 2, 3, 4, 2], [1, 3, 5, 4, 5, 7, 8])
  | .D, .Kt => ([0, 0, 1, 1, 2, 3, 4], [2, 3, 5, 5, 6, 4, 6])
  | .D, .KT => ([0, 0, 1, 1, 2, 3, 4], [2, 3, 5, 6, 8, 4, 5])
  | .D, .Ke => ([0, 0, 1, 1, 2, 3, 4], [2, 3, 5, 7, 4, 5, 6])
  | .D, .B => ([1, 3, 5, 4, 5, 7, 8], [0, 0, 1, 2, 3, 4, 2])
  | .D, .D => ([2, 3, 5, 4, 5, 7, 8], [0, 0, 1, 1, 2, 3, 4])
  | _, _ => ([], [])

/-- Column II digits (`K` first) for gap `m`. -/
def colII : Shp → ℕ → List ℕ × List ℕ
  | .Kt, 2 => ([1, 6, 3, 5, 3, 5], [0, 0, 1, 2, 4, 2, 4])
  | .Kt, 6 => ([1, 0, 0, 2, 3, 2], [3, 4, 5, 4, 5, 1, 6])
  | .Kt, 10 => ([3, 0, 0, 1, 2, 3], [2, 5, 4, 4, 5, 1, 6])
  | .KT, 2 => ([0, 0, 1, 3, 3, 2], [2, 5, 6, 4, 5, 4, 1])
  | .KT, 6 => ([1, 0, 0, 2, 3, 2], [3, 4, 5, 4, 6, 1, 5])
  | .KT, 10 => ([0, 0, 1, 2, 3, 1], [3, 2, 4, 5, 6, 4, 5])
  | .Ke, 2 => ([0, 0, 1, 3, 3, 2], [2, 5, 4, 5, 4, 1, 6])
  | .Ke, 6 => ([1, 0, 0, 2, 3, 2], [3, 4, 4, 5, 1, 5, 6])
  | .Ke, 10 => ([0, 0, 1, 2, 3, 1], [3, 2, 5, 4, 6, 4, 5])
  | .B, 2 => ([3, 5, 5, 6, 2, 3], [1, 0, 4, 0, 4, 2, 1])
  | .B, 6 => ([2, 5, 5, 6, 4, 2], [1, 1, 0, 3, 4, 0, 3])
  | .B, 10 => ([2, 0, 0, 1, 3, 4], [3, 5, 1, 4, 6, 5, 2])
  | .D, 2 => ([0, 0, 1, 5, 2, 3], [2, 4, 6, 1, 5, 3, 4])
  | .D, 6 => ([1, 0, 0, 2, 3, 2], [3, 5, 6, 1, 4, 4, 5])
  | .D, 10 => ([0, 0, 1, 2, 2, 4], [3, 1, 4, 3, 5, 5, 6])
  | _, _ => ([], [])

theorem colI_ok (κ1 κ2 : Shp) (h1 : κ1 ≠ .K) (h2 : κ2.IsC) :
    fwChk κ1.word κ1.sd (colI κ1 κ2).1 κ2.word κ2.sd (colI κ1 κ2).2 (κ1.A1 + κ2.A1 - 1)
      (κ1.B1 + κ2.B1) 4 100 [] = true := by
  cases κ1 <;> cases κ2 <;> first | exact absurd rfl h1 | exact False.elim h2 | decide

theorem colII_ok (κ : Shp) (h : κ.IsC) {m : ℕ} (hm : m = 2 ∨ m = 6 ∨ m = 10) :
    fwChk Shp.K.word Shp.K.sd (colII κ m).1 κ.word κ.sd (colII κ m).2 (Shp.K.A2 + κ.A2)
      (Shp.K.B2 + κ.B2 - 2) 4 12 [m] = true := by
  rcases hm with rfl | rfl | rfl <;> cases κ <;> first | exact False.elim h | decide

/-- The three root pairs of column II have empty intersection (l.158). -/
theorem colII_free (κ : Shp) (h : κ.IsC) (e : ℕ) (he : e < 4) :
    ∃ m, (m = 2 ∨ m = 6 ∨ m = 10) ∧ (colII κ m).1.getD 0 0 ≠ e ∧ (colII κ m).2.getD 0 0 ≠ e := by
  have key : ∀ e < 4, ∃ m ∈ [2, 6, 10], (colII κ m).1.getD 0 0 ≠ e ∧
      (colII κ m).2.getD 0 0 ≠ e := by
    cases κ <;> first | exact False.elim h | decide
  obtain ⟨m, hm, hm'⟩ := key e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact ⟨m, hm, hm'⟩

/-! ## From words to vertices -/

section Bridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Digits of a word as positions of the vertices it enumerates (any digits, no root condition),
with the side of each vertex read off the word (as in `fit_of_wok_on`). -/
theorem word_pos {par : V → V} {col : V → Bool} {S : Finset V} {x : V}
    (hP : IsPiece par col S x) {w : List ℕ} {f : ℕ → V} (hf0 : f 0 = x)
    (hfi : Set.InjOn f (range (w.length + 1) : Set ℕ)) (hfd : S = (range (w.length + 1)).image f)
    (hfp : ∀ i < w.length, par (f (i + 1)) = f (w.getD i 0))
    {sd : List Bool} (hsd : SideOK w sd) (ps : List ℕ) :
    ∃ pos : V → ℕ, ∀ j < w.length + 1, pos (f j) = ps.getD j 0 ∧
      (col (f j) = col x ↔ sd.getD j false = false) := by
  set n := w.length
  have hfm : ∀ j < n + 1, f j ∈ S := fun j hj => by
    rw [hfd]; exact mem_image_of_mem f (mem_range.2 hj)
  have hinj : ∀ j < n + 1, ∀ j' < n + 1, f j = f j' → j = j' := fun j hj j' hj' e =>
    hfi (by simp; omega) (by simp; omega) e
  have hcolj : ∀ j < n + 1, (col (f j) = col x ↔ sd.getD j false = false) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases j with _ | i
      · rw [hf0]; exact ⟨fun _ => hsd.1, fun _ => rfl⟩
      · obtain ⟨hle, hsi⟩ := hsd.2 i (by omega)
        have hne : f (i + 1) ≠ x := fun e => by
          rw [← hf0] at e; have := hinj _ hj 0 (by omega) e; omega
        have hpc := hP.par_col _ (hfm _ hj) hne
        rw [hfp i (by omega)] at hpc
        have ih' := ih (w.getD i 0) (by omega) (by omega)
        rw [hsi]
        revert hpc ih'
        cases col (f (i + 1)) <;> cases col (f (w.getD i 0)) <;> cases col x <;>
          cases sd.getD (w.getD i 0) false <;> simp
  let pos : V → ℕ := fun a => if hh : ∃ j < n + 1, f j = a then ps.getD (Nat.find hh) 0 else 0
  refine ⟨pos, fun j hj => ⟨?_, hcolj j hj⟩⟩
  have hh : ∃ j' < n + 1, f j' = f j := ⟨j, hj, rfl⟩
  simp only [pos, dif_pos hh]
  congr 1
  have hs := Nat.find_spec hh
  exact hinj _ hs.1 _ hj hs.2

/-- A placement of the two-component forest `S₁` (components rooted at `x₁, x₂`, children of
`ρ`) by digits `p`: distinct digits per colour, digits below `Ar` (root side of the components)
and `Br` (the side of `ρ`), roots below `R`, distinct internal sums, all below `Sm` and outside `E`. -/
structure FOK (par : V → V) (col : V → Bool) (S1 : Finset V) (ρ x1 x2 : V) (p : V → ℕ)
    (Ar Br R Sm : ℕ) (E : List ℕ) : Prop where
  inj : ∀ v ∈ S1, ∀ w ∈ S1, col v = col w → p v = p w → v = w
  bd : ∀ v ∈ S1, p v < if col v = col ρ then Br else Ar
  r1 : p x1 < R
  r2 : p x2 < R
  sums : ∀ v ∈ S1, ∀ w ∈ S1, v ≠ x1 → v ≠ x2 → w ≠ x1 → w ≠ x2 →
    p v + p (par v) = p w + p (par w) → v = w
  sm : ∀ v ∈ S1, v ≠ x1 → v ≠ x2 → p v + p (par v) < Sm ∧ p v + p (par v) ∉ E

/-- The checked words give a forest placement of two sibling branches. -/
theorem fok_of_fw {T : RTree V} {col : V → Bool} (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v)
    {u x1 x2 : V} (hx1 : x1 ∈ T.ch u) (hx2 : x2 ∈ T.ch u) (h12 : x1 ≠ x2) {κ1 κ2 : Shp}
    (hs1 : IsShape T x1 κ1.word) (hs2 : IsShape T x2 κ2.word) {p1 p2 : List ℕ}
    {Ar Br R Sm : ℕ} {E : List ℕ} (h : FW κ1.word κ1.sd p1 κ2.word κ2.sd p2 Ar Br R Sm E) :
    ∃ p, FOK T.par col (T.desc x1 ∪ T.desc x2) u x1 x2 p Ar Br R Sm E ∧
      p x1 = p1.getD 0 0 ∧ p x2 = p2.getD 0 0 := by
  obtain ⟨f1, hf10, hf1i, hf1d, hf1p⟩ := hs1
  obtain ⟨f2, hf20, hf2i, hf2d, hf2p⟩ := hs2
  set n1 := κ1.word.length
  set n2 := κ2.word.length
  obtain ⟨q1, hq1⟩ := word_pos (T.desc_piece col hcol x1) hf10 hf1i hf1d hf1p κ1.sideOK p1
  obtain ⟨q2, hq2⟩ := word_pos (T.desc_piece col hcol x2) hf20 hf2i hf2d hf2p κ2.sideOK p2
  have hdisj := RTree.disj_desc hx1 hx2 h12
  have hm1 : ∀ v ∈ T.desc x1, ∃ j < n1 + 1, f1 j = v := fun v hv => by
    rw [hf1d] at hv; obtain ⟨j, hj, rfl⟩ := mem_image.1 hv; exact ⟨j, mem_range.1 hj, rfl⟩
  have hm2 : ∀ v ∈ T.desc x2, ∃ j < n2 + 1, f2 j = v := fun v hv => by
    rw [hf2d] at hv; obtain ⟨j, hj, rfl⟩ := mem_image.1 hv; exact ⟨j, mem_range.1 hj, rfl⟩
  have hf1m : ∀ j < n1 + 1, f1 j ∈ T.desc x1 := fun j hj => by
    rw [hf1d]; exact mem_image_of_mem f1 (mem_range.2 hj)
  have hf2m : ∀ j < n2 + 1, f2 j ∈ T.desc x2 := fun j hj => by
    rw [hf2d]; exact mem_image_of_mem f2 (mem_range.2 hj)
  have hcu1 : col x1 ≠ col u := by
    have := hcol x1 ((RTree.mem_ch).1 hx1).1; rw [((RTree.mem_ch).1 hx1).2] at this
    exact Ne.symm this
  have hcu2 : col x2 ≠ col u := by
    have := hcol x2 ((RTree.mem_ch).1 hx2).1; rw [((RTree.mem_ch).1 hx2).2] at this
    exact Ne.symm this
  have hc12 : col x2 = col x1 := bool3 hcu2 hcu1
  let p : V → ℕ := fun v => if v ∈ T.desc x1 then q1 v else q2 v
  have ep1 : ∀ j < n1 + 1, p (f1 j) = p1.getD j 0 := fun j hj => by
    simp only [p, if_pos (hf1m j hj)]; exact (hq1 j hj).1
  have ep2 : ∀ j < n2 + 1, p (f2 j) = p2.getD j 0 := fun j hj => by
    simp only [p, if_neg (disjoint_right.1 hdisj (hf2m j hj))]; exact (hq2 j hj).1
  -- sides: `true` iff the colour of `u`
  have ec1 : ∀ j < n1 + 1, (col (f1 j) = col u ↔ κ1.sd.getD j false = true) := fun j hj => by
    have := (hq1 j hj).2
    revert this hcu1; cases col (f1 j) <;> cases col x1 <;> cases col u <;>
      cases κ1.sd.getD j false <;> simp
  have ec2 : ∀ j < n2 + 1, (col (f2 j) = col u ↔ κ2.sd.getD j false = true) := fun j hj => by
    have := (hq2 j hj).2
    revert this hcu2; cases col (f2 j) <;> cases col x2 <;> cases col u <;>
      cases κ2.sd.getD j false <;> simp
  have esd : ∀ {a b : Bool} {c d : Bool}, (c = col u ↔ a = true) → (d = col u ↔ b = true) →
      c = d → a = b := by
    intro a b c d h1 h2 e; subst e
    cases a <;> cases b <;> simp_all
  have hn1 : ∀ v ∈ T.desc x1, v ≠ x1 → ∃ i < n1, v = f1 (i + 1) ∧
      p v + p (T.par v) = wsum κ1.word p1 i := by
    intro v hv hvx
    obtain ⟨j, hj, rfl⟩ := hm1 v hv
    rcases j with _ | i
    · exact absurd hf10 hvx
    · refine ⟨i, by omega, rfl, ?_⟩
      have hle := (κ1.sideOK.2 i (by omega)).1
      rw [hf1p i (by omega), ep1 _ hj, ep1 _ (by omega)]; rfl
  have hn2 : ∀ v ∈ T.desc x2, v ≠ x2 → ∃ i < n2, v = f2 (i + 1) ∧
      p v + p (T.par v) = wsum κ2.word p2 i := by
    intro v hv hvx
    obtain ⟨j, hj, rfl⟩ := hm2 v hv
    rcases j with _ | i
    · exact absurd hf20 hvx
    · refine ⟨i, by omega, rfl, ?_⟩
      have hle := (κ2.sideOK.2 i (by omega)).1
      rw [hf2p i (by omega), ep2 _ hj, ep2 _ (by omega)]; rfl
  have hx2n1 : ∀ v ∈ T.desc x1, v ≠ x2 := fun v hv e => disjoint_left.1 hdisj hv
    (e ▸ RTree.self_mem_desc (T := T) x2)
  have hx1n2 : ∀ v ∈ T.desc x2, v ≠ x1 := fun v hv e => disjoint_right.1 hdisj hv
    (e ▸ RTree.self_mem_desc (T := T) x1)
  refine ⟨p, ⟨fun v hv w hw hc hp => ?_, fun v hv => ?_, ?_, ?_,
    fun v hv w hw hv1 hv2 hw1 hw2 hp => ?_, fun v hv hv1 hv2 => ?_⟩, ?_, ?_⟩
  · rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hw with hw | hw
    · obtain ⟨j, hj, rfl⟩ := hm1 v hv
      obtain ⟨j', hj', rfl⟩ := hm1 w hw
      rw [ep1 j hj, ep1 j' hj'] at hp
      rw [h.i11 j (by omega) j' (by omega) (esd (ec1 j hj) (ec1 j' hj') hc) hp]
    · obtain ⟨j, hj, rfl⟩ := hm1 v hv
      obtain ⟨j', hj', rfl⟩ := hm2 w hw
      rw [ep1 j hj, ep2 j' hj'] at hp
      exact absurd hp (h.i12 j (by omega) j' (by omega) (esd (ec1 j hj) (ec2 j' hj') hc))
    · obtain ⟨j, hj, rfl⟩ := hm2 v hv
      obtain ⟨j', hj', rfl⟩ := hm1 w hw
      rw [ep2 j hj, ep1 j' hj'] at hp
      exact absurd hp.symm (h.i12 j' (by omega) j (by omega) (esd (ec1 j' hj') (ec2 j hj) hc.symm))
    · obtain ⟨j, hj, rfl⟩ := hm2 v hv
      obtain ⟨j', hj', rfl⟩ := hm2 w hw
      rw [ep2 j hj, ep2 j' hj'] at hp
      rw [h.i22 j (by omega) j' (by omega) (esd (ec2 j hj) (ec2 j' hj') hc) hp]
  · rcases mem_union.1 hv with hv | hv
    · obtain ⟨j, hj, rfl⟩ := hm1 v hv
      have := h.b1 j (by omega)
      rw [ep1 j hj]
      by_cases e : κ1.sd.getD j false = true
      · rw [if_pos ((ec1 j hj).2 e)]; simp_all
      · rw [if_neg (fun h' => e ((ec1 j hj).1 h'))]; simp_all
    · obtain ⟨j, hj, rfl⟩ := hm2 v hv
      have := h.b2 j (by omega)
      rw [ep2 j hj]
      by_cases e : κ2.sd.getD j false = true
      · rw [if_pos ((ec2 j hj).2 e)]; simp_all
      · rw [if_neg (fun h' => e ((ec2 j hj).1 h'))]; simp_all
  · rw [← hf10, ep1 0 (by omega)]; exact h.r1
  · rw [← hf20, ep2 0 (by omega)]; exact h.r2
  · rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hw with hw | hw
    · obtain ⟨i, hi, rfl, e1⟩ := hn1 v hv hv1
      obtain ⟨i', hi', rfl, e2⟩ := hn1 w hw hw1
      rw [e1, e2] at hp; rw [h.s11 i hi i' hi' hp]
    · obtain ⟨i, hi, rfl, e1⟩ := hn1 v hv hv1
      obtain ⟨i', hi', rfl, e2⟩ := hn2 w hw hw2
      rw [e1, e2] at hp; exact absurd hp (h.s12 i hi i' hi')
    · obtain ⟨i, hi, rfl, e1⟩ := hn2 v hv hv2
      obtain ⟨i', hi', rfl, e2⟩ := hn1 w hw hw1
      rw [e1, e2] at hp; exact absurd hp.symm (h.s12 i' hi' i hi)
    · obtain ⟨i, hi, rfl, e1⟩ := hn2 v hv hv2
      obtain ⟨i', hi', rfl, e2⟩ := hn2 w hw hw2
      rw [e1, e2] at hp; rw [h.s22 i hi i' hi' hp]
  · rcases mem_union.1 hv with hv | hv
    · obtain ⟨i, hi, -, e1⟩ := hn1 v hv hv1
      rw [e1]; exact h.e1 i hi
    · obtain ⟨i, hi, -, e1⟩ := hn2 v hv hv2
      rw [e1]; exact h.e2 i hi
  · rw [← hf10, ep1 0 (by omega)]
  · rw [← hf20, ep2 0 (by omega)]

end Bridge

/-! ## Gluing the forest to the prefix (`source/zeroforest/proof.tex` l.105–120) -/

section Glue2

variable {V : Type*} [Fintype V] [DecidableEq V] {par : V → V} {col : V → Bool}

/-- The prefix placement at guards `Z₀ ∋ a + r₁, a + r₂` and the forest translated by `a` on its
root side and `b` on the side of `ρ`. -/
theorem glue2 {S0 D1 D2 : Finset V} {ρ x1 x2 : V} (hp0 : IsPiece par col S0 ρ)
    (hp1 : IsPiece par col D1 x1) (hp2 : IsPiece par col D2 x2) (hpx1 : par x1 = ρ)
    (hpx2 : par x2 = ρ) (hcx1 : col x1 ≠ col ρ) (hcx2 : col x2 ≠ col ρ)
    (hd : Disjoint S0 (D1 ∪ D2)) {q : ℕ} {Z Z0 : Finset ℕ} {X0 Y0 X Y Ar Br R Sm : ℕ}
    {E : List ℕ} {p0 p1 : V → ℕ} (h0 : FitQ par col S0 ρ q Z0 X0 Y0 p0)
    (h1 : FOK par col (D1 ∪ D2) ρ x1 x2 p1 Ar Br R Sm E) (a b : ℕ) (hq : 1 ≤ q + X0)
    (hb : q + 1 ≤ b) (hXb : b + Br ≤ q + X) (hX0 : X0 ≤ X) (hY0 : Y0 ≤ Y) (hYa : a + Ar ≤ Y)
    (hRb : R ≤ b) (h0a : Y0 ≤ a) (h0b : q + X0 ≤ b)
    (hj1 : a + p1 x1 ∈ Z0) (hj2 : a + p1 x2 ∈ Z0)
    (hZ0 : ∀ z ∈ Z, z < a + b → z ∈ Z0) (hjZ1 : a + p1 x1 ∉ Z) (hjZ2 : a + p1 x2 ∉ Z)
    (hZ1 : ∀ z ∈ Z, a + b ≤ z → z - (a + b) < Sm → z - (a + b) ∈ E) :
    ∃ pos, FitQ par col (S0 ∪ (D1 ∪ D2)) ρ q Z X Y pos := by
  set S1 := D1 ∪ D2
  have hx1 : x1 ∈ S1 := mem_union_left _ hp1.mem
  have hx2 : x2 ∈ S1 := mem_union_right _ hp2.mem
  have hS1 : ∀ v ∈ S1, v ≠ x1 → v ≠ x2 → par v ∈ S1 ∧ col (par v) ≠ col v := by
    intro v hv h1' h2'
    rcases mem_union.1 hv with hv | hv
    · exact ⟨mem_union_left _ (hp1.par_mem v hv h1'), hp1.par_col v hv h1'⟩
    · exact ⟨mem_union_right _ (hp2.par_mem v hv h2'), hp2.par_col v hv h2'⟩
  let pos : V → ℕ := fun v => if v ∈ S1 then (if col v = col ρ then p1 v + b else p1 v + a)
    else p0 v
  have e0 : ∀ v ∈ S0, pos v = p0 v := fun v hv => by
    simp only [pos, if_neg (disjoint_left.1 hd hv)]
  have eB : ∀ v ∈ S1, col v = col ρ → pos v = p1 v + b := fun v hv hc => by
    simp only [pos, if_pos hv, if_pos hc]
  have eA : ∀ v ∈ S1, col v ≠ col ρ → pos v = p1 v + a := fun v hv hc => by
    simp only [pos, if_pos hv, if_neg hc]
  have hρ1 : ρ ∉ S1 := disjoint_left.1 hd hp0.mem
  have sj : ∀ x ∈ S1, par x = ρ → col x ≠ col ρ → pos x + pos (par x) = a + p1 x := by
    intro x hx hpx hcx
    rw [eA x hx hcx, hpx, e0 ρ hp0.mem, h0.root]; omega
  have s1 : ∀ v ∈ S1, v ≠ x1 → v ≠ x2 → pos v + pos (par v) = p1 v + p1 (par v) + (a + b) := by
    intro v hv h1' h2'
    obtain ⟨hpv, hc⟩ := hS1 v hv h1' h2'
    by_cases hcv : col v = col ρ
    · rw [eB v hv hcv, eA _ hpv (by rw [← hcv]; exact hc)]; omega
    · rw [eA v hv hcv, eB _ hpv (bool3 hc (Ne.symm hcv))]; omega
  have s0 : ∀ v ∈ S0, v ≠ ρ → pos v + pos (par v) = p0 v + p0 (par v) := fun v hv hvρ => by
    rw [e0 v hv, e0 _ (hp0.par_mem v hv hvρ)]
  have s0lt : ∀ v ∈ S0, v ≠ ρ → p0 v + p0 (par v) + 2 ≤ a + b := fun v hv hvρ => by
    have := h0.sum_le col hp0 hq hv hvρ; omega
  have hbd : ∀ v ∈ S1, p1 v < if col v = col ρ then Br else Ar := h1.bd
  have hr1 := h1.r1
  have hr2 := h1.r2
  refine ⟨pos, glue (h0.congr hp0 e0) hX0 hY0 hρ1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro v hv hvρ hz
    rw [s0 v hv hvρ] at hz
    exact h0.avoid v hv hvρ (hZ0 _ hz (by have := s0lt v hv hvρ; omega))
  · intro v hv w hw hc hp
    by_cases hcv : col v = col ρ
    · rw [eB v hv hcv, eB w hw (hc ▸ hcv)] at hp; exact h1.inj v hv w hw hc (by omega)
    · rw [eA v hv hcv, eA w hw (hc ▸ hcv)] at hp; exact h1.inj v hv w hw hc (by omega)
  · intro v hv w hw hp
    have j1 := sj x1 hx1 hpx1 hcx1
    have j2 := sj x2 hx2 hpx2 hcx2
    have hj : ∀ y, y = x1 ∨ y = x2 → pos y + pos (par y) = a + p1 y ∧ p1 y < b := by
      rintro y (rfl | rfl)
      · exact ⟨j1, by omega⟩
      · exact ⟨j2, by omega⟩
    by_cases hv' : v = x1 ∨ v = x2 <;> by_cases hw' : w = x1 ∨ w = x2
    · obtain ⟨ev, -⟩ := hj v hv'
      obtain ⟨ew, -⟩ := hj w hw'
      rw [ev, ew] at hp
      have hcvw : col v = col w := by
        rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl <;>
          first | rfl | exact bool3 hcx1 hcx2 | exact bool3 hcx2 hcx1
      exact h1.inj v hv w hw hcvw (by omega)
    · obtain ⟨ev, hlt⟩ := hj v hv'
      rw [ev, s1 w hw (fun e => hw' (Or.inl e)) (fun e => hw' (Or.inr e))] at hp; omega
    · obtain ⟨ew, hlt⟩ := hj w hw'
      rw [ew, s1 v hv (fun e => hv' (Or.inl e)) (fun e => hv' (Or.inr e))] at hp; omega
    · rw [s1 v hv (fun e => hv' (Or.inl e)) (fun e => hv' (Or.inr e)),
        s1 w hw (fun e => hw' (Or.inl e)) (fun e => hw' (Or.inr e))] at hp
      exact h1.sums v hv w hw (fun e => hv' (Or.inl e)) (fun e => hv' (Or.inr e))
        (fun e => hw' (Or.inl e)) (fun e => hw' (Or.inr e)) (by omega)
  · intro v hv hc
    rw [eB v hv hc]
    have := hbd v hv; rw [if_pos hc] at this; omega
  · intro v hv hc
    rw [eA v hv hc]
    have := hbd v hv; rw [if_neg hc] at this; omega
  · intro v hv
    by_cases hv1 : v = x1
    · subst hv1; rw [sj _ hv hpx1 hcx1]; exact hjZ1
    by_cases hv2 : v = x2
    · subst hv2; rw [sj _ hv hpx2 hcx2]; exact hjZ2
    rw [s1 v hv hv1 hv2]
    intro hz
    have hs := h1.sm v hv hv1 hv2
    have := hZ1 _ hz (by omega) (by omega)
    rw [show p1 v + p1 (par v) + (a + b) - (a + b) = p1 v + p1 (par v) by omega] at this
    exact hs.2 this
  · intro v hv w hw hc
    rw [e0 v hv]
    by_cases hcw : col w = col ρ
    · rw [eB w hw hcw]
      by_cases hvρ : v = ρ
      · rw [hvρ, h0.root]; omega
      · have := h0.mid v hv (hc.trans hcw) hvρ; omega
    · rw [eA w hw hcw]
      have := h0.lt2 v hv (fun e => hcw (hc ▸ e)); omega
  · intro v hv hvρ w hw
    rw [s0 v hv hvρ]
    have hlt := s0lt v hv hvρ
    by_cases hw1 : w = x1
    · subst hw1; rw [sj _ hw hpx1 hcx1]; intro e; exact h0.avoid v hv hvρ (e ▸ hj1)
    by_cases hw2 : w = x2
    · subst hw2; rw [sj _ hw hpx2 hcx2]; intro e; exact h0.avoid v hv hvρ (e ▸ hj2)
    rw [s1 w hw hw1 hw2]; omega

end Glue2

/-- The arc allowance adds nothing while at most one guard lies below. -/
theorem allow_h2_le {Z : Finset ℕ} {y : ℕ} (h : #(Z.filter (· < y)) ≤ 1) : allow h2 Z y ≤ y :=
  Nat.find_min' _ (by unfold h2; omega)

/-! ## The two members after the prefix -/

section PairFit

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem piece_pair (u x1 x2 : V) (W : Finset V) :
    piece T u (insert x1 (insert x2 W)) = piece T u W ∪ (T.desc x1 ∪ T.desc x2) := by
  rw [piece_insert T, piece_insert T, union_assoc, union_comm (T.desc x2)]

/-- `source/zeroforest/proof.tex` l.105–120: with `s` exclusions for the prefix (the two joining
sums `a + rᵢ` and the guards below `a + b`), `a = Y + s + i`, `b = q + X + s + j`, a checked forest
placement gives lengths `(X + s + j + Br, Y + s + i + Ar)`. -/
theorem pair_fit (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    {X Y : ℕ} (hW : W ⊆ memb T u) (h : Chain T col false u W X Y false) (hX : 2 ≤ X)
    {x1 x2 : V} (h1 : x1 ∈ memb T u) (h2 : x2 ∈ memb T u) (h12 : x1 ≠ x2) (h1W : x1 ∉ W)
    (h2W : x2 ∉ W) {κ1 κ2 : Shp} (hs1 : IsShape T x1 κ1.word) (hs2 : IsShape T x2 κ2.word)
    {p1 p2 : List ℕ} {Ar Br Sm : ℕ} {E : List ℕ}
    (hfw : FW κ1.word κ1.sd p1 κ2.word κ2.sd p2 Ar Br 4 Sm E) (q s i j : ℕ) (Z : Finset ℕ)
    (hs : #(Z.filter (· < Y + s + i + (q + X + s + j))) + 2 ≤ s) (hs3 : s ≤ 3)
    (hjZ1 : Y + s + i + p1.getD 0 0 ∉ Z) (hjZ2 : Y + s + i + p2.getD 0 0 ∉ Z)
    (hZ1 : ∀ z ∈ Z, Y + s + i + (q + X + s + j) ≤ z → z - (Y + s + i + (q + X + s + j)) < Sm →
      z - (Y + s + i + (q + X + s + j)) ∈ E) :
    ∃ pos, FitQ T.par col (piece T u (insert x1 (insert x2 W))) u q Z (X + s + j + Br)
      (Y + s + i + Ar) pos := by
  obtain ⟨a, ha⟩ : ∃ a, a = Y + s + i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = q + X + s + j := ⟨_, rfl⟩
  rw [← ha, ← hb] at hs hZ1
  rw [← ha] at hjZ1 hjZ2 ⊢
  obtain ⟨Zl, hZl⟩ : ∃ Zl, Zl = Z.filter (· < a + b) := ⟨_, rfl⟩
  rw [← hZl] at hs
  obtain ⟨Z0, hZ0⟩ : ∃ Z0, Z0 = insert (a + p1.getD 0 0) (insert (a + p2.getD 0 0) Zl) :=
    ⟨_, rfl⟩
  have hZ0c : #Z0 ≤ s := by
    have := card_insert_le (a + p1.getD 0 0) (insert (a + p2.getD 0 0) Zl)
    have := card_insert_le (a + p2.getD 0 0) Zl
    rw [hZ0]; omega
  have hZ0p : 1 ≤ #Z0 := card_pos.2 (by rw [hZ0]; exact insert_nonempty _ _)
  obtain ⟨p0, hp0⟩ := h.1 q Z0 ⟨hZ0p, by simp⟩
  beta_reduce at hp0
  rw [show enH false = SevenFifths.h2 from rfl] at hp0
  have hlow : #(Z0.filter (· < Y + #Z0)) ≤ 1 := by
    have hsub : Z0.filter (· < Y + #Z0) ⊆ Zl := by
      intro z hz
      rw [mem_filter] at hz
      have hz1 := hz.1
      rw [hZ0] at hz1
      rcases mem_insert.1 hz1 with e | hz'
      · omega
      rcases mem_insert.1 hz' with e | hz''
      · omega
      exact hz''
    have := card_le_card hsub
    omega
  have hal := allow_h2_le hlow
  obtain ⟨hP0, -, hpx1, hcx1, -⟩ := memb_data T col hcol hW h1 h1W
  obtain ⟨-, -, hpx2, hcx2, -⟩ := memb_data T col hcol hW h2 h2W
  have hd : Disjoint (piece T u W) (T.desc x1 ∪ T.desc x2) :=
    disjoint_union_right.2 ⟨disj_piece_desc T hW h1 h1W, disj_piece_desc T hW h2 h2W⟩
  obtain ⟨p, hfok, e1, e2⟩ := fok_of_fw hcol ((mem_memb T).1 h1).1 ((mem_memb T).1 h2).1 h12
    hs1 hs2 hfw
  have hr1 := hfw.r1
  have hr2 := hfw.r2
  rw [piece_pair]
  refine glue2 hP0 (T.desc_piece col hcol x1) (T.desc_piece col hcol x2) hpx1 hpx2 hcx1 hcx2
    hd hp0 hfok a b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [e1, hZ0]; exact mem_insert_self _ _)
    (by rw [e2, hZ0]; exact mem_insert_of_mem (mem_insert_self _ _))
    (fun z hz hzab => by
      rw [hZ0]; exact mem_insert_of_mem (mem_insert_of_mem (by rw [hZl]; exact mem_filter.2 ⟨hz, hzab⟩)))
    (by rw [e1]; exact hjZ1) (by rw [e2]; exact hjZ2) hZ1

end PairFit

/-! ## Plain conversion and final reductions (moved here from `SFInd.lean`) -/

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {T : RTree V} {col : V → Bool}

/-- `(1, 2*)` and `(1, 2)`. -/
def s12s : Sl := ⟨1, 2, false, true⟩
def s12 : Sl := ⟨1, 2, false, false⟩

/-- Conversion of a raw unit chain to a plain profile: `(1, 2*)` with `h2`, `(1, 2)` with `id`
(`source/arc/proof.tex` §1; `source/cut/proof.tex` l.179–196). -/
theorem ChainAll.plain {en : Bool} {u : V} {W : Finset V} {X Y : ℕ}
    (h : ChainAll T col u W X Y en) :
    Prof T.par col (piece T u W) u ((if en then s12 else s12s).lenX X)
      ((if en then s12 else s12s).lenY Y) := fun q Z _ => by
  obtain ⟨pos, hp⟩ := h q Z trivial
  refine ⟨pos, hp.mono ?_ ?_⟩
  · cases en <;> simp [s12, s12s, Sl.lenX, Sl.len]
  · have hle := allow_le_add (enH en) (enH_mono en) Z (Y + #Z)
    cases en
    · have e : enH false #Z = #Z - 1 := by simp [enH, h2]
      rw [e] at hle
      show _ ≤ Sl.len Y 2 true #Z
      unfold Sl.len
      by_cases hz : 0 < #Z
      · simp only [hz, Bool.true_and, decide_true, ↓reduceIte]; omega
      · simp only [hz, Bool.true_and, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · have e : enH true #Z = #Z := by simp [enH]
      rw [e] at hle
      show _ ≤ Sl.len Y 2 false #Z
      unfold Sl.len
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega

/-- Patching a profile at `k = 0` and `k = 1`. -/
theorem prof_patch {S : Finset V} {ρ : V} {X Y X' Y' : ℕ → ℕ} {x0 y0 x1 y1 : ℕ}
    (h : Prof T.par col S ρ X Y) (h0 : Zero T.par col S ρ x0 y0) (h1 : OneG T.par col S ρ x1 y1)
    (hk0 : x0 ≤ X' 0 ∧ y0 ≤ Y' 0) (hk1 : x1 ≤ X' 1 ∧ y1 ≤ Y' 1)
    (hk : ∀ k, 2 ≤ k → X k ≤ X' k ∧ Y k ≤ Y' k) : Prof T.par col S ρ X' Y' := by
  intro q Z _
  rcases Nat.lt_or_ge #Z 2 with hz | hz
  · rcases Nat.lt_or_ge #Z 1 with hz' | hz'
    · have hZ : Z = ∅ := card_eq_zero.1 (by omega)
      obtain ⟨pos, hp⟩ := h0 q Z hZ
      refine ⟨pos, hp.mono ?_ ?_⟩ <;> simp only [hZ, card_empty] <;> omega
    · have hZ : #Z = 1 := by omega
      obtain ⟨pos, hp⟩ := h1 q Z hZ
      refine ⟨pos, hp.mono ?_ ?_⟩ <;> simp only [hZ] <;> omega
  · obtain ⟨pos, hp⟩ := h q Z trivial
    exact ⟨pos, hp.mono (hk _ hz).1 (hk _ hz).2⟩

def s22 : Sl := ⟨2, 2, false, false⟩
def s2s2 : Sl := ⟨2, 2, true, false⟩
def s22s : Sl := ⟨2, 2, false, true⟩

/-- **Final reductions** (`source/zero/proof.tex` l.228–245), row Y: `(1,2*) → (1,2)`. -/
theorem final_Y {S : Finset V} {ρ : V} {X Y : ℕ}
    (h : Prof T.par col S ρ (s12s.lenX X) (s12s.lenY Y)) (ht : Concl.Y.Holds T.par col S ρ X Y) :
    Prof T.par col S ρ (s12.lenX X) (s12.lenY (Y - 1)) := by
  refine prof_patch h ht h.oneG ?_ ?_ (fun k hk => ?_)
  · simp [s12, Sl.lenX, Sl.lenY, Sl.len]
  · simp [s12s, s12, Sl.lenX, Sl.lenY, Sl.len]; omega
  · have hk0 : 0 < k := by omega
    simp [s12s, s12, Sl.lenX, Sl.lenY, Sl.len, hk0]; omega

/-- Final reduction, row XY: `(1,2*) → (2*,2)` at `(X - 1, Y - 1)`. -/
theorem final_XY {S : Finset V} {ρ : V} {X Y : ℕ}
    (h : Prof T.par col S ρ (s12s.lenX X) (s12s.lenY Y)) (ht : Concl.XY.Holds T.par col S ρ X Y) :
    Prof T.par col S ρ (s2s2.lenX (X - 1)) (s2s2.lenY (Y - 1)) := by
  refine prof_patch h ht.1 ht.2 ?_ ?_ (fun k hk => ?_)
  · simp [s2s2, Sl.lenX, Sl.lenY, Sl.len]
  · simp [s12s, s2s2, Sl.lenX, Sl.lenY, Sl.len]; omega
  · have hk0 : 0 < k := by omega
    simp [s12s, s2s2, Sl.lenX, Sl.lenY, Sl.len, hk0]; omega

/-- Final reduction, row XX from `(1,2*)`: `(2,2*)` at `(X - 2, Y)`. -/
theorem final_XX {S : Finset V} {ρ : V} {X Y : ℕ}
    (h : Prof T.par col S ρ (s12s.lenX X) (s12s.lenY Y)) (ht : Concl.XX.Holds T.par col S ρ X Y) :
    Prof T.par col S ρ (s22s.lenX (X - 2)) (s22s.lenY Y) := by
  refine prof_patch h ht.1 ht.2 ?_ ?_ (fun k hk => ?_)
  · simp [s22s, Sl.lenX, Sl.lenY, Sl.len]
  · simp [s12s, s22s, Sl.lenX, Sl.lenY, Sl.len]; omega
  · have hk0 : 0 < k := by omega
    simp [s12s, s22s, Sl.lenX, Sl.lenY, Sl.len, hk0]; omega

/-- Final reduction, row XX from `(1,2)`: `(2,2)` at `(X - 2, Y)`. -/
theorem final_XX' {S : Finset V} {ρ : V} {X Y : ℕ}
    (h : Prof T.par col S ρ (s12.lenX X) (s12.lenY Y)) (ht : Concl.XX.Holds T.par col S ρ X Y) :
    Prof T.par col S ρ (s22.lenX (X - 2)) (s22.lenY Y) := by
  refine prof_patch h ht.1 ht.2 ?_ ?_ (fun k hk => ?_)
  · simp [s22, Sl.lenX, Sl.lenY, Sl.len]
  · simp [s12, s22, Sl.lenX, Sl.lenY, Sl.len]; omega
  · simp [s12, s22, Sl.lenX, Sl.lenY, Sl.len]; omega

end Helpers

/-! ## Theorem 2 -/

section Pair

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem card_filter_single (z N : ℕ) :
    #(({z} : Finset ℕ).filter (· < N)) = if z < N then 1 else 0 := by
  rw [filter_singleton]; split_ifs <;> simp

/-- Column I at `k = 0` (l.122–138): `(X', Y' - 1)`. -/
theorem pair_zeroI (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    {X Y : ℕ} (hW : W ⊆ memb T u) (h : Chain T col false u W X Y false) (hX : 2 ≤ X)
    {x1 x2 : V} (h1 : x1 ∈ memb T u) (h2 : x2 ∈ memb T u) (h12 : x1 ≠ x2) (h1W : x1 ∉ W)
    (h2W : x2 ∉ W) {κ1 κ2 : Shp} (hs1 : IsShape T x1 κ1.word) (hs2 : IsShape T x2 κ2.word)
    (hκ1 : κ1 ≠ .K) (hc2 : κ2.IsC) :
    Zero T.par col (piece T u (insert x1 (insert x2 W))) u (X + 2 + κ1.B1 + κ2.B1)
      (Y + 1 + κ1.A1 + κ2.A1) := by
  intro q Z hZ
  subst hZ
  beta_reduce
  have hA : 1 ≤ κ1.A1 := by cases κ1 <;> decide
  obtain ⟨pos, hp⟩ := pair_fit T col hcol u hW h hX h1 h2 h12 h1W h2W hs1 hs2
    (fw_of_chk (colI_ok κ1 κ2 hκ1 hc2)) q 2 0 0 ∅ (by simp) (by omega) (by simp) (by simp)
    (by simp)
  exact ⟨pos, hp.mono (by omega) (by omega)⟩

/-- Column II at `k = 0` (l.165–166): `(X' - 2, Y')`. -/
theorem pair_zeroII (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    {X Y : ℕ} (hW : W ⊆ memb T u) (h : Chain T col false u W X Y false) (hX : 2 ≤ X)
    {x1 x2 : V} (h1 : x1 ∈ memb T u) (h2 : x2 ∈ memb T u) (h12 : x1 ≠ x2) (h1W : x1 ∉ W)
    (h2W : x2 ∉ W) {κ2 : Shp} (hs1 : IsShape T x1 Shp.K.word) (hs2 : IsShape T x2 κ2.word)
    (hc2 : κ2.IsC) :
    Zero T.par col (piece T u (insert x1 (insert x2 W))) u (X + Shp.K.B2 + κ2.B2)
      (Y + 2 + Shp.K.A2 + κ2.A2) := by
  intro q Z hZ
  subst hZ
  beta_reduce
  have hB : 2 ≤ Shp.K.B2 := by decide
  obtain ⟨pos, hp⟩ := pair_fit T col hcol u hW h hX h1 h2 h12 h1W h2W hs1 hs2
    (fw_of_chk (colII_ok κ2 hc2 (m := 2) (Or.inl rfl))) q 2 0 0 ∅ (by simp) (by omega)
    (by simp) (by simp) (by simp)
  exact ⟨pos, hp.mono (by omega) (by omega)⟩

/-- Column II at one guard (l.168–182): `(X', Y' + 1)`. -/
theorem pair_oneII (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    {X Y : ℕ} (hW : W ⊆ memb T u) (h : Chain T col false u W X Y false) (hX : 2 ≤ X)
    {x1 x2 : V} (h1 : x1 ∈ memb T u) (h2 : x2 ∈ memb T u) (h12 : x1 ≠ x2) (h1W : x1 ∉ W)
    (h2W : x2 ∉ W) {κ2 : Shp} (hs1 : IsShape T x1 Shp.K.word) (hs2 : IsShape T x2 κ2.word)
    (hc2 : κ2.IsC) :
    OneG T.par col (piece T u (insert x1 (insert x2 W))) u (X + 2 + Shp.K.B2 + κ2.B2)
      (Y + 3 + Shp.K.A2 + κ2.A2) := by
  intro q Z hZ
  obtain ⟨z, rfl⟩ := card_eq_one.1 hZ
  beta_reduce
  have hB : 2 ≤ Shp.K.B2 := by decide
  by_cases hlow : z < Y + 3 + 0 + (q + X + 3 + 0)
  · -- a low guard: three exclusions, a column whose roots miss `z` (l.168–172)
    obtain ⟨m, hm, hr1, hr2⟩ : ∃ m, (m = 2 ∨ m = 6 ∨ m = 10) ∧
        Y + 3 + 0 + (colII κ2 m).1.getD 0 0 ≠ z ∧ Y + 3 + 0 + (colII κ2 m).2.getD 0 0 ≠ z := by
      by_cases hz : Y + 3 ≤ z ∧ z - (Y + 3) < 4
      · obtain ⟨m, hm, e1, e2⟩ := colII_free κ2 hc2 (z - (Y + 3)) hz.2
        exact ⟨m, hm, by omega, by omega⟩
      · have hf := fw_of_chk (colII_ok κ2 hc2 (m := 2) (Or.inl rfl))
        have := hf.r1
        have := hf.r2
        exact ⟨2, Or.inl rfl, by omega, by omega⟩
    obtain ⟨pos, hp⟩ := pair_fit T col hcol u hW h hX h1 h2 h12 h1W h2W hs1 hs2
      (fw_of_chk (colII_ok κ2 hc2 hm)) q 3 0 0 {z}
      (by rw [card_filter_single]; split_ifs; omega) le_rfl
      (by rw [mem_singleton]; exact hr1) (by rw [mem_singleton]; exact hr2)
      (fun z' hz' hz'' => by rw [mem_singleton] at hz'; omega)
    exact ⟨pos, hp.mono (by omega) (by omega)⟩
  · -- a high guard: two exclusions, column `m` with offsets `i, j` (l.174–182)
    have hf2 := fw_of_chk (colII_ok κ2 hc2 (m := 2) (Or.inl rfl))
    have := hf2.r1
    have := hf2.r2
    by_cases hd : 12 ≤ z - (Y + 2) - (q + X + 2)
    · obtain ⟨pos, hp⟩ := pair_fit T col hcol u hW h hX h1 h2 h12 h1W h2W hs1 hs2 hf2 q 2 0 0
        {z} (by rw [card_filter_single]; split_ifs <;> omega) (by omega)
        (by rw [mem_singleton]; omega) (by rw [mem_singleton]; omega)
        (fun z' hz' _ hz'' => by rw [mem_singleton] at hz'; omega)
      exact ⟨pos, hp.mono (by omega) (by omega)⟩
    · obtain ⟨m, i, j, hm, hi, hj, hdm⟩ : ∃ m i j, (m = 2 ∨ m = 6 ∨ m = 10) ∧ i ≤ 1 ∧ j ≤ 2 ∧
          z - (Y + 2) - (q + X + 2) = m + i + j := by
        rcases (show z - (Y + 2) - (q + X + 2) < 6 ∨ (6 ≤ z - (Y + 2) - (q + X + 2) ∧
            z - (Y + 2) - (q + X + 2) < 10) ∨
            10 ≤ z - (Y + 2) - (q + X + 2) by omega) with e | e | e
        · exact ⟨2, min 1 (z - (Y + 2) - (q + X + 2) - 2),
            z - (Y + 2) - (q + X + 2) - 2 - min 1 (z - (Y + 2) - (q + X + 2) - 2),
            Or.inl rfl, by omega, by omega, by omega⟩
        · exact ⟨6, min 1 (z - (Y + 2) - (q + X + 2) - 6),
            z - (Y + 2) - (q + X + 2) - 6 - min 1 (z - (Y + 2) - (q + X + 2) - 6),
            Or.inr (Or.inl rfl), by omega, by omega, by omega⟩
        · exact ⟨10, z - (Y + 2) - (q + X + 2) - 10, 0, Or.inr (Or.inr rfl), by omega, by omega,
            by omega⟩
      have hf := fw_of_chk (colII_ok κ2 hc2 hm)
      have := hf.r1
      have := hf.r2
      obtain ⟨pos, hp⟩ := pair_fit T col hcol u hW h hX h1 h2 h12 h1W h2W hs1 hs2 hf q 2 i j
        {z} (by rw [card_filter_single]; split_ifs <;> omega) (by omega)
        (by rw [mem_singleton]; omega) (by rw [mem_singleton]; omega)
        (fun z' hz' _ _ => by
          rw [mem_singleton] at hz'
          rw [show z' - (Y + 2 + i + (q + X + 2 + j)) = m by omega]
          simp)
      exact ⟨pos, hp.mono (by omega) (by omega)⟩

/-- **Theorem 2** of `source/zeroforest/proof.tex` (l.74–182), as `pairB` in `SFInd.lean`. -/
theorem pairB_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    {X Y : ℕ} (hW : W ⊆ memb T u) (h : Chain T col false u W X Y false) (hX : 2 ≤ X)
    {x1 x2 : V} (h1 : x1 ∈ memb T u) (h2 : x2 ∈ memb T u) (h12 : x1 ≠ x2) (h1W : x1 ∉ W)
    (h2W : x2 ∉ W) {κ1 κ2 : Shp} (hs1 : IsShape T x1 κ1.word) (hs2 : IsShape T x2 κ2.word)
    (hc2 : κ2.IsC) :
    (κ1 ≠ .K → Prof T.par col (piece T u (insert x1 (insert x2 W))) u
        (Sl.lenX ⟨1, 2, false, false⟩ (X + 2 + κ1.B1 + κ2.B1))
        (Sl.lenY ⟨1, 2, false, false⟩ (Y + 1 + κ1.A1 + κ2.A1))) ∧
    (κ1 = .K → Prof T.par col (piece T u (insert x1 (insert x2 W))) u
        (Sl.lenX ⟨2, 2, false, true⟩ (X + κ1.B2 + κ2.B2))
        (Sl.lenY ⟨2, 2, false, true⟩ (Y + 2 + κ1.A2 + κ2.A2))) := by
  have h1W' : x1 ∉ insert x2 W := by
    rw [mem_insert]; rintro (e | e)
    · exact h12 e
    · exact h1W e
  have hW2 : insert x2 W ⊆ memb T u := insert_subset h2 hW
  have joins : ∀ {A1 B1 A2 B2 : ℕ}, UProf T.par col (T.desc x1) x1 A1 B1 →
      UProf T.par col (T.desc x2) x2 A2 B2 →
      Prof T.par col (piece T u (insert x1 (insert x2 W))) u
        (s12s.lenX (X + 2 + B1 + B2)) (s12s.lenY (Y + 2 + A1 + A2)) := by
    intro A1 B1 A2 B2 hp1 hp2
    have j2 := chain_unit_proof T col hcol u hW h h2 h2W hp2 (memb_two_le T col hcol h2 hp2)
    have j1 := chain_unit_proof T col hcol u hW2 (j2.chain (ex := false)) h1 h1W' hp1
      (memb_two_le T col hcol h1 hp1)
    have e1 : X + 1 + B2 + 1 + B1 = X + 2 + B1 + B2 := by omega
    have e2 : Y + 1 + A2 + 1 + A1 = Y + 2 + A1 + A2 := by omega
    rw [e1, e2] at j1
    exact j1.plain
  refine ⟨fun hκ1 => ?_, fun hK => ?_⟩
  · have hp := joins (unit_I_proof T col hcol x1 κ1 hs1) (unit_I_proof T col hcol x2 κ2 hs2)
    have hY : Concl.Y.Holds T.par col (piece T u (insert x1 (insert x2 W))) u
        (X + 2 + κ1.B1 + κ2.B1) (Y + 2 + κ1.A1 + κ2.A1) := by
      show Zero _ _ _ _ _ (Y + 2 + κ1.A1 + κ2.A1 - 1)
      rw [show Y + 2 + κ1.A1 + κ2.A1 - 1 = Y + 1 + κ1.A1 + κ2.A1 by omega]
      exact pair_zeroI T col hcol u hW h hX h1 h2 h12 h1W h2W hs1 hs2 hκ1 hc2
    have := final_Y hp hY
    rwa [show Y + 2 + κ1.A1 + κ2.A1 - 1 = Y + 1 + κ1.A1 + κ2.A1 by omega] at this
  · subst hK
    have hp := joins (unit_II_proof T col hcol x1 .K hs1) (unit_II_proof T col hcol x2 κ2 hs2)
    have hB : 2 ≤ Shp.K.B2 := by decide
    have hXX : Concl.XX.Holds T.par col (piece T u (insert x1 (insert x2 W))) u
        (X + 2 + Shp.K.B2 + κ2.B2) (Y + 2 + Shp.K.A2 + κ2.A2) := by
      refine ⟨?_, ?_⟩
      · rw [show X + 2 + Shp.K.B2 + κ2.B2 - 2 = X + Shp.K.B2 + κ2.B2 by omega]
        exact pair_zeroII T col hcol u hW h hX h1 h2 h12 h1W h2W hs1 hs2 hc2
      · rw [show Y + 2 + Shp.K.A2 + κ2.A2 + 1 = Y + 3 + Shp.K.A2 + κ2.A2 by omega]
        exact pair_oneII T col hcol u hW h hX h1 h2 h12 h1W h2W hs1 hs2 hc2
    have := final_XX hp hXX
    rwa [show X + 2 + Shp.K.B2 + κ2.B2 - 2 = X + Shp.K.B2 + κ2.B2 by omega] at this

end Pair

end SevenFifths
