import SFFinWord
import SFFinGen

/-!
# Checker for the `x_two` certificates

`wokF`/`sepF` are quadratic versions of `wokChk`/`sepChk` (sums computed once, injectivity by
`Nodup`). A certificate for a code is a separated placement at `q = 0` (`lift`), a placement at
`q = 0` and a separated one at `q = 1` (`two`), or an isomorphism onto a row of `E` with widths
`(A, B)` (`iso`). `xc_sound` turns a checked certificate into `Zero` or a row of `E`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-- Side-tagged positions. -/
def keysF (w : List ℕ) (sd : List Bool) (ps : List ℕ) : List ℕ :=
  (List.range (w.length + 1)).map fun i => 2 * ps.getD i 0 + (if sd.getD i false then 1 else 0)

/-- Quadratic check of `WOK`. -/
def wokF (w : List ℕ) (sd : List Bool) (q : ℕ) (Z : List ℕ) (X Y : ℕ) (ps : List ℕ) : Bool :=
  (ps.getD 0 0 == 0) && decide (keysF w sd ps).Nodup &&
  ((List.range (w.length + 1)).all fun i =>
    if sd.getD i false then decide (ps.getD i 0 < Y)
    else (i == 0) || (decide (q + 1 ≤ ps.getD i 0) && decide (ps.getD i 0 < q + X))) &&
  decide (sumsL w ps).Nodup && (sumsL w ps).all fun s => !(Z.contains s)

theorem getD_sumsL {w ps : List ℕ} {i : ℕ} (hi : i < w.length) :
    (sumsL w ps).getD i 0 = esum w ps i := by
  simp [sumsL, List.getD_eq_getElem?_getD, hi]

theorem wok_of_F {w : List ℕ} {sd : List Bool} {q : ℕ} {Zl : List ℕ} {X Y : ℕ} {ps : List ℕ}
    (h : wokF w sd q Zl X Y ps = true) (Z : Finset ℕ) (hZ : ∀ z ∈ Z, z ∈ Zl) :
    WOK w sd q Z X Y ps := by
  simp only [wokF, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, fun i hi j hj hs hp => ?_, fun i hi hs h0 => ?_, fun i hi hs => ?_,
    fun i hi j hj hp => ?_, fun i hi hz => ?_⟩
  · refine List.inj_on_of_nodup_map h2 (List.mem_range.2 (by omega)) (List.mem_range.2 (by omega)) ?_
    simp only [hs, hp]
  · have := h3 i (by omega); rw [hs] at this; simp at this
    rcases this with e | e
    · exact absurd e h0
    · exact e
  · have := h3 i (by omega); rw [hs] at this; simpa using this
  · exact List.inj_on_of_nodup_map h4 (List.mem_range.2 hi) (List.mem_range.2 hj) hp
  · exact h5 _ (mem_sumsL hi) (hZ _ hz)

/-- Root sums (first entry `0`) and the other sums. -/
def rootS (w ps : List ℕ) : List ℕ := ((w.zip (sumsL w ps)).filter (·.1 == 0)).map (·.2)
def othS (w ps : List ℕ) : List ℕ := ((w.zip (sumsL w ps)).filter (·.1 != 0)).map (·.2)

/-- Quadratic `sepChk`. -/
def sepF (w ps : List ℕ) : Bool := (rootS w ps).all fun a => (othS w ps).all fun b => decide (a < b)

theorem mem_zip_sums {w ps : List ℕ} {i : ℕ} (hi : i < w.length) :
    (w.getD i 0, esum w ps i) ∈ w.zip (sumsL w ps) := by
  have hl : (sumsL w ps).length = w.length := by simp [sumsL]
  rw [List.mem_iff_getElem]
  refine ⟨i, by simp [hl, hi], ?_⟩
  simp only [List.getElem_zip]
  rw [← gd w hi, ← gd (sumsL w ps) (by omega), getD_sumsL hi]

theorem sep_of_F {w ps : List ℕ} (h : sepF w ps = true) : sepChk w ps = true := by
  simp only [sepF, List.all_eq_true, decide_eq_true_eq] at h
  simp only [sepChk, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, beq_iff_eq, decide_eq_true_eq]
  intro i hi j hj
  by_cases h0 : w.getD i 0 = 0
  · by_cases h1 : w.getD j 0 = 0
    · exact Or.inl (Or.inr h1)
    · right
      refine h _ ?_ _ ?_
      · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem_zip_sums hi, by rw [beq_iff_eq]; exact h0⟩, rfl⟩
      · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem_zip_sums hj, by rw [bne_iff_ne]; exact h1⟩, rfl⟩
  · exact Or.inl (Or.inl h0)

/-- A certificate for one short-tree code at score two. -/
inductive XC | lift (ps : List ℕ) | two (ps0 ps1 : List ℕ) | iso (j : ℕ) (σ : List ℕ)

/-- Check of one certificate. -/
def xcChk (code : List (List ℕ)) (A B : ℕ) : XC → Bool
  | .lift ps => decide (SideOK (wordC code) (sidesOf (wordC code))) &&
      wokF (wordC code) (sidesOf (wordC code)) 0 [] (A - 1) B ps && sepF (wordC code) ps
  | .two ps0 ps1 => decide (SideOK (wordC code) (sidesOf (wordC code))) &&
      wokF (wordC code) (sidesOf (wordC code)) 0 [] (A - 1) B ps0 &&
      wokF (wordC code) (sidesOf (wordC code)) 1 [] (A - 1) B ps1 && sepF (wordC code) ps1
  | .iso j σ => decide (j < Elist.length) && ((Elist.getD j ([], 0, 0)).2 == (A, B)) &&
      isoChk (wordC code) (Elist.getD j ([], 0, 0)).1 σ

section Sound

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem xc_sound {par : V → V} {col : V → Bool} {S : Finset V} {u : V} (hP : IsPiece par col S u)
    {code : List (List ℕ)} (hs : IsShapeOn par S u (wordC code)) {A B : ℕ} {c : XC}
    (hc : xcChk code A B c = true) :
    Zero par col S u (A - 1) B ∨
      ∃ e ∈ Elist, IsShapeOn par S u e.1 ∧ A = e.2.1 ∧ B = e.2.2 := by
  cases c with
  | lift ps =>
    simp only [xcChk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hsd, hw⟩, hsep⟩ := hc
    left
    intro q Z hZ
    subst hZ
    obtain ⟨ps', hw'⟩ := zero_lift hsd (wok_of_F hw ∅ (by simp)) (sep_of_F hsep) q (Nat.zero_le _)
    exact fit_of_shapeOn hP hs hsd hw'
  | two ps0 ps1 =>
    simp only [xcChk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hsd, hw0⟩, hw1⟩, hsep⟩ := hc
    left
    intro q Z hZ
    subst hZ
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact fit_of_shapeOn hP hs hsd (wok_of_F hw0 ∅ (by simp))
    · obtain ⟨ps', hw'⟩ := zero_lift hsd (wok_of_F hw1 ∅ (by simp)) (sep_of_F hsep) q hq
      exact fit_of_shapeOn hP hs hsd hw'
  | iso j σ =>
    simp only [xcChk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨hj, hAB⟩, hi⟩ := hc
    right
    refine ⟨Elist.getD j ([], 0, 0), ?_, shapeOn_iso hs hi, ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact List.getElem_mem hj
    · rw [hAB]
    · rw [hAB]

end Sound

end SevenFifths
