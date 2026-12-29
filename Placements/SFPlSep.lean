import SFFinMemb

/-!
# One guard at every `q` from separated placements at `q = 0`

For each guard value `z` below the length of the list, a placement at `q = 0` avoiding `z`, with
all root sums below `Nc` and all other sums at least `Nc`. Raising the nonroot first positions by
`q` then serves every guard at every `q` (`one_sep`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-- Root sums below `Nc`, the others at least `Nc`. -/
def sepOK (w ps : List ℕ) (Nc : ℕ) : Bool :=
  (rootS w ps).all (fun a => decide (a < Nc)) && (othS w ps).all (fun b => decide (Nc ≤ b))

/-- Separated placements `cs`; guard value `z < idx.length` is avoided by `cs[idx[z]]`. -/
def oneSepChk (w : List ℕ) (X Y Nc : ℕ) (cs : List (List ℕ)) (idx : List ℕ) : Bool :=
  decide (SideOK w (sidesOf w)) && decide (Nc ≤ idx.length) && decide (X + Y ≤ idx.length) &&
    decide (0 < idx.length) &&
    cs.all (fun ps => wokF w (sidesOf w) 0 [] X Y ps && sepOK w ps Nc) &&
    (List.range idx.length).all fun z =>
      decide (idx.getD z 0 < cs.length) && !((sumsL w (cs.getD (idx.getD z 0) [])).contains z)

theorem sep_facts {w ps : List ℕ} {Nc : ℕ} (h : sepOK w ps Nc = true) {i : ℕ} (hi : i < w.length) :
    (w.getD i 0 = 0 → esum w ps i < Nc) ∧ (w.getD i 0 ≠ 0 → Nc ≤ esum w ps i) := by
  simp only [sepOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun h0 => h.1 _ ?_, fun h0 => h.2 _ ?_⟩
  · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem_zip_sums hi, by rw [beq_iff_eq]; exact h0⟩, rfl⟩
  · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem_zip_sums hi, by rw [bne_iff_ne]; exact h0⟩, rfl⟩

theorem esum_sh1 {w : List ℕ} {sd : List Bool} (hsd : SideOK w sd) (d : ℕ) (ps : List ℕ)
    {i : ℕ} (hi : i < w.length) :
    esum w (sh1 (w.length + 1) sd d ps) i = esum w ps i + if w.getD i 0 = 0 then 0 else d := by
  have hg : ∀ k ≤ w.length, (sh1 (w.length + 1) sd d ps).getD k 0 =
      ps.getD k 0 + if k ≠ 0 ∧ sd.getD k false = false then d else 0 := fun k hk => sh1_getD (by omega)
  obtain ⟨hle, hsi⟩ := hsd.2 i hi
  unfold esum
  rw [hg _ (by omega), hg _ (by omega), hsi]
  by_cases h0 : w.getD i 0 = 0
  · rw [h0, hsd.1]; simp
  · simp only [h0, ne_eq, not_false_eq_true, true_and, if_false]
    cases sd.getD (w.getD i 0) false <;> simp <;> omega

theorem one_sep {w : List ℕ} {X Y Nc : ℕ} {cs : List (List ℕ)} {idx : List ℕ}
    (h : oneSepChk w X Y Nc cs idx = true)
    (q : ℕ) (Z : Finset ℕ) (hZ : #Z ≤ 1) : ∃ ps, WOK w (sidesOf w) q Z X Y ps := by
  simp only [oneSepChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hsd, hN⟩, hXY⟩, h0l⟩, hcs⟩, hall⟩ := h
  have hP : ∀ k < idx.length, WOK w (sidesOf w) 0 {k} X Y (cs.getD (idx.getD k 0) []) ∧
      sepOK w (cs.getD (idx.getD k 0) []) Nc = true := by
    intro k hk
    obtain ⟨hlt, hnc⟩ := hall k hk
    have hm : cs.getD (idx.getD k 0) [] ∈ cs := mem_of_getD hlt
    obtain ⟨hw, hs⟩ := hcs _ hm
    refine ⟨(wok_of_F hw ∅ (by simp)).add_guards fun z hz _ i hi e => ?_, hs⟩
    rw [mem_singleton] at hz
    subst hz
    have := mem_sumsL (ps := cs.getD (idx.getD z 0) []) hi
    rw [e] at this
    rw [List.contains_eq_mem, decide_eq_false_iff_not] at hnc; exact hnc this
  have shift : ∀ k < idx.length, ∀ z', (∀ i < w.length, esum w (cs.getD (idx.getD k 0) []) i +
      (if w.getD i 0 = 0 then 0 else q) ≠ z') →
      ∃ ps, WOK w (sidesOf w) q {z'} X Y ps := by
    intro k hk z' hne
    obtain ⟨hw, hs⟩ := hP k hk
    have h1 := hw.qshift hsd q (fun i hi j hj hi0 hj0 => by
      have := (sep_facts hs hi).1 hi0; have := (sep_facts hs hj).2 hj0; omega)
      (Z' := ∅) (by simp)
    rw [zero_add] at h1
    refine ⟨_, h1.add_guards fun z hz _ i hi e => ?_⟩
    rw [mem_singleton] at hz
    subst hz
    exact hne i hi (by rw [← esum_sh1 hsd q _ hi]; exact e)
  have hsingle : ∀ z', ∃ ps, WOK w (sidesOf w) q {z'} X Y ps := by
    intro z'
    by_cases hlo : z' < Nc
    · refine shift z' (by omega) z' fun i hi => ?_
      obtain ⟨hw, hs⟩ := hP z' (by omega)
      by_cases h0 : w.getD i 0 = 0
      · rw [if_pos h0, add_zero]
        exact fun e => hw.avoid i hi (by rw [mem_singleton]; exact e)
      · have := (sep_facts hs hi).2 h0; rw [if_neg h0]; omega
    · by_cases hmid : z' - q < idx.length ∧ Nc ≤ z' - q
      · refine shift (z' - q) hmid.1 z' fun i hi => ?_
        obtain ⟨hw, hs⟩ := hP (z' - q) hmid.1
        by_cases h0 : w.getD i 0 = 0
        · have := (sep_facts hs hi).1 h0; rw [if_pos h0]; omega
        · rw [if_neg h0]
          intro e
          have hm1 := hmid.2
          exact hw.avoid i hi (by rw [mem_singleton]; unfold esum at e; omega)
      · refine shift 0 (by omega) z' fun i hi => ?_
        obtain ⟨hw, hs⟩ := hP 0 (by omega)
        have hlt := hw.sum_lt hsd hi
        by_cases h0 : w.getD i 0 = 0
        · have := (sep_facts hs hi).1 h0; rw [if_pos h0]; omega
        · have := (sep_facts hs hi).2 h0; rw [if_neg h0]; omega
  rcases (show Z = ∅ ∨ ∃ z, Z = {z} by
    rcases Nat.lt_or_ge #Z 1 with h | h
    · exact Or.inl (card_eq_zero.1 (by omega))
    · exact Or.inr (card_eq_one.1 (by omega))) with rfl | ⟨z, rfl⟩
  · obtain ⟨ps, hps⟩ := hsingle 0
    exact ⟨ps, hps.anti (by simp)⟩
  · exact hsingle z

/-- One guard on a piece enumerated by the word. -/
theorem oneG_of_sep {V : Type*} [Fintype V] [DecidableEq V] {par : V → V} {col : V → Bool}
    {S : Finset V} {u : V} (hP : IsPiece par col S u) {w : List ℕ} (hs : IsShapeOn par S u w)
    {X Y Nc : ℕ} {cs : List (List ℕ)} {idx : List ℕ} (h : oneSepChk w X Y Nc cs idx = true) :
    OneG par col S u X Y := by
  have hsd : SideOK w (sidesOf w) := by
    simp only [oneSepChk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1
  intro q Z hZ
  obtain ⟨ps, hw⟩ := one_sep h q Z hZ.le
  exact fit_of_shapeOn hP hs hsd hw

end SevenFifths
