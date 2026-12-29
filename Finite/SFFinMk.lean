import SFFinMemb

/-!
# Marker certificates

`MKW`: the marker test at word level (lengths `(X + 1, Y + 1)`, marker `y`). A placement whose
root sums lie below `m` and whose other sums lie at or above `m > y` lifts to every larger `q`
(`MKW.lift`). `mkChk`: placements for `q = 0, …, k - 1`, the last one lifting.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-- The marker test at word level. -/
structure MKW (w : List ℕ) (sd : List Bool) (q X Y : ℕ) (ps : List ℕ) (y : ℕ) : Prop where
  wok : WOK w sd q ∅ (X + 1) (Y + 1) ps
  yle : y ≤ Y
  side : ∀ i ≤ w.length, sd.getD i false = true → ps.getD i 0 ≠ y
  sum : ∀ i < w.length, esum w ps i ≠ y ∧ esum w ps i < q + X + 1 + y

theorem esum_sh1 {w : List ℕ} {sd : List Bool} (hsd : SideOK w sd) (d : ℕ) {ps : List ℕ} {i : ℕ}
    (hi : i < w.length) :
    esum w (sh1 (w.length + 1) sd d ps) i = esum w ps i + if w.getD i 0 = 0 then 0 else d := by
  have hg : ∀ i ≤ w.length, (sh1 (w.length + 1) sd d ps).getD i 0 =
      ps.getD i 0 + if i ≠ 0 ∧ sd.getD i false = false then d else 0 := fun i hi => sh1_getD (by omega)
  obtain ⟨hle, hsi⟩ := hsd.2 i hi
  unfold esum
  rw [hg _ (by omega), hg _ (by omega), hsi]
  by_cases h0 : w.getD i 0 = 0
  · rw [h0, hsd.1]; simp
  · simp only [h0, ne_eq, not_false_eq_true, true_and, if_false]
    cases sd.getD (w.getD i 0) false <;> simp <;> omega

/-- Lift of a separated marker placement. -/
theorem MKW.lift {w : List ℕ} {sd : List Bool} {q X Y : ℕ} {ps : List ℕ} {y : ℕ}
    (h : MKW w sd q X Y ps y) (hsd : SideOK w sd) {m : ℕ} (hym : y < m)
    (hr : ∀ i < w.length, w.getD i 0 = 0 → esum w ps i < m)
    (ho : ∀ i < w.length, w.getD i 0 ≠ 0 → m ≤ esum w ps i) (d : ℕ) :
    MKW w sd (q + d) X Y (sh1 (w.length + 1) sd d ps) y := by
  refine ⟨h.wok.qshift hsd d (fun i hi j hj h0 h1 => ?_) (Z' := ∅) (by simp), h.yle,
    fun i hi hs => ?_, fun i hi => ?_⟩
  · have := hr i hi h0; have := ho j hj h1; omega
  · rw [sh1_getD (by omega)]
    have : ¬(i ≠ 0 ∧ sd.getD i false = false) := by rw [hs]; simp
    rw [if_neg this, Nat.add_zero]
    exact h.side i hi hs
  · rw [esum_sh1 hsd d hi]
    obtain ⟨h1, h2⟩ := h.sum i hi
    by_cases h0 : w.getD i 0 = 0
    · rw [if_pos h0]; omega
    · rw [if_neg h0]; have := ho i hi h0; omega

/-- Boolean marker check at `q`. -/
def mkF (w : List ℕ) (sd : List Bool) (q X Y : ℕ) (ps : List ℕ) (y : ℕ) : Bool :=
  wokF w sd q [] (X + 1) (Y + 1) ps && decide (y ≤ Y) &&
    ((List.range (w.length + 1)).all fun i => !(sd.getD i false) || (ps.getD i 0 != y)) &&
    (sumsL w ps).all fun s => (s != y) && decide (s < q + X + 1 + y)

theorem mkw_of_F {w : List ℕ} {sd : List Bool} {q X Y : ℕ} {ps : List ℕ} {y : ℕ}
    (h : mkF w sd q X Y ps y = true) : MKW w sd q X Y ps y := by
  simp only [mkF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hw, hy⟩, hs⟩, hsum⟩ := h
  refine ⟨wok_of_F hw ∅ (by simp), hy, fun i hi hsi => ?_, fun i hi => ?_⟩
  · rcases hs i (by omega) with h1 | h1
    · rw [hsi] at h1; exact absurd h1 (by simp)
    · exact h1
  · exact hsum _ (mem_sumsL hi)

/-- Separation of a placement at `m`, with `y < m`. -/
def liftF (w ps : List ℕ) (y m : ℕ) : Bool :=
  decide (y < m) && (rootS w ps).all (· < m) && (othS w ps).all (m ≤ ·)

theorem lift_of_F {w ps : List ℕ} {y m : ℕ} (h : liftF w ps y m = true) :
    y < m ∧ (∀ i < w.length, w.getD i 0 = 0 → esum w ps i < m) ∧
      (∀ i < w.length, w.getD i 0 ≠ 0 → m ≤ esum w ps i) := by
  simp only [liftF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hy, hr⟩, ho⟩ := h
  refine ⟨hy, fun i hi h0 => ?_, fun i hi h0 => ?_⟩
  · exact (hr _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem_zip_sums hi,
      by rw [beq_iff_eq]; exact h0⟩, rfl⟩))
  · exact (ho _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem_zip_sums hi,
      by rw [bne_iff_ne]; exact h0⟩, rfl⟩))

/-- Marker certificate: placements `(ps, y)` for `q = 0, …, k - 1`; the last lifts at `m`. -/
def mkChk (w : List ℕ) (X Y : ℕ) (cs : List (List ℕ × ℕ)) (m : ℕ) : Bool :=
  decide (SideOK w (sidesOf w)) && decide (0 < cs.length) &&
    ((List.range cs.length).all fun q =>
      mkF w (sidesOf w) q X Y (cs.getD q ([], 0)).1 (cs.getD q ([], 0)).2) &&
    liftF w (cs.getD (cs.length - 1) ([], 0)).1 (cs.getD (cs.length - 1) ([], 0)).2 m

theorem mkw_of_chk {w : List ℕ} {X Y : ℕ} {cs : List (List ℕ × ℕ)} {m : ℕ}
    (h : mkChk w X Y cs m = true) :
    SideOK w (sidesOf w) ∧ ∀ q, ∃ ps y, MKW w (sidesOf w) q X Y ps y := by
  simp only [mkChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hsd, hpos⟩, hall⟩, hl⟩ := h
  refine ⟨hsd, fun q => ?_⟩
  by_cases hq : q < cs.length
  · exact ⟨_, _, mkw_of_F (hall q hq)⟩
  · obtain ⟨hy, hr, ho⟩ := lift_of_F hl
    have := (mkw_of_F (hall _ (by omega))).lift hsd hy hr ho (q - (cs.length - 1))
    rw [show cs.length - 1 + (q - (cs.length - 1)) = q by omega] at this
    exact ⟨_, _, this⟩

/-- Word markers give `Marker` on a piece enumerated by the word. -/
theorem marker_of_chk {V : Type*} [Fintype V] [DecidableEq V] {par : V → V} {col : V → Bool}
    {S : Finset V} {u : V} (hP : IsPiece par col S u) {w : List ℕ} (hs : IsShapeOn par S u w)
    {X Y : ℕ} {cs : List (List ℕ × ℕ)} {m : ℕ} (h : mkChk w X Y cs m = true) :
    Marker par col S u X Y := by
  obtain ⟨hsd, hq⟩ := mkw_of_chk h
  intro q
  obtain ⟨ps, y, hm⟩ := hq q
  obtain ⟨f, hf0, hfi, hfd, hfp⟩ := hs
  obtain ⟨pos, hp, hrel⟩ := fit_of_wok_on hP hf0 hfi hfd hfp hsd hm.wok
  have hmem : ∀ a ∈ S, ∃ j < w.length + 1, f j = a := fun a ha => by
    rw [hfd] at ha; obtain ⟨j, hj, rfl⟩ := mem_image.1 ha; exact ⟨j, mem_range.1 hj, rfl⟩
  refine ⟨pos, y, hm.yle, hp, fun v hv hc => ?_, fun v hv hvu => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := hmem v hv
    obtain ⟨h1, h2⟩ := hrel j hj
    have : (sidesOf w).getD j false = true := by
      by_contra hn; simp only [Bool.not_eq_true] at hn; exact hc (h2.2 hn)
    rw [h1]; exact hm.side j (by omega) this
  · obtain ⟨j, hj, rfl⟩ := hmem v hv
    have j0 : j ≠ 0 := fun e => hvu (by rw [e, hf0])
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hi : i < w.length := by omega
    have hpi := hfp i hi
    have hle := (hsd.2 i hi).1
    rw [hpi, (hrel (i + 1) hj).1, (hrel _ (by omega)).1]
    exact hm.sum i hi

end SevenFifths
