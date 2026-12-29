import SFUnits

/-!
# Finite certificates for placements at zero or one guard, every `q`

Word-level (`WOK`) tools shared by the finite placement facts: the `q`-shift (translate the
nonroot first positions), irrelevant guards, and Boolean checkers whose success gives `Zero`,
`OneG` and `Marker`-type facts for every number of initial holes.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-- Edge sum of edge `i` (vertex `i + 1` and its parent). -/
def esum (w ps : List ℕ) (i : ℕ) : ℕ := ps.getD (i + 1) 0 + ps.getD (w.getD i 0) 0

/-- All edge sums. -/
def sumsL (w ps : List ℕ) : List ℕ := (List.range w.length).map (esum w ps)

/-- Sides of a parent word by depth parity. -/
def sidesOf (w : List ℕ) : List Bool := w.foldl (fun sd p => sd ++ [!(sd.getD p false)]) [false]

/-- Nonroot first positions translated by `d`. -/
def sh1 (n : ℕ) (sd : List Bool) (d : ℕ) (ps : List ℕ) : List ℕ :=
  (List.range n).map fun i => ps.getD i 0 + if i ≠ 0 ∧ sd.getD i false = false then d else 0

theorem sh1_getD {n : ℕ} {sd : List Bool} {d : ℕ} {ps : List ℕ} {i : ℕ} (hi : i < n) :
    (sh1 n sd d ps).getD i 0 = ps.getD i 0 + if i ≠ 0 ∧ sd.getD i false = false then d else 0 := by
  simp [sh1, List.getD_eq_getElem?_getD, hi]

section WOKfacts

variable {w : List ℕ} {sd : List Bool} {q : ℕ} {Z : Finset ℕ} {X Y : ℕ} {ps : List ℕ}

theorem WOK.root_sum (h : WOK w sd q Z X Y ps) (hsd : SideOK w sd) {i : ℕ} (hi : i < w.length)
    (h0 : w.getD i 0 = 0) : esum w ps i < Y := by
  unfold esum
  obtain ⟨-, hs⟩ := hsd.2 i hi
  rw [h0, hsd.1] at hs
  rw [h0, h.root]
  have := h.lt2 (i + 1) (by omega) (by simpa using hs)
  omega

theorem WOK.nonroot_sum (h : WOK w sd q Z X Y ps) (hsd : SideOK w sd) {i : ℕ} (hi : i < w.length)
    (h0 : w.getD i 0 ≠ 0) : q + 1 ≤ esum w ps i := by
  unfold esum
  obtain ⟨hle, hs⟩ := hsd.2 i hi
  cases hc : sd.getD (i + 1) false
  · have := (h.mid (i + 1) (by omega) hc (by omega)).1; omega
  · rw [hc] at hs
    have hc' : sd.getD (w.getD i 0) false = false := by
      cases h' : sd.getD (w.getD i 0) false <;> simp_all
    have := (h.mid (w.getD i 0) (by omega) hc' h0).1; omega

theorem WOK.sum_lt (h : WOK w sd q Z X Y ps) (hsd : SideOK w sd) {i : ℕ} (hi : i < w.length) :
    esum w ps i < q + X + Y := by
  by_cases h0 : w.getD i 0 = 0
  · have := h.root_sum hsd hi h0; omega
  unfold esum
  obtain ⟨hle, hs⟩ := hsd.2 i hi
  cases hc : sd.getD (i + 1) false
  · have a := (h.mid (i + 1) (by omega) hc (by omega)).2
    rw [hc] at hs
    have hp : sd.getD (w.getD i 0) false = true := by
      cases h' : sd.getD (w.getD i 0) false <;> simp_all
    have b := h.lt2 (w.getD i 0) (by omega) hp
    omega
  · rw [hc] at hs
    have hp : sd.getD (w.getD i 0) false = false := by
      cases h' : sd.getD (w.getD i 0) false <;> simp_all
    have a := (h.mid (w.getD i 0) (by omega) hp h0).2
    have b := h.lt2 (i + 1) (by omega) hc
    omega

theorem WOK.anti (h : WOK w sd q Z X Y ps) {Z' : Finset ℕ} (hZ : Z' ⊆ Z) : WOK w sd q Z' X Y ps :=
  ⟨h.root, h.inj, h.mid, h.lt2, h.sums, fun i hi hz => h.avoid i hi (hZ hz)⟩

/-- Guards outside the sums of a placement may be added. -/
theorem WOK.add_guards (h : WOK w sd q Z X Y ps) {Z' : Finset ℕ}
    (hZ : ∀ z ∈ Z', z ∉ Z → ∀ i < w.length, esum w ps i ≠ z) : WOK w sd q Z' X Y ps :=
  ⟨h.root, h.inj, h.mid, h.lt2, h.sums, fun i hi hz => by
    by_cases hzZ : esum w ps i ∈ Z
    · exact h.avoid i hi hzZ
    · exact hZ _ hz hzZ i hi rfl⟩

/-- The `q`-shift: translating the nonroot first positions by `d` keeps the root sums (below
`Y`) and raises the others by `d`. -/
theorem WOK.qshift (h : WOK w sd q Z X Y ps) (hsd : SideOK w sd) (d : ℕ)
    (hsep : ∀ i < w.length, ∀ j < w.length, w.getD i 0 = 0 → w.getD j 0 ≠ 0 →
      esum w ps i < esum w ps j + d)
    {Z' : Finset ℕ} (hZ : ∀ z ∈ Z', (z < Y → z ∈ Z) ∧ (q + 1 + d ≤ z → z - d ∈ Z)) :
    WOK w sd (q + d) Z' X Y (sh1 (w.length + 1) sd d ps) := by
  set ps' := sh1 (w.length + 1) sd d ps
  have hg : ∀ i ≤ w.length, ps'.getD i 0 =
      ps.getD i 0 + if i ≠ 0 ∧ sd.getD i false = false then d else 0 := fun i hi => sh1_getD (by omega)
  have hsum : ∀ i < w.length, esum w ps' i = esum w ps i + if w.getD i 0 = 0 then 0 else d := by
    intro i hi
    obtain ⟨hle, hsi⟩ := hsd.2 i hi
    unfold esum
    rw [hg _ (by omega), hg _ (by omega), hsi]
    by_cases h0 : w.getD i 0 = 0
    · rw [h0, hsd.1]; simp
    · simp only [h0, ne_eq, not_false_eq_true, true_and, if_false]
      cases sd.getD (w.getD i 0) false <;> simp <;> omega
  refine ⟨?_, fun i hi j hj hs hp => ?_, fun i hi hs h0 => ?_, fun i hi hs => ?_,
    fun i hi j hj hp => ?_, fun i hi hz => ?_⟩
  · rw [hg 0 (by omega), h.root]; simp
  · rw [hg i hi, hg j hj] at hp
    have e1 : ∀ k ≤ w.length, k ≠ 0 → sd.getD k false = false → ps'.getD k 0 = ps.getD k 0 + d :=
      fun k hk k0 hk2 => by rw [hg k hk, if_pos ⟨k0, hk2⟩]
    rw [← hg i hi, ← hg j hj] at hp
    cases hsi : sd.getD i false
    · have hsj : sd.getD j false = false := hs ▸ hsi
      by_cases i0 : i = 0
      · by_cases j0 : j = 0
        · omega
        · subst i0
          have := (h.mid j hj hsj j0).1
          rw [e1 j hj j0 hsj, hg 0 (by omega), if_neg (by simp), h.root] at hp; omega
      · by_cases j0 : j = 0
        · subst j0
          have := (h.mid i hi hsi i0).1
          rw [e1 i hi i0 hsi, hg 0 (by omega), if_neg (by simp), h.root] at hp; omega
        · rw [e1 i hi i0 hsi, e1 j hj j0 hsj] at hp
          exact h.inj i hi j hj hs (by omega)
    · have hsj : sd.getD j false = true := hs ▸ hsi
      rw [hg i hi, hg j hj, if_neg (by rw [hsi]; simp), if_neg (by rw [hsj]; simp)] at hp
      exact h.inj i hi j hj hs (by omega)
  · rw [hg i hi, if_pos ⟨h0, hs⟩]; have := h.mid i hi hs h0; omega
  · rw [hg i hi, if_neg (by rw [hs]; simp)]; have := h.lt2 i hi hs; omega
  · change esum w ps' i = esum w ps' j at hp
    rw [hsum i hi, hsum j hj] at hp
    have key : esum w ps i = esum w ps j := by
      by_cases hi0 : w.getD i 0 = 0 <;> by_cases hj0 : w.getD j 0 = 0
      · rw [if_pos hi0, if_pos hj0] at hp; omega
      · have a := hsep i hi j hj hi0 hj0
        rw [if_pos hi0, if_neg hj0] at hp; omega
      · have a := hsep j hj i hi hj0 hi0
        rw [if_neg hi0, if_pos hj0] at hp; omega
      · rw [if_neg hi0, if_neg hj0] at hp; omega
    exact h.sums i hi j hj key
  · change esum w ps' i ∈ Z' at hz
    rw [hsum i hi] at hz
    by_cases hi0 : w.getD i 0 = 0
    · rw [if_pos hi0, Nat.add_zero] at hz
      exact h.avoid i hi ((hZ _ hz).1 (h.root_sum hsd hi hi0))
    · rw [if_neg hi0] at hz
      have hb := h.nonroot_sum hsd hi hi0
      have := (hZ _ hz).2 (by omega)
      rw [Nat.add_sub_cancel] at this
      exact h.avoid i hi this

/-- The `q`-shift when `Y ≤ q + d + 1` (root sums are below `Y`, the others above `q`). -/
theorem WOK.qshiftY (h : WOK w sd q Z X Y ps) (hsd : SideOK w sd) (d : ℕ) (hY : Y ≤ q + d + 1)
    {Z' : Finset ℕ} (hZ : ∀ z ∈ Z', (z < Y → z ∈ Z) ∧ (q + 1 + d ≤ z → z - d ∈ Z)) :
    WOK w sd (q + d) Z' X Y (sh1 (w.length + 1) sd d ps) :=
  h.qshift hsd d (fun i hi j hj hi0 hj0 => by
    have := h.root_sum hsd hi hi0; have := h.nonroot_sum hsd hj hj0; omega) hZ

end WOKfacts

/-! ## Boolean certificates -/

/-- Zero guards for `q ≤ Y`: one placement per `q`. -/
def zeroChk (w : List ℕ) (sd : List Bool) (X Y : ℕ) (cs : List (List ℕ)) : Bool :=
  (List.range (Y + 1)).all fun q => wokChk w sd q [] X Y (cs.getD q [])

/-- One guard for `q ≤ Y`: a few zero-guard placements per `q` such that every relevant guard
is missed by the sums of one of them. -/
def oneChk (w : List ℕ) (sd : List Bool) (X Y : ℕ) (cs : List (List (List ℕ))) : Bool :=
  (List.range (Y + 1)).all fun q =>
    ((cs.getD q []).all fun ps => wokChk w sd q [] X Y ps) &&
    ((List.range (q + X + Y + 1)).all fun z =>
      (cs.getD q []).any fun ps => !((sumsL w ps).contains z))

theorem mem_sumsL {w ps : List ℕ} {i : ℕ} (hi : i < w.length) : esum w ps i ∈ sumsL w ps :=
  List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

section Lift

variable {w : List ℕ} {sd : List Bool} {X Y : ℕ}

/-- Zero guards at every `q` from the certificate. -/
theorem zero_of_chk (hsd : SideOK w sd) {cs : List (List ℕ)} (hc : zeroChk w sd X Y cs = true)
    (q : ℕ) : ∃ ps, WOK w sd q ∅ X Y ps := by
  have hq : ∀ q ≤ Y, WOK w sd q ∅ X Y (cs.getD q []) := by
    intro q hq
    have := List.all_eq_true.1 hc q (List.mem_range.2 (by omega))
    exact wok_of_chk this ∅ (by simp)
  by_cases h : q ≤ Y
  · exact ⟨_, hq q h⟩
  · have := (hq Y le_rfl).qshiftY hsd (q - Y) (by omega) (Z' := ∅) (by simp)
    rw [show Y + (q - Y) = q by omega] at this
    exact ⟨_, this⟩

/-- One guard at every `q` from the certificate. -/
theorem one_of_chk (hsd : SideOK w sd) {cs : List (List (List ℕ))}
    (hc : oneChk w sd X Y cs = true) (q : ℕ) (Z : Finset ℕ) (hZ : #Z ≤ 1) :
    ∃ ps, WOK w sd q Z X Y ps := by
  have hq : ∀ q ≤ Y, ∀ z, ∃ ps, WOK w sd q {z} X Y ps := by
    intro q hq z
    have h1 := List.all_eq_true.1 hc q (List.mem_range.2 (by omega))
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    obtain ⟨hall, hz⟩ := h1
    by_cases hzr : z < q + X + Y + 1
    · obtain ⟨ps, hps, hn⟩ := List.any_eq_true.1 (hz z (List.mem_range.2 hzr))
      have hw := wok_of_chk (hall ps hps) ∅ (by simp)
      refine ⟨ps, hw.add_guards fun z' hz' _ i hi e => ?_⟩
      rw [mem_singleton] at hz'
      subst hz'
      have := mem_sumsL (ps := ps) hi
      rw [e] at this
      simp [this] at hn
    · obtain ⟨ps, hps, -⟩ := List.any_eq_true.1 (hz 0 (List.mem_range.2 (by omega)))
      have hw := wok_of_chk (hall ps hps) ∅ (by simp)
      refine ⟨ps, hw.add_guards fun z' hz' _ i hi e => ?_⟩
      rw [mem_singleton] at hz'
      have := hw.sum_lt hsd hi
      omega
  have hZ' : Z = ∅ ∨ ∃ z, Z = {z} := by
    rcases Nat.lt_or_ge #Z 1 with h | h
    · exact Or.inl (card_eq_zero.1 (by omega))
    · exact Or.inr (card_eq_one.1 (by omega))
  have hq' : ∀ q ≤ Y, ∀ Z : Finset ℕ, #Z ≤ 1 → ∃ ps, WOK w sd q Z X Y ps := by
    intro q hqY Z hZ
    rcases (show Z = ∅ ∨ ∃ z, Z = {z} by
      rcases Nat.lt_or_ge #Z 1 with h | h
      · exact Or.inl (card_eq_zero.1 (by omega))
      · exact Or.inr (card_eq_one.1 (by omega))) with rfl | ⟨z, rfl⟩
    · obtain ⟨ps, hps⟩ := hq q hqY 0
      exact ⟨ps, hps.anti (by simp)⟩
    · exact hq q hqY z
  by_cases h : q ≤ Y
  · exact hq' q h Z hZ
  · set d := q - Y
    have key : ∃ Z0 : Finset ℕ, #Z0 ≤ 1 ∧ ∀ z ∈ Z, (z < Y → z ∈ Z0) ∧ (Y + 1 + d ≤ z → z - d ∈ Z0) := by
      rcases hZ' with rfl | ⟨z, rfl⟩
      · exact ⟨∅, by simp, by simp⟩
      · by_cases hz : z < Y
        · exact ⟨{z}, by simp, by simp; omega⟩
        · exact ⟨{z - d}, by simp, by simp; omega⟩
    obtain ⟨Z0, hc0, hZ0⟩ := key
    obtain ⟨ps, hps⟩ := hq' Y le_rfl Z0 hc0
    have := hps.qshiftY hsd d (by omega) (Z' := Z) hZ0
    rw [show Y + d = q by omega] at this
    exact ⟨_, this⟩

end Lift

end SevenFifths
