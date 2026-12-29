import SFJoin

/-!
# The unit profiles (`source/zeroforest/proof.tex` Lemma 1, `source/cut/proof.tex` l.452–475,
`source/fifth/proof.tex` l.812–1006, 1520–1554)

Placements of the literal unit shapes are handled at the level of parent words: positions are
indexed by the vertices `0, …, n` of the word (`WOK`), and `fit_of_wok` transports them to `FitQ`.
For each shape the core fact is the exact-count profile (compact lengths) for every `q` and `Z`
except `q = 0, Z = ∅` (and `q = 0, Z = {3}, {3, 4}` for `K`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-! ## Word placements -/

/-- Sides of the parent word `w` (`false` = the root's side): vertex `i + 1` has parent
`w[i] ≤ i` and the opposite side. -/
def SideOK (w : List ℕ) (sd : List Bool) : Prop :=
  sd.getD 0 false = false ∧
    ∀ i < w.length, w.getD i 0 ≤ i ∧ sd.getD (i + 1) false = !(sd.getD (w.getD i 0) false)

instance (w : List ℕ) (sd : List Bool) : Decidable (SideOK w sd) := by
  unfold SideOK; infer_instance

/-- Index positions `ps` of the word `w` with sides `sd` (vertex `i` at `ps.getD i 0`), with `q`
initial holes, guards `Z` and lengths `(X, Y)`. -/
structure WOK (w : List ℕ) (sd : List Bool) (q : ℕ) (Z : Finset ℕ) (X Y : ℕ) (ps : List ℕ) :
    Prop where
  root : ps.getD 0 0 = 0
  inj : ∀ i ≤ w.length, ∀ j ≤ w.length, sd.getD i false = sd.getD j false →
    ps.getD i 0 = ps.getD j 0 → i = j
  mid : ∀ i ≤ w.length, sd.getD i false = false → i ≠ 0 →
    q + 1 ≤ ps.getD i 0 ∧ ps.getD i 0 < q + X
  lt2 : ∀ i ≤ w.length, sd.getD i false = true → ps.getD i 0 < Y
  sums : ∀ i < w.length, ∀ j < w.length,
    ps.getD (i + 1) 0 + ps.getD (w.getD i 0) 0 = ps.getD (j + 1) 0 + ps.getD (w.getD j 0) 0 →
    i = j
  avoid : ∀ i < w.length, ps.getD (i + 1) 0 + ps.getD (w.getD i 0) 0 ∉ Z

theorem WOK.mono {w : List ℕ} {sd : List Bool} {q : ℕ} {Z : Finset ℕ} {X Y X' Y' : ℕ}
    {ps : List ℕ} (h : WOK w sd q Z X Y ps) (hX : X ≤ X') (hY : Y ≤ Y') : WOK w sd q Z X' Y' ps :=
  ⟨h.root, h.inj, fun i hi hs h0 => ⟨(h.mid i hi hs h0).1, by have := (h.mid i hi hs h0).2; omega⟩,
    fun i hi hs => (h.lt2 i hi hs).trans_le hY, h.sums, h.avoid⟩

/-- Fewer initial holes (as `FitQ.lower`). -/
theorem WOK.lower {w : List ℕ} {sd : List Bool} {q q' : ℕ} {Z : Finset ℕ} {X Y : ℕ}
    {ps : List ℕ} (h : WOK w sd q Z X Y ps) (hq : q' ≤ q) : WOK w sd q' Z (X + (q - q')) Y ps :=
  ⟨h.root, h.inj, fun i hi hs h0 => by have := h.mid i hi hs h0; omega, h.lt2, h.sums, h.avoid⟩

section Bridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Word placements give placements of any piece enumerated by the word. -/
theorem fit_of_wok_on {par : V → V} {col : V → Bool} {S : Finset V} {x : V}
    (hP : IsPiece par col S x) {w : List ℕ} {f : ℕ → V} (hf0 : f 0 = x)
    (hfi : Set.InjOn f (range (w.length + 1) : Set ℕ)) (hfd : S = (range (w.length + 1)).image f)
    (hfp : ∀ i < w.length, par (f (i + 1)) = f (w.getD i 0))
    {sd : List Bool} (hsd : SideOK w sd) {q : ℕ} {Z : Finset ℕ} {X Y : ℕ}
    {ps : List ℕ} (h : WOK w sd q Z X Y ps) :
    ∃ pos, FitQ par col S x q Z X Y pos ∧ ∀ j < w.length + 1, pos (f j) = ps.getD j 0 ∧
      (col (f j) = col x ↔ sd.getD j false = false) := by
  set n := w.length
  have hmem : ∀ a ∈ S, ∃ j < n + 1, f j = a := fun a ha => by
    rw [hfd] at ha; obtain ⟨j, hj, rfl⟩ := mem_image.1 ha; exact ⟨j, mem_range.1 hj, rfl⟩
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
  have hposf : ∀ j < n + 1, pos (f j) = ps.getD j 0 := by
    intro j hj
    have hh : ∃ j' < n + 1, f j' = f j := ⟨j, hj, rfl⟩
    simp only [pos, dif_pos hh]
    congr 1
    have hs := Nat.find_spec hh
    exact hinj _ hs.1 _ hj hs.2
  have hsum : ∀ i < n, pos (f (i + 1)) + pos (par (f (i + 1))) =
      ps.getD (i + 1) 0 + ps.getD (w.getD i 0) 0 := by
    intro i hi
    rw [hfp i hi, hposf _ (by omega), hposf _ (by have := (hsd.2 i hi).1; omega)]
  have hnx : ∀ a ∈ S, a ≠ x → ∃ i < n, f (i + 1) = a := by
    intro a ha hax
    obtain ⟨j, hj, rfl⟩ := hmem a ha
    rcases j with _ | i
    · exact absurd hf0 hax
    · exact ⟨i, by omega, rfl⟩
  refine ⟨pos, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun j hj => ⟨hposf j hj, hcolj j hj⟩⟩
  · rw [← hf0, hposf 0 (by omega)]; exact h.root
  · intro a ha b hb hab hp
    obtain ⟨j, hj, rfl⟩ := hmem a ha
    obtain ⟨j', hj', rfl⟩ := hmem b hb
    rw [hposf j hj, hposf j' hj'] at hp
    have e1 := hcolj j hj
    have e2 := hcolj j' hj'
    have hsdeq : sd.getD j false = sd.getD j' false := by
      revert e1 e2 hab
      cases col (f j) <;> cases col (f j') <;> cases col x <;> cases sd.getD j false <;>
        cases sd.getD j' false <;> simp
    rw [h.inj j (by omega) j' (by omega) hsdeq hp]
  · intro a ha hac hax
    obtain ⟨j, hj, rfl⟩ := hmem a ha
    rw [hposf j hj]
    exact h.mid j (by omega) ((hcolj j hj).1 hac) (fun e => hax (by rw [e, hf0]))
  · intro a ha hac
    obtain ⟨j, hj, rfl⟩ := hmem a ha
    rw [hposf j hj]
    refine h.lt2 j (by omega) ?_
    have := hcolj j hj
    revert this hac; cases sd.getD j false <;> simp
  · intro a ha b hb hax hbx hp
    obtain ⟨i, hi, rfl⟩ := hnx a ha hax
    obtain ⟨i', hi', rfl⟩ := hnx b hb hbx
    rw [hsum i hi, hsum i' hi'] at hp
    rw [h.sums i hi i' hi' hp]
  · intro a ha hax
    obtain ⟨i, hi, rfl⟩ := hnx a ha hax
    rw [hsum i hi]; exact h.avoid i hi

/-- Word placements give placements of the branch. -/
theorem fit_of_wok {T : RTree V} {col : V → Bool}
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {x : V} {w : List ℕ}
    (hs : IsShape T x w) {sd : List Bool} (hsd : SideOK w sd) {q : ℕ} {Z : Finset ℕ} {X Y : ℕ}
    {ps : List ℕ} (h : WOK w sd q Z X Y ps) :
    ∃ pos, FitQ T.par col (T.desc x) x q Z X Y pos := by
  obtain ⟨f, hf0, hfi, hfd, hfp⟩ := hs
  obtain ⟨pos, hp, -⟩ := fit_of_wok_on (T.desc_piece col hcol x) hf0 hfi hfd hfp hsd h
  exact ⟨pos, hp⟩

end Bridge

/-! ## Sides of the unit shapes -/

namespace Shp

/-- Sides (`false` = the root's side) of the unit words. -/
def sd : Shp → List Bool
  | P => [false, true, false, true]
  | K => [false, true, false, false, true, true]
  | Kt => [false, true, true, false, false, true, true]
  | KT => [false, true, false, false, false, true, true]
  | Ke => [false, true, false, false, true, true, true]
  | B => [false, true, true, false, false, false, true]
  | D => [false, true, false, true, true, false, false]

theorem sideOK (κ : Shp) : SideOK κ.word κ.sd := by cases κ <;> decide

end Shp

/-! ## Explicit placement data for each shape (generated by `work/gen_helpers.py`) -/

/-- Explicit placement data for `P` (vertex `i` at `x{i}`). -/
structure PPl (q : ℕ) (Z : Finset ℕ) (X Y x1 x2 x3 : ℕ) : Prop where
  r1 : x1 < Y
  r2 : q + 1 ≤ x2 ∧ x2 < q + X
  r3 : x3 < Y
  i1_3 : x1 ≠ x3
  s1_2 : x1 ≠ x2 + x1
  s1_3 : x1 ≠ x3 + x2
  s2_3 : x2 + x1 ≠ x3 + x2
  z : ∀ z ∈ Z, z ≠ x1 ∧ z ≠ x2 + x1 ∧ z ≠ x3 + x2

theorem wok_of_P {q : ℕ} {Z : Finset ℕ} {X Y x1 x2 x3 : ℕ}
    (h : PPl q Z X Y x1 x2 x3) : WOK Shp.P.word Shp.P.sd q Z X Y [0, x1, x2, x3] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hs hp
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs hp ⊢
    all_goals first | rfl | exact absurd hs (by decide) | exact absurd hp h.i1_3 | exact absurd hp.symm h.i1_3 | exact absurd hp (by have := h.r2; omega)
  · intro i hi hs h0
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs h0 ⊢
    all_goals first | exact absurd rfl h0 | exact absurd hs (by decide) | exact h.r2
  · intro i hi hs
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs ⊢
    all_goals first | exact absurd hs (by decide) | exact h.r1 | exact h.r3
  · intro i hi j hj hp
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hp ⊢
    all_goals first | rfl | exact absurd hp h.s1_2 | exact absurd hp.symm h.s1_2 | exact absurd hp h.s1_3 | exact absurd hp.symm h.s1_3 | exact absurd hp h.s2_3 | exact absurd hp.symm h.s2_3
  · intro i hi hz
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    have hzz := h.z _ hz
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hzz
    all_goals first | exact hzz.1 rfl | exact hzz.2.1 rfl | exact hzz.2.2 rfl

theorem PP_of_wok {q : ℕ} {Z : Finset ℕ} {X Y : ℕ} {ps : List ℕ}
    (h : WOK Shp.P.word Shp.P.sd q Z X Y ps) :
    PPl q Z X Y (ps.getD 1 0) (ps.getD 2 0) (ps.getD 3 0) := by
  have r0 := h.root
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.lt2 1 (by decide) rfl
  · exact h.mid 2 (by decide) rfl (by decide)
  · exact h.lt2 3 (by decide) rfl
  · exact fun e => absurd (h.inj 1 (by decide) 3 (by decide) rfl e) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 1 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 2 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 2 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro z hz
    refine ⟨?_, ?_, ?_⟩ <;> intro e <;> subst e
    · have := h.avoid 0 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 1 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 2 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz

/-- Explicit placement data for `K` (vertex `i` at `x{i}`). -/
structure KPl (q : ℕ) (Z : Finset ℕ) (X Y x1 x2 x3 x4 x5 : ℕ) : Prop where
  r1 : x1 < Y
  r2 : q + 1 ≤ x2 ∧ x2 < q + X
  r3 : q + 1 ≤ x3 ∧ x3 < q + X
  r4 : x4 < Y
  r5 : x5 < Y
  i1_4 : x1 ≠ x4
  i1_5 : x1 ≠ x5
  i2_3 : x2 ≠ x3
  i4_5 : x4 ≠ x5
  s1_2 : x1 ≠ x2 + x1
  s1_3 : x1 ≠ x3 + x1
  s1_4 : x1 ≠ x4 + x2
  s1_5 : x1 ≠ x5 + x3
  s2_3 : x2 + x1 ≠ x3 + x1
  s2_4 : x2 + x1 ≠ x4 + x2
  s2_5 : x2 + x1 ≠ x5 + x3
  s3_4 : x3 + x1 ≠ x4 + x2
  s3_5 : x3 + x1 ≠ x5 + x3
  s4_5 : x4 + x2 ≠ x5 + x3
  z : ∀ z ∈ Z, z ≠ x1 ∧ z ≠ x2 + x1 ∧ z ≠ x3 + x1 ∧ z ≠ x4 + x2 ∧ z ≠ x5 + x3

theorem wok_of_K {q : ℕ} {Z : Finset ℕ} {X Y x1 x2 x3 x4 x5 : ℕ}
    (h : KPl q Z X Y x1 x2 x3 x4 x5) : WOK Shp.K.word Shp.K.sd q Z X Y [0, x1, x2, x3, x4, x5] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hs hp
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs hp ⊢
    all_goals first | rfl | exact absurd hs (by decide) | exact absurd hp h.i1_4 | exact absurd hp.symm h.i1_4 | exact absurd hp h.i1_5 | exact absurd hp.symm h.i1_5 | exact absurd hp h.i2_3 | exact absurd hp.symm h.i2_3 | exact absurd hp h.i4_5 | exact absurd hp.symm h.i4_5 | exact absurd hp (by have := h.r2; omega) | exact absurd hp (by have := h.r3; omega)
  · intro i hi hs h0
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs h0 ⊢
    all_goals first | exact absurd rfl h0 | exact absurd hs (by decide) | exact h.r2 | exact h.r3
  · intro i hi hs
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs ⊢
    all_goals first | exact absurd hs (by decide) | exact h.r1 | exact h.r4 | exact h.r5
  · intro i hi j hj hp
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hp ⊢
    all_goals first | rfl | exact absurd hp h.s1_2 | exact absurd hp.symm h.s1_2 | exact absurd hp h.s1_3 | exact absurd hp.symm h.s1_3 | exact absurd hp h.s1_4 | exact absurd hp.symm h.s1_4 | exact absurd hp h.s1_5 | exact absurd hp.symm h.s1_5 | exact absurd hp h.s2_3 | exact absurd hp.symm h.s2_3 | exact absurd hp h.s2_4 | exact absurd hp.symm h.s2_4 | exact absurd hp h.s2_5 | exact absurd hp.symm h.s2_5 | exact absurd hp h.s3_4 | exact absurd hp.symm h.s3_4 | exact absurd hp h.s3_5 | exact absurd hp.symm h.s3_5 | exact absurd hp h.s4_5 | exact absurd hp.symm h.s4_5
  · intro i hi hz
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    have hzz := h.z _ hz
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hzz
    all_goals first | exact hzz.1 rfl | exact hzz.2.1 rfl | exact hzz.2.2.1 rfl | exact hzz.2.2.2.1 rfl | exact hzz.2.2.2.2 rfl

theorem KP_of_wok {q : ℕ} {Z : Finset ℕ} {X Y : ℕ} {ps : List ℕ}
    (h : WOK Shp.K.word Shp.K.sd q Z X Y ps) :
    KPl q Z X Y (ps.getD 1 0) (ps.getD 2 0) (ps.getD 3 0) (ps.getD 4 0) (ps.getD 5 0) := by
  have r0 := h.root
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.lt2 1 (by decide) rfl
  · exact h.mid 2 (by decide) rfl (by decide)
  · exact h.mid 3 (by decide) rfl (by decide)
  · exact h.lt2 4 (by decide) rfl
  · exact h.lt2 5 (by decide) rfl
  · exact fun e => absurd (h.inj 1 (by decide) 4 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 1 (by decide) 5 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 2 (by decide) 3 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 4 (by decide) 5 (by decide) rfl e) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 1 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 2 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 2 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 3 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro z hz
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
    · have := h.avoid 0 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 1 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 2 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 3 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 4 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz

/-- Explicit placement data for `Kt` (vertex `i` at `x{i}`). -/
structure KtPl (q : ℕ) (Z : Finset ℕ) (X Y x1 x2 x3 x4 x5 x6 : ℕ) : Prop where
  r1 : x1 < Y
  r2 : x2 < Y
  r3 : q + 1 ≤ x3 ∧ x3 < q + X
  r4 : q + 1 ≤ x4 ∧ x4 < q + X
  r5 : x5 < Y
  r6 : x6 < Y
  i1_2 : x1 ≠ x2
  i1_5 : x1 ≠ x5
  i1_6 : x1 ≠ x6
  i2_5 : x2 ≠ x5
  i2_6 : x2 ≠ x6
  i3_4 : x3 ≠ x4
  i5_6 : x5 ≠ x6
  s1_2 : x1 ≠ x2
  s1_3 : x1 ≠ x3 + x2
  s1_4 : x1 ≠ x4 + x2
  s1_5 : x1 ≠ x5 + x3
  s1_6 : x1 ≠ x6 + x4
  s2_3 : x2 ≠ x3 + x2
  s2_4 : x2 ≠ x4 + x2
  s2_5 : x2 ≠ x5 + x3
  s2_6 : x2 ≠ x6 + x4
  s3_4 : x3 + x2 ≠ x4 + x2
  s3_5 : x3 + x2 ≠ x5 + x3
  s3_6 : x3 + x2 ≠ x6 + x4
  s4_5 : x4 + x2 ≠ x5 + x3
  s4_6 : x4 + x2 ≠ x6 + x4
  s5_6 : x5 + x3 ≠ x6 + x4
  z : ∀ z ∈ Z, z ≠ x1 ∧ z ≠ x2 ∧ z ≠ x3 + x2 ∧ z ≠ x4 + x2 ∧ z ≠ x5 + x3 ∧ z ≠ x6 + x4

theorem wok_of_Kt {q : ℕ} {Z : Finset ℕ} {X Y x1 x2 x3 x4 x5 x6 : ℕ}
    (h : KtPl q Z X Y x1 x2 x3 x4 x5 x6) : WOK Shp.Kt.word Shp.Kt.sd q Z X Y [0, x1, x2, x3, x4, x5, x6] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hs hp
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs hp ⊢
    all_goals first | rfl | exact absurd hs (by decide) | exact absurd hp h.i1_2 | exact absurd hp.symm h.i1_2 | exact absurd hp h.i1_5 | exact absurd hp.symm h.i1_5 | exact absurd hp h.i1_6 | exact absurd hp.symm h.i1_6 | exact absurd hp h.i2_5 | exact absurd hp.symm h.i2_5 | exact absurd hp h.i2_6 | exact absurd hp.symm h.i2_6 | exact absurd hp h.i3_4 | exact absurd hp.symm h.i3_4 | exact absurd hp h.i5_6 | exact absurd hp.symm h.i5_6 | exact absurd hp (by have := h.r3; omega) | exact absurd hp (by have := h.r4; omega)
  · intro i hi hs h0
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs h0 ⊢
    all_goals first | exact absurd rfl h0 | exact absurd hs (by decide) | exact h.r3 | exact h.r4
  · intro i hi hs
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs ⊢
    all_goals first | exact absurd hs (by decide) | exact h.r1 | exact h.r2 | exact h.r5 | exact h.r6
  · intro i hi j hj hp
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hp ⊢
    all_goals first | rfl | exact absurd hp h.s1_2 | exact absurd hp.symm h.s1_2 | exact absurd hp h.s1_3 | exact absurd hp.symm h.s1_3 | exact absurd hp h.s1_4 | exact absurd hp.symm h.s1_4 | exact absurd hp h.s1_5 | exact absurd hp.symm h.s1_5 | exact absurd hp h.s1_6 | exact absurd hp.symm h.s1_6 | exact absurd hp h.s2_3 | exact absurd hp.symm h.s2_3 | exact absurd hp h.s2_4 | exact absurd hp.symm h.s2_4 | exact absurd hp h.s2_5 | exact absurd hp.symm h.s2_5 | exact absurd hp h.s2_6 | exact absurd hp.symm h.s2_6 | exact absurd hp h.s3_4 | exact absurd hp.symm h.s3_4 | exact absurd hp h.s3_5 | exact absurd hp.symm h.s3_5 | exact absurd hp h.s3_6 | exact absurd hp.symm h.s3_6 | exact absurd hp h.s4_5 | exact absurd hp.symm h.s4_5 | exact absurd hp h.s4_6 | exact absurd hp.symm h.s4_6 | exact absurd hp h.s5_6 | exact absurd hp.symm h.s5_6
  · intro i hi hz
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    have hzz := h.z _ hz
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hzz
    all_goals first | exact hzz.1 rfl | exact hzz.2.1 rfl | exact hzz.2.2.1 rfl | exact hzz.2.2.2.1 rfl | exact hzz.2.2.2.2.1 rfl | exact hzz.2.2.2.2.2 rfl

theorem KtP_of_wok {q : ℕ} {Z : Finset ℕ} {X Y : ℕ} {ps : List ℕ}
    (h : WOK Shp.Kt.word Shp.Kt.sd q Z X Y ps) :
    KtPl q Z X Y (ps.getD 1 0) (ps.getD 2 0) (ps.getD 3 0) (ps.getD 4 0) (ps.getD 5 0) (ps.getD 6 0) := by
  have r0 := h.root
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.lt2 1 (by decide) rfl
  · exact h.lt2 2 (by decide) rfl
  · exact h.mid 3 (by decide) rfl (by decide)
  · exact h.mid 4 (by decide) rfl (by decide)
  · exact h.lt2 5 (by decide) rfl
  · exact h.lt2 6 (by decide) rfl
  · exact fun e => absurd (h.inj 1 (by decide) 2 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 1 (by decide) 5 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 1 (by decide) 6 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 2 (by decide) 5 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 2 (by decide) 6 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 3 (by decide) 4 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 5 (by decide) 6 (by decide) rfl e) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 1 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 2 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 2 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 3 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 3 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 4 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro z hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
    · have := h.avoid 0 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 1 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 2 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 3 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 4 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 5 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz

/-- Explicit placement data for `KT` (vertex `i` at `x{i}`). -/
structure KTPl (q : ℕ) (Z : Finset ℕ) (X Y x1 x2 x3 x4 x5 x6 : ℕ) : Prop where
  r1 : x1 < Y
  r2 : q + 1 ≤ x2 ∧ x2 < q + X
  r3 : q + 1 ≤ x3 ∧ x3 < q + X
  r4 : q + 1 ≤ x4 ∧ x4 < q + X
  r5 : x5 < Y
  r6 : x6 < Y
  i1_5 : x1 ≠ x5
  i1_6 : x1 ≠ x6
  i2_3 : x2 ≠ x3
  i2_4 : x2 ≠ x4
  i3_4 : x3 ≠ x4
  i5_6 : x5 ≠ x6
  s1_2 : x1 ≠ x2 + x1
  s1_3 : x1 ≠ x3 + x1
  s1_4 : x1 ≠ x4 + x1
  s1_5 : x1 ≠ x5 + x3
  s1_6 : x1 ≠ x6 + x4
  s2_3 : x2 + x1 ≠ x3 + x1
  s2_4 : x2 + x1 ≠ x4 + x1
  s2_5 : x2 + x1 ≠ x5 + x3
  s2_6 : x2 + x1 ≠ x6 + x4
  s3_4 : x3 + x1 ≠ x4 + x1
  s3_5 : x3 + x1 ≠ x5 + x3
  s3_6 : x3 + x1 ≠ x6 + x4
  s4_5 : x4 + x1 ≠ x5 + x3
  s4_6 : x4 + x1 ≠ x6 + x4
  s5_6 : x5 + x3 ≠ x6 + x4
  z : ∀ z ∈ Z, z ≠ x1 ∧ z ≠ x2 + x1 ∧ z ≠ x3 + x1 ∧ z ≠ x4 + x1 ∧ z ≠ x5 + x3 ∧ z ≠ x6 + x4

theorem wok_of_KT {q : ℕ} {Z : Finset ℕ} {X Y x1 x2 x3 x4 x5 x6 : ℕ}
    (h : KTPl q Z X Y x1 x2 x3 x4 x5 x6) : WOK Shp.KT.word Shp.KT.sd q Z X Y [0, x1, x2, x3, x4, x5, x6] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hs hp
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs hp ⊢
    all_goals first | rfl | exact absurd hs (by decide) | exact absurd hp h.i1_5 | exact absurd hp.symm h.i1_5 | exact absurd hp h.i1_6 | exact absurd hp.symm h.i1_6 | exact absurd hp h.i2_3 | exact absurd hp.symm h.i2_3 | exact absurd hp h.i2_4 | exact absurd hp.symm h.i2_4 | exact absurd hp h.i3_4 | exact absurd hp.symm h.i3_4 | exact absurd hp h.i5_6 | exact absurd hp.symm h.i5_6 | exact absurd hp (by have := h.r2; omega) | exact absurd hp (by have := h.r3; omega) | exact absurd hp (by have := h.r4; omega)
  · intro i hi hs h0
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs h0 ⊢
    all_goals first | exact absurd rfl h0 | exact absurd hs (by decide) | exact h.r2 | exact h.r3 | exact h.r4
  · intro i hi hs
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs ⊢
    all_goals first | exact absurd hs (by decide) | exact h.r1 | exact h.r5 | exact h.r6
  · intro i hi j hj hp
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hp ⊢
    all_goals first | rfl | exact absurd hp h.s1_2 | exact absurd hp.symm h.s1_2 | exact absurd hp h.s1_3 | exact absurd hp.symm h.s1_3 | exact absurd hp h.s1_4 | exact absurd hp.symm h.s1_4 | exact absurd hp h.s1_5 | exact absurd hp.symm h.s1_5 | exact absurd hp h.s1_6 | exact absurd hp.symm h.s1_6 | exact absurd hp h.s2_3 | exact absurd hp.symm h.s2_3 | exact absurd hp h.s2_4 | exact absurd hp.symm h.s2_4 | exact absurd hp h.s2_5 | exact absurd hp.symm h.s2_5 | exact absurd hp h.s2_6 | exact absurd hp.symm h.s2_6 | exact absurd hp h.s3_4 | exact absurd hp.symm h.s3_4 | exact absurd hp h.s3_5 | exact absurd hp.symm h.s3_5 | exact absurd hp h.s3_6 | exact absurd hp.symm h.s3_6 | exact absurd hp h.s4_5 | exact absurd hp.symm h.s4_5 | exact absurd hp h.s4_6 | exact absurd hp.symm h.s4_6 | exact absurd hp h.s5_6 | exact absurd hp.symm h.s5_6
  · intro i hi hz
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    have hzz := h.z _ hz
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hzz
    all_goals first | exact hzz.1 rfl | exact hzz.2.1 rfl | exact hzz.2.2.1 rfl | exact hzz.2.2.2.1 rfl | exact hzz.2.2.2.2.1 rfl | exact hzz.2.2.2.2.2 rfl

theorem KTP_of_wok {q : ℕ} {Z : Finset ℕ} {X Y : ℕ} {ps : List ℕ}
    (h : WOK Shp.KT.word Shp.KT.sd q Z X Y ps) :
    KTPl q Z X Y (ps.getD 1 0) (ps.getD 2 0) (ps.getD 3 0) (ps.getD 4 0) (ps.getD 5 0) (ps.getD 6 0) := by
  have r0 := h.root
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.lt2 1 (by decide) rfl
  · exact h.mid 2 (by decide) rfl (by decide)
  · exact h.mid 3 (by decide) rfl (by decide)
  · exact h.mid 4 (by decide) rfl (by decide)
  · exact h.lt2 5 (by decide) rfl
  · exact h.lt2 6 (by decide) rfl
  · exact fun e => absurd (h.inj 1 (by decide) 5 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 1 (by decide) 6 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 2 (by decide) 3 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 2 (by decide) 4 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 3 (by decide) 4 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 5 (by decide) 6 (by decide) rfl e) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 1 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 2 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 2 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 3 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 3 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 4 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro z hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
    · have := h.avoid 0 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 1 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 2 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 3 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 4 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 5 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz

/-- Explicit placement data for `Ke` (vertex `i` at `x{i}`). -/
structure KePl (q : ℕ) (Z : Finset ℕ) (X Y x1 x2 x3 x4 x5 x6 : ℕ) : Prop where
  r1 : x1 < Y
  r2 : q + 1 ≤ x2 ∧ x2 < q + X
  r3 : q + 1 ≤ x3 ∧ x3 < q + X
  r4 : x4 < Y
  r5 : x5 < Y
  r6 : x6 < Y
  i1_4 : x1 ≠ x4
  i1_5 : x1 ≠ x5
  i1_6 : x1 ≠ x6
  i2_3 : x2 ≠ x3
  i4_5 : x4 ≠ x5
  i4_6 : x4 ≠ x6
  i5_6 : x5 ≠ x6
  s1_2 : x1 ≠ x2 + x1
  s1_3 : x1 ≠ x3 + x1
  s1_4 : x1 ≠ x4 + x2
  s1_5 : x1 ≠ x5 + x3
  s1_6 : x1 ≠ x6 + x3
  s2_3 : x2 + x1 ≠ x3 + x1
  s2_4 : x2 + x1 ≠ x4 + x2
  s2_5 : x2 + x1 ≠ x5 + x3
  s2_6 : x2 + x1 ≠ x6 + x3
  s3_4 : x3 + x1 ≠ x4 + x2
  s3_5 : x3 + x1 ≠ x5 + x3
  s3_6 : x3 + x1 ≠ x6 + x3
  s4_5 : x4 + x2 ≠ x5 + x3
  s4_6 : x4 + x2 ≠ x6 + x3
  s5_6 : x5 + x3 ≠ x6 + x3
  z : ∀ z ∈ Z, z ≠ x1 ∧ z ≠ x2 + x1 ∧ z ≠ x3 + x1 ∧ z ≠ x4 + x2 ∧ z ≠ x5 + x3 ∧ z ≠ x6 + x3

theorem wok_of_Ke {q : ℕ} {Z : Finset ℕ} {X Y x1 x2 x3 x4 x5 x6 : ℕ}
    (h : KePl q Z X Y x1 x2 x3 x4 x5 x6) : WOK Shp.Ke.word Shp.Ke.sd q Z X Y [0, x1, x2, x3, x4, x5, x6] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hs hp
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs hp ⊢
    all_goals first | rfl | exact absurd hs (by decide) | exact absurd hp h.i1_4 | exact absurd hp.symm h.i1_4 | exact absurd hp h.i1_5 | exact absurd hp.symm h.i1_5 | exact absurd hp h.i1_6 | exact absurd hp.symm h.i1_6 | exact absurd hp h.i2_3 | exact absurd hp.symm h.i2_3 | exact absurd hp h.i4_5 | exact absurd hp.symm h.i4_5 | exact absurd hp h.i4_6 | exact absurd hp.symm h.i4_6 | exact absurd hp h.i5_6 | exact absurd hp.symm h.i5_6 | exact absurd hp (by have := h.r2; omega) | exact absurd hp (by have := h.r3; omega)
  · intro i hi hs h0
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs h0 ⊢
    all_goals first | exact absurd rfl h0 | exact absurd hs (by decide) | exact h.r2 | exact h.r3
  · intro i hi hs
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs ⊢
    all_goals first | exact absurd hs (by decide) | exact h.r1 | exact h.r4 | exact h.r5 | exact h.r6
  · intro i hi j hj hp
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hp ⊢
    all_goals first | rfl | exact absurd hp h.s1_2 | exact absurd hp.symm h.s1_2 | exact absurd hp h.s1_3 | exact absurd hp.symm h.s1_3 | exact absurd hp h.s1_4 | exact absurd hp.symm h.s1_4 | exact absurd hp h.s1_5 | exact absurd hp.symm h.s1_5 | exact absurd hp h.s1_6 | exact absurd hp.symm h.s1_6 | exact absurd hp h.s2_3 | exact absurd hp.symm h.s2_3 | exact absurd hp h.s2_4 | exact absurd hp.symm h.s2_4 | exact absurd hp h.s2_5 | exact absurd hp.symm h.s2_5 | exact absurd hp h.s2_6 | exact absurd hp.symm h.s2_6 | exact absurd hp h.s3_4 | exact absurd hp.symm h.s3_4 | exact absurd hp h.s3_5 | exact absurd hp.symm h.s3_5 | exact absurd hp h.s3_6 | exact absurd hp.symm h.s3_6 | exact absurd hp h.s4_5 | exact absurd hp.symm h.s4_5 | exact absurd hp h.s4_6 | exact absurd hp.symm h.s4_6 | exact absurd hp h.s5_6 | exact absurd hp.symm h.s5_6
  · intro i hi hz
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    have hzz := h.z _ hz
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hzz
    all_goals first | exact hzz.1 rfl | exact hzz.2.1 rfl | exact hzz.2.2.1 rfl | exact hzz.2.2.2.1 rfl | exact hzz.2.2.2.2.1 rfl | exact hzz.2.2.2.2.2 rfl

theorem KeP_of_wok {q : ℕ} {Z : Finset ℕ} {X Y : ℕ} {ps : List ℕ}
    (h : WOK Shp.Ke.word Shp.Ke.sd q Z X Y ps) :
    KePl q Z X Y (ps.getD 1 0) (ps.getD 2 0) (ps.getD 3 0) (ps.getD 4 0) (ps.getD 5 0) (ps.getD 6 0) := by
  have r0 := h.root
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.lt2 1 (by decide) rfl
  · exact h.mid 2 (by decide) rfl (by decide)
  · exact h.mid 3 (by decide) rfl (by decide)
  · exact h.lt2 4 (by decide) rfl
  · exact h.lt2 5 (by decide) rfl
  · exact h.lt2 6 (by decide) rfl
  · exact fun e => absurd (h.inj 1 (by decide) 4 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 1 (by decide) 5 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 1 (by decide) 6 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 2 (by decide) 3 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 4 (by decide) 5 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 4 (by decide) 6 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 5 (by decide) 6 (by decide) rfl e) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 1 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 2 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 2 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 3 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 3 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 4 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro z hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
    · have := h.avoid 0 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 1 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 2 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 3 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 4 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 5 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz

/-- Explicit placement data for `B` (vertex `i` at `x{i}`). -/
structure BPl (q : ℕ) (Z : Finset ℕ) (X Y x1 x2 x3 x4 x5 x6 : ℕ) : Prop where
  r1 : x1 < Y
  r2 : x2 < Y
  r3 : q + 1 ≤ x3 ∧ x3 < q + X
  r4 : q + 1 ≤ x4 ∧ x4 < q + X
  r5 : q + 1 ≤ x5 ∧ x5 < q + X
  r6 : x6 < Y
  i1_2 : x1 ≠ x2
  i1_6 : x1 ≠ x6
  i2_6 : x2 ≠ x6
  i3_4 : x3 ≠ x4
  i3_5 : x3 ≠ x5
  i4_5 : x4 ≠ x5
  s1_2 : x1 ≠ x2
  s1_3 : x1 ≠ x3 + x1
  s1_4 : x1 ≠ x4 + x1
  s1_5 : x1 ≠ x5 + x2
  s1_6 : x1 ≠ x6 + x5
  s2_3 : x2 ≠ x3 + x1
  s2_4 : x2 ≠ x4 + x1
  s2_5 : x2 ≠ x5 + x2
  s2_6 : x2 ≠ x6 + x5
  s3_4 : x3 + x1 ≠ x4 + x1
  s3_5 : x3 + x1 ≠ x5 + x2
  s3_6 : x3 + x1 ≠ x6 + x5
  s4_5 : x4 + x1 ≠ x5 + x2
  s4_6 : x4 + x1 ≠ x6 + x5
  s5_6 : x5 + x2 ≠ x6 + x5
  z : ∀ z ∈ Z, z ≠ x1 ∧ z ≠ x2 ∧ z ≠ x3 + x1 ∧ z ≠ x4 + x1 ∧ z ≠ x5 + x2 ∧ z ≠ x6 + x5

theorem wok_of_B {q : ℕ} {Z : Finset ℕ} {X Y x1 x2 x3 x4 x5 x6 : ℕ}
    (h : BPl q Z X Y x1 x2 x3 x4 x5 x6) : WOK Shp.B.word Shp.B.sd q Z X Y [0, x1, x2, x3, x4, x5, x6] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hs hp
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs hp ⊢
    all_goals first | rfl | exact absurd hs (by decide) | exact absurd hp h.i1_2 | exact absurd hp.symm h.i1_2 | exact absurd hp h.i1_6 | exact absurd hp.symm h.i1_6 | exact absurd hp h.i2_6 | exact absurd hp.symm h.i2_6 | exact absurd hp h.i3_4 | exact absurd hp.symm h.i3_4 | exact absurd hp h.i3_5 | exact absurd hp.symm h.i3_5 | exact absurd hp h.i4_5 | exact absurd hp.symm h.i4_5 | exact absurd hp (by have := h.r3; omega) | exact absurd hp (by have := h.r4; omega) | exact absurd hp (by have := h.r5; omega)
  · intro i hi hs h0
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs h0 ⊢
    all_goals first | exact absurd rfl h0 | exact absurd hs (by decide) | exact h.r3 | exact h.r4 | exact h.r5
  · intro i hi hs
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs ⊢
    all_goals first | exact absurd hs (by decide) | exact h.r1 | exact h.r2 | exact h.r6
  · intro i hi j hj hp
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hp ⊢
    all_goals first | rfl | exact absurd hp h.s1_2 | exact absurd hp.symm h.s1_2 | exact absurd hp h.s1_3 | exact absurd hp.symm h.s1_3 | exact absurd hp h.s1_4 | exact absurd hp.symm h.s1_4 | exact absurd hp h.s1_5 | exact absurd hp.symm h.s1_5 | exact absurd hp h.s1_6 | exact absurd hp.symm h.s1_6 | exact absurd hp h.s2_3 | exact absurd hp.symm h.s2_3 | exact absurd hp h.s2_4 | exact absurd hp.symm h.s2_4 | exact absurd hp h.s2_5 | exact absurd hp.symm h.s2_5 | exact absurd hp h.s2_6 | exact absurd hp.symm h.s2_6 | exact absurd hp h.s3_4 | exact absurd hp.symm h.s3_4 | exact absurd hp h.s3_5 | exact absurd hp.symm h.s3_5 | exact absurd hp h.s3_6 | exact absurd hp.symm h.s3_6 | exact absurd hp h.s4_5 | exact absurd hp.symm h.s4_5 | exact absurd hp h.s4_6 | exact absurd hp.symm h.s4_6 | exact absurd hp h.s5_6 | exact absurd hp.symm h.s5_6
  · intro i hi hz
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    have hzz := h.z _ hz
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hzz
    all_goals first | exact hzz.1 rfl | exact hzz.2.1 rfl | exact hzz.2.2.1 rfl | exact hzz.2.2.2.1 rfl | exact hzz.2.2.2.2.1 rfl | exact hzz.2.2.2.2.2 rfl

theorem BP_of_wok {q : ℕ} {Z : Finset ℕ} {X Y : ℕ} {ps : List ℕ}
    (h : WOK Shp.B.word Shp.B.sd q Z X Y ps) :
    BPl q Z X Y (ps.getD 1 0) (ps.getD 2 0) (ps.getD 3 0) (ps.getD 4 0) (ps.getD 5 0) (ps.getD 6 0) := by
  have r0 := h.root
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.lt2 1 (by decide) rfl
  · exact h.lt2 2 (by decide) rfl
  · exact h.mid 3 (by decide) rfl (by decide)
  · exact h.mid 4 (by decide) rfl (by decide)
  · exact h.mid 5 (by decide) rfl (by decide)
  · exact h.lt2 6 (by decide) rfl
  · exact fun e => absurd (h.inj 1 (by decide) 2 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 1 (by decide) 6 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 2 (by decide) 6 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 3 (by decide) 4 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 3 (by decide) 5 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 4 (by decide) 5 (by decide) rfl e) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 1 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 2 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 2 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 3 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 3 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 4 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro z hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
    · have := h.avoid 0 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 1 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 2 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 3 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 4 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 5 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz

/-- Explicit placement data for `D` (vertex `i` at `x{i}`). -/
structure DPl (q : ℕ) (Z : Finset ℕ) (X Y x1 x2 x3 x4 x5 x6 : ℕ) : Prop where
  r1 : x1 < Y
  r2 : q + 1 ≤ x2 ∧ x2 < q + X
  r3 : x3 < Y
  r4 : x4 < Y
  r5 : q + 1 ≤ x5 ∧ x5 < q + X
  r6 : q + 1 ≤ x6 ∧ x6 < q + X
  i1_3 : x1 ≠ x3
  i1_4 : x1 ≠ x4
  i2_5 : x2 ≠ x5
  i2_6 : x2 ≠ x6
  i3_4 : x3 ≠ x4
  i5_6 : x5 ≠ x6
  s1_2 : x1 ≠ x2 + x1
  s1_3 : x1 ≠ x3 + x2
  s1_4 : x1 ≠ x4 + x2
  s1_5 : x1 ≠ x5 + x3
  s1_6 : x1 ≠ x6 + x4
  s2_3 : x2 + x1 ≠ x3 + x2
  s2_4 : x2 + x1 ≠ x4 + x2
  s2_5 : x2 + x1 ≠ x5 + x3
  s2_6 : x2 + x1 ≠ x6 + x4
  s3_4 : x3 + x2 ≠ x4 + x2
  s3_5 : x3 + x2 ≠ x5 + x3
  s3_6 : x3 + x2 ≠ x6 + x4
  s4_5 : x4 + x2 ≠ x5 + x3
  s4_6 : x4 + x2 ≠ x6 + x4
  s5_6 : x5 + x3 ≠ x6 + x4
  z : ∀ z ∈ Z, z ≠ x1 ∧ z ≠ x2 + x1 ∧ z ≠ x3 + x2 ∧ z ≠ x4 + x2 ∧ z ≠ x5 + x3 ∧ z ≠ x6 + x4

theorem wok_of_D {q : ℕ} {Z : Finset ℕ} {X Y x1 x2 x3 x4 x5 x6 : ℕ}
    (h : DPl q Z X Y x1 x2 x3 x4 x5 x6) : WOK Shp.D.word Shp.D.sd q Z X Y [0, x1, x2, x3, x4, x5, x6] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hs hp
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs hp ⊢
    all_goals first | rfl | exact absurd hs (by decide) | exact absurd hp h.i1_3 | exact absurd hp.symm h.i1_3 | exact absurd hp h.i1_4 | exact absurd hp.symm h.i1_4 | exact absurd hp h.i2_5 | exact absurd hp.symm h.i2_5 | exact absurd hp h.i2_6 | exact absurd hp.symm h.i2_6 | exact absurd hp h.i3_4 | exact absurd hp.symm h.i3_4 | exact absurd hp h.i5_6 | exact absurd hp.symm h.i5_6 | exact absurd hp (by have := h.r2; omega) | exact absurd hp (by have := h.r5; omega) | exact absurd hp (by have := h.r6; omega)
  · intro i hi hs h0
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs h0 ⊢
    all_goals first | exact absurd rfl h0 | exact absurd hs (by decide) | exact h.r2 | exact h.r5 | exact h.r6
  · intro i hi hs
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hs ⊢
    all_goals first | exact absurd hs (by decide) | exact h.r1 | exact h.r3 | exact h.r4
  · intro i hi j hj hp
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hp ⊢
    all_goals first | rfl | exact absurd hp h.s1_2 | exact absurd hp.symm h.s1_2 | exact absurd hp h.s1_3 | exact absurd hp.symm h.s1_3 | exact absurd hp h.s1_4 | exact absurd hp.symm h.s1_4 | exact absurd hp h.s1_5 | exact absurd hp.symm h.s1_5 | exact absurd hp h.s1_6 | exact absurd hp.symm h.s1_6 | exact absurd hp h.s2_3 | exact absurd hp.symm h.s2_3 | exact absurd hp h.s2_4 | exact absurd hp.symm h.s2_4 | exact absurd hp h.s2_5 | exact absurd hp.symm h.s2_5 | exact absurd hp h.s2_6 | exact absurd hp.symm h.s2_6 | exact absurd hp h.s3_4 | exact absurd hp.symm h.s3_4 | exact absurd hp h.s3_5 | exact absurd hp.symm h.s3_5 | exact absurd hp h.s3_6 | exact absurd hp.symm h.s3_6 | exact absurd hp h.s4_5 | exact absurd hp.symm h.s4_5 | exact absurd hp h.s4_6 | exact absurd hp.symm h.s4_6 | exact absurd hp h.s5_6 | exact absurd hp.symm h.s5_6
  · intro i hi hz
    simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hi
    have hzz := h.z _ hz
    interval_cases i <;> simp only [Shp.word, Shp.sd, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, List.length_cons, List.length_nil] at hzz
    all_goals first | exact hzz.1 rfl | exact hzz.2.1 rfl | exact hzz.2.2.1 rfl | exact hzz.2.2.2.1 rfl | exact hzz.2.2.2.2.1 rfl | exact hzz.2.2.2.2.2 rfl

theorem DP_of_wok {q : ℕ} {Z : Finset ℕ} {X Y : ℕ} {ps : List ℕ}
    (h : WOK Shp.D.word Shp.D.sd q Z X Y ps) :
    DPl q Z X Y (ps.getD 1 0) (ps.getD 2 0) (ps.getD 3 0) (ps.getD 4 0) (ps.getD 5 0) (ps.getD 6 0) := by
  have r0 := h.root
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.lt2 1 (by decide) rfl
  · exact h.mid 2 (by decide) rfl (by decide)
  · exact h.lt2 3 (by decide) rfl
  · exact h.lt2 4 (by decide) rfl
  · exact h.mid 5 (by decide) rfl (by decide)
  · exact h.mid 6 (by decide) rfl (by decide)
  · exact fun e => absurd (h.inj 1 (by decide) 3 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 1 (by decide) 4 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 2 (by decide) 5 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 2 (by decide) 6 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 3 (by decide) 4 (by decide) rfl e) (by decide)
  · exact fun e => absurd (h.inj 5 (by decide) 6 (by decide) rfl e) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 1 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 2 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 0 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 2 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 1 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 3 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 2 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 3 (by decide) 4 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 3 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro e; exact absurd (h.sums 4 (by decide) 5 (by decide) (by simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero]; omega)) (by decide)
  · intro z hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
    · have := h.avoid 0 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 1 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 2 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 3 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 4 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz
    · have := h.avoid 5 (by decide); simp only [Shp.word, List.getD_cons_succ, List.getD_cons_zero, r0, Nat.add_zero] at this; exact this hz


/-! ## A verified checker for closed placements -/

/-- Boolean version of `WOK` with the guards given as a list. -/
def wokChk (w : List ℕ) (sd : List Bool) (q : ℕ) (Z : List ℕ) (X Y : ℕ) (ps : List ℕ) : Bool :=
  (ps.getD 0 0 == 0) &&
  ((List.range (w.length + 1)).all fun i => (List.range (w.length + 1)).all fun j =>
    (i == j) || (sd.getD i false != sd.getD j false) || (ps.getD i 0 != ps.getD j 0)) &&
  ((List.range (w.length + 1)).all fun i =>
    if sd.getD i false then decide (ps.getD i 0 < Y)
    else (i == 0) || (decide (q + 1 ≤ ps.getD i 0) && decide (ps.getD i 0 < q + X))) &&
  ((List.range w.length).all fun i => (List.range w.length).all fun j =>
    (i == j) || (ps.getD (i + 1) 0 + ps.getD (w.getD i 0) 0 !=
      ps.getD (j + 1) 0 + ps.getD (w.getD j 0) 0)) &&
  ((List.range w.length).all fun i => !(Z.contains (ps.getD (i + 1) 0 + ps.getD (w.getD i 0) 0)))

theorem wok_of_chk {w : List ℕ} {sd : List Bool} {q : ℕ} {Zl : List ℕ} {X Y : ℕ} {ps : List ℕ}
    (h : wokChk w sd q Zl X Y ps = true) (Z : Finset ℕ) (hZ : ∀ z ∈ Z, z ∈ Zl) :
    WOK w sd q Z X Y ps := by
  simp only [wokChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, fun i hi j hj hs hp => ?_, fun i hi hs h0 => ?_, fun i hi hs => ?_,
    fun i hi j hj hp => ?_, fun i hi hz => ?_⟩
  · rcases h2 i (by omega) j (by omega) with (e | e) | e
    · exact e
    · exact absurd hs e
    · exact absurd hp e
  · have := h3 i (by omega); rw [hs] at this; simp at this
    rcases this with e | e
    · exact absurd e h0
    · exact e
  · have := h3 i (by omega); rw [hs] at this; simpa using this
  · rcases h4 i hi j hj with e | e
    · exact e
    · exact absurd hp e
  · exact h5 i hi (hZ _ hz)

/-! ## Guard windows, shifted guard sets, the second-side shift -/

/-- Guards in the window `[a, b]`. -/
def win (Z : Finset ℕ) (a b : ℕ) : Finset ℕ := Z.filter fun z => a ≤ z ∧ z ≤ b

theorem win_le_len (Z : Finset ℕ) (a b : ℕ) : #(win Z a b) ≤ b + 1 - a := by
  calc #(win Z a b) ≤ #(Icc a b) := card_le_card fun z hz => by
          simp only [win, mem_filter] at hz; simp only [mem_Icc]; omega
    _ = b + 1 - a := Nat.card_Icc a b

theorem win_full (Z : Finset ℕ) (a b : ℕ) (h : ∀ x, a ≤ x → x ≤ b → x ∈ Z) :
    b + 1 - a ≤ #(win Z a b) := by
  rw [← Nat.card_Icc]
  exact card_le_card fun x hx => by
    simp only [mem_Icc] at hx; simp only [win, mem_filter]; exact ⟨h x hx.1 hx.2, hx⟩

theorem win_le_card (Z : Finset ℕ) (a b : ℕ) : #(win Z a b) ≤ #Z := card_filter_le _ _

theorem win_disj (Z : Finset ℕ) (a b c d : ℕ) (h : b < c) : #(win Z a b) + #(win Z c d) ≤ #Z := by
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  · refine disjoint_left.2 fun z hz hz' => ?_
    simp only [win, mem_filter] at hz hz'; omega

theorem win_split (Z : Finset ℕ) (a b c : ℕ) :
    #(win Z a c) ≤ #(win Z a b) + #(win Z (b + 1) c) := by
  refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
  simp only [win, mem_filter, mem_union] at hz ⊢
  rcases Nat.lt_or_ge b z with h | h
  · exact Or.inr ⟨hz.1, by omega, hz.2.2⟩
  · exact Or.inl ⟨hz.1, hz.2.1, h⟩

theorem win_mono (Z : Finset ℕ) {a b a' b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') :
    #(win Z a b) ≤ #(win Z a' b') :=
  card_le_card fun z hz => by
    simp only [win, mem_filter] at hz ⊢; exact ⟨hz.1, by omega, by omega⟩

theorem win_insert (Z : Finset ℕ) (e a b : ℕ) : #(win (insert e Z) a b) ≤ #(win Z a b) + 1 := by
  refine (card_le_card fun z hz => ?_).trans (card_insert_le e _)
  simp only [win, mem_filter, mem_insert] at hz ⊢
  rcases hz.1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hz.2⟩

/-- A leaf list `{x ∈ [1, L] : s + x ∉ B}` misses at most the guards of `B` in `[s+1, s+L]`. -/
theorem leaf_cnt (L s : ℕ) (B : Finset ℕ) :
    L ≤ #((Icc 1 L).filter fun x => s + x ∉ B) + #(win B (s + 1) (s + L)) := by
  have hsub : Icc 1 L ⊆ ((Icc 1 L).filter fun x => s + x ∉ B) ∪
      (win B (s + 1) (s + L)).image (· - s) := by
    intro x hx
    by_cases h : s + x ∈ B
    · refine mem_union_right _ (mem_image.2 ⟨s + x, ?_, by omega⟩)
      simp only [mem_Icc] at hx; simp only [win, mem_filter]; exact ⟨h, by omega, by omega⟩
    · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
  have := card_le_card hsub
  rw [Nat.card_Icc] at this
  have h2 := card_union_le ((Icc 1 L).filter fun x => s + x ∉ B)
    ((win B (s + 1) (s + L)).image (· - s))
  have h3 : #((win B (s + 1) (s + L)).image (· - s)) ≤ #(win B (s + 1) (s + L)) := card_image_le
  omega

/-- The largest value of `[a, b]` outside `Z`. -/
theorem exists_maxfree (Z : Finset ℕ) (a b : ℕ) (h : #(win Z a b) < b + 1 - a) :
    ∃ d, a ≤ d ∧ d ≤ b ∧ d ∉ Z ∧ ∀ x, d < x → x ≤ b → x ∈ Z := by
  have hex : ∃ x, x ≤ b ∧ (a ≤ x ∧ x ∉ Z) := by
    by_contra hno
    push_neg at hno
    have := win_full Z a b fun x h1 h2 => by_contra fun hx => absurd (hno x h2 h1) (by simpa using hx)
    omega
  obtain ⟨x0, hx0b, hx0⟩ := hex
  refine ⟨Nat.findGreatest (fun x => a ≤ x ∧ x ∉ Z) b, ?_⟩
  have hs := Nat.findGreatest_spec (P := fun x => a ≤ x ∧ x ∉ Z) hx0b hx0
  refine ⟨hs.1, Nat.findGreatest_le b, hs.2, fun x hx hxb => ?_⟩
  by_contra hxZ
  exact Nat.findGreatest_is_greatest hx hxb ⟨by omega, hxZ⟩

/-- Guards translated down by `s` (those below `s` are dropped). -/
def dn (Z : Finset ℕ) (s : ℕ) : Finset ℕ := (Z.filter (s ≤ ·)).image (· - s)

theorem mem_dn {Z : Finset ℕ} {s x : ℕ} : x ∈ dn Z s ↔ x + s ∈ Z := by
  simp only [dn, mem_image, mem_filter]
  constructor
  · rintro ⟨z, ⟨hz, hsz⟩, rfl⟩; rwa [Nat.sub_add_cancel hsz]
  · intro h; exact ⟨x + s, ⟨h, by omega⟩, by omega⟩

theorem card_dn (Z : Finset ℕ) (s : ℕ) : #(dn Z s) = #(Z.filter (s ≤ ·)) :=
  card_image_of_injOn fun a ha b hb e => by
    simp only [coe_filter, Set.mem_setOf_eq] at ha hb; omega

theorem card_dn_le (Z : Finset ℕ) (s : ℕ) : #(dn Z s) ≤ #Z := (card_dn Z s).le.trans (card_filter_le _ _)

theorem card_dn_one {Z : Finset ℕ} (h : 0 ∈ Z) : #(dn Z 1) + 1 = #Z := by
  rw [card_dn]
  have := card_filter_add_card_filter_not (s := Z) (1 ≤ ·)
  have h2 : Z.filter (fun z => ¬ 1 ≤ z) = {0} := by
    ext z; simp only [mem_filter, mem_singleton, not_le]
    constructor
    · rintro ⟨-, hz⟩; omega
    · rintro rfl; exact ⟨h, by omega⟩
  rw [h2, card_singleton] at this; omega

/-- The second side translated by `s` (vertices of side `true`). -/
def sh2 (n : ℕ) (sd : List Bool) (s : ℕ) (ps : List ℕ) : List ℕ :=
  (List.range n).map fun i => ps.getD i 0 + if sd.getD i false then s else 0

theorem sh2_getD {n : ℕ} {sd : List Bool} {s : ℕ} {ps : List ℕ} {i : ℕ} (hi : i < n) :
    (sh2 n sd s ps).getD i 0 = ps.getD i 0 + if sd.getD i false then s else 0 := by
  simp [sh2, List.getD_eq_getElem?_getD, hi]

/-- Translating the second side by `s` translates every edge sum by `s`. -/
theorem WOK.shift2 {w : List ℕ} {sd : List Bool} {q : ℕ} {Z' : Finset ℕ} {X Y : ℕ} {ps : List ℕ}
    (h : WOK w sd q Z' X Y ps) (hsd : SideOK w sd) (s : ℕ) {Z : Finset ℕ}
    (hZ : ∀ z ∈ Z, s ≤ z → z - s ∈ Z') : WOK w sd q Z X (Y + s) (sh2 (w.length + 1) sd s ps) := by
  have hg : ∀ i ≤ w.length, (sh2 (w.length + 1) sd s ps).getD i 0 =
      ps.getD i 0 + if sd.getD i false then s else 0 := fun i hi => sh2_getD (by omega)
  have hsum : ∀ i < w.length, (sh2 (w.length + 1) sd s ps).getD (i + 1) 0 +
      (sh2 (w.length + 1) sd s ps).getD (w.getD i 0) 0 =
      ps.getD (i + 1) 0 + ps.getD (w.getD i 0) 0 + s := by
    intro i hi
    obtain ⟨hle, hsi⟩ := hsd.2 i hi
    rw [hg _ (by omega), hg _ (by omega), hsi]
    cases sd.getD (w.getD i 0) false <;> simp <;> omega
  refine ⟨?_, fun i hi j hj hs hp => ?_, fun i hi hs h0 => ?_, fun i hi hs => ?_,
    fun i hi j hj hp => ?_, fun i hi hz => ?_⟩
  · rw [hg 0 (by omega), hsd.1, h.root]; simp
  · rw [hg i hi, hg j hj, hs] at hp
    exact h.inj i hi j hj hs (by omega)
  · rw [hg i hi, hs]; simpa using h.mid i hi hs h0
  · rw [hg i hi, hs, if_pos rfl]; have := h.lt2 i hi hs; omega
  · rw [hsum i hi, hsum j hj] at hp; exact h.sums i hi j hj (by omega)
  · rw [hsum i hi] at hz
    have := hZ _ hz (by omega)
    rw [show ps.getD (i + 1) 0 + ps.getD (w.getD i 0) 0 + s - s =
      ps.getD (i + 1) 0 + ps.getD (w.getD i 0) 0 by omega] at this
    exact h.avoid i hi this

/-- Reduction (R0): a guard at zero is absorbed by translating the second side by one. -/
theorem wok_R0 {w : List ℕ} {sd : List Bool} (hsd : SideOK w sd) {q a b : ℕ} {Z : Finset ℕ}
    (h0 : 0 ∈ Z) (h : ∃ ps, WOK w sd q (dn Z 1) (a + #(dn Z 1)) (b + #(dn Z 1)) ps) :
    ∃ ps, WOK w sd q Z (a + #Z) (b + #Z) ps := by
  obtain ⟨ps, hps⟩ := h
  have hc := card_dn_one h0
  refine ⟨_, (hps.shift2 hsd 1 (Z := Z) fun z hz h1 => mem_dn.2 (by rwa [Nat.sub_add_cancel h1])).mono
    (by omega) (by omega)⟩

/-! ## `K` with its centre parent at zero: the reduced problem `K0` -/

/-- `K` with `v` at zero, translated by `q` on the first side: centres `c, d`, leaves `l, r`. -/
structure K0OK (Z : Finset ℕ) (L c d l r : ℕ) : Prop where
  hc : 1 ≤ c ∧ c ≤ L
  hd : 1 ≤ d ∧ d ≤ L
  hl : 1 ≤ l ∧ l ≤ L
  hr : 1 ≤ r ∧ r ≤ L
  cd : c ≠ d
  lr : l ≠ r
  s1 : c + l ≠ d
  s2 : d + r ≠ c
  s3 : c + l ≠ d + r
  zc : c ∉ Z
  zd : d ∉ Z
  zl : c + l ∉ Z
  zr : d + r ∉ Z

theorem Icc_eq_of {Z : Finset ℕ} {a b : ℕ} (hsub : ∀ x, a ≤ x → x ≤ b → x ∈ Z)
    (hc : #Z ≤ b + 1 - a) : Z = Icc a b := by
  symm
  refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [Nat.card_Icc]; exact hc)
  simp only [mem_Icc] at hx; exact hsub x hx.1 hx.2

theorem leaf_cnt' (L s a b : ℕ) (B : Finset ℕ) (ha : a = s + 1) (hb : b = s + L) :
    L ≤ #((Icc 1 L).filter fun x => s + x ∉ B) + #(win B a b) := by
  subst ha hb; exact leaf_cnt L s B

theorem mem_of_win_pos {Z : Finset ℕ} {a : ℕ} (h : 1 ≤ #(win Z a a)) : a ∈ Z := by
  obtain ⟨z, hz⟩ := card_pos.1 h
  simp only [win, mem_filter] at hz
  rw [show a = z by omega]; exact hz.1

/-- Shifting a guard set without `0` down by one after dropping the guard `1`. -/
theorem card_dn_erase1 {Z : Finset ℕ} (h0 : 0 ∉ Z) (h1 : 1 ∈ Z) : #(dn (Z.erase 1) 1) + 1 = #Z := by
  rw [card_dn, filter_true_of_mem (fun z hz => ?_), card_erase_of_mem h1]
  · have : 1 ≤ #Z := card_pos.2 ⟨1, h1⟩
    omega
  · have : z ≠ 0 := fun e => h0 (e ▸ mem_of_mem_erase hz)
    omega

theorem mem_dn_erase1 {Z : Finset ℕ} {x : ℕ} : x ∈ dn (Z.erase 1) 1 ↔ x + 1 ∈ Z ∧ x ≠ 0 := by
  rw [mem_dn, mem_erase]; constructor
  · rintro ⟨h, h'⟩; exact ⟨h', by omega⟩
  · rintro ⟨h, h'⟩; exact ⟨by omega, h⟩

/-- The reduced `K` problem: solvable unless `Z = [3, L]` with `L = #Z + 2`. -/
theorem K0 : ∀ (L : ℕ) (Z : Finset ℕ), 0 ∉ Z → #Z + 2 ≤ L → ¬ (Z = Icc 3 L ∧ #Z + 2 = L) →
    ∃ c d l r, K0OK Z L c d l r := by
  intro L
  induction L with
  | zero => intro Z _ hL; omega
  | succ L ih =>
  intro Z h0 hL hex
  by_cases h1 : 1 ∈ Z
  · -- the first side translated by one
    set Z' := dn (Z.erase 1) 1 with hZ'
    have hm : ∀ x, x ∈ Z' ↔ x + 1 ∈ Z ∧ x ≠ 0 := fun x => mem_dn_erase1
    have hc' : #Z' + 1 = #Z := card_dn_erase1 h0 h1
    have h0' : 0 ∉ Z' := fun h => ((hm 0).1 h).2 rfl
    by_cases hex' : Z' = Icc 3 L ∧ #Z' + 2 = L
    · -- `Z = {1} ∪ [4, L+1]`
      have nZ : ∀ x, x ∈ Z → x = 1 ∨ (4 ≤ x ∧ x ≤ L + 1) := fun x hx => by
        by_cases hx1 : x = 1
        · exact Or.inl hx1
        · have hx0 : x ≠ 0 := fun e => h0 (e ▸ hx)
          have := (hm (x - 1)).2 ⟨by rwa [Nat.sub_add_cancel (by omega)], by omega⟩
          rw [hex'.1, mem_Icc] at this
          omega
      refine ⟨2, 3, L, L + 1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
        intro h <;> rcases nZ _ h with e | e <;> omega
    · obtain ⟨c, d, l, r, k⟩ := ih Z' h0' (by omega) hex'
      have zz : ∀ x, x ∉ Z' → x ≠ 0 → x + 1 ∉ Z := fun x hx hx0 h => hx ((hm x).2 ⟨h, hx0⟩)
      refine ⟨c + 1, d + 1, l, r, ⟨by omega, by have := k.hc; omega⟩,
        ⟨by omega, by have := k.hd; omega⟩, ⟨k.hl.1, by have := k.hl; omega⟩,
        ⟨k.hr.1, by have := k.hr; omega⟩, by have := k.cd; omega, k.lr,
        by have := k.s1; omega, by have := k.s2; omega, by have := k.s3; omega,
        zz _ k.zc (by have := k.hc; omega), zz _ k.zd (by have := k.hd; omega), ?_, ?_⟩
      · rw [show c + 1 + l = c + l + 1 by omega]; exact zz _ k.zl (by have := k.hc; omega)
      · rw [show d + 1 + r = d + r + 1 by omega]; exact zz _ k.zr (by have := k.hd; omega)
  · -- `c = 1` and `d` the largest free value in `[2, L+1]`
    set M := L + 1 with hM
    have hg := win_le_card Z 2 M
    obtain ⟨d, hd2, hdM, hdZ, hdmax⟩ := exists_maxfree Z 2 M (by omega)
    have f1 := leaf_cnt' M 1 2 (M + 1) (insert d Z) rfl (by omega)
    have f2 := win_insert Z d 2 (M + 1)
    have f3 := win_split Z 2 M (M + 1)
    have f4 := leaf_cnt M d Z
    have f5 := win_split Z (d + 1) M (d + M)
    have f6 := win_le_len Z (d + 1) M
    have f7 := win_disj Z 2 M (M + 1) (d + M) (by omega)
    have f8 := win_full Z (d + 1) M hdmax
    have f9 := win_mono Z (a := d + 1) (b := M) (a' := 2) (b' := M) (by omega) le_rfl
    have f10 := win_le_len Z (M + 1) (M + 1)
    have f11 := win_mono Z (a := M + 1) (b := M + 1) (a' := M + 1) (b' := d + M) le_rfl (by omega)
    set Lc := (Icc 1 M).filter fun x => 1 + x ∉ insert d Z with hLc
    set Ld := (Icc 1 M).filter fun x => d + x ∉ Z with hLd
    by_cases hsz : (2 ≤ #Lc ∧ 2 ≤ #Ld) ∨ (1 ≤ #Lc ∧ 3 ≤ #Ld)
    · obtain ⟨l, hl, r, hr, hlr, hs⟩ := two_lists (c := 1) (d := d) (by omega) hsz
      simp only [hLc, hLd, mem_filter, mem_Icc, mem_insert, not_or] at hl hr
      exact ⟨1, d, l, r, ⟨le_rfl, by omega⟩, ⟨by omega, hdM⟩, hl.1, hr.1, by omega, hlr,
        hl.2.1, by omega, hs, h1, hdZ, hl.2.2, hr.2⟩
    · -- the size test fails only for `Z = [3, M]` (excluded) and `Z = [4, M+1]`
      have key : (d = 2 ∧ #Z + 2 = M) ∨ (d = 3 ∧ 1 ≤ #(win Z (M + 1) (M + 1))) := by omega
      rcases key with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
      · exact absurd ⟨Icc_eq_of (fun x h3 hx => hdmax x (by omega) hx) (by omega), hk⟩ hex
      · have hZe : Z = Icc 4 (M + 1) := Icc_eq_of (fun x h4 hx => by
          rcases Nat.lt_or_ge M x with h | h
          · rw [show x = M + 1 by omega]; exact mem_of_win_pos hk
          · exact hdmax x (by omega) h) (by omega)
        subst hZe
        refine ⟨1, 2, 2, M, ⟨le_rfl, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, le_rfl⟩, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
          simp only [mem_Icc] <;> omega

/-- The exceptions of the exact-count profile (`source/fifth/proof.tex` Thm 12 and l.1520–1554;
exhaustive search `work/units_exact.py`). -/
def Exc (κ : Shp) (q : ℕ) (Z : Finset ℕ) : Prop :=
  q = 0 ∧ (Z = ∅ ∨ (κ = .K ∧ (Z = {3} ∨ Z = {3, 4})))

/-- The guards above `q`, translated down by `q`. -/
def up (Z : Finset ℕ) (q : ℕ) : Finset ℕ := (Z.filter (q < ·)).image (· - q)

theorem mem_up {Z : Finset ℕ} {q x : ℕ} : x ∈ up Z q ↔ 0 < x ∧ x + q ∈ Z := by
  simp only [up, mem_image, mem_filter]
  constructor
  · rintro ⟨z, ⟨hz, hqz⟩, rfl⟩; exact ⟨by omega, by rwa [Nat.sub_add_cancel hqz.le]⟩
  · rintro ⟨h0, h⟩; exact ⟨x + q, ⟨h, by omega⟩, by omega⟩

theorem card_up (Z : Finset ℕ) (q : ℕ) : #(up Z q) + #(Z.filter (· ≤ q)) = #Z := by
  rw [up, card_image_of_injOn fun a ha b hb e => by
    simp only [coe_filter, Set.mem_setOf_eq] at ha hb; omega]
  have := card_filter_add_card_filter_not (s := Z) (q < ·)
  simp only [not_lt] at this; exact this

theorem up_all {Z : Finset ℕ} {q : ℕ} (h : #Z ≤ #(up Z q)) : ∀ z ∈ Z, q < z := by
  intro z hz
  by_contra hzq
  have := card_up Z q
  have : 1 ≤ #(Z.filter (· ≤ q)) := card_pos.2 ⟨z, mem_filter.2 ⟨hz, by omega⟩⟩
  omega

theorem notin_up {Z : Finset ℕ} {q x : ℕ} (hx : x ∉ up Z q) (h0 : 0 < x) : ∀ z ∈ Z, z ≠ x + q :=
  fun z hz e => hx (mem_up.2 ⟨h0, e ▸ hz⟩)

/-! ## The core fact for `K` (`source/fifth/proof.tex` Thm 12 with `T = 0`, `d₁ = d₂ = 1`) -/

theorem coreK : ∀ (k q : ℕ) (Z : Finset ℕ), #Z = k → ¬ Exc .K q Z →
    ∃ ps, WOK Shp.K.word Shp.K.sd q Z (3 + #Z) (3 + #Z) ps := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro q Z hk hex
  by_cases h0 : 0 ∈ Z
  · have hc := card_dn_one h0
    by_cases hex' : Exc .K q (dn Z 1)
    · obtain ⟨rfl, hZ'⟩ := hex'
      have hm : ∀ z ∈ Z, z = 0 ∨ z - 1 ∈ dn Z 1 := fun z hz => by
        by_cases hz0 : z = 0
        · exact Or.inl hz0
        · exact Or.inr (mem_dn.2 (by rwa [Nat.sub_add_cancel (by omega)]))
      refine ⟨_, wok_of_K (x1 := 1) (x2 := 1) (x3 := #Z + 2) (x4 := 2) (x5 := 3) ?_⟩
      constructor
      all_goals try omega
      intro z hz
      rcases hm z hz with e | e
      · omega
      · rcases hZ' with h | ⟨-, h | h⟩ <;> rw [h] at e hc <;> simp at e hc <;> omega
    · obtain ⟨ps, hps⟩ := ih _ (by omega) q (dn Z 1) rfl hex'
      exact wok_R0 Shp.K.sideOK h0 ⟨ps, hps⟩
  · have hcu := card_up Z q
    have h0u : 0 ∉ up Z q := fun h => by have := (mem_up.1 h).1; omega
    by_cases hx : up Z q = Icc 3 (#Z + 2) ∧ #(up Z q) + 2 = #Z + 2
    · -- `Z = q + [3, k + 2]`
      have hall := up_all (Z := Z) (q := q) (by omega)
      have hZ : ∀ z ∈ Z, q + 3 ≤ z ∧ z ≤ q + #Z + 2 := fun z hz => by
        have := (mem_up (Z := Z) (q := q) (x := z - q)).2 ⟨by have := hall z hz; omega,
          by rwa [Nat.sub_add_cancel (hall z hz).le]⟩
        rw [hx.1, mem_Icc] at this; omega
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · have h3 : 3 ≤ #Z := by
          by_contra hlt
          refine hex ⟨rfl, ?_⟩
          have hZe : Z = Icc 3 (#Z + 2) := Icc_eq_of (fun x h1 h2 => by
              have := hx.1 ▸ (mem_Icc.2 ⟨h1, h2⟩ : x ∈ Icc 3 (#Z + 2))
              rw [mem_up] at this; simpa using this.2) (by omega)
          have : #Z = 0 ∨ #Z = 1 ∨ #Z = 2 := by omega
          rcases this with h | h | h <;> rw [h] at hZe
          · exact Or.inl hZe
          · exact Or.inr ⟨rfl, Or.inl (by rw [hZe]; decide)⟩
          · exact Or.inr ⟨rfl, Or.inr (by rw [hZe]; decide)⟩
        refine ⟨_, wok_of_K (x1 := 2) (x2 := #Z + 1) (x3 := #Z + 2) (x4 := 4) (x5 := 5) ?_⟩
        constructor
        all_goals try omega
        intro z hz; have := hZ z hz; omega
      · refine ⟨_, wok_of_K (x1 := 1) (x2 := q + 1) (x3 := q + #Z + 2) (x4 := 0) (x5 := 2) ?_⟩
        constructor
        all_goals try omega
        intro z hz; have := hZ z hz; omega
    · obtain ⟨c, d, l, r, kk⟩ := K0 (#Z + 2) (up Z q) h0u (by omega) hx
      have hc := kk.hc; have hd := kk.hd; have hl := kk.hl; have hr := kk.hr
      have hcd := kk.cd; have hlr := kk.lr; have s1 := kk.s1; have s2 := kk.s2; have s3 := kk.s3
      refine ⟨_, wok_of_K (x1 := 0) (x2 := c + q) (x3 := d + q) (x4 := l) (x5 := r) ?_⟩
      constructor
      all_goals try omega
      intro z hz
      have n1 := notin_up kk.zc (by omega) z hz
      have n2 := notin_up kk.zd (by omega) z hz
      have n3 := notin_up kk.zl (by omega) z hz
      have n4 := notin_up kk.zr (by omega) z hz
      have : z ≠ 0 := fun e => h0 (e ▸ hz)
      omega

/-! ## Core facts: the exact-count profiles -/

/-- The path `P`: `(2 + k, 2 + k)` for every `q`, `Z` (`source/cut/proof.tex` l.460–475). -/
theorem coreP_aux : ∀ (k q : ℕ) (Z : Finset ℕ), #Z = k →
    ∃ ps, WOK Shp.P.word Shp.P.sd q Z (2 + #Z) (2 + #Z) ps := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro q Z hk
  by_cases h0 : 0 ∈ Z
  · have hc := card_dn_one h0
    exact wok_R0 Shp.P.sideOK h0 (ih _ (by omega) q (dn Z 1) rfl)
  · have hw := win_le_card Z (q + 1) (q + #Z + 1)
    obtain ⟨p, hp1, hp2, hpZ, hpmax⟩ := exists_maxfree Z (q + 1) (q + #Z + 1) (by omega)
    have f1 := leaf_cnt (#Z + 1) p Z
    have f2 := win_split Z (p + 1) (q + #Z + 1) (p + (#Z + 1))
    have f3 := win_mono Z (a := p + 1) (b := q + #Z + 1) (a' := q + 1) (b' := q + #Z + 1)
      (by omega) le_rfl
    have f4 := win_disj Z (q + 1) (q + #Z + 1) (q + #Z + 1 + 1) (p + (#Z + 1)) (by omega)
    obtain ⟨x, hx⟩ := card_pos.1 (by omega :
      0 < #((Icc 1 (#Z + 1)).filter fun x => p + x ∉ Z))
    simp only [mem_filter, mem_Icc] at hx
    refine ⟨_, wok_of_P (x1 := 0) (x2 := p) (x3 := x) ?_⟩
    constructor
    all_goals try omega
    intro z hz
    have e1 : z ≠ 0 := fun e => h0 (e ▸ hz)
    have e2 : z ≠ p := fun e => hpZ (e ▸ hz)
    have e3 : z ≠ p + x := fun e => hx.2 (e ▸ hz)
    omega

theorem coreP (q : ℕ) (Z : Finset ℕ) :
    ∃ ps, WOK Shp.P.word Shp.P.sd q Z (2 + #Z) (2 + #Z) ps := coreP_aux _ q Z rfl

/-- The exact-count core of a shape. -/
def Core (κ : Shp) : Prop :=
  ∀ q Z, ¬ Exc κ q Z → ∃ ps, WOK κ.word κ.sd q Z (κ.Ac + #Z) (κ.Bc + #Z) ps

/-- Column I from the core: `(Ac + 1, Bc)` everywhere. -/
theorem wok_colI {κ : Shp} (hc : Core κ) (q : ℕ) (Z : Finset ℕ) :
    ∃ ps, WOK κ.word κ.sd q Z (κ.Ac + 1 + #Z) (κ.Bc + #Z) ps := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨ps, hps⟩ := hc 1 Z (fun e => by have := e.1; omega)
    exact ⟨ps, (hps.lower (q' := 0) (by omega)).mono (by omega) le_rfl⟩
  · obtain ⟨ps, hps⟩ := hc q Z (fun e => by have := e.1; omega)
    exact ⟨ps, hps.mono (by omega) le_rfl⟩

/-- Column II from the core: `(Ac, Bc + 1)` everywhere (closed placements at the exceptions). -/
theorem wok_colII {κ : Shp} (hκ : κ ≠ .P) (hc : Core κ) (q : ℕ) (Z : Finset ℕ) :
    ∃ ps, WOK κ.word κ.sd q Z (κ.Ac + #Z) (κ.Bc + 1 + #Z) ps := by
  by_cases hex : Exc κ q Z
  · obtain ⟨rfl, hZ⟩ := hex
    rcases hZ with rfl | ⟨rfl, rfl | rfl⟩
    · cases κ
      · exact absurd rfl hκ
      · exact ⟨_, wok_of_chk (ps := [0, 0, 1, 2, 2, 3]) (Zl := []) (by decide) _ (by simp)⟩
      · exact ⟨_, wok_of_chk (ps := [0, 0, 1, 1, 2, 3, 4]) (Zl := []) (by decide) _ (by simp)⟩
      · exact ⟨_, wok_of_chk (ps := [0, 0, 1, 2, 3, 2, 3]) (Zl := []) (by decide) _ (by simp)⟩
      · exact ⟨_, wok_of_chk (ps := [0, 0, 1, 2, 2, 3, 4]) (Zl := []) (by decide) _ (by simp)⟩
      · exact ⟨_, wok_of_chk (ps := [0, 0, 2, 1, 3, 2, 3]) (Zl := []) (by decide) _ (by simp)⟩
      · exact ⟨_, wok_of_chk (ps := [0, 0, 1, 1, 3, 2, 3]) (Zl := []) (by decide) _ (by simp)⟩
    · exact ⟨_, wok_of_chk (Zl := [3]) (ps := [0, 0, 1, 2, 3, 4]) (by decide) _ (by simp)⟩
    · exact ⟨_, wok_of_chk (Zl := [3, 4]) (ps := [0, 0, 1, 2, 4, 5]) (by decide) _ (by simp)⟩
  · obtain ⟨ps, hps⟩ := hc q Z hex
    exact ⟨ps, hps.mono le_rfl (by omega)⟩

theorem coreK' : Core .K := fun q Z hex => coreK _ q Z rfl hex

theorem card_low_dn {Z : Finset ℕ} {y s : ℕ} (hlow : ∀ x < y, x ∈ Z) (hys : y ≤ s) :
    y + #(dn Z s) ≤ #Z := by
  rw [card_dn]
  have hsub : range y ∪ Z.filter (s ≤ ·) ⊆ Z :=
    union_subset (fun x hx => hlow x (mem_range.1 hx)) (filter_subset _ _)
  have := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_left.2 fun x hx hx' => by
    simp only [mem_range] at hx; simp only [mem_filter] at hx'; omega), card_range] at this
  exact this

theorem tight_low {Z : Finset ℕ} {y s : ℕ} (hlow : ∀ x < y, x ∈ Z) (hys : y ≤ s)
    (h : #Z ≤ y + #(dn Z s)) : ∀ g ∈ Z, g < y ∨ s ≤ g := by
  intro g hg
  by_contra hno
  push_neg at hno
  rw [card_dn] at h
  have hsub : insert g (range y ∪ Z.filter (s ≤ ·)) ⊆ Z :=
    insert_subset hg (union_subset (fun x hx => hlow x (mem_range.1 hx)) (filter_subset _ _))
  have := card_le_card hsub
  rw [card_insert_of_notMem (by simp only [mem_union, mem_range, mem_filter]; omega),
    card_union_of_disjoint (disjoint_left.2 fun x hx hx' => by
      simp only [mem_range] at hx; simp only [mem_filter] at hx'; omega), card_range] at this
  omega

/-- `K⁺` with the extra leaf at the root (`source/fifth/proof.tex` l.881–918): the leaf at `z`,
`K` with its second side translated by `z + 1`. -/
theorem Kt_of_K {q z k : ℕ} {Z ZK : Finset ℕ} {XK YK v c d l r : ℕ}
    (hK : KPl q ZK XK YK v c d l r) (hX : XK ≤ 3 + k) (hY : z + YK ≤ 3 + k) (hz : z ∉ Z)
    (hZ : ∀ y ∈ Z, z + 1 ≤ y → y - (z + 1) ∈ ZK) :
    KtPl q Z (3 + k) (4 + k) z (v + z + 1) c d (l + z + 1) (r + z + 1) := by
  constructor
  all_goals try first | omega | (have := hK.r1; omega) | (have := hK.r2; omega) | (have := hK.r3; omega) | (have := hK.r4; omega) | (have := hK.r5; omega) | (have := hK.i1_4; omega) | (have := hK.i1_5; omega) | (have := hK.i2_3; omega) | (have := hK.i4_5; omega) | (have := hK.s1_2; omega) | (have := hK.s1_3; omega) | (have := hK.s1_4; omega) | (have := hK.s1_5; omega) | (have := hK.s2_3; omega) | (have := hK.s2_4; omega) | (have := hK.s2_5; omega) | (have := hK.s3_4; omega) | (have := hK.s3_5; omega) | (have := hK.s4_5; omega)
  intro y hy
  have hyz : y ≠ z := fun e => hz (e ▸ hy)
  rcases Nat.lt_or_ge y (z + 1) with h | h
  · omega
  · have := hK.z _ (hZ y hy h); omega

/-- `K⁺` with a root leaf (`source/fifth/proof.tex` Lemma after Thm 12, with its table). -/
theorem coreKt : Core .Kt := by
  intro q Z hex
  set z := nf Z 0 with hzdef
  have hz : z ∉ Z := nf_notMem Z 0
  have hlow : ∀ y < z, y ∈ Z := fun y hy => nf_min Z (Nat.zero_le _) hy
  have hcard := card_low_dn hlow (show z ≤ z + 1 by omega)
  have hZK : ∀ y ∈ Z, z + 1 ≤ y → y - (z + 1) ∈ dn Z (z + 1) := fun y hy h =>
    mem_dn.2 (by rwa [Nat.sub_add_cancel h])
  have hA : Shp.K.Ac = 3 := rfl
  have hB : Shp.K.Bc = 3 := rfl
  by_cases hE : Exc .K q (dn Z (z + 1))
  · obtain ⟨rfl, hE⟩ := hE
    -- all guards are below `z` or at `z + 4`, `z + 5`
    have hZ' : ∀ y ∈ Z, y < z ∨ (y = z + 4 ∧ 1 ≤ #(dn Z (z + 1))) ∨
        (y = z + 5 ∧ #(dn Z (z + 1)) = 2) := by
      intro y hy
      rcases Nat.lt_or_ge y z with h | h
      · exact Or.inl h
      · have hyz : y ≠ z := fun e => hz (e ▸ hy)
        have hm := hZK y hy (by omega)
        rcases hE with e | ⟨-, e | e⟩ <;> rw [e] at hm ⊢ <;> simp at hm ⊢ <;> omega
    have hj : #(dn Z (z + 1)) ≤ 2 := by
      rcases hE with e | ⟨-, e | e⟩ <;> rw [e] <;> decide
    have hz0 : z = 0 → 1 ≤ #(dn Z (z + 1)) := by
      intro h0
      by_contra hj0
      refine hex ⟨rfl, Or.inl (eq_empty_of_forall_notMem fun y hy => ?_)⟩
      rcases hZ' y hy with h | h | h <;> omega
    set j := #(dn Z (z + 1)) with hjdef
    have row : ∀ x1 x2 x3 x4 x5 x6 : ℕ, KtPl 0 Z (3 + #Z) (4 + #Z) x1 x2 x3 x4 x5 x6 →
        ∃ ps, WOK Shp.Kt.word Shp.Kt.sd 0 Z (Shp.Kt.Ac + #Z) (Shp.Kt.Bc + #Z) ps :=
      fun _ _ _ _ _ _ h => ⟨_, wok_of_Kt h⟩
    have hzc : ∀ x1 x2 x3 x4 x5 x6 : ℕ, (∀ y, y < z ∨ (y = z + 4 ∧ 1 ≤ j) ∨ (y = z + 5 ∧ j = 2) →
        y ≠ x1 ∧ y ≠ x2 ∧ y ≠ x3 + x2 ∧ y ≠ x4 + x2 ∧ y ≠ x5 + x3 ∧ y ≠ x6 + x4) →
        ∀ y ∈ Z, y ≠ x1 ∧ y ≠ x2 ∧ y ≠ x3 + x2 ∧ y ≠ x4 + x2 ∧ y ≠ x5 + x3 ∧ y ≠ x6 + x4 :=
      fun _ _ _ _ _ _ h y hy => h y (hZ' y hy)
    rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ 4 ≤ z) with h | h | h | h | h
    · refine row 1 0 3 2 (j + 1) (j + 3) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hzc _ _ _ _ _ _ fun y hy => ?_⟩
      all_goals have := hz0 h; omega
    · rcases (by omega : j = 0 ∨ 1 ≤ j) with hj0 | hj0
      · refine row 1 2 3 2 0 4 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hzc _ _ _ _ _ _ fun y hy => ?_⟩
        all_goals omega
      · refine row 1 2 1 (j + 3) 3 4 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hzc _ _ _ _ _ _ fun y hy => ?_⟩
        all_goals omega
    · rcases (by omega : j = 0 ∨ 1 ≤ j) with hj0 | hj0
      · refine row 2 3 4 2 0 4 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hzc _ _ _ _ _ _ fun y hy => ?_⟩
        all_goals omega
      · refine row 2 3 (j + 3) (j + 4) 0 4 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hzc _ _ _ _ _ _ fun y hy => ?_⟩
        all_goals omega
    · rcases (by omega : j = 2 ∨ j ≤ 1) with hj0 | hj0
      · refine row 3 4 6 7 0 2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hzc _ _ _ _ _ _ fun y hy => ?_⟩
        all_goals omega
      · refine row 3 4 5 4 0 2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hzc _ _ _ _ _ _ fun y hy => ?_⟩
        all_goals omega
    · refine row z (z + 1) (z + 2) (z + 1) 0 2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        hzc _ _ _ _ _ _ fun y hy => ?_⟩
      all_goals omega
  · obtain ⟨ps, hps⟩ := coreK' q (dn Z (z + 1)) hE
    have hK := KP_of_wok hps
    exact ⟨_, wok_of_Kt (Kt_of_K hK (by omega) (by omega) hz hZK)⟩

theorem card_low_dn' {Z : Finset ℕ} {a y s : ℕ} (hlow : ∀ x, a ≤ x → x < y → x ∈ Z)
    (hys : y ≤ s) : (y - a) + #(dn Z s) ≤ #Z := by
  rw [card_dn]
  have hsub : Ico a y ∪ Z.filter (s ≤ ·) ⊆ Z :=
    union_subset (fun x hx => by simp only [mem_Ico] at hx; exact hlow x hx.1 hx.2)
      (filter_subset _ _)
  have := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_left.2 fun x hx hx' => by
    simp only [mem_Ico] at hx; simp only [mem_filter] at hx'; omega), Nat.card_Ico] at this
  exact this

/-- `K_T` with `v` at zero, translated by `q`: the bare leaf `e` and the centres `c, d` on the
first side, the leaves `l, r`. -/
structure KT0OK (Z : Finset ℕ) (L e c d l r : ℕ) : Prop where
  he : 1 ≤ e ∧ e ≤ L + 1
  hc : 1 ≤ c ∧ c ≤ L + 1
  hd : 1 ≤ d ∧ d ≤ L + 1
  hl : 1 ≤ l ∧ l ≤ L
  hr : 1 ≤ r ∧ r ≤ L
  ec : e ≠ c
  ed : e ≠ d
  cd : c ≠ d
  lr : l ≠ r
  s1 : c + l ≠ e
  s2 : c + l ≠ d
  s3 : d + r ≠ e
  s4 : d + r ≠ c
  s5 : c + l ≠ d + r
  ze : e ∉ Z
  zc : c ∉ Z
  zd : d ∉ Z
  zl : c + l ∉ Z
  zr : d + r ∉ Z

/-- The reduced `K_T` problem: the bare leaf at the least free value `f ≥ 1`, then `K0` above it;
solvable unless `Z = [4, L+1]` with `L = #Z + 2`. -/
theorem KT0 (L : ℕ) (Z : Finset ℕ) (h0 : 0 ∉ Z) (hL : #Z + 2 ≤ L)
    (hex : ¬ (Z = Icc 4 (L + 1) ∧ #Z + 2 = L)) : ∃ e c d l r, KT0OK Z L e c d l r := by
  set f := nf Z 1 with hfdef
  have hf : f ∉ Z := nf_notMem Z 1
  have hf1 : 1 ≤ f := le_nf Z 1
  have hlow : ∀ x, 1 ≤ x → x < f → x ∈ Z := fun x h1 h2 => nf_min Z h1 h2
  have hcard := card_low_dn' hlow (le_refl f)
  have h0' : 0 ∉ dn Z f := fun h => hf (by simpa using mem_dn.1 h)
  have hm : ∀ g ∈ Z, f ≤ g → g - f ∈ dn Z f := fun g hg h => mem_dn.2 (by rwa [Nat.sub_add_cancel h])
  have zz : ∀ x, x ∉ dn Z f → x + f ∉ Z := fun x hx h => hx (mem_dn.2 h)
  by_cases hx : dn Z f = Icc 3 (L + 1 - f) ∧ #(dn Z f) + 2 = L + 1 - f
  · have hZ : ∀ g ∈ Z, g < f ∨ (f + 3 ≤ g ∧ g ≤ L + 1) := by
      intro g hg
      rcases Nat.lt_or_ge g f with h | h
      · exact Or.inl h
      · have := hm g hg h; rw [hx.1, mem_Icc] at this; omega
    rcases Nat.lt_or_ge f 2 with hf2 | hf2
    · exfalso
      refine hex ⟨Icc_eq_of (fun x h4 hx' => ?_) (by omega), by omega⟩
      have := hx.1 ▸ (mem_Icc.2 ⟨show 3 ≤ x - f by omega, show x - f ≤ L + 1 - f by omega⟩ :
        x - f ∈ Icc 3 (L + 1 - f))
      have := mem_dn.1 this
      rwa [Nat.sub_add_cancel (by omega)] at this
    · refine ⟨f, f + 1, f + 2, L - 1, L, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, le_rfl⟩, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, hf, ?_, ?_, ?_, ?_⟩ <;>
        intro h <;> rcases hZ _ h with e | e <;> omega
  · obtain ⟨c, d, l, r, k⟩ := K0 (L + 1 - f) (dn Z f) h0' (by omega) hx
    have hc := k.hc; have hd := k.hd; have hl := k.hl; have hr := k.hr
    have hcd := k.cd; have hlr := k.lr; have s1 := k.s1; have s2 := k.s2; have s3 := k.s3
    refine ⟨f, c + f, d + f, l, r, ⟨hf1, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega, by omega, hlr, by omega,
      by omega, by omega, by omega, by omega, hf, zz _ k.zc, zz _ k.zd, ?_, ?_⟩
    · rw [show c + f + l = c + l + f by omega]; exact zz _ k.zl
    · rw [show d + f + r = d + r + f by omega]; exact zz _ k.zr

/-- `K⁺` with the extra leaf at the centre parent (`source/fifth/proof.tex` Thm 12, `T = 1`). -/
theorem coreKT_aux : ∀ (k q : ℕ) (Z : Finset ℕ), #Z = k → ¬ Exc .KT q Z →
    ∃ ps, WOK Shp.KT.word Shp.KT.sd q Z (4 + #Z) (3 + #Z) ps := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro q Z hk hex
  by_cases h0 : 0 ∈ Z
  · have hc := card_dn_one h0
    by_cases hex' : Exc .KT q (dn Z 1)
    · obtain ⟨rfl, hZ'⟩ := hex'
      rcases hZ' with hZ' | ⟨h, -⟩
      · have hZ : Z = {0} := by
          ext z; simp only [mem_singleton]
          constructor
          · intro hz; by_contra hz0
            have : z - 1 ∈ dn Z 1 := mem_dn.2 (by rwa [Nat.sub_add_cancel (by omega)])
            rw [hZ'] at this; simp at this
          · rintro rfl; exact h0
        subst hZ
        exact ⟨_, wok_of_chk (Zl := [0]) (ps := [0, 1, 1, 2, 4, 2, 3]) (by decide) _ (by simp)⟩
      · exact absurd h (by decide)
    · exact wok_R0 Shp.KT.sideOK h0 (ih _ (by omega) q (dn Z 1) rfl hex')
  · have hcu := card_up Z q
    have h0u : 0 ∉ up Z q := fun h => by have := (mem_up.1 h).1; omega
    by_cases hx : up Z q = Icc 4 (#Z + 3) ∧ #(up Z q) + 2 = #Z + 2
    · have hall := up_all (Z := Z) (q := q) (by omega)
      have hZ : ∀ z ∈ Z, q + 4 ≤ z ∧ z ≤ q + #Z + 3 := fun z hz => by
        have := (mem_up (Z := Z) (q := q) (x := z - q)).2 ⟨by have := hall z hz; omega,
          by rwa [Nat.sub_add_cancel (hall z hz).le]⟩
        rw [hx.1, mem_Icc] at this; omega
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · have hZe : Z = Icc 4 (#Z + 3) := Icc_eq_of (fun x h1 h2 => by
            have := hx.1 ▸ (mem_Icc.2 ⟨h1, h2⟩ : x ∈ Icc 4 (#Z + 3))
            rw [mem_up] at this; simpa using this.2) (by omega)
        rcases (by omega : #Z = 0 ∨ #Z = 1 ∨ #Z = 2 ∨ 3 ≤ #Z) with h | h | h | h
        · exact absurd ⟨rfl, Or.inl (card_eq_zero.1 h)⟩ hex
        · rw [h] at hZe; rw [hZe]
          exact ⟨_, wok_of_chk (Zl := [4]) (ps := [0, 2, 3, 1, 4, 0, 3]) (by decide) _ (by simp)⟩
        · rw [h] at hZe; rw [hZe]
          exact ⟨_, wok_of_chk (Zl := [4, 5]) (ps := [0, 2, 4, 1, 5, 0, 3]) (by decide) _
            (by simp; omega)⟩
        · refine ⟨_, wok_of_KT (x1 := 2) (x2 := 1) (x3 := #Z + 2) (x4 := #Z + 3) (x5 := 4)
            (x6 := 5) ?_⟩
          constructor
          all_goals try omega
          intro z hz; have := hZ z hz; omega
      · refine ⟨_, wok_of_KT (x1 := 1) (x2 := q + 2) (x3 := q + 1) (x4 := q + #Z + 3) (x5 := 0)
          (x6 := 2) ?_⟩
        constructor
        all_goals try omega
        intro z hz; have := hZ z hz; omega
    · obtain ⟨e, c, d, l, r, kk⟩ := KT0 (#Z + 2) (up Z q) h0u (by omega) hx
      have he := kk.he; have hc := kk.hc; have hd := kk.hd; have hl := kk.hl; have hr := kk.hr
      have hec := kk.ec; have hed := kk.ed; have hcd := kk.cd; have hlr := kk.lr
      have s1 := kk.s1; have s2 := kk.s2; have s3 := kk.s3; have s4 := kk.s4; have s5 := kk.s5
      refine ⟨_, wok_of_KT (x1 := 0) (x2 := e + q) (x3 := c + q) (x4 := d + q) (x5 := l)
        (x6 := r) ?_⟩
      constructor
      all_goals try omega
      intro z hz
      have n0 := notin_up kk.ze (by omega) z hz
      have n1 := notin_up kk.zc (by omega) z hz
      have n2 := notin_up kk.zd (by omega) z hz
      have n3 := notin_up kk.zl (by omega) z hz
      have n4 := notin_up kk.zr (by omega) z hz
      have : z ≠ 0 := fun e => h0 (e ▸ hz)
      omega

theorem coreKT : Core .KT := fun q Z hex => coreKT_aux _ q Z rfl hex

theorem win_split_ge (Z : Finset ℕ) {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) :
    #(win Z a b) + #(win Z (b + 1) c) ≤ #(win Z a c) := by
  rw [← card_union_of_disjoint (disjoint_left.2 fun x hx hx' => by
    simp only [win, mem_filter] at hx hx'; omega)]
  exact card_le_card (union_subset (fun x hx => by
    simp only [win, mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, by omega⟩) fun x hx => by
    simp only [win, mem_filter] at hx ⊢; exact ⟨hx.1, by omega, hx.2.2⟩)

theorem win_pos {Z : Finset ℕ} {a b x : ℕ} (hx : x ∈ Z) (h1 : a ≤ x) (h2 : x ≤ b) :
    1 ≤ #(win Z a b) := card_pos.2 ⟨x, by simp only [win, mem_filter]; exact ⟨hx, h1, h2⟩⟩

/-- One leaf at `c` and two at `d`, by counting the excluded values. -/
theorem three_lists {Lc Ld : Finset ℕ} {c d : ℕ} (hcd : c ≠ d)
    (h : (1 ≤ #Lc ∧ 4 ≤ #Ld) ∨ (3 ≤ #Lc ∧ 3 ≤ #Ld)) :
    ∃ l ∈ Lc, ∃ r1 ∈ Ld, ∃ r2 ∈ Ld, r1 ≠ r2 ∧ l ≠ r1 ∧ l ≠ r2 ∧ c + l ≠ d + r1 ∧
      c + l ≠ d + r2 := by
  have good : ∀ l ∈ Lc, 2 ≤ #(Ld.filter fun r => r ≠ l ∧ d + r ≠ c + l) →
      ∃ l ∈ Lc, ∃ r1 ∈ Ld, ∃ r2 ∈ Ld, r1 ≠ r2 ∧ l ≠ r1 ∧ l ≠ r2 ∧ c + l ≠ d + r1 ∧
        c + l ≠ d + r2 := by
    intro l hl h2
    obtain ⟨r1, h1, r2, h2', h12⟩ := one_lt_card.1 (by omega :
      1 < #(Ld.filter fun r => r ≠ l ∧ d + r ≠ c + l))
    simp only [mem_filter] at h1 h2'
    exact ⟨l, hl, r1, h1.1, r2, h2'.1, h12, Ne.symm h1.2.1, Ne.symm h2'.2.1, Ne.symm h1.2.2,
      Ne.symm h2'.2.2⟩
  -- the bad second leaves for `l`: `l` itself and `c + l - d`
  have split : ∀ l, #Ld ≤ #(Ld.filter fun r => r ≠ l ∧ d + r ≠ c + l) +
      #(Ld.filter fun r => r = l) + #(Ld.filter fun r => d + r = c + l) := by
    intro l
    have h1 := card_filter_add_card_filter_not (s := Ld) (fun r => r ≠ l ∧ d + r ≠ c + l)
    have h2 : Ld.filter (fun r => ¬ (r ≠ l ∧ d + r ≠ c + l)) ⊆
        Ld.filter (fun r => r = l) ∪ Ld.filter (fun r => d + r = c + l) := by
      intro r hr
      simp only [mem_filter, not_and_or, not_not, mem_union] at hr ⊢
      rcases hr.2 with e | e
      · exact Or.inl ⟨hr.1, e⟩
      · exact Or.inr ⟨hr.1, e⟩
    have := (card_le_card h2).trans (card_union_le _ _)
    omega
  have p1 : ∀ l, #(Ld.filter fun r => r = l) ≤ 1 := fun l =>
    (card_le_card fun r hr => by simp only [mem_filter] at hr; simp [hr.2]).trans
      (card_singleton l).le
  have p2 : ∀ l, #(Ld.filter fun r => d + r = c + l) ≤ 1 := fun l =>
    (card_le_card fun r hr => by
      simp only [mem_filter] at hr; simp only [mem_singleton]; omega).trans
      (card_singleton (c + l - d)).le
  rcases h with ⟨h1, h4⟩ | ⟨h3, h3'⟩
  · obtain ⟨l, hl⟩ := card_pos.1 (by omega : 0 < #Lc)
    exact good l hl (by have := split l; have := p1 l; have := p2 l; omega)
  · by_cases h4 : 4 ≤ #Ld
    · obtain ⟨l, hl⟩ := card_pos.1 (by omega : 0 < #Lc)
      exact good l hl (by have := split l; have := p1 l; have := p2 l; omega)
    by_contra hno
    have hall : ∀ l ∈ Lc, l ∈ Ld ∧ ∃ r ∈ Ld, d + r = c + l := by
      intro l hl
      have hlt : #(Ld.filter fun r => r ≠ l ∧ d + r ≠ c + l) ≤ 1 := by
        by_contra hge; exact hno (good l hl (by omega))
      have := split l; have := p1 l; have := p2 l
      obtain ⟨r, hr⟩ := card_pos.1 (by omega : 0 < #(Ld.filter fun r => r = l))
      obtain ⟨r', hr'⟩ := card_pos.1 (by omega : 0 < #(Ld.filter fun r => d + r = c + l))
      simp only [mem_filter] at hr hr'
      exact ⟨hr.2 ▸ hr.1, r', hr'.1, hr'.2⟩
    have hsub : Lc ⊆ Ld := fun l hl => (hall l hl).1
    have heq : Lc = Ld := eq_of_subset_of_card_le hsub (by omega)
    have hne : Ld.Nonempty := card_pos.1 (by omega)
    rcases Nat.lt_or_gt_of_ne hcd with hlt | hlt
    · obtain ⟨r, hr, e⟩ := (hall (Ld.min' hne) (heq ▸ Ld.min'_mem hne)).2
      have := Ld.min'_le r hr; omega
    · obtain ⟨r, hr, e⟩ := (hall (Ld.max' hne) (heq ▸ Ld.max'_mem hne)).2
      have := Ld.le_max' r hr; omega

/-- `K_e` with `v` at zero, translated by `q`: centres `c` (one leaf `l`) and `d` (leaves
`r₁, r₂`). -/
structure Ke0OK (Z : Finset ℕ) (L c d l r1 r2 : ℕ) : Prop where
  hc : 1 ≤ c ∧ c ≤ L
  hd : 1 ≤ d ∧ d ≤ L
  hl : 1 ≤ l ∧ l ≤ L + 1
  h1 : 1 ≤ r1 ∧ r1 ≤ L + 1
  h2 : 1 ≤ r2 ∧ r2 ≤ L + 1
  cd : c ≠ d
  lr1 : l ≠ r1
  lr2 : l ≠ r2
  r12 : r1 ≠ r2
  s1 : c + l ≠ d
  s2 : d + r1 ≠ c
  s3 : d + r2 ≠ c
  s4 : c + l ≠ d + r1
  s5 : c + l ≠ d + r2
  zc : c ∉ Z
  zd : d ∉ Z
  zl : c + l ∉ Z
  z1 : d + r1 ∉ Z
  z2 : d + r2 ∉ Z

/-- The reduced `K_e` problem with `1 ∉ Z`: `c = 1`, `d` the largest free value of `[2, L]`. -/
theorem Ke0' (L : ℕ) (Z : Finset ℕ) (h0 : 0 ∉ Z) (h1 : 1 ∉ Z) (hL : #Z + 2 ≤ L)
    (hex : ¬ (Z = Icc 3 L ∧ #Z + 2 = L)) : ∃ c d l r1 r2, Ke0OK Z L c d l r1 r2 := by
  have hg := win_le_card Z 2 L
  obtain ⟨d, hd2, hdL, hdZ, hdmax⟩ := exists_maxfree Z 2 L (by omega)
  have f1 := leaf_cnt' (L + 1) 1 2 (L + 2) (insert d Z) rfl (by omega)
  have f2 := win_insert Z d 2 (L + 2)
  have f3 := win_split Z 2 L (L + 2)
  have f4 := leaf_cnt (L + 1) d Z
  have f5 := win_split Z (d + 1) L (d + (L + 1))
  have f6 := win_le_len Z (d + 1) L
  have f7 := win_disj Z 2 L (L + 1) (d + (L + 1)) (by omega)
  have f8 := win_full Z (d + 1) L hdmax
  have f9 := win_mono Z (a := d + 1) (b := L) (a' := 2) (b' := L) (by omega) le_rfl
  have f10 := win_mono Z (a := L + 1) (b := L + 2) (a' := L + 1) (b' := d + (L + 1)) le_rfl
    (by omega)
  have f11 := win_le_len Z (L + 1) (L + 2)
  set Lc := (Icc 1 (L + 1)).filter fun x => 1 + x ∉ insert d Z with hLc
  set Ld := (Icc 1 (L + 1)).filter fun x => d + x ∉ Z with hLd
  by_cases hsz : (1 ≤ #Lc ∧ 4 ≤ #Ld) ∨ (3 ≤ #Lc ∧ 3 ≤ #Ld)
  · obtain ⟨l, hl, r1, hr1, r2, hr2, h12, hl1, hl2, hs1, hs2⟩ :=
      three_lists (c := 1) (d := d) (by omega) hsz
    simp only [hLc, hLd, mem_filter, mem_Icc, mem_insert, not_or] at hl hr1 hr2
    exact ⟨1, d, l, r1, r2, ⟨le_rfl, by omega⟩, ⟨by omega, hdL⟩, hl.1, hr1.1, hr2.1, by omega, hl1,
      hl2, h12, hl.2.1, by omega, by omega, hs1, hs2, h1, hdZ, hl.2.2, hr1.2, hr2.2⟩
  · have key : d = 2 + #(win Z (L + 1) (L + 2)) ∧
        #(win Z (L + 1) (L + 2)) = #(win Z (L + 1) (d + (L + 1))) ∧
        #(win Z 2 L) + d = L ∧ #Z + 2 = L := by omega
    rcases Nat.eq_zero_or_pos #(win Z (L + 1) (L + 2)) with h | h
    · exact absurd ⟨Icc_eq_of (fun x h3 hx => hdmax x (by omega) hx) (by omega), key.2.2.2⟩ hex
    · have h2Z : 2 ∉ Z := by
        intro h2
        have e1 := win_split_ge Z (a := 2) (b := 2) (c := L) (by omega) (by omega)
        have e2 := win_pos (a := 2) (b := 2) h2 le_rfl le_rfl
        have e3 := win_mono Z (a := d + 1) (b := L) (a' := 2 + 1) (b' := L) (by omega) le_rfl
        omega
      have hhi : ∀ x, d + L ≤ x → x ≤ d + L + 1 → x ∉ Z := by
        intro x hx1 hx2 hx
        have e1 := win_split_ge Z (a := L + 1) (b := L + 2) (c := d + (L + 1)) (by omega)
          (by omega)
        have e2 := win_pos (a := L + 2 + 1) (b := d + (L + 1)) hx (by omega) (by omega)
        omega
      refine ⟨1, d, 1, L, L + 1, ⟨le_rfl, by omega⟩, ⟨by omega, hdL⟩, ⟨le_rfl, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, le_rfl⟩, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, h1, hdZ, h2Z, hhi _ le_rfl (by omega),
        hhi _ (by omega) (by omega)⟩

theorem up_zero {Z : Finset ℕ} (h0 : 0 ∉ Z) : up Z 0 = Z := by
  ext x; rw [mem_up]; constructor
  · rintro ⟨-, h⟩; simpa using h
  · intro h; exact ⟨Nat.pos_of_ne_zero fun e => h0 (e ▸ h), by simpa using h⟩

/-- The reduced `K_e` problem: solvable unless `Z = [3, L]` with `L = #Z + 2`. -/
theorem Ke0 (L : ℕ) (Z : Finset ℕ) (h0 : 0 ∉ Z) (hL : #Z + 2 ≤ L)
    (hex : ¬ (Z = Icc 3 L ∧ #Z + 2 = L)) : ∃ c d l r1 r2, Ke0OK Z L c d l r1 r2 := by
  set f := nf Z 1 with hfdef
  have hf : f ∉ Z := nf_notMem Z 1
  have hf1 : 1 ≤ f := le_nf Z 1
  have hlow : ∀ x, 1 ≤ x → x < f → x ∈ Z := fun x h1 h2 => nf_min Z h1 h2
  have hcu := card_up Z (f - 1)
  have hsub : Ico 1 f ⊆ Z.filter (· ≤ f - 1) := fun x hx => by
    simp only [mem_Ico] at hx; simp only [mem_filter]; exact ⟨hlow x hx.1 hx.2, by omega⟩
  have hcl := card_le_card hsub
  rw [Nat.card_Ico] at hcl
  have h0' : 0 ∉ up Z (f - 1) := fun h => by have := (mem_up.1 h).1; omega
  have h1' : 1 ∉ up Z (f - 1) := fun h => hf (by have := (mem_up.1 h).2; rwa [show 1 + (f - 1) = f
    by omega] at this)
  by_cases hx : up Z (f - 1) = Icc 3 (L + 1 - f) ∧ #(up Z (f - 1)) + 2 = L + 1 - f
  · have hZ : ∀ g ∈ Z, g < f ∨ (f + 2 ≤ g ∧ g ≤ L) := by
      intro g hg
      rcases Nat.lt_or_ge g f with h | h
      · exact Or.inl h
      · have := (mem_up (Z := Z) (q := f - 1) (x := g - (f - 1))).2 ⟨by omega,
          by rwa [Nat.sub_add_cancel (by omega)]⟩
        rw [hx.1, mem_Icc] at this; omega
    rcases Nat.lt_or_ge f 2 with hf2 | hf2
    · have hf1' : f = 1 := by omega
      rw [hf1', Nat.sub_self, up_zero h0] at hx
      exact absurd ⟨by rw [hx.1, Nat.add_sub_cancel], by omega⟩ hex
    · refine ⟨f, f + 1, L - 1, L, L + 1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, le_rfl⟩, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, hf, ?_, ?_, ?_, ?_⟩ <;>
        intro h <;> rcases hZ _ h with e | e <;> omega
  · obtain ⟨c, d, l, r1, r2, k⟩ := Ke0' (L + 1 - f) (up Z (f - 1)) h0' h1' (by omega) hx
    have hc := k.hc; have hd := k.hd; have hl := k.hl; have h1 := k.h1; have h2 := k.h2
    have hcd := k.cd; have s1 := k.s1; have s2 := k.s2; have s3 := k.s3; have s4 := k.s4
    have s5 := k.s5
    refine ⟨c + (f - 1), d + (f - 1), l, r1, r2, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨hl.1, by omega⟩, ⟨h1.1, by omega⟩, ⟨h2.1, by omega⟩, by omega, k.lr1, k.lr2, k.r12,
      by omega, by omega, by omega, by omega, by omega, fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_, fun h => ?_⟩
    · exact notin_up k.zc (by omega) _ h rfl
    · exact notin_up k.zd (by omega) _ h rfl
    · exact notin_up k.zl (by omega) _ h (by omega)
    · exact notin_up k.z1 (by omega) _ h (by omega)
    · exact notin_up k.z2 (by omega) _ h (by omega)

/-- `K⁺` with the extra leaf at a centre (`source/fifth/proof.tex` Thm 12, `d₂ = 2`). -/
theorem coreKe_aux : ∀ (k q : ℕ) (Z : Finset ℕ), #Z = k → ¬ Exc .Ke q Z →
    ∃ ps, WOK Shp.Ke.word Shp.Ke.sd q Z (3 + #Z) (4 + #Z) ps := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro q Z hk hex
  by_cases h0 : 0 ∈ Z
  · have hc := card_dn_one h0
    by_cases hex' : Exc .Ke q (dn Z 1)
    · obtain ⟨rfl, hZ'⟩ := hex'
      rcases hZ' with hZ' | ⟨h, -⟩
      · have hZ : Z = {0} := by
          ext z; simp only [mem_singleton]
          constructor
          · intro hz; by_contra hz0
            have : z - 1 ∈ dn Z 1 := mem_dn.2 (by rwa [Nat.sub_add_cancel (by omega)])
            rw [hZ'] at this; simp at this
          · rintro rfl; exact h0
        subst hZ
        exact ⟨_, wok_of_chk (Zl := [0]) (ps := [0, 1, 1, 3, 2, 3, 4]) (by decide) _ (by simp)⟩
      · exact absurd h (by decide)
    · exact wok_R0 Shp.Ke.sideOK h0 (ih _ (by omega) q (dn Z 1) rfl hex')
  · have hcu := card_up Z q
    have h0u : 0 ∉ up Z q := fun h => by have := (mem_up.1 h).1; omega
    by_cases hx : up Z q = Icc 3 (#Z + 2) ∧ #(up Z q) + 2 = #Z + 2
    · have hall := up_all (Z := Z) (q := q) (by omega)
      have hZ : ∀ z ∈ Z, q + 3 ≤ z ∧ z ≤ q + #Z + 2 := fun z hz => by
        have := (mem_up (Z := Z) (q := q) (x := z - q)).2 ⟨by have := hall z hz; omega,
          by rwa [Nat.sub_add_cancel (hall z hz).le]⟩
        rw [hx.1, mem_Icc] at this; omega
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · have hZe : Z = Icc 3 (#Z + 2) := Icc_eq_of (fun x h1 h2 => by
            have := hx.1 ▸ (mem_Icc.2 ⟨h1, h2⟩ : x ∈ Icc 3 (#Z + 2))
            rw [mem_up] at this; simpa using this.2) (by omega)
        rcases (by omega : #Z = 0 ∨ #Z = 1 ∨ 2 ≤ #Z) with h | h | h
        · exact absurd ⟨rfl, Or.inl (card_eq_zero.1 h)⟩ hex
        · rw [h] at hZe; rw [hZe]
          exact ⟨_, wok_of_chk (Zl := [3]) (ps := [0, 4, 3, 1, 3, 0, 1]) (by decide) _ (by simp)⟩
        · refine ⟨_, wok_of_Ke (x1 := 1) (x2 := 1) (x3 := #Z + 2) (x4 := #Z + 3) (x5 := 3)
            (x6 := 4) ?_⟩
          constructor
          all_goals try omega
          intro z hz; have := hZ z hz; omega
      · refine ⟨_, wok_of_Ke (x1 := 1) (x2 := q + 1) (x3 := q + #Z + 2) (x4 := 0) (x5 := 2)
          (x6 := 3) ?_⟩
        constructor
        all_goals try omega
        intro z hz; have := hZ z hz; omega
    · obtain ⟨c, d, l, r1, r2, kk⟩ := Ke0 (#Z + 2) (up Z q) h0u (by omega) hx
      have hc := kk.hc; have hd := kk.hd; have hl := kk.hl; have h1 := kk.h1; have h2 := kk.h2
      have hcd := kk.cd; have lr1 := kk.lr1; have lr2 := kk.lr2; have r12 := kk.r12
      have s1 := kk.s1; have s2 := kk.s2; have s3 := kk.s3; have s4 := kk.s4; have s5 := kk.s5
      refine ⟨_, wok_of_Ke (x1 := 0) (x2 := c + q) (x3 := d + q) (x4 := l) (x5 := r1)
        (x6 := r2) ?_⟩
      constructor
      all_goals try omega
      intro z hz
      have n1 := notin_up kk.zc (by omega) z hz
      have n2 := notin_up kk.zd (by omega) z hz
      have n3 := notin_up kk.zl (by omega) z hz
      have n4 := notin_up kk.z1 (by omega) z hz
      have n5 := notin_up kk.z2 (by omega) z hz
      have : z ≠ 0 := fun e => h0 (e ▸ hz)
      omega

theorem coreKe : Core .Ke := fun q Z hex => coreKe_aux _ q Z rfl hex

theorem card_win_dn_le (Z : Finset ℕ) (s a b : ℕ) :
    #(win (dn Z s) a b) ≤ #(win Z (a + s) (b + s)) := by
  refine card_le_card_of_injOn (· + s) (fun x hx => ?_) (fun x _ y _ e => by simpa using e)
  simp only [win, coe_filter, Set.mem_setOf_eq, mem_dn] at hx ⊢
  exact ⟨hx.1, by omega, by omega⟩

theorem free_cnt (Z : Finset ℕ) (a b : ℕ) :
    b + 1 - a ≤ #((Icc a b).filter (· ∉ Z)) + #(win Z a b) := by
  have hsub : Icc a b ⊆ (Icc a b).filter (· ∉ Z) ∪ win Z a b := by
    intro x hx
    by_cases h : x ∈ Z
    · simp only [mem_Icc] at hx; exact mem_union_right _ (by simp only [win, mem_filter]; exact ⟨h, hx⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  rwa [Nat.card_Icc] at this

theorem win_disj3 (Z : Finset ℕ) (a b c d e f : ℕ) (h1 : b < c) (h2 : d < e) (h3 : b < e) :
    #(win Z a b) + #(win Z c d) + #(win Z e f) ≤ #Z := by
  have hd : Disjoint (win Z a b) (win Z c d) := disjoint_left.2 fun x hx hx' => by
    simp only [win, mem_filter] at hx hx'; omega
  have hd' : Disjoint (win Z a b ∪ win Z c d) (win Z e f) := disjoint_left.2 fun x hx hx' => by
    simp only [win, mem_filter, mem_union] at hx hx'; omega
  rw [← card_union_of_disjoint hd, ← card_union_of_disjoint hd']
  exact card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _))

/-- `B` (`source/fifth/proof.tex` Lemma `double`, l.614–683, the case where the single parent's
child receives the leaf): the double parent at zero, the single parent at the least free value
`y ≥ 1`, its child `m` as large as possible, the two bare children free values in
`[max(q+1, y+1), m)`; at `q = 0` with one such value the two special placements of the lemma. -/
theorem coreB_aux : ∀ (k q : ℕ) (Z : Finset ℕ), #Z = k → ¬ Exc .B q Z →
    ∃ ps, WOK Shp.B.word Shp.B.sd q Z (4 + #Z) (3 + #Z) ps := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro q Z hk hex
  by_cases h0 : 0 ∈ Z
  · have hc := card_dn_one h0
    by_cases hex' : Exc .B q (dn Z 1)
    · obtain ⟨rfl, hZ'⟩ := hex'
      rcases hZ' with hZ' | ⟨h, -⟩
      · have hZ : Z = {0} := by
          ext z; simp only [mem_singleton]
          constructor
          · intro hz; by_contra hz0
            have : z - 1 ∈ dn Z 1 := mem_dn.2 (by rwa [Nat.sub_add_cancel (by omega)])
            rw [hZ'] at this; simp at this
          · rintro rfl; exact h0
        subst hZ
        exact ⟨_, wok_of_chk (Zl := [0]) (ps := [0, 1, 2, 2, 3, 4, 3]) (by decide) _ (by simp)⟩
      · exact absurd h (by decide)
    · exact wok_R0 Shp.B.sideOK h0 (ih _ (by omega) q (dn Z 1) rfl hex')
  · set y := nf Z 1 with hydef
    have hy : y ∉ Z := nf_notMem Z 1
    have hy1 : 1 ≤ y := le_nf Z 1
    have hlow : ∀ x, 1 ≤ x → x < y → x ∈ Z := fun x h1 h2 => nf_min Z h1 h2
    have wl : y - 1 ≤ #(win Z 1 (y - 1)) := by
      have := win_full Z 1 (y - 1) fun x h1 h2 => hlow x h1 (by omega)
      omega
    set M := q + #Z + 3 with hM
    have e1 := card_win_dn_le Z y (q + 1) M
    have e2 := win_disj Z 1 (y - 1) (q + 1 + y) (M + y) (by omega)
    obtain ⟨m, hm1, hmM, hmZ, hmmax⟩ := exists_maxfree (dn Z y) (q + 1) M (by omega)
    have hmZ' : m + y ∉ Z := fun h => hmZ (mem_dn.2 h)
    have whi : M - m ≤ #(win Z (m + 1 + y) (M + y)) := by
      have := win_full Z (m + 1 + y) (M + y) fun x h1 h2 => by
        have := mem_dn.1 (hmmax (x - y) (by omega) (by omega))
        rwa [Nat.sub_add_cancel (by omega)] at this
      omega
    set lo := max (q + 1) (y + 1) with hlo
    have fA := free_cnt Z lo (m - 1)
    have w3 := win_disj3 Z 1 (y - 1) lo (m - 1) (m + 1 + y) (M + y) (by omega) (by omega) (by omega)
    set FA := (Icc lo (m - 1)).filter (· ∉ Z) with hFA
    have hFAm : ∀ x ∈ FA, lo ≤ x ∧ x ≤ m - 1 ∧ x ∉ Z := fun x hx => by
      simp only [hFA, mem_filter, mem_Icc] at hx; exact ⟨hx.1.1, hx.1.2, hx.2⟩
    by_cases hA2 : 2 ≤ #FA
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < #FA)
      have ha' := hFAm a ha; have hb' := hFAm b hb
      have f1 := leaf_cnt (#Z + 2 - y) (m + y) Z
      have f2 := win_disj Z 1 (y - 1) (m + y + 1) (m + y + (#Z + 2 - y)) (by omega)
      obtain ⟨x, hx⟩ := card_pos.1 (by omega :
        0 < #((Icc 1 (#Z + 2 - y)).filter fun x => m + y + x ∉ Z))
      simp only [mem_filter, mem_Icc] at hx
      refine ⟨_, wok_of_B (x1 := 0) (x2 := y) (x3 := a) (x4 := b) (x5 := m) (x6 := y + x) ?_⟩
      constructor
      all_goals try omega
      intro z hz
      have n0 : z ≠ 0 := fun e => h0 (e ▸ hz)
      have n1 : z ≠ y := fun e => hy (e ▸ hz)
      have n2 : z ≠ a := fun e => ha'.2.2 (e ▸ hz)
      have n3 : z ≠ b := fun e => hb'.2.2 (e ▸ hz)
      have n4 : z ≠ m + y := fun e => hmZ' (e ▸ hz)
      have n5 : z ≠ m + y + x := fun e => hx.2 (e ▸ hz)
      omega
    · -- `q = 0` and exactly one free value `A₀` in `[y + 1, m)`; all guards accounted for
      have hq : q = 0 := by omega
      obtain ⟨A0, hA0⟩ := card_pos.1 (by omega : 0 < #FA)
      have hA0' := hFAm A0 hA0
      have tight : #(win Z 1 (y - 1)) + #(win Z lo (m - 1)) + #(win Z (m + 1 + y) (M + y)) = #Z ∧
          #(win Z 1 (y - 1)) = y - 1 ∧ #(win Z lo (m - 1)) + 2 + y = m ∧ lo = y + 1 := by
        omega
      have hmZm : m ∉ Z := by
        intro hm
        have g1 := win_split_ge Z (a := lo) (b := m - 1) (c := m) (by omega) (by omega)
        have g2 := win_pos (a := m - 1 + 1) (b := m) hm (by omega) le_rfl
        have g3 := win_disj3 Z 1 (y - 1) lo m (m + 1 + y) (M + y) (by omega) (by omega) (by omega)
        omega
      rcases Nat.lt_or_ge m M with hmlt | hmge
      · have hm1Z : m + 1 ∉ Z := by
          intro hm
          have g1 := win_split_ge Z (a := lo) (b := m - 1) (c := m + 1) (by omega) (by omega)
          have g2 := win_pos (a := m - 1 + 1) (b := m + 1) hm (by omega) le_rfl
          have g3 := win_disj3 Z 1 (y - 1) lo (m + 1) (m + 1 + y) (M + y) (by omega) (by omega) (by omega)
          omega
        have f1 := leaf_cnt (#Z + 2) (m + 1) (insert (m + 1 + y) Z)
        have f2 := win_insert Z (m + 1 + y) (m + 1 + 1) (m + 1 + (#Z + 2))
        have f3 := win_disj3 Z 1 (y - 1) lo (m - 1) (m + 1 + 1) (m + 1 + (#Z + 2)) (by omega)
          (by omega) (by omega)
        obtain ⟨s, hs⟩ := card_pos.1 (by omega :
          0 < #((Icc 1 (#Z + 2)).filter fun x => m + 1 + x ∉ insert (m + 1 + y) Z))
        simp only [mem_filter, mem_Icc, mem_insert, not_or] at hs
        refine ⟨_, wok_of_B (x1 := y) (x2 := 0) (x3 := A0 - y) (x4 := m - y) (x5 := m + 1)
          (x6 := s) ?_⟩
        constructor
        all_goals try omega
        intro z hz
        have n0 : z ≠ 0 := fun e => h0 (e ▸ hz)
        have n1 : z ≠ y := fun e => hy (e ▸ hz)
        have n2 : z ≠ A0 := fun e => hA0'.2.2 (e ▸ hz)
        have n3 : z ≠ m := fun e => hmZm (e ▸ hz)
        have n4 : z ≠ m + 1 := fun e => hm1Z (e ▸ hz)
        have n5 : z ≠ m + 1 + s := fun e => hs.2.2 (e ▸ hz)
        omega
      · have hmM' : m = M := by omega
        have hk1 : 1 ≤ #Z := by
          by_contra h
          exact hex ⟨hq, Or.inl (card_eq_zero.1 (by omega))⟩
        have hbig : ∀ g ∈ Z, g < M := by
          intro g hg
          by_contra hge
          have g1 := win_pos (a := M) (b := g) hg (by omega) le_rfl
          have g3 := win_disj3 Z 1 (y - 1) lo (m - 1) M g (by omega) (by omega) (by omega)
          omega
        refine ⟨_, wok_of_B (x1 := 0) (x2 := A0) (x3 := y) (x4 := M) (x5 := M - 1)
          (x6 := if A0 = 2 then 3 else 2) ?_⟩
        constructor
        all_goals try first | omega | (split_ifs <;> omega)
        intro z hz
        have n0 : z ≠ 0 := fun e => h0 (e ▸ hz)
        have n1 : z ≠ y := fun e => hy (e ▸ hz)
        have n2 : z ≠ A0 := fun e => hA0'.2.2 (e ▸ hz)
        have := hbig z hz
        split_ifs <;> omega

theorem coreB : Core .B := fun q Z hex => coreB_aux _ q Z rfl hex

/-- `D`, a new root over `K` (`source/fifth/proof.tex` Lemma `prefix` with `a = 0`): the child at
`y`, `K` at zero holes with its root side translated by `y` and its other side by `q + 1`. -/
theorem D_of_K {q y k : ℕ} {Z ZK : Finset ℕ} {XK YK v c d l r : ℕ}
    (hK : KPl 0 ZK XK YK v c d l r) (hX : y + XK ≤ 3 + k) (hY : YK ≤ 3 + k) (hy : y ∉ Z)
    (hZ : ∀ g ∈ Z, y + q + 1 ≤ g → g - (y + q + 1) ∈ ZK) :
    DPl q Z (4 + k) (3 + k) y (v + q + 1) (c + y) (d + y) (l + q + 1) (r + q + 1) := by
  constructor
  all_goals try first | omega | (have := hK.r1; omega) | (have := hK.r2; omega) | (have := hK.r3; omega) | (have := hK.r4; omega) | (have := hK.r5; omega) | (have := hK.i1_4; omega) | (have := hK.i1_5; omega) | (have := hK.i2_3; omega) | (have := hK.i4_5; omega) | (have := hK.s1_2; omega) | (have := hK.s1_3; omega) | (have := hK.s1_4; omega) | (have := hK.s1_5; omega) | (have := hK.s2_3; omega) | (have := hK.s2_4; omega) | (have := hK.s2_5; omega) | (have := hK.s3_4; omega) | (have := hK.s3_5; omega) | (have := hK.s4_5; omega)
  intro g hg
  have hgy : g ≠ y := fun e => hy (e ▸ hg)
  rcases Nat.lt_or_ge g (y + q + 1) with h | h
  · omega
  · have := hK.z _ (hZ g hg h); omega

theorem coreD : Core .D := by
  intro q Z hex
  set y := nf Z 0 with hydef
  have hy : y ∉ Z := nf_notMem Z 0
  have hlow : ∀ x < y, x ∈ Z := fun x hx => nf_min Z (Nat.zero_le _) hx
  have hcard := card_low_dn hlow (show y ≤ y + q + 1 by omega)
  have hZK : ∀ g ∈ Z, y + q + 1 ≤ g → g - (y + q + 1) ∈ dn Z (y + q + 1) := fun g hg h =>
    mem_dn.2 (by rwa [Nat.sub_add_cancel h])
  have hA : Shp.K.Ac = 3 := rfl
  have hB : Shp.K.Bc = 3 := rfl
  by_cases hE : Exc .K 0 (dn Z (y + q + 1))
  · by_cases hsl : y + #(dn Z (y + q + 1)) < #Z
    · obtain ⟨ps, hps⟩ := wok_colI coreK' 0 (dn Z (y + q + 1))
      have hK := KP_of_wok hps
      exact ⟨_, wok_of_D (D_of_K hK (by omega) (by omega) hy hZK)⟩
    · have ht := tight_low hlow (show y ≤ y + q + 1 by omega) (by omega)
      obtain ⟨-, hE⟩ := hE
      set j := #(dn Z (y + q + 1)) with hjdef
      have hZ' : ∀ g ∈ Z, g < y ∨ (g = y + q + 4 ∧ 1 ≤ j) ∨ (g = y + q + 5 ∧ j = 2) := by
        intro g hg
        rcases ht g hg with h | h
        · exact Or.inl h
        · have hm := hZK g hg h
          rcases hE with e | ⟨-, e | e⟩ <;> rw [e] at hm <;> rw [hjdef, e] <;> simp at hm ⊢ <;>
            omega
      have hj : j ≤ 2 := by
        rw [hjdef]; rcases hE with e | ⟨-, e | e⟩ <;> rw [e] <;> decide
      have hqy : j = 0 → 0 < q + y := by
        intro hj0
        by_contra h0
        refine hex ⟨by omega, Or.inl (eq_empty_of_forall_notMem fun g hg => ?_)⟩
        rcases hZ' g hg with h | h | h <;> omega
      have row : ∀ x1 x2 x3 x4 x5 x6 : ℕ, DPl q Z (4 + #Z) (3 + #Z) x1 x2 x3 x4 x5 x6 →
          ∃ ps, WOK Shp.D.word Shp.D.sd q Z (Shp.D.Ac + #Z) (Shp.D.Bc + #Z) ps :=
        fun _ _ _ _ _ _ h => ⟨_, wok_of_D h⟩
      have hzc : ∀ x1 x2 x3 x4 x5 x6 : ℕ, (∀ g, g < y ∨ (g = y + q + 4 ∧ 1 ≤ j) ∨
          (g = y + q + 5 ∧ j = 2) →
          g ≠ x1 ∧ g ≠ x2 + x1 ∧ g ≠ x3 + x2 ∧ g ≠ x4 + x2 ∧ g ≠ x5 + x3 ∧ g ≠ x6 + x4) →
          ∀ g ∈ Z, g ≠ x1 ∧ g ≠ x2 + x1 ∧ g ≠ x3 + x2 ∧ g ≠ x4 + x2 ∧ g ≠ x5 + x3 ∧ g ≠ x6 + x4 :=
        fun _ _ _ _ _ _ h g hg => h g (hZ' g hg)
      rcases (by omega : j = 0 ∨ (j = 1 ∧ q = 0) ∨ (j = 1 ∧ 0 < q) ∨ j = 2) with h | h | h | h
      · have := hqy h
        refine row (y + 1) (q + y + 2) y (y + 2) (q + y + 1) (q + y + 3) ⟨?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hzc _ _ _ _ _ _ fun g hg => ?_⟩
        all_goals omega
      · refine row (y + 2) 3 y (y + 3) 1 4 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hzc _ _ _ _ _ _ fun g hg => ?_⟩
        all_goals omega
      · refine row (y + 1) (q + 2) y (y + 3) (q + 1) (q + 3) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hzc _ _ _ _ _ _ fun g hg => ?_⟩
        all_goals omega
      · refine row (y + 1) (q + 5) (y + 2) (y + 4) (q + 1) (q + 4) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hzc _ _ _ _ _ _ fun g hg => ?_⟩
        all_goals omega
  · obtain ⟨ps, hps⟩ := coreK' 0 (dn Z (y + q + 1)) hE
    have hK := KP_of_wok hps
    exact ⟨_, wok_of_D (D_of_K hK (by omega) (by omega) hy hZK)⟩

/-- Compact lengths `(Ac + k, Bc + k)` outside the exceptions. -/
theorem core (κ : Shp) (hκ : κ ≠ .P) : Core κ := by
  cases κ
  · exact absurd rfl hκ
  · exact coreK'
  · exact coreKt
  · exact coreKT
  · exact coreKe
  · exact coreB
  · exact coreD

/-! ## The unit interfaces -/

section Units

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem unit_c_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (x : V) (κ : Shp)
    (hκ : κ ≠ .P) (h : IsShape T x κ.word) :
    ProfOn T.par col (fun q _ => 1 ≤ q) (T.desc x) x (κ.Ac + ·) (κ.Bc + ·) := by
  intro q Z hq
  obtain ⟨ps, hps⟩ := core κ hκ q Z (fun e => by have := e.1; omega)
  exact fit_of_wok hcol h κ.sideOK hps

theorem unit_I_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (x : V) (κ : Shp)
    (h : IsShape T x κ.word) : UProf T.par col (T.desc x) x κ.A1 κ.B1 := by
  intro q Z _
  show ∃ pos, FitQ T.par col (T.desc x) x q Z (κ.A1 + #Z) (κ.B1 + #Z) pos
  by_cases hP : κ = .P
  · subst hP
    obtain ⟨ps, hps⟩ := coreP q Z
    exact fit_of_wok hcol h Shp.P.sideOK hps
  have hA : κ.A1 = κ.Ac + 1 := by cases κ <;> simp_all [Shp.A1, Shp.Ac]
  have hB : κ.B1 = κ.Bc := by cases κ <;> simp_all [Shp.B1, Shp.Bc]
  obtain ⟨ps, hps⟩ := wok_colI (core κ hP) q Z
  rw [hA, hB]
  exact fit_of_wok hcol h κ.sideOK hps

theorem unit_II_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (x : V) (κ : Shp)
    (h : IsShape T x κ.word) : UProf T.par col (T.desc x) x κ.A2 κ.B2 := by
  intro q Z _
  show ∃ pos, FitQ T.par col (T.desc x) x q Z (κ.A2 + #Z) (κ.B2 + #Z) pos
  by_cases hP : κ = .P
  · subst hP
    obtain ⟨ps, hps⟩ := coreP q Z
    exact fit_of_wok hcol h Shp.P.sideOK hps
  have hA : κ.A2 = κ.Ac := by cases κ <;> simp_all [Shp.A2, Shp.Ac]
  have hB : κ.B2 = κ.Bc + 1 := by cases κ <;> simp_all [Shp.B2, Shp.Bc]
  obtain ⟨ps, hps⟩ := wok_colII hP (core κ hP) q Z
  rw [hA, hB]
  exact fit_of_wok hcol h κ.sideOK hps

/-- The short tree of a `J` vertex: its leaves at distinct free values below `y`. -/
theorem short_fit (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u : V} (hJ : JType T u)
    (q : ℕ) (Z : Finset ℕ) (y : ℕ) (ht : tLv T u ≤ free Z y) :
    ∃ p0, FitQ T.par col (piece T u ∅) u q Z 1 y p0 ∧ ∀ v ∈ piece T u ∅, v ≠ u → T.par v = u := by
  classical
  set Lv := (T.ch u).filter fun c => T.ch c = ∅ with hLv
  have hS : ∀ v, v ∈ piece T u ∅ ↔ v = u ∨ v ∈ Lv := by
    intro v
    rw [mem_piece, mem_shortT, hLv, mem_filter]
    constructor
    · rintro ((rfl | ⟨c, hc, h3, hv⟩) | ⟨_, h, _⟩)
      · exact Or.inl rfl
      · have hc0 := hJ c hc h3
        have : v = c := by
          rcases (RTree.mem_desc_iff).1 hv with h | ⟨c', hc', -⟩
          · exact h
          · rw [hc0] at hc'; exact absurd hc' (notMem_empty _)
        subst this; exact Or.inr ⟨hc, hc0⟩
      · exact absurd h (notMem_empty _)
    · rintro (rfl | ⟨hc, hc0⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨v, hc, fun h3 => ch_ne_of_ht3 T h3 hc0, RTree.self_mem_desc v⟩)
  have hLch : ∀ c ∈ Lv, c ≠ T.root ∧ T.par c = u := fun c hc =>
    (RTree.mem_ch).1 (mem_filter.1 hc).1
  have hLcol : ∀ c ∈ Lv, col c ≠ col u := fun c hc => by
    have := hcol c (hLch c hc).1; rw [(hLch c hc).2] at this; exact Ne.symm this
  have huL : u ∉ Lv := fun h => RTree.par_ne_self (hLch u h).1 (hLch u h).2
  obtain ⟨e⟩ : Nonempty (Lv ↪ ((range y).filter (· ∉ Z))) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_coe]; exact ht)
  let p0 : V → ℕ := fun v => if h : v ∈ Lv then (e ⟨v, h⟩ : ℕ) else 0
  have hp0 : ∀ v (h : v ∈ Lv), p0 v = e ⟨v, h⟩ := fun v h => by simp only [p0, dif_pos h]
  have hp0r : ∀ v ∈ Lv, p0 v < y ∧ p0 v ∉ Z := fun v h => by
    have := (e ⟨v, h⟩).2
    rw [mem_filter, mem_range] at this
    rw [hp0 v h]; exact this
  have hp0i : ∀ v ∈ Lv, ∀ w ∈ Lv, p0 v = p0 w → v = w := fun v hv w hw hp => by
    rw [hp0 v hv, hp0 w hw] at hp
    exact congrArg Subtype.val (e.injective (Subtype.ext hp))
  have hu0 : p0 u = 0 := by simp only [p0, dif_neg huL]
  refine ⟨p0, ⟨hu0, fun v hv w hw hc hp => ?_, fun v hv hc hvu => ?_, fun v hv hc => ?_,
    fun v hv w hw hvu hwu hp => ?_, fun v hv hvu => ?_⟩, fun v hv hvu => ?_⟩
  · rcases (hS v).1 hv with rfl | hv <;> rcases (hS w).1 hw with rfl | hw
    · rfl
    · exact absurd hc.symm (hLcol w hw)
    · exact absurd hc (hLcol v hv)
    · exact hp0i v hv w hw hp
  · rcases (hS v).1 hv with h | h
    · exact absurd h hvu
    · exact absurd hc (hLcol v h)
  · rcases (hS v).1 hv with rfl | h
    · exact absurd rfl hc
    · exact (hp0r v h).1
  · have hv' := ((hS v).1 hv).resolve_left hvu
    have hw' := ((hS w).1 hw).resolve_left hwu
    rw [(hLch v hv').2, (hLch w hw').2] at hp
    exact hp0i v hv' w hw' (by omega)
  · have hv' := ((hS v).1 hv).resolve_left hvu
    rw [(hLch v hv').2, hu0, Nat.add_zero]; exact (hp0r v hv').2
  · exact (hLch v (((hS v).1 hv).resolve_left hvu)).2

theorem piece_single (u x : V) : piece T u {x} = piece T u ∅ ∪ T.desc x := by
  rw [← piece_insert]; rfl

/-- A placement of the piece `u` + leaves + `x` from a word placement of `u` followed by the branch
of `x`, with the leaves at `0, …, t - 1` below everything else on their side. -/
theorem fit_J_word (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u x : V} (hJ : JType T u)
    (hx : x ∈ memb T u) {w : List ℕ} (hs : IsShape T x w) {sd : List Bool}
    (hsd : SideOK (0 :: w.map (· + 1)) sd) {q : ℕ} {Z : Finset ℕ} {X Y : ℕ} {ps : List ℕ}
    (h : WOK (0 :: w.map (· + 1)) sd q Z X Y ps)
    (hlo : ∀ j ≤ w.length + 1, sd.getD j false = true → tLv T u ≤ ps.getD j 0)
    (hsum : ∀ i < w.length + 1,
      tLv T u ≤ ps.getD (i + 1) 0 + ps.getD ((0 :: w.map (· + 1)).getD i 0) 0)
    (hZ : ∀ z ∈ Z, tLv T u ≤ z) (hY : tLv T u ≤ Y) (hX : 1 ≤ X) :
    ∃ pos, FitQ T.par col (piece T u {x}) u q Z X Y pos := by
  classical
  obtain ⟨hP0, hP1, hpx, hcx, hd⟩ := memb_data T col hcol (W := ∅) (empty_subset _) hx
    (notMem_empty x)
  obtain ⟨f, hf0, hfi, hfd, hfp⟩ := hs
  set t := tLv T u with htdef
  set n := w.length with hn
  have hux : u ∉ T.desc x := disjoint_left.1 hd ((mem_piece T).2 (Or.inl
    ((mem_shortT T).2 (Or.inl rfl))))
  have hfm : ∀ j < n + 1, f j ∈ T.desc x := fun j hj => by
    rw [hfd]; exact mem_image_of_mem f (mem_range.2 hj)
  let g : ℕ → V := fun m => if m = 0 then u else f (m - 1)
  have hg0 : g 0 = u := by simp [g]
  have hgs : ∀ j, g (j + 1) = f j := fun j => by simp [g]
  have hlen : (0 :: w.map (· + 1)).length = n + 1 := by simp [hn]
  have hgw : ∀ i < n, (w.map (· + 1)).getD i 0 = w.getD i 0 + 1 := by
    intro i hi
    rw [getD_of_lt _ (by simpa using hi), getD_of_lt _ hi, List.getElem_map]
  have hPD : IsPiece T.par col (insert u (T.desc x)) u := by
    refine ⟨mem_insert_self _ _, fun v hv hvu => ?_, fun v hv hvu => ?_⟩
    · have hv' := (mem_insert.1 hv).resolve_left hvu
      by_cases hvx : v = x
      · rw [hvx, hpx]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (hP1.par_mem v hv' hvx)
    · have hv' := (mem_insert.1 hv).resolve_left hvu
      by_cases hvx : v = x
      · rw [hvx, hpx]; exact hcx.symm
      · exact hP1.par_col v hv' hvx
  have hgi : Set.InjOn g (range ((0 :: w.map (· + 1)).length + 1) : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio, hlen] at ha hb
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · rw [hg0, hgs] at hab; exact absurd (hab ▸ hfm b (by omega)) hux
    · rw [hg0, hgs] at hab; exact absurd (hab ▸ hfm a (by omega)) hux
    · rw [hgs, hgs] at hab
      have := hfi (by simp; omega) (by simp; omega) hab
      omega
  have hgd : insert u (T.desc x) = (range ((0 :: w.map (· + 1)).length + 1)).image g := by
    ext v
    simp only [mem_insert, mem_image, mem_range, hlen]
    constructor
    · rintro (rfl | hv)
      · exact ⟨0, by omega, hg0⟩
      · rw [hfd] at hv
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
        exact ⟨j + 1, by simp at hj; omega, hgs j⟩
    · rintro ⟨j, hj, rfl⟩
      rcases j with _ | j
      · exact Or.inl hg0
      · rw [hgs]; exact Or.inr (hfm j (by omega))
  have hgp : ∀ i < (0 :: w.map (· + 1)).length,
      T.par (g (i + 1)) = g ((0 :: w.map (· + 1)).getD i 0) := by
    intro i hi
    rw [hlen] at hi
    rcases i with _ | i
    · simp only [List.getD_cons_zero, hgs, hf0, hg0, hpx]
    · rw [List.getD_cons_succ, hgw i (by omega), hgs, hgs, hfp i (by omega)]
  obtain ⟨pD, hD, hidx⟩ := fit_of_wok_on hPD hg0 hgi hgd hgp hsd h
  rw [hlen] at hidx
  have hfree : t ≤ free Z t := by
    have h1 := free_add_card Z t
    have h2 : Z.filter (· < t) = ∅ := filter_eq_empty_iff.2 fun z hz => by
      have := hZ z hz; omega
    rw [h2, card_empty] at h1; omega
  obtain ⟨p0, h0, hpar⟩ := short_fit T col hcol hJ q Z t hfree
  let pos : V → ℕ := fun v => if v ∈ T.desc x then pD v else p0 v
  have e0 : ∀ v ∈ piece T u ∅, pos v = p0 v := fun v hv => by
    simp only [pos, if_neg (disjoint_left.1 hd hv)]
  have e1 : ∀ v ∈ T.desc x, pos v = pD v := fun v hv => by simp only [pos, if_pos hv]
  have hS0u : u ∈ piece T u ∅ := hP0.mem
  have hpu : pos u = 0 := by rw [e0 u hS0u, h0.root]
  have hDu : pD u = 0 := hD.root
  have hpp : ∀ v ∈ T.desc x, pos (T.par v) = pD (T.par v) := by
    intro v hv
    by_cases hvx : v = x
    · rw [hvx, hpx, hpu, hDu]
    · exact e1 _ (hP1.par_mem v hv hvx)
  have hmD : ∀ v ∈ T.desc x, v ∈ insert u (T.desc x) := fun v hv => mem_insert_of_mem hv
  have hvu : ∀ v ∈ T.desc x, v ≠ u := fun v hv e => hux (e ▸ hv)
  have hS0col : ∀ v ∈ piece T u ∅, v ≠ u → col v ≠ col u := fun v hv hvu' => by
    have := hP0.par_col v hv hvu'; rw [hpar v hv hvu'] at this; exact Ne.symm this
  have hidx' : ∀ v ∈ T.desc x, ∃ j < n + 1, v = g (j + 1) := fun v hv => by
    rw [hfd] at hv
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
    exact ⟨j, mem_range.1 hj, (hgs j).symm⟩
  rw [piece_single]
  refine ⟨pos, glue (h0.congr hP0 e0) hX hY (fun h => hux h) (fun v hv hvu' => ?_)
    (fun v hv w hw hc hp => ?_) (fun v hv w hw hp => ?_) (fun v hv hc => ?_) (fun v hv hc => ?_)
    (fun v hv => ?_) (fun v hv w hw hc => ?_) (fun v hv hvu' w hw => ?_)⟩
  · rw [e0 v hv, e0 _ (hP0.par_mem v hv hvu')]; exact h0.avoid v hv hvu'
  · rw [e1 v hv, e1 w hw] at hp; exact hD.inj v (hmD v hv) w (hmD w hw) hc hp
  · rw [e1 v hv, e1 w hw, hpp v hv, hpp w hw] at hp
    exact hD.sums v (hmD v hv) w (hmD w hw) (hvu v hv) (hvu w hw) hp
  · rw [e1 v hv]; exact hD.mid v (hmD v hv) hc (hvu v hv)
  · rw [e1 v hv]; exact hD.lt2 v (hmD v hv) hc
  · rw [e1 v hv, hpp v hv]; exact hD.avoid v (hmD v hv) (hvu v hv)
  · rw [e0 v hv, e1 w hw]
    by_cases hvu' : v = u
    · subst hvu'
      rw [h0.root]
      have := hD.mid w (hmD w hw) hc.symm (hvu w hw); omega
    · have hl := h0.lt2 v hv (hS0col v hv hvu')
      obtain ⟨j, hj, rfl⟩ := hidx' w hw
      have hsdj : sd.getD (j + 1) false = true := by
        have := (hidx (j + 1) (by omega)).2
        have hc' : col (g (j + 1)) ≠ col u := hc ▸ hS0col v hv hvu'
        revert this hc'; cases sd.getD (j + 1) false <;> simp
      rw [(hidx (j + 1) (by omega)).1]
      have := hlo (j + 1) (by omega) hsdj
      omega
  · rw [e0 v hv, e0 _ (hP0.par_mem v hv hvu'), hpar v hv hvu', h0.root, e1 w hw, hpp w hw]
    have hl := h0.lt2 v hv (hS0col v hv hvu')
    obtain ⟨j, hj, rfl⟩ := hidx' w hw
    rw [hgp j (by rw [hlen]; omega), (hidx (j + 1) (by omega)).1,
      (hidx _ (by have := (hsd.2 j (by rw [hlen]; omega)).1; omega)).1]
    have := hsum j hj
    omega

/-- The tight `K` case of the compact first member: `u`, its leaves at `0, …, t - 1`, and `K`
placed explicitly. -/
theorem K_J_exc (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u x : V} (hJ : JType T u)
    (hx : x ∈ memb T u) (hs : IsShape T x Shp.K.word) {q k : ℕ} {Z : Finset ℕ}
    (hk : 1 ≤ k ∧ k ≤ 2) (hZ : ∀ z ∈ Z, tLv T u + q + 4 ≤ z ∧ z < tLv T u + q + 4 + k) :
    ∃ pos, FitQ T.par col (piece T u {x}) u q Z (4 + k) (tLv T u + 3 + k) pos := by
  set t := tLv T u with htdef
  have hw : (0 :: Shp.K.word.map (· + 1)) = Shp.D.word := rfl
  have hsd : SideOK (0 :: Shp.K.word.map (· + 1)) Shp.D.sd := by rw [hw]; exact Shp.sideOK .D
  obtain ⟨x1, x2, x3, x4, x5, x6, hD, h1, h3, h4⟩ : ∃ x1 x2 x3 x4 x5 x6,
      DPl q Z (4 + k) (t + 3 + k) x1 x2 x3 x4 x5 x6 ∧ t ≤ x1 ∧ t ≤ x3 ∧ t ≤ x4 := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · refine ⟨t + 2, 3, t, t + 3, 1, 4, ?_, by omega, le_rfl, by omega⟩
        constructor
        all_goals try omega
        intro z hz; have := hZ z hz; omega
      · refine ⟨t + 1, 5, t + 2, t + 4, 1, 4, ?_, by omega, by omega, by omega⟩
        constructor
        all_goals try omega
        intro z hz; have := hZ z hz; omega
    · refine ⟨t + 1, q + 2, t, t + 2 + k, q + 1, q + 3, ?_, by omega, le_rfl, by omega⟩
      constructor
      all_goals try omega
      intro z hz; have := hZ z hz; omega
  have hwok := wok_of_D hD
  rw [← hw] at hwok
  refine fit_J_word T col hcol hJ hx hs hsd hwok (fun j hj hsj => ?_) (fun i hi => ?_)
    (fun z hz => by have := hZ z hz; omega) (by omega) (by omega)
  · simp only [Shp.word, List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp [Shp.sd] at hsj ⊢ <;> omega
  · simp only [Shp.word, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [Shp.word] <;> omega

/-- **Bare first member, compact** (`source/fifth/proof.tex` l.1536–1554): the leaves at the first
`t` free values, the member at the next free value `y` and at `q + 1` on the other side, with the
guards above `y + q + 1` passed down; the tight `K` case explicitly. -/
theorem chain_Jcompact_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hJ : JType T u) (_h2 : 2 ≤ #(memb T u)) (x : V) (hx : x ∈ memb T u) (κ : Shp) (hκ : κ ≠ .P)
    (hs : IsShape T x κ.word) : Chain T col false u {x} (1 + κ.Bc) (tLv T u + κ.Ac) false := by
  refine ⟨fun q Z hqZ => ?_, fun h => absurd h (by decide)⟩
  have hk1 : 1 ≤ #Z := hqZ.1
  suffices hs' : ∃ pos, FitQ T.par col (piece T u {x}) u q Z (1 + κ.Bc + #Z)
      (tLv T u + κ.Ac + #Z) pos by
    obtain ⟨pos, hp⟩ := hs'
    exact ⟨pos, hp.mono le_rfl (le_allow _ _ _)⟩
  have hAc : 1 ≤ κ.Ac := by cases κ <;> simp [Shp.Ac]
  set t := tLv T u with htdef
  obtain ⟨hyZ, hyf⟩ := pz_spec Z t
  set y := pz Z t with hydef
  have hfa := free_add_card Z y
  have hcd := card_dn Z (y + q + 1)
  have hdisj : #(Z.filter (· < y)) + #(Z.filter (y + q + 1 ≤ ·)) ≤ #Z := by
    have e1 := card_filter_add_card_filter_not (s := Z) (· < y)
    have e2 := card_le_card (show Z.filter (y + q + 1 ≤ ·) ⊆ Z.filter (fun z => ¬ z < y) from
      fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩)
    omega
  obtain ⟨hP0, hP1, hpx, hcx, hd⟩ := memb_data T col hcol (W := ∅) (empty_subset _) hx
    (notMem_empty x)
  obtain ⟨p0, h0, hpar⟩ := short_fit T col hcol hJ q Z y (by rw [hyf])
  have hS0col : ∀ v ∈ piece T u ∅, v ≠ u → col v ≠ col u := fun v hv hvu' => by
    have := hP0.par_col v hv hvu'; rw [hpar v hv hvu'] at this; exact Ne.symm this
  have gl : ∀ {A B : ℕ} {Z1 : Finset ℕ} {p1 : V → ℕ},
      FitQ T.par col (T.desc x) x 0 Z1 A B p1 → y + A ≤ t + κ.Ac + #Z →
      B ≤ κ.Bc + #Z → (∀ z ∈ Z, y + q + 1 ≤ z → z - (y + q + 1) ∈ Z1) →
      ∃ pos, FitQ T.par col (piece T u {x}) u q Z (1 + κ.Bc + #Z) (t + κ.Ac + #Z) pos := by
    intro A B Z1 p1 h1 hA hB hZ1
    rw [piece_single]
    refine glue_tr hP0 hP1 hpx hcx hd h0 h1 y (q + 1) le_rfl (by omega) (by omega) (by omega)
      (by omega) (by omega) (fun v hv hc => ?_) (fun v hv hc => ?_) (fun v hv hvu => ?_)
      (fun z hz _ => hz) hyZ (fun z hz hz' => by
        have := hZ1 z hz (by omega); rwa [show y + (q + 1) = y + q + 1 by omega])
    · have := h0.lt2 v hv hc; omega
    · by_cases hvu : v = u
      · rw [hvu, h0.root]; omega
      · have := h0.mid v hv hc hvu; omega
    · rw [hpar v hv hvu, h0.root]
      have := h0.lt2 v hv (hS0col v hv hvu)
      omega
  have hdn : ∀ z ∈ Z, y + q + 1 ≤ z → z - (y + q + 1) ∈ dn Z (y + q + 1) := fun z hz hz' =>
    mem_dn.2 (by rwa [Nat.sub_add_cancel hz'])
  by_cases hlt : #(dn Z (y + q + 1)) < #Z
  · obtain ⟨ps, hps⟩ := wok_colII hκ (core κ hκ) 0 (dn Z (y + q + 1))
    obtain ⟨p1, h1⟩ := fit_of_wok hcol hs κ.sideOK hps
    exact gl h1 (by omega) (by omega) hdn
  have heq : #(dn Z (y + q + 1)) = #Z := le_antisymm (card_dn_le _ _) (by omega)
  have hall : ∀ z ∈ Z, y + q + 1 ≤ z := by
    intro z hz
    by_contra hlt'
    have : #(Z.filter (y + q + 1 ≤ ·)) < #Z := card_lt_card (filter_ssubset.2 ⟨z, hz, hlt'⟩)
    omega
  by_cases hE : Exc κ 0 (dn Z (y + q + 1))
  · obtain ⟨-, hE⟩ := hE
    rcases hE with e | ⟨rfl, e⟩
    · rw [e, card_empty] at heq; omega
    · have hyt : y = t := by omega
      have hA : Shp.K.Ac = 3 := rfl
      have hB : Shp.K.Bc = 3 := rfl
      rw [hA, hB, show 1 + 3 + #Z = 4 + #Z by omega, show t + 3 + #Z = tLv T u + 3 + #Z from rfl]
      have hk : #Z = #(dn Z (y + q + 1)) := heq.symm
      refine K_J_exc T col hcol hJ hx hs ⟨hk1, ?_⟩ fun z hz => ?_
      · rw [hk]; rcases e with e | e <;> rw [e] <;> decide
      · have hm := hdn z hz (hall z hz)
        have hz' := hall z hz
        rw [hk]
        rcases e with e | e <;> rw [e] at hm ⊢ <;> simp at hm <;> simp <;> omega
  · obtain ⟨ps, hps⟩ := core κ hκ 0 (dn Z (y + q + 1)) hE
    obtain ⟨p1, h1⟩ := fit_of_wok hcol hs κ.sideOK hps
    exact gl h1 (by omega) (by omega) hdn

end Units

end SevenFifths
