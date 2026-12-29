import SFScV4

/-!
# [F] Lemma `four` (`source-18b/fifth/proof.tex` l.525–612)

Tuple `(3, 1, 1, 0, 0, 0, t)`: three parents with one bare child each, one parent with a centre
carrying one leaf. Profile `(6, 5 + t)`. Parents: the first four permitted positions `y₀ < … < y₃ = v`;
rows from four lists (sums above `v`) with one of the five deviation vectors of the source; the
leaf at the greatest first position, in `(v, M)`. Residual case (`q = 0`, parents `0, 1, 2, v`,
`v = 3, 4`): explicit target templates by the gaps of the two (three) greatest free values `a < b`
in `(v, M]`, and the replacement rows of the source for its three failures
(`work/sav/four_res.py`, `four_pipe.py`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace F4

/-- Four values as a function on `0..3`. -/
def f4 (a b c d : ℕ) : ℕ → ℕ := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

/-- Rows: parents at most `v`, sums above `v`. -/
def Rows (q M v : ℕ) (G : Finset ℕ) (p x : ℕ → ℕ) : Prop :=
  (∀ i < 4, p i ≤ v ∧ p i ∉ G) ∧ (∀ i < 4, ∀ j < 4, p i = p j → i = j) ∧
  (∀ i < 4, q + 1 ≤ x i ∧ x i ≤ q + M) ∧ (∀ i < 4, ∀ j < 4, x i = x j → i = j) ∧
  (∀ i < 4, v < x i + p i ∧ x i + p i ∉ G) ∧ (∀ i < 4, ∀ j < 4, x i + p i = x j + p j → i = j)

/-- All conditions of the layout, the centre at row `3`. -/
def Full (q M : ℕ) (G : Finset ℕ) (p x : ℕ → ℕ) (lp : ℕ) : Prop :=
  (∀ i < 4, p i < M ∧ p i ∉ G) ∧ (∀ i < 4, ∀ j < 4, p i = p j → i = j) ∧
  (∀ i < 4, q + 1 ≤ x i ∧ x i ≤ q + M) ∧ (∀ i < 4, ∀ j < 4, x i = x j → i = j) ∧
  (∀ i < 4, x i + p i ∉ G) ∧ (∀ i < 4, ∀ j < 4, x i + p i = x j + p j → i = j) ∧
  (∀ i < 4, ∀ j < 4, x i + p i ≠ p j) ∧
  lp < M ∧ lp + x 3 ∉ G ∧ ∀ i < 4, lp ≠ p i ∧ lp + x 3 ≠ p i ∧ lp + x 3 ≠ x i + p i

theorem mk {q K : ℕ} {G : Finset ℕ} {p x : ℕ → ℕ} {lp : ℕ} (h : Full q (K + 5) G p x lp) :
    Lay2 q G (6 + K) (5 + K) 0 4 4 1 (fun r => r) (fun _ => 3) (fun _ => 0) p x (fun _ => lp) := by
  obtain ⟨hp, hpi, hx, hxi, hs, hsi, hsp, hl1, hl2, hl3⟩ := h
  exact
    { pp_lt := fun r hr => hr
      lc_lt := fun _ _ => by omega
      dl_lt := fun j hj => absurd hj (by omega)
      dl_inj := fun j hj => absurd hj (by omega)
      dl_G := fun j hj => absurd hj (by omega)
      dl_yp := fun j hj => absurd hj (by omega)
      dl_lp := fun j hj => absurd hj (by omega)
      yp_lt := fun i hi => by have := (hp i hi).1; omega
      yp_inj := hpi
      yp_G := fun i hi => (hp i hi).2
      yp_lp := fun i hi _ _ => (hl3 i hi).1.symm
      yp_row := fun i hi r hr => (hsp r hr i hi).symm
      yp_lf := fun i hi _ _ => (hl3 i hi).2.1.symm
      xp_rng := fun r hr => by have := hx r hr; omega
      xp_inj := hxi
      row_inj := hsi
      row_G := hs
      row_lf := fun r hr _ _ => (hl3 r hr).2.2.symm
      lp_lt := fun _ _ => by omega
      lp_inj := fun l hl l' hl' _ => by omega
      lf_inj := fun l hl l' hl' _ => by omega
      lf_G := fun _ _ => hl2 }

/-- The swap of `c` and `3`. -/
def sw (c i : ℕ) : ℕ := if i = c then 3 else if i = 3 then c else i

theorem sw_lt {c i : ℕ} (hc : c < 4) (hi : i < 4) : sw c i < 4 := by
  unfold sw; split_ifs <;> omega

theorem sw_inj {c i j : ℕ} (e : sw c i = sw c j) : i = j := by
  unfold sw at e; split_ifs at e <;> omega

theorem sw_three (c : ℕ) : sw c 3 = c := by unfold sw; split_ifs <;> omega

/-- Rows with a leaf at the greatest first position give the layout. -/
theorem full_of_rows {q M v : ℕ} {G : Finset ℕ} {p x : ℕ → ℕ} (h : Rows q M v G p x) (hvM : v < M)
    {c : ℕ} (hc : c < 4) (hmax : ∀ i < 4, x i ≤ x c) {lp : ℕ} (hl : v < lp ∧ lp < M ∧ lp + x c ∉ G) :
    Full q M G (fun i => p (sw c i)) (fun i => x (sw c i)) lp := by
  obtain ⟨hp, hpi, hx, hxi, hs, hsi⟩ := h
  have L := fun i (hi : i < 4) => sw_lt hc hi
  refine ⟨fun i hi => ⟨by beta_reduce; have := (hp _ (L i hi)).1; omega, (hp _ (L i hi)).2⟩,
    fun i hi j hj e => sw_inj (hpi _ (L i hi) _ (L j hj) e), fun i hi => hx _ (L i hi),
    fun i hi j hj e => sw_inj (hxi _ (L i hi) _ (L j hj) e), fun i hi => (hs _ (L i hi)).2,
    fun i hi j hj e => sw_inj (hsi _ (L i hi) _ (L j hj) e),
    fun i hi j hj => by beta_reduce; have := (hs _ (L i hi)).1; have := (hp _ (L j hj)).1; omega,
    hl.2.1, ?_, fun i hi => ?_⟩
  · simp only [sw_three]; exact hl.2.2
  · simp only [sw_three]
    beta_reduce
    have := (hp _ (L i hi)).1; have := hmax _ (L i hi); have := (hs _ (L i hi)).1
    refine ⟨by omega, by omega, by omega⟩

theorem argmax (x : ℕ → ℕ) : ∃ c < 4, ∀ i < 4, x i ≤ x c := by
  obtain ⟨c, hc, hm⟩ := (range 4).exists_max_image x ⟨0, by simp⟩
  exact ⟨c, mem_range.1 hc, fun i hi => hm i (mem_range.2 hi)⟩

/-- A leaf position in `(v, M)` with its sum off the guards. -/
theorem leaf_ex {K v : ℕ} {G : Finset ℕ} (hK : #G ≤ K) (hlc : v - 3 ≤ #(G.filter (· < v + 1)))
    (hvM : v < K + 5) (X : ℕ) : ∃ lp, v < lp ∧ lp < K + 5 ∧ lp + X ∉ G := by
  have hs := card_filter_add_card_filter_not (s := Ico (v + 1) (K + 5)) (fun y => X + y ∈ G)
  have c5 := N2.filt_le G X (v + 1) (K + 5)
  have c6 := OT.card2 G (a := v + 1) (b := X + (v + 1)) (c := X + (K + 5)) (e := X + (K + 5))
    (by omega) (by omega) le_rfl
  have := (card_filter_le G (· < X + (K + 5))).trans hK
  beta_reduce at hs
  rw [Nat.card_Ico] at hs
  obtain ⟨lp, hlp⟩ := card_pos.1 (show 0 < #((Ico (v + 1) (K + 5)).filter fun y => X + y ∉ G) by
    omega)
  simp only [mem_filter, mem_Ico] at hlp
  exact ⟨lp, by omega, by omega, by rw [Nat.add_comm]; exact hlp.2⟩

theorem full_of_rows' {q K v : ℕ} {G : Finset ℕ} {p x : ℕ → ℕ} (h : Rows q (K + 5) v G p x)
    (hK : #G ≤ K) (hlc : v - 3 ≤ #(G.filter (· < v + 1))) (hvM : v < K + 5) :
    ∃ p x lp, Full q (K + 5) G p x lp := by
  obtain ⟨c, hc, hm⟩ := argmax x
  obtain ⟨lp, hl⟩ := leaf_ex hK hlc hvM (x c)
  exact ⟨_, _, _, full_of_rows h hvM hc hm hl⟩

set_option maxHeartbeats 4000000 in
/-- Rows from explicit values. -/
theorem rows_mk {q M v : ℕ} {G : Finset ℕ} {p0 p1 p2 p3 x0 x1 x2 x3 : ℕ}
    (hp : p0 ≤ v ∧ p1 ≤ v ∧ p2 ≤ v ∧ p3 ≤ v) (hpG : p0 ∉ G ∧ p1 ∉ G ∧ p2 ∉ G ∧ p3 ∉ G)
    (hpi : p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3)
    (hx : q + 1 ≤ x0 ∧ x0 ≤ q + M ∧ q + 1 ≤ x1 ∧ x1 ≤ q + M ∧ q + 1 ≤ x2 ∧ x2 ≤ q + M ∧
      q + 1 ≤ x3 ∧ x3 ≤ q + M)
    (hxi : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3)
    (hsv : v < x0 + p0 ∧ v < x1 + p1 ∧ v < x2 + p2 ∧ v < x3 + p3)
    (hsG : x0 + p0 ∉ G ∧ x1 + p1 ∉ G ∧ x2 + p2 ∉ G ∧ x3 + p3 ∉ G)
    (hsi : x0 + p0 ≠ x1 + p1 ∧ x0 + p0 ≠ x2 + p2 ∧ x0 + p0 ≠ x3 + p3 ∧ x1 + p1 ≠ x2 + p2 ∧
      x1 + p1 ≠ x3 + p3 ∧ x2 + p2 ≠ x3 + p3) :
    Rows q M v G (f4 p0 p1 p2 p3) (f4 x0 x1 x2 x3) := by
  obtain ⟨_, _, _, _⟩ := hp
  obtain ⟨_, _, _, _⟩ := hsv
  obtain ⟨_, _, _, _⟩ := hpG
  obtain ⟨_, _, _, _⟩ := hsG
  obtain ⟨_, _, _, _, _, _⟩ := hpi
  obtain ⟨_, _, _, _, _, _, _, _⟩ := hx
  obtain ⟨_, _, _, _, _, _⟩ := hxi
  obtain ⟨_, _, _, _, _, _⟩ := hsi
  refine ⟨fun i hi => ?_, fun i hi j hj e => ?_, fun i hi => ?_, fun i hi j hj e => ?_,
    fun i hi => ?_, fun i hi j hj e => ?_⟩
  · interval_cases i <;> simp only [f4, reduceIte, Nat.reduceEqDiff] <;> exact ⟨‹_›, ‹_›⟩
  · interval_cases i <;> interval_cases j <;> simp only [f4, reduceIte, Nat.reduceEqDiff] at e ⊢ <;>
      first | rfl | exact absurd e ‹_› | exact absurd e.symm ‹_›
  · interval_cases i <;> simp only [f4, reduceIte, Nat.reduceEqDiff] <;> exact ⟨‹_›, ‹_›⟩
  · interval_cases i <;> interval_cases j <;> simp only [f4, reduceIte, Nat.reduceEqDiff] at e ⊢ <;>
      first | rfl | exact absurd e ‹_› | exact absurd e.symm ‹_›
  · interval_cases i <;> simp only [f4, reduceIte, Nat.reduceEqDiff] <;> exact ⟨‹_›, ‹_›⟩
  · interval_cases i <;> interval_cases j <;> simp only [f4, reduceIte, Nat.reduceEqDiff] at e ⊢ <;>
      first | rfl | exact absurd e ‹_› | exact absurd e.symm ‹_›

set_option maxHeartbeats 4000000 in
/-- The layout from explicit values, the centre last. -/
theorem full_mk {q M : ℕ} {G : Finset ℕ} {p0 p1 p2 p3 x0 x1 x2 x3 lp : ℕ}
    (hp : p0 < M ∧ p1 < M ∧ p2 < M ∧ p3 < M) (hpG : p0 ∉ G ∧ p1 ∉ G ∧ p2 ∉ G ∧ p3 ∉ G)
    (hpi : p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3)
    (hx : q + 1 ≤ x0 ∧ x0 ≤ q + M ∧ q + 1 ≤ x1 ∧ x1 ≤ q + M ∧ q + 1 ≤ x2 ∧ x2 ≤ q + M ∧
      q + 1 ≤ x3 ∧ x3 ≤ q + M)
    (hxi : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3)
    (hsG : x0 + p0 ∉ G ∧ x1 + p1 ∉ G ∧ x2 + p2 ∉ G ∧ x3 + p3 ∉ G)
    (hsi : x0 + p0 ≠ x1 + p1 ∧ x0 + p0 ≠ x2 + p2 ∧ x0 + p0 ≠ x3 + p3 ∧ x1 + p1 ≠ x2 + p2 ∧
      x1 + p1 ≠ x3 + p3 ∧ x2 + p2 ≠ x3 + p3)
    (hsp : ∀ s ∈ [x0 + p0, x1 + p1, x2 + p2, x3 + p3], s ≠ p0 ∧ s ≠ p1 ∧ s ≠ p2 ∧ s ≠ p3)
    (hl : lp < M ∧ lp + x3 ∉ G ∧ lp ≠ p0 ∧ lp ≠ p1 ∧ lp ≠ p2 ∧ lp ≠ p3)
    (hls : ∀ s ∈ [p0, p1, p2, p3, x0 + p0, x1 + p1, x2 + p2, x3 + p3], lp + x3 ≠ s) :
    Full q M G (f4 p0 p1 p2 p3) (f4 x0 x1 x2 x3) lp := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsp hls
  obtain ⟨_, _, _, _⟩ := hp
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ := hsp
  obtain ⟨_, _, _, _, _, _, _, _⟩ := hls
  obtain ⟨_, _, _, _, _, _⟩ := hl
  obtain ⟨_, _, _, _⟩ := hpG
  obtain ⟨_, _, _, _⟩ := hsG
  obtain ⟨_, _, _, _, _, _⟩ := hpi
  obtain ⟨_, _, _, _, _, _, _, _⟩ := hx
  obtain ⟨_, _, _, _, _, _⟩ := hxi
  obtain ⟨_, _, _, _, _, _⟩ := hsi
  refine ⟨fun i hi => ?_, fun i hi j hj e => ?_, fun i hi => ?_, fun i hi j hj e => ?_,
    fun i hi => ?_, fun i hi j hj e => ?_, fun i hi j hj => ?_, ‹_›, ‹_›,
    fun i hi => ?_⟩
  · interval_cases i <;> simp only [f4, reduceIte, Nat.reduceEqDiff] <;> exact ⟨‹_›, ‹_›⟩
  · interval_cases i <;> interval_cases j <;> simp only [f4, reduceIte, Nat.reduceEqDiff] at e ⊢ <;>
      first | rfl | exact absurd e ‹_› | exact absurd e.symm ‹_›
  · interval_cases i <;> simp only [f4, reduceIte, Nat.reduceEqDiff] <;> exact ⟨‹_›, ‹_›⟩
  · interval_cases i <;> interval_cases j <;> simp only [f4, reduceIte, Nat.reduceEqDiff] at e ⊢ <;>
      first | rfl | exact absurd e ‹_› | exact absurd e.symm ‹_›
  · interval_cases i <;> simp only [f4, reduceIte, Nat.reduceEqDiff] <;> assumption
  · interval_cases i <;> interval_cases j <;> simp only [f4, reduceIte, Nat.reduceEqDiff] at e ⊢ <;>
      first | rfl | exact absurd e ‹_› | exact absurd e.symm ‹_›
  · interval_cases i <;> interval_cases j <;> simp only [f4, reduceIte, Nat.reduceEqDiff] <;> assumption
  · interval_cases i <;> simp only [f4, reduceIte, Nat.reduceEqDiff] <;> exact ⟨‹_›, ‹_›, ‹_›⟩

theorem ng {G : Finset ℕ} {n m : ℕ} (h : m ∉ G) (e : n = m) : n ∉ G := e ▸ h

theorem card3' (G : Finset ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    #(G.filter (· < a)) + #(G.filter (fun z => b ≤ z ∧ z < c)) + #(G.filter (c ≤ ·)) ≤ #G := by
  have d1 : Disjoint (G.filter (· < a)) (G.filter (fun z => b ≤ z ∧ z < c)) :=
    disjoint_left.2 fun z h1 h2 => by simp only [mem_filter] at h1 h2; omega
  have d2 : Disjoint (G.filter (· < a) ∪ G.filter (fun z => b ≤ z ∧ z < c)) (G.filter (c ≤ ·)) :=
    disjoint_left.2 fun z h1 h2 => by simp only [mem_union, mem_filter] at h1 h2; omega
  rw [← card_union_of_disjoint d1, ← card_union_of_disjoint d2]
  exact card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _))

/-- The list of a parent at `y ≤ v`: first positions with sums above `v`, off the guards. -/
theorem lcard {q K v y : ℕ} {G : Finset ℕ} (hK : #G ≤ K) (hlc : v - 3 ≤ #(G.filter (· < v + 1)))
    (hy : y ≤ v) (hv3 : 3 ≤ v) :
    2 + y + min q (v - y) + #(G.filter (q + (K + 5) + 1 + y ≤ ·)) ≤
      #((Ico (q + 1) (q + (K + 5) + 1)).filter (fun x => v < x + y ∧ x + y ∉ G)) := by
  obtain ⟨lo, hl1⟩ : ∃ lo, lo = q + 1 + (v - y - q) := ⟨_, rfl⟩
  have c9 := (card_filter_le G (· < v + 1)).trans hK
  have hsub : (Ico lo (q + (K + 5) + 1)).filter (fun x => ¬ y + x ∈ G) ⊆
      (Ico (q + 1) (q + (K + 5) + 1)).filter (fun x => v < x + y ∧ x + y ∉ G) := fun x hx => by
    simp only [mem_filter, mem_Ico] at hx ⊢
    exact ⟨⟨by omega, hx.1.2⟩, by omega, by rw [Nat.add_comm]; exact hx.2⟩
  have hs := card_filter_add_card_filter_not (s := Ico lo (q + (K + 5) + 1)) (fun x => y + x ∈ G)
  have c5 := N2.filt_le G y lo (q + (K + 5) + 1)
  have c6 := card3' G (a := v + 1) (b := y + lo) (c := y + (q + (K + 5) + 1)) (by omega) (by omega)
  have c7 : #(G.filter (q + (K + 5) + 1 + y ≤ ·)) = #(G.filter (y + (q + (K + 5) + 1) ≤ ·)) := by
    congr 1; ext z; simp only [mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have c8 := card_le_card hsub
  rw [Nat.card_Ico] at hs
  rcases le_total q (v - y) with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

/-- The case split of the source's table (deviation rows `R1 … R5`); `m j` stands for
`min q (v - y j)`. -/
theorem select {q y0 y1 y2 v s0 s1 s2 s3 h0 h1 h2 h3 m0 m1 m2 : ℕ}
    (hy : y0 < y1 ∧ y1 < y2 ∧ y2 < v) (hh : h3 ≤ h2 ∧ h2 ≤ h1 ∧ h1 ≤ h0)
    (hm : q = 0 ∧ m0 = 0 ∧ m1 = 0 ∧ m2 = 0 ∨ 1 ≤ q ∧ 1 ≤ m0 ∧ 1 ≤ m1 ∧ 1 ≤ m2)
    (e0 : 2 + y0 + m0 + h0 ≤ s0) (e1 : 2 + y1 + m1 + h1 ≤ s1)
    (e2 : 2 + y2 + m2 + h2 ≤ s2) (e3 : 2 + v + h3 ≤ s3) :
    (q = 0 ∧ y0 = 0 ∧ y1 = 1 ∧ y2 = 2 ∧ (v = 3 ∧ h1 = 0 ∨ v = 4 ∧ h0 = 0)) ∨
      (3 ≤ s0 ∧ 4 ≤ s1 ∧ 4 ≤ s2 ∧ 5 ≤ s3) ∨ (2 ≤ s0 ∧ 4 ≤ s1 ∧ 4 ≤ s2 ∧ 6 ≤ s3) ∨
      (2 ≤ s0 ∧ 3 ≤ s1 ∧ 5 ≤ s2 ∧ 6 ≤ s3) ∨ (2 ≤ s0 ∧ 3 ≤ s1 ∧ 4 ≤ s2 ∧ 7 ≤ s3) ∨
      (3 ≤ s0 ∧ 3 ≤ s1 ∧ 4 ≤ s2 ∧ 6 ≤ s3) := by
  obtain ⟨y01, y12, y2v⟩ := hy
  rcases hm with ⟨hq, a0, a1, a2⟩ | ⟨hq, a0, a1, a2⟩
  swap
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
  by_cases c1 : 1 ≤ y0
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
  by_cases c2 : 2 ≤ y1
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
  by_cases c3 : 3 ≤ y2
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))
  by_cases c5 : 5 ≤ v
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))))
  by_cases c4 : v = 4
  · by_cases ch : 1 ≤ h0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))))
    · exact Or.inl ⟨hq, by omega, by omega, by omega, Or.inr ⟨c4, by omega⟩⟩
  · by_cases ch : 1 ≤ h1
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    · exact Or.inl ⟨hq, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩

set_option maxHeartbeats 4000000 in
/-- The residual case: `q = 0`, parents `0, 1, 2, v` with `v = 3, 4`, guards above `M` at most
`M + 1` (only at `v = 3`). -/
theorem residual {K v : ℕ} {G : Finset ℕ} (hK : #G ≤ K) (hv : v = 3 ∨ v = 4) (g0 : 0 ∉ G)
    (g1 : 1 ∉ G) (g2 : 2 ∉ G) (gv : v ∉ G) (hlc : v - 3 ≤ #(G.filter (· < v + 1)))
    (hhigh : ∀ n, K + 7 ≤ n → n ∉ G) (h4 : v = 4 → K + 6 ∉ G) :
    ∃ p x lp, Full 0 (K + 5) G p x lp := by
  classical
  set M := K + 5 with hM
  have hvM : v < M := by omega
  set F := (Icc (v + 1) M).filter (· ∉ G) with hF
  have hFm : ∀ n ∈ F, v + 1 ≤ n ∧ n ≤ M ∧ n ∉ G := fun n hn => by
    simp only [hF, mem_filter, mem_Icc] at hn; exact ⟨hn.1.1, hn.1.2, hn.2⟩
  have hcnt : 2 + (if M + 1 ∈ G then 1 else 0) ≤ #F := by
    have hs := card_filter_add_card_filter_not (s := Icc (v + 1) M) (fun n => n ∈ G)
    have c1 : #((Icc (v + 1) M).filter (· ∈ G)) ≤ #(G.filter (fun z => v + 1 ≤ z ∧ z < M + 1)) :=
      card_le_card fun z hz => by
        simp only [mem_filter, mem_Icc] at hz ⊢; exact ⟨hz.2, hz.1.1, by omega⟩
    have c2 := OT.card3 G (a := v + 1) (b := M + 1) (c := M + 1) (d := M + 2) (by omega) le_rfl
    have c3 : (if M + 1 ∈ G then 1 else 0) ≤ #(G.filter (fun z => M + 1 ≤ z ∧ z < M + 2)) := by
      split_ifs with h
      · exact card_pos.2 ⟨M + 1, mem_filter.2 ⟨h, by omega, by omega⟩⟩
      · exact Nat.zero_le _
    rw [Nat.card_Icc] at hs
    have : #((Icc (v + 1) M).filter (fun n => ¬ n ∈ G)) = #F := rfl
    omega
  have hFne : F.Nonempty := card_pos.1 (by omega)
  set b := F.max' hFne with hb
  have hbF := hFm b (max'_mem _ _)
  have hF1 : (F.erase b).Nonempty := card_pos.1 (by rw [card_erase_of_mem (max'_mem _ _)]; omega)
  set a := (F.erase b).max' hF1 with ha
  have haE := max'_mem _ hF1
  have haF := hFm a (mem_of_mem_erase haE)
  have hab : a < b := lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase haE)) (ne_of_mem_erase haE)
  obtain ⟨b1, b2, gb⟩ := hbF
  obtain ⟨a1, a2, ga⟩ := haF
  rcases hv with rfl | rfl
  · by_cases hr : M + 1 ∈ G
    · rw [if_pos hr] at hcnt
      have hF2 : ((F.erase b).erase a).Nonempty := card_pos.1 (by
        rw [card_erase_of_mem haE, card_erase_of_mem (max'_mem _ _)]; omega)
      set c := ((F.erase b).erase a).max' hF2 with hc
      have hcE := max'_mem _ hF2
      have hcF := hFm c (mem_of_mem_erase (mem_of_mem_erase hcE))
      have hca : c < a := lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase hcE)) (ne_of_mem_erase hcE)
      obtain ⟨c1, c2, gc⟩ := hcF
      by_cases hb1 : b = M - 1
      · exact full_of_rows' (rows_mk (q := 0) (M := M) (p0 := 0) (p1 := 1) (p2 := 2) (p3 := 3)
          (x0 := b) (x1 := a - 1) (x2 := c - 2) (x3 := M) ⟨by omega, by omega, by omega, by omega⟩
          ⟨g0, g1, g2, gv⟩ (by omega) (by omega) (by omega) (by omega)
          ⟨ng gb (by omega), ng ga (by omega), ng gc (by omega), hhigh _ (by omega)⟩ (by omega))
          hK hlc hvM
      · exact full_of_rows' (rows_mk (q := 0) (M := M) (p0 := 0) (p1 := 1) (p2 := 2) (p3 := 3)
          (x0 := b) (x1 := a - 1) (x2 := c - 2) (x3 := M - 1) ⟨by omega, by omega, by omega, by omega⟩
          ⟨g0, g1, g2, gv⟩ (by omega) (by omega) (by omega) (by omega)
          ⟨ng gb (by omega), ng ga (by omega), ng gc (by omega), hhigh _ (by omega)⟩ (by omega))
          hK hlc hvM
    have hi : ∀ n, M + 1 ≤ n → n ∉ G := fun n hn => by
      rcases Nat.lt_or_ge n (M + 2) with h | h
      · rw [show n = M + 1 by omega]; exact hr
      · exact hhigh n (by omega)
    by_cases hA : b = M ∧ a = M - 1
    · obtain ⟨hbM, ha'⟩ := hA
      rcases Nat.eq_zero_or_pos K with hK0 | hK0
      · have hG : G = ∅ := card_eq_zero.1 (by omega)
        subst hG
        exact ⟨_, _, _, full_mk (q := 0) (M := M) (p0 := 0) (p1 := 2) (p2 := 3) (p3 := 4) (x0 := 1)
          (x1 := 3) (x2 := 4) (x3 := 5) (lp := 1) (by omega) (by simp) (by omega) (by omega)
          (by omega) (by simp) (by omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)⟩
      · exact ⟨_, _, _, full_mk (q := 0) (M := M) (p0 := 0) (p1 := 2) (p2 := M - 1) (p3 := 3)
          (x0 := 1) (x1 := M - 2) (x2 := 2) (x3 := M - 1) (lp := 4) (by omega)
          ⟨g0, g2, ng ga (by omega), gv⟩ (by omega) (by omega) (by omega)
          ⟨g1, ng gb (by omega), hi _ (by omega), hi _ (by omega)⟩ (by omega) (by simp <;> omega)
          ⟨by omega, hi _ (by omega), by omega, by omega, by omega, by omega⟩ (by simp <;> omega)⟩
    by_cases hC : b = M ∧ a = M - 2
    · obtain ⟨hbM, ha'⟩ := hC
      exact ⟨_, _, _, full_mk (q := 0) (M := M) (p0 := 0) (p1 := 2) (p2 := M - 2) (p3 := 3)
        (x0 := 1) (x1 := M - 2) (x2 := 3) (x3 := M - 1) (lp := if K = 1 then 5 else 4) (by omega)
        ⟨g0, g2, ng ga (by omega), gv⟩ (by omega) (by omega) (by omega)
        ⟨g1, ng gb (by omega), hi _ (by omega), hi _ (by omega)⟩ (by omega)
        (by simp <;> omega)
        ⟨by split_ifs <;> omega, hi _ (by split_ifs <;> omega), by split_ifs <;> omega,
          by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
        (by simp <;> split_ifs <;> omega)⟩
    by_cases h2 : b - a = 2
    · exact full_of_rows' (rows_mk (q := 0) (M := M) (p0 := 0) (p1 := 1) (p2 := 2) (p3 := 3)
        (x0 := a) (x1 := b - 1) (x2 := M - 1) (x3 := M) ⟨by omega, by omega, by omega, by omega⟩
        ⟨g0, g1, g2, gv⟩ (by omega) (by omega) (by omega) (by omega)
        ⟨ng ga (by omega), ng gb (by omega), hi _ (by omega), hi _ (by omega)⟩ (by omega))
        hK hlc hvM
    · exact full_of_rows' (rows_mk (q := 0) (M := M) (p0 := 0) (p1 := 1) (p2 := 2) (p3 := 3)
        (x0 := a) (x1 := M) (x2 := b - 2) (x3 := M - 1) ⟨by omega, by omega, by omega, by omega⟩
        ⟨g0, g1, g2, gv⟩ (by omega) (by omega) (by omega) (by omega)
        ⟨ng ga (by omega), hi _ (by omega), ng gb (by omega), hi _ (by omega)⟩ (by omega))
        hK hlc hvM
  · have hi : ∀ n, M + 1 ≤ n → n ∉ G := fun n hn => by
      rcases Nat.lt_or_ge n (M + 2) with h | h
      · rw [show n = M + 1 by omega]; exact h4 rfl
      · exact hhigh n (by omega)
    have hK1 : 1 ≤ K := by have := (card_filter_le G (· < 4 + 1)).trans hK; omega
    by_cases hA : b = M ∧ a = M - 1
    · obtain ⟨hbM, ha'⟩ := hA
      rcases Nat.lt_or_ge K 2 with hK2 | hK2
      · exact ⟨_, _, _, full_mk (q := 0) (M := M) (p0 := 0) (p1 := 2) (p2 := 4) (p3 := 5)
          (x0 := 1) (x1 := 4) (x2 := 3) (x3 := 5) (lp := 3) (by omega)
          ⟨g0, g2, gv, ng ga (by omega)⟩ (by omega) (by omega) (by omega)
          ⟨g1, ng gb (by omega), hi _ (by omega), hi _ (by omega)⟩ (by omega) (by simp <;> omega)
          ⟨by omega, hi _ (by omega), by omega, by omega, by omega, by omega⟩ (by simp <;> omega)⟩
      · exact ⟨_, _, _, full_mk (q := 0) (M := M) (p0 := 0) (p1 := 4) (p2 := M - 1) (p3 := 2)
          (x0 := 1) (x1 := M - 3) (x2 := 3) (x3 := M - 2) (lp := 5) (by omega)
          ⟨g0, gv, ng ga (by omega), g2⟩ (by omega) (by omega) (by omega)
          ⟨g1, hi _ (by omega), hi _ (by omega), ng gb (by omega)⟩ (by omega) (by simp <;> omega)
          ⟨by omega, hi _ (by omega), by omega, by omega, by omega, by omega⟩ (by simp <;> omega)⟩
    by_cases h2 : b - a = 2
    · by_cases hbM : b = M
      · exact full_of_rows' (rows_mk (q := 0) (M := M) (p0 := 0) (p1 := 1) (p2 := 2) (p3 := 4)
          (x0 := a) (x1 := b - 1) (x2 := M) (x3 := M - 3) ⟨by omega, by omega, by omega, by omega⟩
          ⟨g0, g1, g2, gv⟩ (by omega) (by omega) (by omega) (by omega)
          ⟨ng ga (by omega), ng gb (by omega), hi _ (by omega), hi _ (by omega)⟩ (by omega))
          hK hlc hvM
      · exact full_of_rows' (rows_mk (q := 0) (M := M) (p0 := 0) (p1 := 1) (p2 := 2) (p3 := 4)
          (x0 := a) (x1 := b - 1) (x2 := M - 1) (x3 := M) ⟨by omega, by omega, by omega, by omega⟩
          ⟨g0, g1, g2, gv⟩ (by omega) (by omega) (by omega) (by omega)
          ⟨ng ga (by omega), ng gb (by omega), hi _ (by omega), hi _ (by omega)⟩ (by omega))
          hK hlc hvM
    · exact full_of_rows' (rows_mk (q := 0) (M := M) (p0 := 0) (p1 := 1) (p2 := 2) (p3 := 4)
        (x0 := a) (x1 := M) (x2 := b - 2) (x3 := M - 1) ⟨by omega, by omega, by omega, by omega⟩
        ⟨g0, g1, g2, gv⟩ (by omega) (by omega) (by omega) (by omega)
        ⟨ng ga (by omega), hi _ (by omega), ng gb (by omega), hi _ (by omega)⟩ (by omega))
        hK hlc hvM

theorem nomem_of_card {G : Finset ℕ} {c : ℕ} (h : #(G.filter (c ≤ ·)) = 0) {n : ℕ} (hn : c ≤ n) :
    n ∉ G := fun hm => by
  have : 0 < #(G.filter (c ≤ ·)) := card_pos.2 ⟨n, mem_filter.2 ⟨hm, hn⟩⟩
  omega

/-- **The placement of Lemma `four`**: lengths `(6 + K, 5 + K)`. -/
theorem place {q K : ℕ} {G : Finset ℕ} (hK : #G ≤ K) : ∃ p x lp, Full q (K + 5) G p x lp := by
  classical
  set y := Stage.grd G 0 (fun _ => 0) with hy
  have ym : StrictMono y := Stage.grd_mono G 0 _
  have yG : ∀ j, y j ∉ G := fun j => by simpa using Stage.grd_avoid G 0 (fun _ => 0) j
  have y01 : y 0 < y 1 := ym (by norm_num)
  have y12 : y 1 < y 2 := ym (by norm_num)
  have y23 : y 2 < y 3 := ym (by norm_num)
  have y34 : y 3 < y 4 := ym (by norm_num)
  have fc := free_count G 4 (y 3 + 1) (by show y 3 + 1 ≤ y 4; omega)
  have hlc : y 3 - 3 ≤ #(G.filter (· < y 3 + 1)) := by omega
  have c9 := (card_filter_le G (· < y 3 + 1)).trans hK
  have hvM : y 3 < K + 5 := by omega
  have hv3 : 3 ≤ y 3 := by omega
  have hyv : ∀ j < 4, y j ≤ y 3 := fun j hj => ym.monotone (by omega)
  set S : ℕ → Finset ℕ := fun j =>
    (Ico (q + 1) (q + (K + 5) + 1)).filter (fun x => y 3 < x + y j ∧ x + y j ∉ G) with hSdef
  set hi : ℕ → ℕ := fun j => #(G.filter (q + (K + 5) + 1 + y j ≤ ·)) with hhi
  have hS : ∀ j < 4, 2 + y j + min q (y 3 - y j) + hi j ≤ #(S j) := fun j hj =>
    lcard (q := q) hK hlc (hyv j hj) hv3
  have pick : ∀ d : List ℤ, Scr.ListOK d → d.length = 4 →
      (∀ r < 4, (4 : ℤ) + d.getD r 0 ≤ #(S r)) → ∃ p x lp, Full q (K + 5) G p x lp := by
    intro d hd hl hS'
    obtain ⟨x, hx, hxi⟩ := Stage.list_pick hd hl S y (by simpa using hS')
    have hm : ∀ r < 4, (q + 1 ≤ x r ∧ x r ≤ q + (K + 5)) ∧ y 3 < x r + y r ∧ x r + y r ∉ G :=
      fun r hr => by
        have := hx r hr
        simp only [hSdef, mem_filter, mem_Ico] at this
        exact ⟨⟨this.1.1, by omega⟩, this.2.1, this.2.2⟩
    exact full_of_rows' (v := y 3) ⟨fun i hi => ⟨hyv i hi, yG i⟩,
      fun i _ j _ e => ym.injective e, fun i hi => (hm i hi).1,
      fun i hi j hj e => by by_contra hne; exact (hxi i hi j hj hne).1 e,
      fun i hi => (hm i hi).2, fun i hi j hj e => by by_contra hne; exact (hxi i hi j hj hne).2 e⟩
      hK hlc hvM
  have hh : hi 3 ≤ hi 2 ∧ hi 2 ≤ hi 1 ∧ hi 1 ≤ hi 0 := by
    refine ⟨card_le_card fun z hz => ?_, card_le_card fun z hz => ?_, card_le_card fun z hz => ?_⟩ <;>
      simp only [mem_filter] at hz ⊢ <;> exact ⟨hz.1, by omega⟩
  have hmm : q = 0 ∧ min q (y 3 - y 0) = 0 ∧ min q (y 3 - y 1) = 0 ∧ min q (y 3 - y 2) = 0 ∨
      1 ≤ q ∧ 1 ≤ min q (y 3 - y 0) ∧ 1 ≤ min q (y 3 - y 1) ∧ 1 ≤ min q (y 3 - y 2) := by
    rcases Nat.eq_zero_or_pos q with h | h
    · left; subst h; simp
    · right; exact ⟨h, le_min h (by omega), le_min h (by omega), le_min h (by omega)⟩
  have e3 : 2 + y 3 + hi 3 ≤ #(S 3) := by have := hS 3 (by norm_num); simpa using this
  rcases select ⟨y01, y12, y23⟩ hh hmm (hS 0 (by norm_num)) (hS 1 (by norm_num))
    (hS 2 (by norm_num)) e3 with hres | h | h | h | h | h
  · obtain ⟨rfl, e0, e1, e2, hv⟩ := hres
    have hhigh : ∀ n, K + 7 ≤ n → n ∉ G := by
      rcases hv with ⟨-, h1⟩ | ⟨-, h0⟩
      · exact fun n hn => nomem_of_card h1 (by omega)
      · exact fun n hn => nomem_of_card h0 (by omega)
    have h4 : y 3 = 4 → K + 6 ∉ G := fun h4 => by
      rcases hv with ⟨h3, -⟩ | ⟨-, h0⟩
      · omega
      · exact nomem_of_card h0 (by omega)
    exact residual hK (by omega) (e0 ▸ yG 0) (e1 ▸ yG 1) (e2 ▸ yG 2) (yG 3) hlc hhigh h4
  · exact pick [-1, 0, 0, 1] (okB_sound (by decide)) rfl (fun r hr => by
      interval_cases r <;> simp <;> omega)
  · exact pick [-2, 0, 0, 2] (okB_sound (by decide)) rfl (fun r hr => by
      interval_cases r <;> simp <;> omega)
  · exact pick [-2, -1, 1, 2] (okB_sound (by decide)) rfl (fun r hr => by
      interval_cases r <;> simp <;> omega)
  · exact pick [-2, -1, 0, 3] (okB_sound (by decide)) rfl (fun r hr => by
      interval_cases r <;> simp <;> omega)
  · exact pick [-1, -1, 0, 2] (okB_sound (by decide)) rfl (fun r hr => by
      interval_cases r <;> simp <;> omega)

theorem coreF4 {q K : ℕ} {G : Finset ℕ} (hK : #G ≤ K) :
    ∃ yp xp lp, Lay2 q G (6 + K) (5 + K) 0 4 4 1 (fun r => r) (fun _ => 3) (fun _ => 0) yp xp lp := by
  obtain ⟨p, x, lp, h⟩ := place hK
  exact ⟨p, x, fun _ => lp, mk h⟩

end F4

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- **[F] Lemma `four`**: tuple `(3, 1, 1, 0, 0, 0, t)`, terminal profile `(6, t + 5)`. -/
theorem f4T (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (3, 1, 1, 0, 0, 0)) :
    UProf T.par col (shortT T u) u 6 ((tupOf T u).t + 5) := by
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hτ
  have eT : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = #(bareG T u) := (card_bareG T u).symm
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have hh : #(hch T u) = 3 := h1
  have hs' : s2 T u = 1 := h2
  have hP : #(cents T u) = 1 := h3
  have hl : #(mixd T u) = 0 := h5
  have hb : #(bareG T u) = 3 := by omega
  have hD : #(fLv T u) = 1 := by omega
  have he := enum_excD T u hP hs' hl (by omega)
  refine fun q Z _ => ?_
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
  have hc := card_downG Z a
  obtain ⟨yp, xp, lp, hlay⟩ := F4.coreF4 (q := q) (G := downG Z a) (K := #(downG Z a)) le_rfl
  have hs := hlay.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hlay.yp_G i hi))
    (fun r hr => not_mem_of_downG (hlay.row_G r hr))
    (fun l hl' => not_mem_of_downG (hlay.lf_G l hl'))
  have hm := hs.mono (X' := 6 + #Z) (Y' := (tupOf T u).t + 5 + #Z) (by omega)
    (by have : tLv T u = (tupOf T u).t := rfl; omega)
  have hm' : Lay2 q Z (6 + #Z) ((tupOf T u).t + 5 + #Z) (tLv T u) (#(hch T u) + s2 T u)
      (#(bareG T u) + #(cents T u)) #(fLv T u) (fun r => r) (fun _ => #(hch T u)) dl
      (fun i => yp i + a) xp (fun l => lp l + a) := by
    rw [hh, hs', hb, hP, hD]; exact hm
  obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm' (oD T u) (eP T u) (eG T u) (mL T u)
    he.hD he.hDi he.hP he.hPi he.hG he.hGi he.hL he.hLi
  exact ⟨pos, hfit⟩

end Tree

end SevenFifths
