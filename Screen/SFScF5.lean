import SFScF4

/-!
# [F] Lemma `five` (`source-18b/fifth/proof.tex` l.685–734)

Tuple `(4, 1, 1, 0, 0, 1, t)`: three parents with one bare child, one (double) parent with two,
one parent with a centre carrying one leaf. Profile `(9, 6 + t)`. Parents: the first five
permitted positions `y₀ < … < y₄ = v`, the centre at `y₄`, the double parent at `y₃`. The centre
first position `U` is the greatest in `(q, q + K + 8]` with `U + v` permitted (every later one is
guarded, which pays for the lists); the five bare rows come from lists below `U` with sums above
`v` and one of the source's four deviation vectors. Residual case (`q = 0`, `y = 0, 1, 2, 3`,
list sizes `3, 4, 5, 6`): the three free values `t₁ < t₂ < t₃` in `(v, U)` and `U, U + 1, U + 2`;
three target templates (`work/sav/five_res.py`) or, at gaps `(1, 1, 1)`, the source's exchange
(double parent at `v`, centre at `3`). Tested: `work/sav/five_pipe.py`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace F5

/-- Parent index of row `r`: rows `3, 4` at the double parent `3`, row `5` the centre. -/
def pp5 (r : ℕ) : ℕ := if r < 3 then r else if r < 5 then 3 else 4

def f5 (a b c d e : ℕ) : ℕ → ℕ :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e

def f6 (a b c d e f : ℕ) : ℕ → ℕ :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d
    else if i = 4 then e else f

/-- All conditions of the layout. -/
def Full (q M X : ℕ) (G : Finset ℕ) (p x : ℕ → ℕ) (lp : ℕ) : Prop :=
  (∀ i < 5, p i < M ∧ p i ∉ G) ∧ (∀ i < 5, ∀ j < 5, p i = p j → i = j) ∧
  (∀ r < 6, q + 1 ≤ x r ∧ x r < q + X) ∧ (∀ r < 6, ∀ r' < 6, x r = x r' → r = r') ∧
  (∀ r < 6, x r + p (pp5 r) ∉ G) ∧
  (∀ r < 6, ∀ r' < 6, x r + p (pp5 r) = x r' + p (pp5 r') → r = r') ∧
  (∀ r < 6, ∀ i < 5, x r + p (pp5 r) ≠ p i) ∧
  lp < M ∧ lp + x 5 ∉ G ∧ (∀ i < 5, lp ≠ p i ∧ lp + x 5 ≠ p i) ∧
  ∀ r < 6, lp + x 5 ≠ x r + p (pp5 r)

theorem pp5_lt {r : ℕ} (h : r < 6) : pp5 r < 5 := by unfold pp5; split_ifs <;> omega

theorem mk {q K : ℕ} {G : Finset ℕ} {p x : ℕ → ℕ} {lp : ℕ} (h : Full q (K + 6) (K + 9) G p x lp) :
    Lay2 q G (K + 9) (K + 6) 0 5 6 1 pp5 (fun _ => 5) (fun _ => 0) p x (fun _ => lp) := by
  obtain ⟨hp, hpi, hx, hxi, hs, hsi, hsp, hl1, hl2, hl3, hl4⟩ := h
  exact
    { pp_lt := fun r hr => pp5_lt hr
      lc_lt := fun _ _ => by omega
      dl_lt := fun j hj => absurd hj (by omega)
      dl_inj := fun j hj => absurd hj (by omega)
      dl_G := fun j hj => absurd hj (by omega)
      dl_yp := fun j hj => absurd hj (by omega)
      dl_lp := fun j hj => absurd hj (by omega)
      yp_lt := fun i hi => (hp i hi).1
      yp_inj := hpi
      yp_G := fun i hi => (hp i hi).2
      yp_lp := fun i hi _ _ => (hl3 i hi).1.symm
      yp_row := fun i hi r hr => (hsp r hr i hi).symm
      yp_lf := fun i hi _ _ => (hl3 i hi).2.symm
      xp_rng := hx
      xp_inj := hxi
      row_inj := hsi
      row_G := hs
      row_lf := fun r hr _ _ => (hl4 r hr).symm
      lp_lt := fun _ _ => hl1
      lp_inj := fun l hl l' hl' _ => by omega
      lf_inj := fun l hl l' hl' _ => by omega
      lf_G := fun _ _ => hl2 }

/-- The layout from bare rows below the centre position `xc`, the centre sum above all bare sums,
the leaf above all parents. -/
theorem full_of {q K v xc lp : ℕ} {G : Finset ℕ} {p x : ℕ → ℕ}
    (hp : ∀ i < 5, p i ≤ v ∧ p i ∉ G) (hpi : ∀ i < 5, ∀ j < 5, p i = p j → i = j)
    (hx : ∀ r < 5, q + 1 ≤ x r ∧ x r < xc) (hxi : ∀ r < 5, ∀ r' < 5, x r = x r' → r = r')
    (hs : ∀ r < 5, v < x r + p (pp5 r) ∧ x r + p (pp5 r) ∉ G)
    (hsi : ∀ r < 5, ∀ r' < 5, x r + p (pp5 r) = x r' + p (pp5 r') → r = r')
    (hx5 : x 5 = xc) (hc : q + 1 ≤ xc ∧ xc ≤ q + K + 8) (hcG : xc + p 4 ∉ G)
    (hcs : ∀ r < 5, x r + p (pp5 r) < xc + p 4)
    (hl : v < lp ∧ lp < K + 6 ∧ lp + xc ∉ G) : Full q (K + 6) (K + 9) G p x lp := by
  have e5 : pp5 5 = 4 := by unfold pp5; simp
  have hp5 : ∀ r < 5, p (pp5 r) ≤ v := fun r hr => (hp _ (pp5_lt (by omega))).1
  have c5 : v < xc + p 4 := by have := (hs 0 (by norm_num)).1; have := hcs 0 (by norm_num); omega
  refine ⟨fun i hi => ⟨by have := (hp i hi).1; omega, (hp i hi).2⟩, hpi, fun r hr => ?_,
    fun r hr r' hr' e => ?_, fun r hr => ?_, fun r hr r' hr' e => ?_, fun r hr i hi => ?_,
    hl.2.1, by rw [hx5]; exact hl.2.2, fun i hi => ?_, fun r hr => ?_⟩
  · rcases (show r < 5 ∨ r = 5 by omega) with h | rfl
    · have := hx r h; omega
    · omega
  · rcases (show r < 5 ∨ r = 5 by omega) with h | rfl <;>
      rcases (show r' < 5 ∨ r' = 5 by omega) with h' | rfl
    · exact hxi r h r' h' e
    · have := hx r h; omega
    · have := hx r' h'; omega
    · rfl
  · rcases (show r < 5 ∨ r = 5 by omega) with h | rfl
    · exact (hs r h).2
    · rw [hx5, e5]; exact hcG
  · rcases (show r < 5 ∨ r = 5 by omega) with h | rfl <;>
      rcases (show r' < 5 ∨ r' = 5 by omega) with h' | rfl
    · exact hsi r h r' h' e
    · rw [hx5, e5] at e; have := hcs r h; omega
    · rw [hx5, e5] at e; have := hcs r' h'; omega
    · rfl
  · have := (hp i hi).1
    rcases (show r < 5 ∨ r = 5 by omega) with h | rfl
    · have := (hs r h).1; omega
    · rw [hx5, e5]; omega
  · have := (hp i hi).1; rw [hx5]; omega
  · rw [hx5]
    rcases (show r < 5 ∨ r = 5 by omega) with h | rfl
    · have := (hx r h).2; have := hp5 r h; omega
    · rw [hx5, e5]; have := (hp 4 (by norm_num)).1; omega

/-- A leaf position in `(v, K + 6)` with its sum off the guards. -/
theorem leaf_ex {K v : ℕ} {G : Finset ℕ} (hK : #G ≤ K) (hlc : v - 4 ≤ #(G.filter (· < v + 1)))
    (hvM : v < K + 6) (X : ℕ) : ∃ lp, v < lp ∧ lp < K + 6 ∧ lp + X ∉ G := by
  have hs := card_filter_add_card_filter_not (s := Ico (v + 1) (K + 6)) (fun y => X + y ∈ G)
  have c5 := N2.filt_le G X (v + 1) (K + 6)
  have c6 := OT.card2 G (a := v + 1) (b := X + (v + 1)) (c := X + (K + 6)) (e := X + (K + 6))
    (by omega) (by omega) le_rfl
  have := (card_filter_le G (· < X + (K + 6))).trans hK
  beta_reduce at hs
  rw [Nat.card_Ico] at hs
  obtain ⟨lp, hlp⟩ := card_pos.1 (show 0 < #((Ico (v + 1) (K + 6)).filter fun y => X + y ∉ G) by
    omega)
  simp only [mem_filter, mem_Ico] at hlp
  exact ⟨lp, by omega, by omega, by rw [Nat.add_comm]; exact hlp.2⟩

/-- The list of a bare parent at `y ≤ v` below the centre position `U`. -/
theorem lcard {q K v y U : ℕ} {G : Finset ℕ} (hK : #G ≤ K) (hlc : v - 4 ≤ #(G.filter (· < v + 1)))
    (hup : q + K + 8 - U ≤ #(G.filter (fun z => U + v + 1 ≤ z ∧ z < q + K + 8 + v + 1)))
    (hU : U ≤ q + K + 8) (hy : y ≤ v) :
    3 + y + min q (v - y) ≤ #((Ico (q + 1) U).filter (fun x => v < x + y ∧ x + y ∉ G)) := by
  obtain ⟨lo, hl1⟩ : ∃ lo, lo = q + 1 + (v - y - q) := ⟨_, rfl⟩
  have hsub : (Ico lo U).filter (fun x => ¬ y + x ∈ G) ⊆
      (Ico (q + 1) U).filter (fun x => v < x + y ∧ x + y ∉ G) := fun x hx => by
    simp only [mem_filter, mem_Ico] at hx ⊢
    exact ⟨⟨by omega, hx.1.2⟩, by omega, by rw [Nat.add_comm]; exact hx.2⟩
  have hs := card_filter_add_card_filter_not (s := Ico lo U) (fun x => y + x ∈ G)
  have c5 := N2.filt_le G y lo U
  have c6 := OT.card3 G (a := v + 1) (b := v + 1 + (y + U - (v + 1))) (c := U + v + 1)
    (d := q + K + 8 + v + 1) (by omega) (by omega)
  have c7 : #(G.filter (fun z => y + lo ≤ z ∧ z < y + U)) ≤
      #(G.filter (fun z => v + 1 ≤ z ∧ z < v + 1 + (y + U - (v + 1)))) :=
    card_le_card fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega, by omega⟩
  have c8 := card_le_card hsub
  rw [Nat.card_Ico] at hs
  rcases le_total q (v - y) with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

theorem pp5_0 : pp5 0 = 0 := rfl
theorem pp5_1 : pp5 1 = 1 := rfl
theorem pp5_2 : pp5 2 = 2 := rfl
theorem pp5_3 : pp5 3 = 3 := rfl
theorem pp5_4 : pp5 4 = 3 := rfl

set_option maxHeartbeats 4000000 in
/-- `full_of` with explicit values. -/
theorem full_of5 {q K v lp p0 p1 p2 p3 p4 x0 x1 x2 x3 x4 xc : ℕ} {G : Finset ℕ}
    (hp : p0 ≤ v ∧ p1 ≤ v ∧ p2 ≤ v ∧ p3 ≤ v ∧ p4 ≤ v)
    (hpG : p0 ∉ G ∧ p1 ∉ G ∧ p2 ∉ G ∧ p3 ∉ G ∧ p4 ∉ G)
    (hpi : p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p0 ≠ p4 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p2 ≠ p3 ∧
      p2 ≠ p4 ∧ p3 ≠ p4)
    (hx : (q + 1 ≤ x0 ∧ x0 < xc) ∧ (q + 1 ≤ x1 ∧ x1 < xc) ∧ (q + 1 ≤ x2 ∧ x2 < xc) ∧
      (q + 1 ≤ x3 ∧ x3 < xc) ∧ (q + 1 ≤ x4 ∧ x4 < xc))
    (hxi : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x0 ≠ x4 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x2 ≠ x3 ∧
      x2 ≠ x4 ∧ x3 ≠ x4)
    (hsv : v < x0 + p0 ∧ v < x1 + p1 ∧ v < x2 + p2 ∧ v < x3 + p3 ∧ v < x4 + p3)
    (hsG : x0 + p0 ∉ G ∧ x1 + p1 ∉ G ∧ x2 + p2 ∉ G ∧ x3 + p3 ∉ G ∧ x4 + p3 ∉ G)
    (hsi : x0 + p0 ≠ x1 + p1 ∧ x0 + p0 ≠ x2 + p2 ∧ x0 + p0 ≠ x3 + p3 ∧ x0 + p0 ≠ x4 + p3 ∧
      x1 + p1 ≠ x2 + p2 ∧ x1 + p1 ≠ x3 + p3 ∧ x1 + p1 ≠ x4 + p3 ∧ x2 + p2 ≠ x3 + p3 ∧
      x2 + p2 ≠ x4 + p3 ∧ x3 + p3 ≠ x4 + p3)
    (hc : q + 1 ≤ xc ∧ xc ≤ q + K + 8) (hcG : xc + p4 ∉ G)
    (hcs : x0 + p0 < xc + p4 ∧ x1 + p1 < xc + p4 ∧ x2 + p2 < xc + p4 ∧ x3 + p3 < xc + p4 ∧
      x4 + p3 < xc + p4)
    (hl : v < lp ∧ lp < K + 6 ∧ lp + xc ∉ G) :
    Full q (K + 6) (K + 9) G (f5 p0 p1 p2 p3 p4) (f6 x0 x1 x2 x3 x4 xc) lp := by
  obtain ⟨_, _, _, _, _⟩ := hp
  obtain ⟨_, _, _, _, _⟩ := hpG
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := hpi
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := hxi
  obtain ⟨_, _, _, _, _⟩ := hsv
  obtain ⟨_, _, _, _, _⟩ := hsG
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := hsi
  obtain ⟨_, _, _, _, _⟩ := hcs
  have S := fun (r : ℕ) => (rfl : pp5 r = pp5 r)
  refine full_of (v := v) (xc := xc) (fun i hi => ?_) (fun i hi j hj e => ?_) (fun r hr => ?_)
    (fun r hr r' hr' e => ?_) (fun r hr => ?_) (fun r hr r' hr' e => ?_) (by simp [f6]) hc
    (by simpa [f5] using hcG) (fun r hr => ?_) hl
  · interval_cases i <;> simp only [f5, reduceIte, Nat.reduceEqDiff] <;> exact ⟨‹_›, ‹_›⟩
  · interval_cases i <;> interval_cases j <;> simp only [f5, reduceIte, Nat.reduceEqDiff] at e ⊢ <;>
      first | rfl | exact absurd e ‹_› | exact absurd e.symm ‹_›
  · interval_cases r <;> simp only [f6, reduceIte, Nat.reduceEqDiff] <;> exact ⟨‹_›, ‹_›⟩
  · interval_cases r <;> interval_cases r' <;> simp only [f6, reduceIte, Nat.reduceEqDiff] at e ⊢ <;>
      first | rfl | exact absurd e ‹_› | exact absurd e.symm ‹_›
  · interval_cases r <;>
      simp only [f5, f6, pp5_0, pp5_1, pp5_2, pp5_3, pp5_4, reduceIte, Nat.reduceEqDiff] <;>
      exact ⟨‹_›, ‹_›⟩
  · interval_cases r <;> interval_cases r' <;>
      simp only [f5, f6, pp5_0, pp5_1, pp5_2, pp5_3, pp5_4, reduceIte, Nat.reduceEqDiff] at e ⊢ <;>
      first | rfl | exact absurd e ‹_› | exact absurd e.symm ‹_›
  · interval_cases r <;>
      simp only [f5, f6, pp5_0, pp5_1, pp5_2, pp5_3, pp5_4, reduceIte, Nat.reduceEqDiff] <;>
      assumption

/-- From `U + a ∈ G`: the list at the next parent is no longer than the list at `a`. -/
theorem step {G : Finset ℕ} {U v a b : ℕ} (hab : b = a + 1) (h : U + a ∈ G) :
    #((Ico 1 U).filter (fun x => v < x + b ∧ x + b ∉ G)) ≤
      #((Ico 1 U).filter (fun x => v < x + a ∧ x + a ∉ G)) := by
  refine card_le_card_of_injOn (· + 1) (fun x hx => ?_) (fun x _ y _ e => by simpa using e)
  simp only [coe_filter, Set.mem_ofPred_eq, mem_Ico] at hx ⊢
  have : x + 1 ≠ U := fun e => hx.2.2 (by rw [hab, show x + (a + 1) = U + a by omega]; exact h)
  refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
  rw [show x + 1 + a = x + b by omega]; exact hx.2.2

set_option maxHeartbeats 4000000 in
/-- The residual case: `q = 0`, parents `0, 1, 2, 3, v`, exactly three free values in `(v, U)`,
and `U, U + 1, U + 2` free. -/
theorem residual {K v U : ℕ} {G : Finset ℕ} (S0 : Finset ℕ) (hK : #G ≤ K) (hv4 : 4 ≤ v)
    (hvM : v < K + 6) (g0 : 0 ∉ G) (g1 : 1 ∉ G) (g2 : 2 ∉ G) (g3 : 3 ∉ G) (gv : v ∉ G)
    (hlc : v - 4 ≤ #(G.filter (· < v + 1))) (hUK : U ≤ K + 8) (hUG : U + v ∉ G)
    (hm : ∀ x ∈ S0, v < x ∧ x < U ∧ x ∉ G) (hc : ∀ x, v < x → x < U → x ∉ G → x ∈ S0)
    (h3 : #S0 = 3) (u0 : U ∉ G) (u1 : U + 1 ∉ G) (u2 : U + 2 ∉ G) :
    ∃ p x lp, Full 0 (K + 6) (K + 9) G p x lp := by
  classical
  have hne : S0.Nonempty := card_pos.1 (by omega)
  set t3 := S0.max' hne with ht3
  have m3 := max'_mem S0 hne
  have hne2 : (S0.erase t3).Nonempty := card_pos.1 (by rw [card_erase_of_mem m3]; omega)
  set t2 := (S0.erase t3).max' hne2 with ht2
  have m2 := max'_mem _ hne2
  have hne1 : ((S0.erase t3).erase t2).Nonempty := card_pos.1 (by
    rw [card_erase_of_mem m2, card_erase_of_mem m3]; omega)
  set t1 := ((S0.erase t3).erase t2).max' hne1 with ht1
  have m1 := max'_mem _ hne1
  have l23 : t2 < t3 := lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase m2)) (ne_of_mem_erase m2)
  have l12 : t1 < t2 := lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase m1)) (ne_of_mem_erase m1)
  obtain ⟨a1, b1, c1⟩ := hm t1 (mem_of_mem_erase (mem_of_mem_erase m1))
  obtain ⟨a2, b2, c2⟩ := hm t2 (mem_of_mem_erase m2)
  obtain ⟨a3, b3, c3⟩ := hm t3 m3
  have ng := @F4.ng G
  by_cases T1 : t3 ≠ t1 + 2 ∧ U ≠ t1 + 2 ∧ t2 ≠ t1 + 3
  · obtain ⟨lp, hl⟩ := leaf_ex hK hlc hvM U
    exact ⟨_, _, _, full_of5 (q := 0) (v := v) (p0 := 0) (p1 := 1) (p2 := 2) (p3 := 3) (p4 := v)
      (x0 := t1) (x1 := U - 1) (x2 := t3 - 2) (x3 := U - 2) (x4 := t2 - 3) (xc := U)
      (by omega) ⟨g0, g1, g2, g3, gv⟩ (by omega) (by omega) (by omega) (by omega)
      ⟨ng c1 (by omega), ng u0 (by omega), ng c3 (by omega), ng u1 (by omega), ng c2 (by omega)⟩
      (by omega) (by omega) hUG (by omega) hl⟩
  by_cases T2 : t3 ≠ t1 + 1 ∧ t2 ≠ t1 + 2 ∧ U ≠ t1 + 2 ∧ t3 + 1 ≠ U
  · obtain ⟨lp, hl⟩ := leaf_ex hK hlc hvM U
    exact ⟨_, _, _, full_of5 (q := 0) (v := v) (p0 := 0) (p1 := 1) (p2 := 2) (p3 := 3) (p4 := v)
      (x0 := t1) (x1 := t3 - 1) (x2 := t2 - 2) (x3 := U - 2) (x4 := U - 1) (xc := U)
      (by omega) ⟨g0, g1, g2, g3, gv⟩ (by omega) (by omega) (by omega) (by omega)
      ⟨ng c1 (by omega), ng c3 (by omega), ng c2 (by omega), ng u1 (by omega), ng u2 (by omega)⟩
      (by omega) (by omega) hUG (by omega) hl⟩
  by_cases T3 : t3 ≠ t1 + 1 ∧ t2 ≠ t1 + 2 ∧ U ≠ t1 + 3 ∧ t3 + 2 ≠ U ∧ t2 + 1 ≠ U
  · obtain ⟨lp, hl⟩ := leaf_ex hK hlc hvM U
    exact ⟨_, _, _, full_of5 (q := 0) (v := v) (p0 := 0) (p1 := 1) (p2 := 2) (p3 := 3) (p4 := v)
      (x0 := t1) (x1 := t3 - 1) (x2 := t2 - 2) (x3 := U - 3) (x4 := U - 1) (xc := U)
      (by omega) ⟨g0, g1, g2, g3, gv⟩ (by omega) (by omega) (by omega) (by omega)
      ⟨ng c1 (by omega), ng c3 (by omega), ng c2 (by omega), ng u0 (by omega), ng u2 (by omega)⟩
      (by omega) (by omega) hUG (by omega) hl⟩
  have e1 : t1 + 3 = U ∧ t2 + 2 = U ∧ t3 + 1 = U := by omega
  -- exchange: double parent at `v`, centre at `3`
  have hex : ∃ x', U ≤ x' ∧ x' ≤ K + 8 ∧ x' + 3 ∉ G := by
    by_contra hn
    push Not at hn
    have c1' : #(G.filter (fun z => v + 1 ≤ z ∧ z < U)) + 3 ≥ U - (v + 1) := by
      have cov : Ico (v + 1) U ⊆ S0 ∪ G.filter (fun z => v + 1 ≤ z ∧ z < U) := fun x hx => by
        simp only [mem_Ico] at hx
        by_cases hg : x ∈ G
        · exact mem_union_right _ (mem_filter.2 ⟨hg, hx.1, hx.2⟩)
        · exact mem_union_left _ (hc x (by omega) hx.2 hg)
      have := (card_le_card cov).trans (card_union_le _ _)
      rw [Nat.card_Ico] at this; omega
    have c2' : K + 9 - U ≤ #(G.filter (fun z => U + 3 ≤ z ∧ z < K + 12)) := by
      have : (Icc U (K + 8)).image (· + 3) ⊆ G.filter (fun z => U + 3 ≤ z ∧ z < K + 12) :=
        fun z hz => by
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
          rw [mem_Icc] at hx
          exact mem_filter.2 ⟨hn x hx.1 hx.2, by omega, by omega⟩
      have := card_le_card this
      rw [card_image_of_injective _ (add_left_injective _), Nat.card_Icc] at this
      exact this
    have c3' := OT.card3 G (a := v + 1) (b := U) (c := U + 3) (d := K + 12) (by omega) (by omega)
    omega
  obtain ⟨x', hx1, hx2, hx3⟩ := hex
  obtain ⟨lp, hl⟩ := leaf_ex hK hlc hvM x'
  exact ⟨_, _, _, full_of5 (q := 0) (v := v) (p0 := 0) (p1 := 1) (p2 := 2) (p3 := v) (p4 := 3)
    (x0 := U - 3) (x1 := U - 2) (x2 := U - 1) (x3 := U - 2 - v) (x4 := U - v) (xc := x')
    (by omega) ⟨g0, g1, g2, gv, g3⟩ (by omega) (by omega) (by omega) (by omega)
    ⟨ng c1 (by omega), ng c3 (by omega), ng u1 (by omega), ng c2 (by omega), ng u0 (by omega)⟩
    (by omega) (by omega) hx3 (by omega) hl⟩

theorem pp5_le {r : ℕ} (h : r < 5) : pp5 r ≤ 3 := by unfold pp5; split_ifs <;> omega

set_option maxHeartbeats 1000000 in
/-- **The placement of Lemma `five`**: lengths `(K + 9, K + 6)`. -/
theorem place {q K : ℕ} {G : Finset ℕ} (hK : #G ≤ K) :
    ∃ p x lp, Full q (K + 6) (K + 9) G p x lp := by
  classical
  set y := Stage.grd G 0 (fun _ => 0) with hy
  have ym : StrictMono y := Stage.grd_mono G 0 _
  have yG : ∀ j, y j ∉ G := fun j => by simpa using Stage.grd_avoid G 0 (fun _ => 0) j
  have yge : ∀ j, j ≤ y j := fun j => by simpa using Stage.grd_ge G 0 (fun _ => 0) j
  have y01 : y 0 < y 1 := ym (by norm_num)
  have y12 : y 1 < y 2 := ym (by norm_num)
  have y23 : y 2 < y 3 := ym (by norm_num)
  have y34 : y 3 < y 4 := ym (by norm_num)
  have y45 : y 4 < y 5 := ym (by norm_num)
  have fc := free_count G 5 (y 4 + 1) (by show y 4 + 1 ≤ y 5; omega)
  have hlc : y 4 - 4 ≤ #(G.filter (· < y 4 + 1)) := by omega
  have c9 := (card_filter_le G (· < y 4 + 1)).trans hK
  have hvM : y 4 < K + 6 := by omega
  have hv4 : 4 ≤ y 4 := by omega
  have hCne : ((Icc (q + 1) (q + K + 8)).filter (fun x => ¬ x + y 4 ∈ G)).Nonempty := by
    have hs := card_filter_add_card_filter_not (s := Icc (q + 1) (q + K + 8))
      (fun x => x + y 4 ∈ G)
    have : #((Icc (q + 1) (q + K + 8)).filter (fun x => x + y 4 ∈ G)) ≤ #G := by
      rw [← card_image_of_injective _ (add_left_injective (y 4))]
      exact card_le_card fun z hz => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz; exact (mem_filter.1 hx).2
    beta_reduce at hs
    rw [Nat.card_Icc] at hs
    exact card_pos.1 (by omega)
  obtain ⟨U, hUC, hUmax⟩ : ∃ U ∈ (Icc (q + 1) (q + K + 8)).filter (fun x => ¬ x + y 4 ∈ G),
      ∀ x ∈ (Icc (q + 1) (q + K + 8)).filter (fun x => ¬ x + y 4 ∈ G), x ≤ U :=
    ⟨_, max'_mem _ hCne, fun x hx => le_max' _ x hx⟩
  simp only [mem_filter, mem_Icc] at hUC
  have hup : q + K + 8 - U ≤ #(G.filter (fun z => U + y 4 + 1 ≤ z ∧ z < q + K + 8 + y 4 + 1)) := by
    have hsub : (Ioc U (q + K + 8)).image (· + y 4) ⊆
        G.filter (fun z => U + y 4 + 1 ≤ z ∧ z < q + K + 8 + y 4 + 1) := fun z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      rw [mem_Ioc] at hx
      refine mem_filter.2 ⟨?_, by omega, by omega⟩
      by_contra hn
      have := hUmax x (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hx.2⟩, hn⟩); omega
    have := card_le_card hsub
    rw [card_image_of_injective _ (add_left_injective _), Nat.card_Ioc] at this
    exact this
  set S : ℕ → Finset ℕ := fun j =>
    (Ico (q + 1) U).filter (fun x => y 4 < x + y j ∧ x + y j ∉ G) with hSdef
  have hS : ∀ j < 4, 3 + y j + min q (y 4 - y j) ≤ #(S j) := fun j hj =>
    lcard hK hlc hup hUC.1.2 (ym.monotone (by omega))
  have hS' : ∀ j < 4, 3 + j ≤ #(S j) := fun j hj => by have := hS j hj; have := yge j; omega
  have pick : ∀ d : List ℤ, Scr.ListOK d → d.length = 5 →
      (∀ r < 5, (5 : ℤ) + d.getD r 0 ≤ #(S (pp5 r))) → ∃ p x lp, Full q (K + 6) (K + 9) G p x lp := by
    intro d hd hl hd'
    obtain ⟨x, hx, hxi⟩ := Stage.list_pick hd hl (fun r => S (pp5 r)) (fun r => y (pp5 r))
      (by simpa using hd')
    have hm : ∀ r < 5, (q + 1 ≤ x r ∧ x r < U) ∧ y 4 < x r + y (pp5 r) ∧
        x r + y (pp5 r) ∉ G := fun r hr => by
      have := hx r hr
      simp only [hSdef, mem_filter, mem_Ico] at this
      exact ⟨this.1, this.2.1, this.2.2⟩
    obtain ⟨lp, hl⟩ := leaf_ex hK hlc hvM U
    refine ⟨y, fun r => if r = 5 then U else x r, lp, full_of (v := y 4) (xc := U)
      (fun i hi => ⟨ym.monotone (by omega), yG i⟩) (fun i _ j _ e => ym.injective e)
      (fun r hr => ?_) (fun r hr r' hr' e => ?_) (fun r hr => ?_) (fun r hr r' hr' e => ?_)
      (by simp) ⟨hUC.1.1, hUC.1.2⟩ hUC.2 (fun r hr => ?_) hl⟩
    · simp only [if_neg (show r ≠ 5 by omega)]; exact (hm r hr).1
    · simp only [if_neg (show r ≠ 5 by omega), if_neg (show r' ≠ 5 by omega)] at e
      by_contra hne; exact (hxi r hr r' hr' hne).1 e
    · simp only [if_neg (show r ≠ 5 by omega)]; exact (hm r hr).2
    · simp only [if_neg (show r ≠ 5 by omega), if_neg (show r' ≠ 5 by omega)] at e
      by_contra hne; exact (hxi r hr r' hr' hne).2 e
    · simp only [if_neg (show r ≠ 5 by omega)]
      have := (hm r hr).1.2
      have : y (pp5 r) ≤ y 3 := ym.monotone (pp5_le hr)
      omega
  by_cases a1 : 4 ≤ #(S 0)
  · exact pick [-1, -1, 0, 1, 1] (okB_sound (by decide)) rfl (fun r hr => by
      have := hS' 1 (by norm_num); have := hS' 2 (by norm_num); have := hS' 3 (by norm_num)
      interval_cases r <;> simp [pp5_0, pp5_1, pp5_2, pp5_3, pp5_4] <;> omega)
  by_cases a2 : 5 ≤ #(S 1)
  · exact pick [-2, 0, 0, 1, 1] (okB_sound (by decide)) rfl (fun r hr => by
      have := hS' 0 (by norm_num); have := hS' 2 (by norm_num); have := hS' 3 (by norm_num)
      interval_cases r <;> simp [pp5_0, pp5_1, pp5_2, pp5_3, pp5_4] <;> omega)
  by_cases a3 : 6 ≤ #(S 2)
  · exact pick [-2, -1, 1, 1, 1] (okB_sound (by decide)) rfl (fun r hr => by
      have := hS' 0 (by norm_num); have := hS' 1 (by norm_num); have := hS' 3 (by norm_num)
      interval_cases r <;> simp [pp5_0, pp5_1, pp5_2, pp5_3, pp5_4] <;> omega)
  by_cases a4 : 7 ≤ #(S 3)
  · exact pick [-2, -1, 0, 1, 2] (okB_sound (by decide)) rfl (fun r hr => by
      have := hS' 0 (by norm_num); have := hS' 1 (by norm_num); have := hS' 2 (by norm_num)
      interval_cases r <;> simp [pp5_0, pp5_1, pp5_2, pp5_3, pp5_4] <;> omega)
  -- residual
  have s0 := hS 0 (by norm_num)
  have s1 := hS 1 (by norm_num)
  have s2 := hS 2 (by norm_num)
  have s3 := hS 3 (by norm_num)
  have e0 : y 0 = 0 := by omega
  have e1 : y 1 = 1 := by omega
  have e2 : y 2 = 2 := by omega
  have e3 : y 3 = 3 := by omega
  have hq : q = 0 := by
    rcases le_total q (y 4 - y 0) with h | h
    · rw [min_eq_left h] at s0; omega
    · rw [min_eq_right h] at s0; omega
  subst hq
  have hSj : ∀ j < 4, S j = (Ico 1 U).filter (fun x => y 4 < x + j ∧ x + j ∉ G) := fun j hj => by
    have : y j = j := by interval_cases j <;> assumption
    simp only [hSdef, this]
  have u0 : U + 0 ∉ G := fun h => by
    have := step (U := U) (v := y 4) (a := 0) (b := 1) rfl h
    rw [← hSj 0 (by norm_num), ← hSj 1 (by norm_num)] at this; omega
  have u1 : U + 1 ∉ G := fun h => by
    have := step (U := U) (v := y 4) (a := 1) (b := 2) rfl h
    rw [← hSj 1 (by norm_num), ← hSj 2 (by norm_num)] at this; omega
  have u2 : U + 2 ∉ G := fun h => by
    have := step (U := U) (v := y 4) (a := 2) (b := 3) rfl h
    rw [← hSj 2 (by norm_num), ← hSj 3 (by norm_num)] at this; omega
  refine residual (S 0) hK hv4 hvM (e0 ▸ yG 0) (e1 ▸ yG 1) (e2 ▸ yG 2) (e3 ▸ yG 3) (yG 4) hlc
    (by omega) hUC.2 (fun x hx => ?_) (fun x h1 h2 h3 => ?_) (by omega) u0 u1 u2
  · simp only [hSdef, mem_filter, mem_Ico, e0, Nat.add_zero] at hx
    exact ⟨hx.2.1, hx.1.2, hx.2.2⟩
  · simp only [hSdef, mem_filter, mem_Ico, e0, Nat.add_zero]
    exact ⟨⟨by omega, h2⟩, h1, h3⟩

theorem coreF5 {q K : ℕ} {G : Finset ℕ} (hK : #G ≤ K) :
    ∃ yp xp lp, Lay2 q G (K + 9) (K + 6) 0 5 6 1 pp5 (fun _ => 5) (fun _ => 0) yp xp lp := by
  obtain ⟨p, x, lp, h⟩ := place hK
  exact ⟨p, x, fun _ => lp, mk h⟩

end F5

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

namespace F5

noncomputable def eP (u v : V) : ℕ :=
  if v ∈ hch T u then enumOf (hch T u) (fun c => #(T.ch c)) v else 4

noncomputable def B3 (u : V) : Finset V := (bareG T u).filter fun w => eP T u (T.par w) = 3

noncomputable def eG (u w : V) : ℕ :=
  if w ∈ bareG T u then
    (if eP T u (T.par w) < 3 then eP T u (T.par w) else 3 + enumOf (B3 T u) (fun _ => (0 : ℕ)) w)
  else 5

theorem disj_ch {a b : V} (h : a ≠ b) : Disjoint (T.ch a) (T.ch b) :=
  disjoint_left.2 fun w h1 h2 => h ((ch_par T h1).symm.trans (ch_par T h2))

theorem enum (u : V) (hh : #(hch T u) = 4) (hs : s2 T u = 1) (hP : #(cents T u) = 1)
    (hl : #(mixd T u) = 0) (hT : #(bareG T u) = 5) :
    Enum T u (tLv T u) 5 6 #(fLv T u) pp5 (fun _ => 5) (oD T u) (eP T u) (eG T u) (mL T u) := by
  have hmix : mixd T u = ∅ := card_eq_zero.1 hl
  have bpar : ∀ w ∈ bareG T u, T.par w ∈ hch T u := fun w hw => by
    rcases bare_par T hw with h | h
    · exact h
    · rw [hmix] at h; simp at h
  have hs' : #(sch T u) = 1 := hs
  have one : ∀ S : Finset V, #S ≤ 1 → ∀ v ∈ S, ∀ w ∈ S, v = w := fun S h v hv w hw =>
    card_le_one.1 h v hv w hw
  have eH := enumOf_enum (hch T u) (fun c => #(T.ch c))
  have ePh : ∀ v ∈ hch T u, eP T u v = enumOf (hch T u) (fun c => #(T.ch c)) v := fun v h => by
    simp only [eP, if_pos h]
  have ePs : ∀ v ∈ sch T u, eP T u v = 4 := fun v h => by
    simp only [eP, if_neg (fun h' => disjoint_left.1 (hch_sch_disj T u) h' h)]
  have ePlt : ∀ v ∈ hch T u, eP T u v < 4 := fun v h => by rw [ePh v h]; have := eH.lt v h; omega
  have ePi : ∀ v ∈ hch T u, ∀ w ∈ hch T u, eP T u v = eP T u w → v = w := fun v hv w hw e => by
    rw [ePh v hv, ePh w hw] at e; exact eH.inj v hv w hw e
  have sur : ∀ k < 4, ∃ A ∈ hch T u, eP T u A = k := fun k hk => by
    obtain ⟨A, hA, e⟩ := eH.surj (show k < #(hch T u) by omega)
    exact ⟨A, hA, by rw [ePh A hA, e]⟩
  obtain ⟨A0, hA0, e0⟩ := sur 0 (by norm_num)
  obtain ⟨A1, hA1, e1⟩ := sur 1 (by norm_num)
  obtain ⟨A2, hA2, e2⟩ := sur 2 (by norm_num)
  obtain ⟨A3, hA3, e3⟩ := sur 3 (by norm_num)
  have mono : ∀ {a b : V}, a ∈ hch T u → b ∈ hch T u → eP T u a < eP T u b →
      #(T.ch a) ≤ #(T.ch b) := fun ha hb h => by
    rw [ePh _ ha, ePh _ hb] at h
    exact enumOf_le (κ := fun c => #(T.ch c)) ha hb h
  have pos : ∀ {a : V}, a ∈ hch T u → 1 ≤ #(T.ch a) := fun ha => by
    obtain ⟨-, h1, -⟩ := (mem_hch T).1 ha
    exact card_pos.2 (nonempty_iff_ne_empty.2 ((htGe_one T).1 h1))
  have ne : ∀ {a b : V}, a ∈ hch T u → b ∈ hch T u → eP T u a ≠ eP T u b → a ≠ b :=
    fun _ _ h e => h (by rw [e])
  have m01 := mono hA0 hA1 (by omega)
  have m12 := mono hA1 hA2 (by omega)
  have m23 := mono hA2 hA3 (by omega)
  have p0 := pos hA0
  have hsum : #(T.ch A0) + #(T.ch A1) + #(T.ch A2) + #(T.ch A3) ≤ 5 := by
    have d01 := disj_ch T (ne hA0 hA1 (by omega))
    have d02 := disj_ch T (ne hA0 hA2 (by omega))
    have d03 := disj_ch T (ne hA0 hA3 (by omega))
    have d12 := disj_ch T (ne hA1 hA2 (by omega))
    have d13 := disj_ch T (ne hA1 hA3 (by omega))
    have d23 := disj_ch T (ne hA2 hA3 (by omega))
    rw [← card_union_of_disjoint d01, ← card_union_of_disjoint (disjoint_union_left.2 ⟨d02, d12⟩),
      ← card_union_of_disjoint (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨d03, d13⟩, d23⟩),
      ← hT]
    refine card_le_card (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) <;>
      exact fun w hw => ch_hch_bare T (by assumption) hw
  have c2 : #(T.ch A2) ≤ 1 := by omega
  have c3 : #(T.ch A3) ≤ 2 := by omega
  have parA : ∀ w ∈ bareG T u, ∀ {A : V}, A ∈ hch T u → eP T u (T.par w) = eP T u A →
      w ∈ T.ch A := fun w hw A hA e => by
    rw [← ePi _ (bpar w hw) _ hA e]
    exact (gS_par T (bare_gS T hw)).2.1
  have hB3 : #(B3 T u) ≤ 2 := (card_le_card fun w hw => by
    obtain ⟨hw, he⟩ := mem_filter.1 hw
    exact parA w hw hA3 (by rw [he, e3])).trans c3
  have eB := enumOf_enum (B3 T u) (fun _ => (0 : ℕ))
  have uniq : ∀ v ∈ bareG T u, ∀ w ∈ bareG T u, eP T u (T.par v) < 3 →
      eP T u (T.par v) = eP T u (T.par w) → v = w := fun v hv w hw h3 e => by
    have hk : eP T u (T.par v) = 0 ∨ eP T u (T.par v) = 1 ∨ eP T u (T.par v) = 2 := by omega
    rcases hk with k | k | k
    · exact one _ (by omega) v (parA v hv hA0 (by rw [k, e0])) w (parA w hw hA0 (by rw [← e, k, e0]))
    · exact one _ (by omega) v (parA v hv hA1 (by rw [k, e1])) w (parA w hw hA1 (by rw [← e, k, e1]))
    · exact one _ (by omega) v (parA v hv hA2 (by rw [k, e2])) w (parA w hw hA2 (by rw [← e, k, e2]))
  have eGc : ∀ w ∈ cents T u, eG T u w = 5 := fun w hw => by
    simp only [eG, if_neg (cent_not_bare T hw)]
  have eGb : ∀ w ∈ bareG T u, (eP T u (T.par w) < 3 ∧ eG T u w = eP T u (T.par w)) ∨
      (eP T u (T.par w) = 3 ∧ w ∈ B3 T u ∧
        eG T u w = 3 + enumOf (B3 T u) (fun _ => (0 : ℕ)) w) := fun w hw => by
    have := ePlt _ (bpar w hw)
    by_cases h : eP T u (T.par w) < 3
    · exact Or.inl ⟨h, by simp only [eG, if_pos hw, if_pos h]⟩
    · exact Or.inr ⟨by omega, mem_filter.2 ⟨hw, by omega⟩, by simp only [eG, if_pos hw, if_neg h]⟩
  have parS : ∀ v ∈ pars T u, v ∉ hch T u → v ∈ sch T u := fun v hv h => by
    rcases mem_union.1 ((pars_eq T u) ▸ hv) with a | a
    · exact absurd a h
    · exact a
  exact {
    hD := fun v hv => (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
    hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
    hP := fun v hv => by
      by_cases h : v ∈ hch T u
      · have := ePlt v h; omega
      · rw [ePs v (parS v hv h)]; omega
    hPi := fun v hv w hw e => by
      by_cases a : v ∈ hch T u <;> by_cases b : w ∈ hch T u
      · exact ePi v a w b e
      · rw [ePs w (parS w hw b)] at e; have := ePlt v a; omega
      · rw [ePs v (parS v hv a)] at e; have := ePlt w b; omega
      · exact one _ (by omega) v (parS v hv a) w (parS w hw b)
    hG := fun w hw => by
      by_cases hb : w ∈ bareG T u
      · rcases eGb w hb with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · rw [h2]; refine ⟨by omega, ?_⟩; unfold pp5; rw [if_pos h1]
        · rw [h3]
          have := eB.lt w h2
          refine ⟨by omega, ?_⟩; unfold pp5; rw [if_neg (by omega), if_pos (by omega), h1]
      · have hc := bare_or_cent T hw hb
        rw [eGc w hc, ePs _ (par_cent T hc)]
        exact ⟨by omega, rfl⟩
    hGi := fun v hv w hw e => by
      by_cases hbv : v ∈ bareG T u <;> by_cases hbw : w ∈ bareG T u
      · rcases eGb v hbv with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;>
          rcases eGb w hbw with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
        · rw [a2, b2] at e; exact uniq v hbv w hbw a1 e
        · rw [a2, b3] at e; omega
        · rw [a3, b2] at e; omega
        · rw [a3, b3] at e; exact eB.inj v a2 w b2 (by omega)
      · rw [eGc w (bare_or_cent T hw hbw)] at e
        rcases eGb v hbv with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩
        · rw [a2] at e; omega
        · rw [a3] at e; have := eB.lt v a2; omega
      · rw [eGc v (bare_or_cent T hv hbv)] at e
        rcases eGb w hbw with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
        · rw [b2] at e; omega
        · rw [b3] at e; have := eB.lt w b2; omega
      · exact one _ (by omega) v (bare_or_cent T hv hbv) w (bare_or_cent T hw hbw)
    hL := fun x hx => ⟨(enumOf_enum (fLv T u) fun _ => (0 : ℕ)).lt x hx,
      by rw [eGc _ (fLv_cent T hx)]⟩
    hLi := (enumOf_enum (fLv T u) fun _ => (0 : ℕ)).inj }

end F5

/-- **[F] Lemma `five`**: tuple `(4, 1, 1, 0, 0, 1, t)`, terminal profile `(9, t + 6)`. -/
theorem f5T (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (4, 1, 1, 0, 0, 1)) :
    UProf T.par col (shortT T u) u 9 ((tupOf T u).t + 6) := by
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hτ
  have eT : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = #(bareG T u) := (card_bareG T u).symm
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have hh : #(hch T u) = 4 := h1
  have hs' : s2 T u = 1 := h2
  have hP : #(cents T u) = 1 := h3
  have hl : #(mixd T u) = 0 := h5
  have hb : #(bareG T u) = 5 := by omega
  have hD : #(fLv T u) = 1 := by omega
  have he := F5.enum T u hh hs' hP hl hb
  refine fun q Z _ => ?_
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
  have hc := card_downG Z a
  obtain ⟨yp, xp, lp, hlay⟩ := F5.coreF5 (q := q) (G := downG Z a) (K := #(downG Z a)) le_rfl
  have hs := hlay.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hlay.yp_G i hi))
    (fun r hr => not_mem_of_downG (hlay.row_G r hr))
    (fun l hl' => not_mem_of_downG (hlay.lf_G l hl'))
  have hm := hs.mono (X' := 9 + #Z) (Y' := (tupOf T u).t + 6 + #Z) (by omega)
    (by have : tLv T u = (tupOf T u).t := rfl; omega)
  have hm' : Lay2 q Z (9 + #Z) ((tupOf T u).t + 6 + #Z) (tLv T u) 5 6 #(fLv T u) F5.pp5
      (fun _ => 5) dl (fun i => yp i + a) xp (fun l => lp l + a) := by
    rw [hD]; exact hm
  obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm' (oD T u) (F5.eP T u) (F5.eG T u) (mL T u)
    he.hD he.hDi he.hP he.hPi he.hG he.hGi he.hL he.hLi
  exact ⟨pos, hfit⟩

end Tree

end SevenFifths
