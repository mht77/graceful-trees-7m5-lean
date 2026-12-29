import SFScLay

/-!
# Two parents with one-leaf centres (`source-18b/highwork/high.tex` Theorem 1, one extra first
position)

Tuple `(h, s, P, e, ℓ, ρ) = (0, 2, 2, 0, 0, 0)`: the root has two children, each with one centre
carrying one leaf. Terminal unit profile `(4, 4 + t)` (`[G]` row of `term_two` at `t = 0`).
Construction (high.tex l.45–113 at `a = b = 0`, `d = 1`): parents at `0` and the first positive
permitted `w`; the two largest permitted `s < s'` in `[q + w + 1, q + 3 + k]`; centres `s'` under
`0` and `s - w` under `w`; leaves in `[w + 1, 4 + k)`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace Spd

def yv (a b : ℕ) (i : ℕ) : ℕ := if i = 0 then a else b

/-- A layout from six values: parents `p0, p1`, centre `x_i` under `p_i`, leaf `y_i` at `x_i`. -/
theorem mk {q : ℕ} {G : Finset ℕ} {X Y p0 p1 x0 x1 y0 y1 : ℕ}
    (h2 : [p0, p1, y0, y1].Nodup ∧ p0 < Y ∧ p1 < Y ∧ y0 < Y ∧ y1 < Y)
    (h1 : x0 ≠ x1 ∧ q + 1 ≤ x0 ∧ q + 1 ≤ x1 ∧ x0 < q + X ∧ x1 < q + X)
    (hs : [p0, p1, x0 + p0, x1 + p1, y0 + x0, y1 + x1].Nodup)
    (hG : p0 ∉ G ∧ p1 ∉ G ∧ x0 + p0 ∉ G ∧ x1 + p1 ∉ G ∧ y0 + x0 ∉ G ∧ y1 + x1 ∉ G) :
    Lay2 q G X Y 0 2 2 2 id id (fun _ => 0) (yv p0 p1) (yv x0 x1) (yv y0 y1) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h2 hs
  obtain ⟨⟨⟨a1, a2, a3⟩, ⟨b2, b3⟩, c3⟩, l0, l1, l2, l3⟩ := h2
  obtain ⟨⟨d1, d2, d3, d4, d5⟩, ⟨e2, e3, e4, e5⟩, ⟨f3, f4, f5⟩, ⟨g4, g5⟩, h5⟩ := hs
  obtain ⟨G0, G1, G2, G3, G4, G5⟩ := hG
  refine
    { pp_lt := fun r hr => by simpa using hr
      lc_lt := fun l hl => by simpa using hl
      dl_lt := fun j hj => absurd hj (by omega)
      dl_inj := fun j hj => absurd hj (by omega)
      dl_G := fun j hj => absurd hj (by omega)
      dl_yp := fun j hj => absurd hj (by omega)
      dl_lp := fun j hj => absurd hj (by omega)
      yp_lt := fun i hi => ?_
      yp_inj := fun i hi i' hi' e => ?_
      yp_G := fun i hi => ?_
      yp_lp := fun i hi l hl => ?_
      yp_row := fun i hi r hr => ?_
      yp_lf := fun i hi l hl => ?_
      xp_rng := fun r hr => ?_
      xp_inj := fun r hr r' hr' e => ?_
      row_inj := fun r hr r' hr' e => ?_
      row_G := fun r hr => ?_
      row_lf := fun r hr l hl => ?_
      lp_lt := fun l hl => ?_
      lp_inj := fun l hl l' hl' e => ?_
      lf_inj := fun l hl l' hl' e => ?_
      lf_G := fun l hl => ?_ } <;>
    (try interval_cases i) <;> (try interval_cases i') <;> (try interval_cases r) <;>
    (try interval_cases r') <;> (try interval_cases l) <;> (try interval_cases l') <;>
    simp only [yv, id, if_true, if_false, Nat.one_ne_zero, ↓reduceIte] at * <;>
    first | omega | assumption | tauto

theorem pick2 {A B : Finset ℕ} (hA : 2 ≤ #A) (hB : 2 ≤ #B) {c s : ℕ} (hcs : c < s) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a + c ≠ b + s := by
  have hBn : B.Nonempty := card_pos.1 (by omega)
  have hlt : B.min' hBn < B.max' hBn := min'_lt_max'_of_card B (by omega)
  obtain ⟨a, ha, hab⟩ : ∃ a ∈ A, a ≠ B.max' hBn := by
    by_contra h
    push_neg at h
    have : A ⊆ {B.max' hBn} := fun x hx => mem_singleton.2 (h x hx)
    have := card_le_card this
    rw [card_singleton] at this
    omega
  by_cases h : a + c = B.max' hBn + s
  · exact ⟨a, ha, B.min' hBn, min'_mem _ _, by omega, by omega⟩
  · exact ⟨a, ha, B.max' hBn, max'_mem _ _, hab, h⟩

theorem filt_ge (R G : Finset ℕ) (c w : ℕ) (hR : ∀ y ∈ R, w < c + y) :
    #(R.filter (fun y => c + y ∈ G)) ≤ #(G.filter (w < ·)) :=
  card_le_card_of_injOn (c + ·) (fun y hy => by
    simp only [coe_filter, Set.mem_setOf_eq] at hy ⊢; exact ⟨hy.2, hR y hy.1⟩)
    (fun a _ b _ h => by simpa using h)

/-- **The core with `0 ∉ G`**: lengths `(4 + k, 4 + k)`. -/
theorem core0 (q : ℕ) (G : Finset ℕ) (h0 : 0 ∉ G) :
    ∃ yp xp lp, Lay2 q G (4 + #G) (4 + #G) 0 2 2 2 id id (fun _ => 0) yp xp lp := by
  classical
  set k := #G with hk
  have hex : ∃ n, 0 < n ∧ n ∉ G := by
    refine ⟨G.sup id + 1, by omega, fun h => ?_⟩
    have := Finset.le_sup (f := id) h; simp only [id] at this; omega
  set w := Nat.find hex with hwdef
  have hw : 0 < w ∧ w ∉ G := Nat.find_spec hex
  have hlow : ∀ n, 0 < n → n < w → n ∈ G := fun n h1 h2 => by
    have := Nat.find_min hex h2
    by_contra h; exact this ⟨h1, h⟩
  have c1 : w - 1 ≤ #(G.filter (· < w)) := by
    have : Ioo 0 w ⊆ G.filter (· < w) := fun n hn => by
      simp only [mem_Ioo] at hn; exact mem_filter.2 ⟨hlow n hn.1 hn.2, hn.2⟩
    have := card_le_card this; rw [Nat.card_Ioo] at this; omega
  have c2 : #(G.filter (· < w)) + #(G.filter (w < ·)) ≤ k := by
    rw [← card_union_of_disjoint (disjoint_left.2 fun z h1 h2 => by
      simp only [mem_filter] at h1 h2; omega)]
    exact card_le_card fun z hz => by simp only [mem_union, mem_filter] at hz; tauto
  set U := #(G.filter (w < ·)) with hU
  have hwk : w ≤ k + 1 := by omega
  set M := q + 3 + k with hM
  set H := 4 + k with hH
  set I := (Icc (q + w + 1) M).filter (· ∉ G) with hI
  have cI : 2 ≤ #I := by
    have hsub : Icc (q + w + 1) M ⊆ I ∪ (Icc (q + w + 1) M).filter (· ∈ G) := fun x hx => by
      by_cases h : x ∈ G
      · exact mem_union_right _ (mem_filter.2 ⟨hx, h⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
    have e := (card_le_card hsub).trans (card_union_le _ _)
    have : #((Icc (q + w + 1) M).filter (· ∈ G)) ≤ U :=
      card_le_card fun x hx => by
        simp only [mem_filter, mem_Icc] at hx; exact mem_filter.2 ⟨hx.2, by omega⟩
    rw [Nat.card_Icc] at e
    omega
  have hIn : I.Nonempty := card_pos.1 (by omega)
  set s' := I.max' hIn with hs'
  have hs'I := max'_mem I hIn
  have hI2 : (I.erase s').Nonempty := card_pos.1 (by rw [card_erase_of_mem hs'I]; omega)
  set s := (I.erase s').max' hI2 with hsdef
  have hsI := max'_mem _ hI2
  have hss : s < s' := lt_of_le_of_ne (le_max' I s (mem_of_mem_erase hsI)) (ne_of_mem_erase hsI)
  replace hs'I : s' ∈ (Icc (q + w + 1) M).filter (· ∉ G) := hs'I
  rw [mem_filter, mem_Icc] at hs'I
  have hsI' : s ∈ (Icc (q + w + 1) M).filter (· ∉ G) := mem_of_mem_erase hsI
  rw [mem_filter, mem_Icc] at hsI'
  set c := s - w with hc
  have hcw : c + w = s := by omega
  -- the two leaves
  have hleaf : ∃ ya yb, w + 1 ≤ ya ∧ ya < H ∧ w + 1 ≤ yb ∧ yb < H ∧ ya ≠ yb ∧ c + ya ∉ G ∧
      c + ya ≠ s' ∧ s' + yb ∉ G ∧ ya + c ≠ yb + s' := by
    set R := Ico (w + 1) H with hR
    have cR : #R = 3 + k - w := by rw [hR, Nat.card_Ico]; omega
    have bad := filt_ge R G c w (fun y hy => by simp only [hR, mem_Ico] at hy; omega)
    have bad' := filt_ge R G s' w (fun y hy => by simp only [hR, mem_Ico] at hy; omega)
    have one : #(R.filter (fun y => c + y = s')) ≤ 1 :=
      card_le_one.2 fun a ha b hb => by simp only [mem_filter] at ha hb; omega
    set A := R.filter (fun y => c + y ∉ G ∧ c + y ≠ s') with hA
    set B := R.filter (fun y => s' + y ∉ G) with hB
    have cA : #R ≤ #A + #(R.filter (fun y => c + y ∈ G)) + #(R.filter (fun y => c + y = s')) := by
      have : R ⊆ A ∪ R.filter (fun y => c + y ∈ G) ∪ R.filter (fun y => c + y = s') :=
        fun y hy => by
          simp only [hA, mem_union, mem_filter]
          by_cases h1 : c + y ∈ G
          · exact Or.inl (Or.inr ⟨hy, h1⟩)
          by_cases h2 : c + y = s'
          · exact Or.inr ⟨hy, h2⟩
          · exact Or.inl (Or.inl ⟨hy, h1, h2⟩)
      exact (card_le_card this).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    have cB : 2 ≤ #B := by
      have hsub : R ⊆ B ∪ R.filter (fun y => s' + y ∈ G) := fun y hy => by
        by_cases h : s' + y ∈ G
        · exact mem_union_right _ (mem_filter.2 ⟨hy, h⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨hy, h⟩)
      have e := (card_le_card hsub).trans (card_union_le _ _)
      omega
    by_cases hhi : ∀ g ∈ G, w < g → g < c + H
    · obtain ⟨ya, hya⟩ : A.Nonempty := card_pos.1 (by omega)
      simp only [hA, hR, mem_filter, mem_Ico] at hya
      have top : ∀ yb, H - 2 ≤ yb → yb < H → s' + yb ∉ G := fun yb h1 h2 hg => by
        have := hhi _ hg (by omega); omega
      by_cases hy1 : ya = H - 1
      · exact ⟨ya, H - 2, by omega, by omega, by omega, by omega, by omega, hya.2.1, hya.2.2,
          top _ le_rfl (by omega), by omega⟩
      · exact ⟨ya, H - 1, by omega, by omega, by omega, by omega, hy1, hya.2.1, hya.2.2,
          top _ (by omega) (by omega), by omega⟩
    · push_neg at hhi
      obtain ⟨g0, hg0, hwg, hg0c⟩ := hhi
      have bad2 : #(R.filter (fun y => c + y ∈ G)) ≤ U - 1 := by
        have : #(R.filter (fun y => c + y ∈ G)) ≤ #((G.filter (w < ·)).erase g0) :=
          card_le_card_of_injOn (c + ·) (fun y hy => by
            simp only [coe_filter, coe_erase, Set.mem_diff, Set.mem_setOf_eq,
              Set.mem_singleton_iff, hR, mem_Ico] at hy ⊢
            refine ⟨⟨hy.2, by omega⟩, by omega⟩)
            (fun a _ b _ h => by simpa using h)
        rw [card_erase_of_mem (mem_filter.2 ⟨hg0, hwg⟩)] at this
        exact this
      have hU1 : 1 ≤ U := card_pos.2 ⟨g0, mem_filter.2 ⟨hg0, hwg⟩⟩
      obtain ⟨ya, hya, yb, hyb, hne, hsum⟩ := pick2 (A := A) (B := B) (by omega) cB
        (show c < s' by omega)
      simp only [hA, hB, hR, mem_filter, mem_Ico] at hya hyb
      exact ⟨ya, yb, hya.1.1, hya.1.2, hyb.1.1, hyb.1.2, hne, hya.2.1, hya.2.2, hyb.2, hsum⟩
  obtain ⟨ya, yb, a1, a2, b1, b2, hne, hA1, hA2, hB1, hsum⟩ := hleaf
  refine ⟨_, _, _, mk (p0 := 0) (p1 := w) (x0 := s') (x1 := c) (y0 := yb) (y1 := ya)
    ⟨by simp; omega, by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega, by omega⟩ (by simp; omega)
    ⟨h0, hw.2, by simpa using hs'I.2, by rw [hcw]; exact hsI'.2, by rw [Nat.add_comm]; exact hB1,
      by rw [Nat.add_comm]; exact hA1⟩⟩

theorem zero_downG (G : Finset ℕ) {a : ℕ} (ha : a ∉ G) : 0 ∉ downG G a := fun h => by
  simp only [downG, mem_image, mem_filter] at h
  obtain ⟨z, ⟨hz, haz⟩, e⟩ := h
  exact ha (by rwa [show a = z by omega])

/-- **The core, any guards**: strip the initial guard run (high.tex l.244–247). -/
theorem core (q : ℕ) (G : Finset ℕ) :
    ∃ yp xp lp, Lay2 q G (4 + #G) (4 + #G) 0 2 2 2 id id (fun _ => 0) yp xp lp := by
  classical
  have hex : ∃ n, n ∉ G := by
    refine ⟨G.sup id + 1, fun h => ?_⟩
    have := Finset.le_sup (f := id) h; simp only [id] at this; omega
  set a := Nat.find hex
  have ha : a ∉ G := Nat.find_spec hex
  have hlow : range a ⊆ G.filter (· < a) := fun n hn => by
    simp only [mem_range] at hn
    exact mem_filter.2 ⟨by have := Nat.find_min hex hn; simpa using this, hn⟩
  have c1 := card_le_card hlow
  rw [card_range] at c1
  have c2 := card_downG G a
  obtain ⟨yp, xp, lp, hl⟩ := core0 q (downG G a) (zero_downG G ha)
  have hs := hl.shift (G := G) (t := 0) (a := a) (dl := fun _ => 0) (fun j hj => absurd hj (by omega))
    (fun j hj => absurd hj (by omega)) (fun j hj => absurd hj (by omega))
    (fun i hi => not_mem_of_downG (hl.yp_G i hi)) (fun r hr => not_mem_of_downG (hl.row_G r hr))
    (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
  exact ⟨_, _, _, hs.mono (by omega) (by omega)⟩

end Spd

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

namespace Spd

theorem injOn_of_onto {s t : Finset V} (f : V → V) (hm : ∀ x ∈ s, f x ∈ t)
    (hs : ∀ y ∈ t, ∃ x ∈ s, f x = y) (hc : #s = #t) : Set.InjOn f s := by
  have : s.image f = t := by
    ext y; simp only [mem_image]
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ hm x hx, fun hy => hs y hy⟩
  exact card_image_iff.1 (by rw [this, hc])

noncomputable def eP (u : V) : V → ℕ := enumOf (sch T u) fun _ => (0 : ℕ)

theorem enum (u : V) (hh : #(hch T u) = 0) (hs : s2 T u = 2) (hP : #(cents T u) = 2)
    (hT : #(bareG T u) = 0) (hD : #(fLv T u) = 2) :
    Enum T u (tLv T u) 2 2 2 id id (oD T u) (eP T u) (fun w => eP T u (T.par w))
      (fun x => eP T u (T.par (T.par x))) := by
  have hs' : #(sch T u) = 2 := hs
  have hhe : hch T u = ∅ := card_eq_zero.1 hh
  have hbe : bareG T u = ∅ := card_eq_zero.1 hT
  have psch : ∀ v ∈ pars T u, v ∈ sch T u := fun v hv => by
    rcases mem_union.1 ((pars_eq T u) ▸ hv) with h | h
    · rw [hhe] at h; simp at h
    · exact h
  have gcent : ∀ w ∈ gS T u, w ∈ cents T u := fun w hw =>
    bare_or_cent T hw (by rw [hbe]; simp)
  have eE := enumOf_enum (sch T u) (fun _ => (0 : ℕ))
  have inj1 : Set.InjOn T.par (cents T u) := injOn_of_onto T.par (fun w hw => par_cent T hw)
    (fun c hc => by
      obtain ⟨hcu, h2, h3⟩ := (mem_sch T).1 hc
      obtain ⟨w, hw, h1⟩ := (htGe_succ T).1 h2
      exact ⟨w, mem_filter.2 ⟨(mem_gS T).2 ⟨c, hcu, h3, hw⟩, (htGe_one T).1 h1⟩, ch_par T hw⟩)
    (by rw [hP, hs'])
  have inj2 : Set.InjOn T.par (fLv T u) := injOn_of_onto T.par (fun x hx => fLv_cent T hx)
    (fun w hw => by
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 (mem_filter.1 hw).2
      exact ⟨x, mem_biUnion.2 ⟨w, cent_gS T hw, hx⟩, ch_par T hx⟩)
    (by rw [hD, hP])
  have hGi : ∀ v ∈ gS T u, ∀ w ∈ gS T u, eP T u (T.par v) = eP T u (T.par w) → v = w :=
    fun v hv w hw h => inj1 (gcent v hv) (gcent w hw)
      (eE.inj _ (par_cent T (gcent v hv)) _ (par_cent T (gcent w hw)) h)
  exact {
    hD := fun v hv => (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
    hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
    hP := fun v hv => by have := eE.lt v (psch v hv); rw [hs'] at this; exact this
    hPi := fun v hv w hw h => eE.inj v (psch v hv) w (psch w hw) h
    hG := fun w hw => ⟨by have := eE.lt _ (par_cent T (gcent w hw)); rw [hs'] at this; exact this,
      rfl⟩
    hGi := hGi
    hL := fun x hx => ⟨by
      have := eE.lt _ (par_cent T (fLv_cent T hx)); rw [hs'] at this; exact this, rfl⟩
    hLi := fun v hv w hw h => inj2 hv hw
      (hGi _ (cent_gS T (fLv_cent T hv)) _ (cent_gS T (fLv_cent T hw)) h) }

end Spd

/-- **[G] Theorem 1 with one extra first position** (`source-18b/highwork/high.tex` l.25–47,
l.244–250), tuple `(0, 2, 2, 0, 0, 0, t)`: the terminal unit profile `(4, 4 + t)`. -/
theorem spider_uprof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 0) (hs : (tupOf T u).s = 2) (hP : (tupOf T u).P = 2)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    UProf T.par col (shortT T u) u 4 (4 + (tupOf T u).t) := by
  have eT := card_bareG T u
  have eD := card_fLv T u
  unfold Tup.T at eT; unfold Tup.D at eD
  have hen := Spd.enum T u (by exact hh) (by exact hs) (by exact hP) (by omega) (by omega)
  intro q Z _
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
  have hc := card_downG Z a
  obtain ⟨yp, xp, lp, hl⟩ := Spd.core q (downG Z a)
  have hsh := hl.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hl.yp_G i hi))
    (fun r hr => not_mem_of_downG (hl.row_G r hr)) (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
  have hm := hsh.mono (X' := 4 + #Z) (Y' := 4 + (tupOf T u).t + #Z) (by omega)
    (by show 4 + #(downG Z a) + a ≤ 4 + tLv T u + #Z; omega)
  obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm (oD T u) (Spd.eP T u)
    (fun w => Spd.eP T u (T.par w)) (fun x => Spd.eP T u (T.par (T.par x)))
    hen.hD hen.hDi hen.hP hen.hPi hen.hG hen.hGi hen.hL hen.hLi
  exact ⟨pos, hfit⟩

/-- The `[G]` hypothesis `hG` of `ttwo_all` (term_two). -/
theorem spider_hG (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) :
    tupOf T u = ⟨0, 2, 2, 0, 0, 0, 0⟩ → UProf T.par col (shortT T u) u 4 4 := fun h => by
  have := spider_uprof T col hcol u (by rw [h]) (by rw [h]) (by rw [h]) (by rw [h]) (by rw [h])
    (by rw [h])
  rwa [h] at this

end Tree

end SevenFifths
