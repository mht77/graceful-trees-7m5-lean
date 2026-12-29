import SFScArms
import SFScDouble

/-!
# Two arms (`P = s = 1`, `h = T = 1`): `source-18b/fifth/proof.tex` Lemma `single`, `N = 2`
(`[D]` Lemma `arms`)

`coreN2` (tree-free): parents at the first two permitted values `v < w`, grandchildren from the
first two permitted sums `a₁ < a₂` at least `q + w + 1` (five cases), the larger grandchild the
centre with its `D` leaves above `w`; at `q = 0`, `G = [2, K + 1]` the non-layered placement
(parents `0, K + 2`, grandchildren `1, K + 2`). Lengths `(3 + K, 2 + D + K)`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace N2

theorem pickD {S : Finset ℕ} {D : ℕ} (h : D ≤ #S) :
    ∃ lp : ℕ → ℕ, (∀ l < D, lp l ∈ S) ∧ ∀ l < D, ∀ l' < D, lp l = lp l' → l = l' := by
  obtain ⟨s, hsS, hsD⟩ := Finset.exists_subset_card_eq h
  exact ⟨fun l => if h : l < D then s.orderEmbOfFin hsD ⟨l, h⟩ else 0,
    fun l hl => by simp only [dif_pos hl]; exact hsS (s.orderEmbOfFin_mem hsD _),
    fun l hl l' hl' h => by
      simp only [dif_pos hl, dif_pos hl'] at h
      have := (s.orderEmbOfFin hsD).injective h
      simpa using this⟩

/-- Two arms, the second (parent `pc`, grandchild `xc`) carrying the `D` leaves `lp`. -/
theorem mk2 {q : ℕ} {G : Finset ℕ} {X Y D pb pc xb xc : ℕ} {lp : ℕ → ℕ}
    (hp : pb ≠ pc ∧ pb < Y ∧ pc < Y ∧ pb ∉ G ∧ pc ∉ G)
    (hx : xb ≠ xc ∧ q + 1 ≤ xb ∧ q + 1 ≤ xc ∧ xb < q + X ∧ xc < q + X)
    (hs : xb + pb ∉ G ∧ xc + pc ∉ G ∧ xb + pb ≠ xc + pc ∧ xb + pb ≠ pc ∧ xc + pc ≠ pb)
    (hl : ∀ l < D, lp l < Y ∧ lp l ≠ pb ∧ lp l ≠ pc ∧ lp l + xc ∉ G ∧ lp l + xc ≠ pb ∧
      lp l + xc ≠ pc ∧ lp l + xc ≠ xb + pb)
    (hli : ∀ l < D, ∀ l' < D, lp l = lp l' → l = l') :
    Lay2 q G X Y 0 2 2 D (fun r => r) (fun _ => 1) (fun _ => 0)
      (fun i => if i = 0 then pb else pc) (fun r => if r = 0 then xb else xc) lp := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  obtain ⟨s1, s2, s3, s4, s5⟩ := hs
  refine
    { pp_lt := fun r hr => hr
      lc_lt := fun _ _ => by omega
      dl_lt := fun j hj => absurd hj (by omega)
      dl_inj := fun j hj => absurd hj (by omega)
      dl_G := fun j hj => absurd hj (by omega)
      dl_yp := fun j hj => absurd hj (by omega)
      dl_lp := fun j hj => absurd hj (by omega)
      yp_lt := fun i hi => ?_
      yp_inj := fun i hi i' hi' e => ?_
      yp_G := fun i hi => ?_
      yp_lp := fun i hi l hl' => ?_
      yp_row := fun i hi r hr => ?_
      yp_lf := fun i hi l hl' => ?_
      xp_rng := fun r hr => ?_
      xp_inj := fun r hr r' hr' e => ?_
      row_inj := fun r hr r' hr' e => ?_
      row_G := fun r hr => ?_
      row_lf := fun r hr l hl' => ?_
      lp_lt := fun l hl' => (hl l hl').1
      lp_inj := hli
      lf_inj := fun l hl' l' hl'' e => hli l hl' l' hl'' (by simp only [one_ne_zero, ↓reduceIte] at e; omega)
      lf_G := fun l hl' => by simpa using (hl l hl').2.2.2.1 }
  · interval_cases i <;> simp only [↓reduceIte, one_ne_zero] <;> omega
  · interval_cases i <;> interval_cases i' <;> simp only [↓reduceIte, one_ne_zero] at e ⊢ <;> omega
  · interval_cases i <;> simp only [↓reduceIte, one_ne_zero] <;> assumption
  · have := hl l hl'
    interval_cases i <;> simp only [↓reduceIte, one_ne_zero] <;> omega
  · interval_cases i <;> interval_cases r <;> simp only [↓reduceIte, one_ne_zero] <;> omega
  · have := hl l hl'
    interval_cases i <;> simp only [↓reduceIte, one_ne_zero] <;> omega
  · interval_cases r <;> simp only [↓reduceIte, one_ne_zero] <;> omega
  · interval_cases r <;> interval_cases r' <;> simp only [↓reduceIte, one_ne_zero] at e ⊢ <;> omega
  · interval_cases r <;> interval_cases r' <;> simp only [↓reduceIte, one_ne_zero] at e ⊢ <;> omega
  · interval_cases r <;> simp only [↓reduceIte, one_ne_zero] <;> assumption
  · have := hl l hl'
    interval_cases r <;> simp only [↓reduceIte, one_ne_zero] <;> omega

/-- Two layered arms (sums at least `R`, parents below `R`, at most `R - 2` guards missing below
`R`): the larger grandchild takes the `D` leaves from `[R, 2 + D + K)`. -/
theorem layered2 {q : ℕ} {G : Finset ℕ} {K D R p p' x x' : ℕ} (hK : #G ≤ K)
    (hz : R - 2 ≤ #(G.filter (· < R))) (h2R : 2 ≤ R)
    (hp : p < R ∧ p' < R ∧ p ≠ p' ∧ p ∉ G ∧ p' ∉ G)
    (hx : x ≠ x' ∧ q + 1 ≤ x ∧ q + 1 ≤ x' ∧ x < q + (3 + K) ∧ x' < q + (3 + K))
    (hs : x + p ∉ G ∧ x' + p' ∉ G ∧ x + p ≠ x' + p' ∧ R ≤ x + p ∧ R ≤ x' + p') :
    ∃ yp xp lp, Lay2 q G (3 + K) (2 + D + K) 0 2 2 D (fun r => r) (fun _ => 1) (fun _ => 0)
      yp xp lp := by
  classical
  have key : ∀ pb pc xb xc : ℕ, pb < R → pc < R → pb ≠ pc → pb ∉ G → pc ∉ G → xb < xc →
      q + 1 ≤ xb → xc < q + (3 + K) → xb + pb ∉ G → xc + pc ∉ G → xb + pb ≠ xc + pc →
      R ≤ xb + pb → R ≤ xc + pc →
      ∃ yp xp lp, Lay2 q G (3 + K) (2 + D + K) 0 2 2 D (fun r => r) (fun _ => 1) (fun _ => 0)
        yp xp lp := by
    intro pb pc xb xc a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    have hc := Stage.card_list R (2 + D + K) xc G (G.filter (xc + R ≤ ·)) (fun r h1 h2 h3 => by
      simp only [mem_filter]; exact ⟨h3, by omega⟩)
    have hd : Disjoint (G.filter (· < R)) (G.filter (xc + R ≤ ·)) :=
      disjoint_left.2 fun z h1 h2 => by simp only [mem_filter] at h1 h2; omega
    have := card_union_of_disjoint hd
    have := card_le_card (union_subset (filter_subset (· < R) G) (filter_subset (xc + R ≤ ·) G))
    obtain ⟨lp, hlp, hli⟩ := pickD (S := (Ico R (2 + D + K)).filter (fun r => r + xc ∉ G))
      (D := D) (by omega)
    refine ⟨_, _, _, mk2 (pb := pb) (pc := pc) (xb := xb) (xc := xc) (lp := lp)
      ⟨a3, by omega, by omega, a4, a5⟩ ⟨by omega, a7, by omega, by omega, a8⟩
      ⟨a9, a10, a11, by omega, by omega⟩ (fun l hl => ?_) hli⟩
    have := hlp l hl
    simp only [mem_filter, mem_Ico] at this
    exact ⟨this.1.2, by omega, by omega, this.2, by omega, by omega, by omega⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hp
  obtain ⟨b1, b2, b3, b4, b5⟩ := hx
  obtain ⟨c1, c2, c3, c4, c5⟩ := hs
  rcases lt_or_gt_of_ne b1 with h | h
  · exact key p p' x x' a1 a2 a3 a4 a5 h b2 b5 c1 c2 c3 c4 c5
  · exact key p' p x' x a2 a1 (Ne.symm a3) a5 a4 h b3 b4 c2 c1 (Ne.symm c3) c5 c4

theorem coreN2 {q : ℕ} {G : Finset ℕ} {K D : ℕ} (hK : #G ≤ K) (hD : 1 ≤ D) :
    ∃ yp xp lp, Lay2 q G (3 + K) (2 + D + K) 0 2 2 D (fun r => r) (fun _ => 1) (fun _ => 0)
      yp xp lp := by
  classical
  set v := Stage.nxt G 0 0 with hv
  have hvG : v ∉ G := by simpa using Stage.nxt_avoid G 0 0
  have hvZ : ∀ n, n < v → n ∈ G := fun n h => by simpa using Stage.nxt_min G (c := 0) (Nat.zero_le n) h
  set w := Stage.nxt G (v + 1) 0 with hw
  have hw1 : v + 1 ≤ w := Stage.nxt_ge G _ 0
  have hwG : w ∉ G := by simpa using Stage.nxt_avoid G (v + 1) 0
  have hwZ : ∀ n, v + 1 ≤ n → n < w → n ∈ G := fun n h1 h2 => by
    simpa using Stage.nxt_min G (c := 0) h1 h2
  set R := w + 1 with hR
  set a1 := Stage.nxt G (q + R) 0 with ha1
  have ha1R : q + R ≤ a1 := Stage.nxt_ge G _ 0
  have ha1G : a1 ∉ G := by simpa using Stage.nxt_avoid G (q + R) 0
  have ha1Z : ∀ n, q + R ≤ n → n < a1 → n ∈ G := fun n h1 h2 => by
    simpa using Stage.nxt_min G (c := 0) h1 h2
  set a2 := Stage.nxt G (a1 + 1) 0 with ha2
  have ha21 : a1 + 1 ≤ a2 := Stage.nxt_ge G _ 0
  have ha2G : a2 ∉ G := by simpa using Stage.nxt_avoid G (a1 + 1) 0
  have ha2Z : ∀ n, a1 + 1 ≤ n → n < a2 → n ∈ G := fun n h1 h2 => by
    simpa using Stage.nxt_min G (c := 0) h1 h2
  -- guard counts
  have hzl : Ico 0 v ∪ Ico (v + 1) w ⊆ G.filter (· < R) := fun n hn => by
    simp only [mem_union, mem_Ico, mem_filter] at hn ⊢
    rcases hn with h | h
    · exact ⟨hvZ n h.2, by omega⟩
    · exact ⟨hwZ n h.1 h.2, by omega⟩
  have hz : R - 2 ≤ #(G.filter (· < R)) := by
    have hd : Disjoint (Ico 0 v) (Ico (v + 1) w) := disjoint_left.2 fun n h1 h2 => by
      simp only [mem_Ico] at h1 h2; omega
    have := card_le_card hzl
    rw [card_union_of_disjoint hd, Nat.card_Ico, Nat.card_Ico] at this
    omega
  have hgl : Ico (q + R) a1 ∪ Ico (a1 + 1) a2 ⊆ G.filter (fun z => q + R ≤ z ∧ z < a2) :=
    fun n hn => by
      simp only [mem_union, mem_Ico, mem_filter] at hn ⊢
      rcases hn with h | h
      · exact ⟨ha1Z n h.1 h.2, h.1, by omega⟩
      · exact ⟨ha2Z n h.1 h.2, by omega, h.2⟩
  have hg : a1 - (q + R) + (a2 - (a1 + 1)) ≤ #(G.filter (fun z => q + R ≤ z ∧ z < a2)) := by
    have hd : Disjoint (Ico (q + R) a1) (Ico (a1 + 1) a2) := disjoint_left.2 fun n h1 h2 => by
      simp only [mem_Ico] at h1 h2; omega
    have := card_le_card hgl
    rw [card_union_of_disjoint hd, Nat.card_Ico, Nat.card_Ico] at this
    exact this
  have hsplit : #(G.filter (· < R)) + #(G.filter (fun z => q + R ≤ z ∧ z < a2)) ≤ #G := by
    have hd : Disjoint (G.filter (· < R)) (G.filter (fun z => q + R ≤ z ∧ z < a2)) :=
      disjoint_left.2 fun z h1 h2 => by simp only [mem_filter] at h1 h2; omega
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hR2 : 2 ≤ R := by omega
  have hvR : v < R := by omega
  have hwR : w < R := by omega
  have hvw : v ≠ w := by omega
  clear_value a2 a1 R w v
  by_cases c1 : a2 - a1 ≠ w - v
  · exact layered2 (p := v) (p' := w) (x := a1 - v) (x' := a2 - w) hK hz hR2 ⟨hvR, hwR, hvw, hvG, hwG⟩
      ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by rw [show a1 - v + v = a1 by omega]; exact ha1G,
        by rw [show a2 - w + w = a2 by omega]; exact ha2G, by omega, by omega, by omega⟩
  push Not at c1
  by_cases c2 : 1 ≤ v
  · exact layered2 (p := v) (p' := w) (x := a2 - v) (x' := a1 - w) hK hz hR2 ⟨hvR, hwR, hvw, hvG, hwG⟩
      ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by rw [show a2 - v + v = a2 by omega]; exact ha2G,
        by rw [show a1 - w + w = a1 by omega]; exact ha1G, by omega, by omega, by omega⟩
  have hv0 : v = 0 := by omega
  by_cases c3 : 2 * w - 1 + (a1 - (q + R)) ≤ K
  · exact layered2 (p := v) (p' := w) (x := a2) (x' := a1 - w) hK hz hR2 ⟨hvR, hwR, hvw, hvG, hwG⟩
      ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by rw [show a2 + v = a2 by omega]; exact ha2G,
        by rw [show a1 - w + w = a1 by omega]; exact ha1G, by omega, by omega, by omega⟩
  -- tight: every guard is counted
  have tight : ∀ n, n ∉ G.filter (· < R) → n ∉ G.filter (fun z => q + R ≤ z ∧ z < a2) →
      n ∉ G := fun n h1 h2 hn => by
    have hd : Disjoint (G.filter (· < R) ∪ G.filter (fun z => q + R ≤ z ∧ z < a2)) {n} :=
      disjoint_left.2 fun z hz hz' => by
        rw [mem_singleton] at hz'; subst hz'
        rcases mem_union.1 hz with h | h
        · exact h1 h
        · exact h2 h
    have := card_union_of_disjoint hd
    have := card_le_card (union_subset (union_subset (filter_subset (· < R) G)
      (filter_subset (fun z => q + R ≤ z ∧ z < a2) G)) (singleton_subset_iff.2 hn))
    have hd2 : Disjoint (G.filter (· < R)) (G.filter (fun z => q + R ≤ z ∧ z < a2)) :=
      disjoint_left.2 fun z h1 h2 => by simp only [mem_filter] at h1 h2; omega
    have := card_union_of_disjoint hd2
    rw [card_singleton] at *
    omega
  by_cases c4 : 2 ≤ w
  · have hfree : a2 + 1 ∉ G := tight _ (by simp only [mem_filter]; omega)
      (by simp only [mem_filter]; omega)
    exact layered2 (p := v) (p' := w) (x := a1) (x' := a1 + 1) hK hz hR2 ⟨hvR, hwR, hvw, hvG, hwG⟩
      ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by rw [show a1 + v = a1 by omega]; exact ha1G,
        by rw [show a1 + 1 + w = a2 + 1 by omega]; exact hfree, by omega, by omega, by omega⟩
  have hw1' : w = 1 := by omega
  by_cases c5 : 1 ≤ q
  · have hfree : q + 1 ∉ G := tight _ (by simp only [mem_filter]; omega)
      (by simp only [mem_filter]; omega)
    exact layered2 (p := v) (p' := w) (x := q + 1) (x' := a1) hK hz hR2 ⟨hvR, hwR, hvw, hvG, hwG⟩
      ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by rw [show q + 1 + v = q + 1 by omega]; exact hfree,
        by rw [show a1 + w = a2 by omega]; exact ha2G, by omega, by omega, by omega⟩
  -- q = 0, G = [2, K + 1]: parents `0, K + 2`, grandchildren `1, K + 2`
  have hq0 : q = 0 := by omega
  have hfree : ∀ n, K + 2 ≤ n → n ∉ G := fun n hn => by
    by_cases hna : n = a1
    · rw [hna]; exact ha1G
    · exact tight _ (by simp only [mem_filter]; omega) (by simp only [mem_filter]; omega)
  have h1G : (1 : ℕ) ∉ G := by
    have := hwG; rw [hw1'] at this; exact this
  have h0G : (0 : ℕ) ∉ G := by have := hvG; rw [hv0] at this; exact this
  refine ⟨_, _, _, mk2 (pb := 0) (pc := K + 2) (xb := 1) (xc := K + 2)
    (lp := fun l => if l + 1 < K + 2 then l + 1 else l + 2)
    ⟨by omega, by omega, by omega, h0G, hfree _ le_rfl⟩ ⟨by omega, by omega, by omega, by omega,
      by omega⟩ ⟨h1G, hfree _ (by omega), by omega, by omega, by omega⟩
    (fun l hl => ?_) (fun l hl l' hl' e => ?_)⟩
  · split_ifs with h
    · exact ⟨by omega, by omega, by omega, hfree _ (by omega), by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega, hfree _ (by omega), by omega, by omega, by omega⟩
  · split_ifs at e <;> omega

end N2

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

namespace N2

noncomputable def eP (u v : V) : ℕ := if v ∈ hch T u then 0 else 1
noncomputable def eG (u w : V) : ℕ := if w ∈ bareG T u then 0 else 1

theorem enum (u : V) (hh : #(hch T u) = 1) (hs : s2 T u = 1) (hP : #(cents T u) = 1)
    (hl : #(mixd T u) = 0) (hT : #(bareG T u) = 1) :
    Enum T u (tLv T u) 2 2 #(fLv T u) (fun r => r) (fun _ => 1) (oD T u) (eP T u) (eG T u)
      (mL T u) := by
  have hmix : mixd T u = ∅ := card_eq_zero.1 hl
  have bpar : ∀ w ∈ bareG T u, T.par w ∈ hch T u := fun w hw => by
    rcases bare_par T hw with h | h
    · exact h
    · rw [hmix] at h; simp at h
  have one : ∀ S : Finset V, #S = 1 → ∀ v ∈ S, ∀ w ∈ S, v = w := fun S h v hv w hw =>
    card_le_one.1 (by omega) v hv w hw
  have hs' : #(sch T u) = 1 := hs
  have ePh : ∀ v ∈ hch T u, eP T u v = 0 := fun v h => by simp only [eP, if_pos h]
  have ePs : ∀ v ∈ sch T u, eP T u v = 1 := fun v h => by
    simp only [eP, if_neg (fun h' => disjoint_left.1 (hch_sch_disj T u) h' h)]
  have eGb : ∀ w ∈ bareG T u, eG T u w = 0 := fun w hw => by simp only [eG, if_pos hw]
  have eGc : ∀ w ∈ cents T u, eG T u w = 1 := fun w hw => by
    simp only [eG, if_neg (cent_not_bare T hw)]
  exact {
    hD := fun v hv => (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
    hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
    hP := fun v hv => by unfold eP; split_ifs <;> omega
    hPi := fun v hv w hw h => by
      rcases mem_union.1 ((pars_eq T u) ▸ hv) with a | a <;>
        rcases mem_union.1 ((pars_eq T u) ▸ hw) with b | b
      · exact one _ hh v a w b
      · rw [ePh v a, ePs w b] at h; omega
      · rw [ePs v a, ePh w b] at h; omega
      · exact one _ hs' v a w b
    hG := fun w hw => by
      by_cases hb : w ∈ bareG T u
      · rw [eGb w hb, ePh _ (bpar w hb)]; exact ⟨by omega, rfl⟩
      · have hc := bare_or_cent T hw hb
        rw [eGc w hc, ePs _ (par_cent T hc)]; exact ⟨by omega, rfl⟩
    hGi := fun v hv w hw h => by
      by_cases hbv : v ∈ bareG T u <;> by_cases hbw : w ∈ bareG T u
      · exact one _ hT v hbv w hbw
      · rw [eGb v hbv, eGc w (bare_or_cent T hw hbw)] at h; omega
      · rw [eGc v (bare_or_cent T hv hbv), eGb w hbw] at h; omega
      · exact one _ hP v (bare_or_cent T hv hbv) w (bare_or_cent T hw hbw)
    hL := fun x hx => ⟨(enumOf_enum (fLv T u) fun _ => (0 : ℕ)).lt x hx,
      by rw [eGc _ (fLv_cent T hx)]⟩
    hLi := (enumOf_enum (fLv T u) fun _ => (0 : ℕ)).inj }

end N2

/-- **Two arms** (`h = T = s = P = 1`): terminal profile `(3, t + 2 + D)`. -/
theorem n2T (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).l, (tupOf T u).ρ) =
      (1, 1, 1, 0, 0)) :
    UProf T.par col (shortT T u) u 3 ((tupOf T u).t + (2 + ((tupOf T u).P + (tupOf T u).e))) := by
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h1, h2, h3, h5, h6⟩ := hτ
  have eT := card_bareG T u
  have eD := card_fLv T u
  unfold Tup.T at eT; unfold Tup.D at eD
  have he := N2.enum T u (by exact h1) (by exact h2) (by exact h3) (by exact h5) (by omega)
  refine fun q Z _ => ?_
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
  have hc := card_downG Z a
  obtain ⟨yp, xp, lp, hl⟩ := N2.coreN2 (q := q) (G := downG Z a) (K := #(downG Z a))
    (D := #(fLv T u)) le_rfl (by omega)
  have hs := hl.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hl.yp_G i hi))
    (fun r hr => not_mem_of_downG (hl.row_G r hr)) (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
  have hm := hs.mono (X' := 3 + #Z)
    (Y' := (tupOf T u).t + (2 + ((tupOf T u).P + (tupOf T u).e)) + #Z) (by omega)
    (by have : tLv T u = (tupOf T u).t := rfl; omega)
  obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm (oD T u) (N2.eP T u) (N2.eG T u)
    (mL T u) he.hD he.hDi he.hP he.hPi he.hG he.hGi he.hL he.hLi
  exact ⟨pos, hfit⟩

end Tree

end SevenFifths
