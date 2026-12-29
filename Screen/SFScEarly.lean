import SFScL1

/-!
# Lemma `early` at `p = 4`, `e = 0`, `β = 0`, `u = 1` (`source-18b/fifth/proof.tex` l.314–420)

`coreE4` (tree-free): parents at the first `L` permitted values, `R` one past the last; the centre
of the last parent takes the first two permitted sums `a < b` from `q + R` on (first position
`a − (R − 1)`, leaf `R − 1 + (b − a)`); the bare rows and the other three centres by
`Stage.stage_ord` from `b + 1` on (zero saving); the three last leaves from `[R + b − a, L + 4 + K)`
by `three_pick`. Widths `(L + T + 5, L + 4)`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

theorem layE4 {q : ℕ} {G : Finset ℕ} {K L T R1 d xs a b S : ℕ} {pp lc' x ys lp xp : ℕ → ℕ}
    (hpp : ∀ r < T + 4, pp r < L) (hlcid : ∀ l < 4, lc' l = l)
    (ysR : ∀ i < L, ys i ≤ R1) (ysi : ∀ i < L, ∀ i' < L, ys i = ys i' → i = i')
    (ysG : ∀ i, ys i ∉ G) (hRL : R1 + 1 ≤ L + K)
    (hab : b = a + d + 1) (haxs : a = xs + R1) (hqxs : q + 1 ≤ xs)
    (hxsX : xs < q + (L + T + 5 + K)) (haG : a ∉ G) (hbG : b ∉ G) (p3 : ys (pp (T + 3)) = R1)
    (xlo : ∀ r < T + 3, b + 2 ≤ x r + R1 + 1) (xhi : ∀ r < T + 3, x r < q + (L + T + 5 + K))
    (slo : ∀ r < T + 3, b + 1 ≤ x r + ys (pp r)) (shi : ∀ r < T + 3, x r + ys (pp r) ≤ S)
    (hinj : ∀ r < T + 3, ∀ r' < T + 3, x r = x r' → r = r')
    (hsinj : ∀ r < T + 3, ∀ r' < T + 3, x r + ys (pp r) = x r' + ys (pp r') → r = r')
    (havoid : ∀ r < T + 3, x r + ys (pp r) ∉ G)
    (hΛ : ∀ l < 3, R1 + d + 2 ≤ lp l ∧ lp l < L + 4 + K ∧ x (T + l) + lp l ∉ G ∧
      S < x (T + l) + lp l)
    (hlpi : ∀ l < 3, ∀ l' < 3, l ≠ l' → lp l ≠ lp l' ∧ lp l + x (T + l) ≠ lp l' + x (T + l'))
    (lp3 : lp 3 = R1 + d + 1) (hY3 : R1 + d + 1 < L + 4 + K)
    (xpS : ∀ r < T + 3, xp r = x r) (xp3 : xp (T + 3) = xs) :
    Lay q G (L + T + 5 + K) (L + 4 + K) 0 L (T + 4) 4 pp (fun l => T + lc' l) (fun _ => 0) ys xp
      lp := by
  have rowc : ∀ r < T + 4, r < T + 3 ∨ r = T + 3 := fun r hr => by omega
  have leafc : ∀ l < 4, l < 3 ∨ l = 3 := fun l hl => by omega
  have xpl : ∀ l < 3, xp (T + lc' l) = x (T + l) := fun l hl => by
    rw [hlcid l (by omega)]; exact xpS _ (by omega)
  have xpl3 : xp (T + lc' 3) = xs := by rw [hlcid 3 (by omega)]; exact xp3
  refine ⟨hpp, fun l hl => by have := hlcid l hl; omega,
    fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
    fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
    fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_, ysi, fun i _ => ysG i,
    fun i hi l hl => ?_, fun i hi r hr => ?_, fun r hr => ?_, fun r hr r' hr' e' => ?_,
    fun r hr r' hr' e' => ?_, fun r hr => ?_, fun r hr l hl => ?_, fun l hl => ?_,
    fun l hl l' hl' e' => ?_, fun l hl l' hl' e' => ?_, fun l hl => ?_⟩
  · have := ysR i hi; omega
  · have := ysR i hi
    rcases leafc l hl with h | rfl
    · have := hΛ l h; omega
    · rw [lp3]; omega
  · have := ysR i hi
    rcases rowc r hr with h | rfl
    · rw [xpS r h]; have := slo r h; omega
    · rw [xp3, p3]; omega
  · rcases rowc r hr with h | rfl
    · rw [xpS r h]; have := xlo r h; have := xhi r h; omega
    · rw [xp3]; omega
  · rcases rowc r hr with h | rfl <;> rcases rowc r' hr' with h' | rfl
    · rw [xpS r h, xpS r' h'] at e'; exact hinj r h r' h' e'
    · rw [xpS r h, xp3] at e'; have := xlo r h; omega
    · rw [xpS r' h', xp3] at e'; have := xlo r' h'; omega
    · rfl
  · rcases rowc r hr with h | rfl <;> rcases rowc r' hr' with h' | rfl
    · rw [xpS r h, xpS r' h'] at e'; exact hsinj r h r' h' e'
    · rw [xpS r h, xp3, p3] at e'; have := slo r h; omega
    · rw [xpS r' h', xp3, p3] at e'; have := slo r' h'; omega
    · rfl
  · rcases rowc r hr with h | rfl
    · rw [xpS r h]; exact havoid r h
    · rw [xp3, p3, ← haxs]; exact haG
  · rcases rowc r hr with h | rfl <;> rcases leafc l hl with h' | rfl
    · rw [xpS r h, xpl l h']; have := shi r h; have := hΛ l h'; omega
    · rw [xpS r h, xpl3, lp3]; have := slo r h; omega
    · rw [xp3, p3, xpl l h']; have := hΛ l h'; have := slo (T + l) (by omega)
      have := shi (T + l) (by omega); omega
    · rw [xp3, p3, xpl3, lp3]; omega
  · rcases leafc l hl with h | rfl
    · have := hΛ l h; omega
    · rw [lp3]; exact hY3
  · rcases leafc l hl with h | rfl <;> rcases leafc l' hl' with h' | rfl
    · by_contra hne; exact (hlpi l h l' h' hne).1 e'
    · rw [lp3] at e'; have := hΛ l h; omega
    · rw [lp3] at e'; have := hΛ l' h'; omega
    · rfl
  · rcases leafc l hl with h | rfl <;> rcases leafc l' hl' with h' | rfl
    · rw [xpl l h, xpl l' h'] at e'; by_contra hne; exact (hlpi l h l' h' hne).2 e'
    · rw [xpl l h, xpl3, lp3] at e'; have := hΛ l h; have := slo (T + l) (by omega)
      have := shi (T + l) (by omega); omega
    · rw [xpl l' h', xpl3, lp3] at e'; have := hΛ l' h'; have := slo (T + l') (by omega)
      have := shi (T + l') (by omega); omega
    · rfl
  · rcases leafc l hl with h | rfl
    · rw [xpl l h, Nat.add_comm]; exact (hΛ l h).2.2.1
    · rw [xpl3, lp3, show R1 + d + 1 + xs = b by omega]; exact hbG

set_option maxHeartbeats 1000000 in
theorem coreE4 {q : ℕ} {G : Finset ℕ} {K L T : ℕ} {pb pc lc' : ℕ → ℕ}
    (hpb : ∀ r < T, pb r < L) (hpc : ∀ j < 4, pc j < L) (hpc3 : pc 3 = L - 1)
    (hmono : ∀ j, j + 1 < 4 → pc j ≤ pc (j + 1)) (hlcid : ∀ l < 4, lc' l = l) (hK : #G ≤ K) :
    ∃ yp xp lp, Lay q G (L + T + 5 + K) (L + 4 + K) 0 L (T + 4) 4
      (fun r => if r < T then pb r else pc (r - T)) (fun l => T + lc' l) (fun _ => 0) yp xp lp := by
  classical
  have hL1 : 1 ≤ L := by have := hpc 0 (by omega); omega
  set ys := Stage.grd G 0 (fun _ => 0) with hys
  have ys_ge : ∀ i, i ≤ ys i := fun i => by simpa using Stage.grd_ge G 0 (fun _ => 0) i
  have ys_mono : StrictMono ys := Stage.grd_mono G 0 _
  have ys_G : ∀ i, ys i ∉ G := fun i => by simpa using Stage.grd_avoid G 0 (fun _ => 0) i
  set R := ys (L - 1) + 1 with hR
  have ys_R : ∀ i < L, ys i < R := fun i hi => by
    have := ys_mono.monotone (show i ≤ L - 1 by omega); omega
  have hz : R ≤ L + #(G.filter (· < R)) := by
    have h1 : ys (L - 1) ≤ 0 + (L - 1) + #(G.filter fun z => 0 ≤ z ∧ z < ys (L - 1)) :=
      Stage.grd0_cnt G 0 (L - 1)
    have h2 : #(G.filter fun z => 0 ≤ z ∧ z < ys (L - 1)) ≤ #(G.filter (· < R)) :=
      card_le_card fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
    omega
  -- the first two permitted sums from `q + R`
  set a := Stage.nxt G (q + R) 0 with ha
  have ha1 : q + R ≤ a := Stage.nxt_ge G _ 0
  have haG : a ∉ G := by simpa using Stage.nxt_avoid G (q + R) 0
  have haZ : ∀ n, q + R ≤ n → n < a → n ∈ G := fun n h1 h2 => by
    simpa using Stage.nxt_min G (c := 0) h1 h2
  set b := Stage.nxt G (a + 1) 0 with hb
  have hb1 : a + 1 ≤ b := Stage.nxt_ge G _ 0
  have hbG : b ∉ G := by simpa using Stage.nxt_avoid G (a + 1) 0
  have hbZ : ∀ n, a + 1 ≤ n → n < b → n ∈ G := fun n h1 h2 => by
    simpa using Stage.nxt_min G (c := 0) h1 h2
  have hgab : b - q - R - 1 ≤ #(G.filter (fun z => q + R ≤ z ∧ z < b + 1)) := by
    have hsub : Ico (q + R) a ∪ Ioo a b ⊆ G.filter (fun z => q + R ≤ z ∧ z < b + 1) := by
      intro n hn
      simp only [mem_union, mem_Ico, mem_Ioo, mem_filter] at hn ⊢
      rcases hn with h | h
      · exact ⟨haZ n h.1 h.2, h.1, by omega⟩
      · exact ⟨hbZ n (by omega) h.2, by omega, by omega⟩
    have hd : Disjoint (Ico (q + R) a) (Ioo a b) := disjoint_left.2 fun n h1 h2 => by
      simp only [mem_Ico, mem_Ioo] at h1 h2; omega
    have := card_le_card hsub
    rw [card_union_of_disjoint hd, Nat.card_Ico, Nat.card_Ioo] at this
    omega
  -- the stage from `b + 1`
  set pp : ℕ → ℕ := fun r => if r < T then pb r else pc (r - T) with hpp
  set p : ℕ → ℕ := fun r => ys (pp r) with hp
  have pT : ∀ r < T, p r = ys (pb r) := fun r hr => by simp only [hp, hpp, if_pos hr]
  have pC : ∀ j, p (T + j) = ys (pc j) := fun j => by
    simp only [hp, hpp, if_neg (show ¬ T + j < T by omega), Nat.add_sub_cancel_left]
  have ppL : ∀ r < T + 4, pp r < L := fun r hr => by
    simp only [hpp]
    split_ifs with h
    · exact hpb r h
    · exact hpc _ (by omega)
  have pR : ∀ r < T + 4, p r < R := fun r hr => ys_R _ (ppL r hr)
  have p3 : p (T + 3) = R - 1 := by rw [pC, hpc3]; omega
  set q' := b + 1 - R with hq'
  have hq'R : q' + R = b + 1 := by omega
  obtain ⟨x, hF, hx1, hx2, hx3, hx4, -⟩ := Stage.stage_ord (q := q') (R := R) (T := T) (P := 3)
    (a := 0) (g := 0) (b := 0) (p := p) (d := List.replicate T 0)
    (Scr.listOK_nonneg (by simp)) (by simp)
    (fun r hr => by rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hr]; simp)
    (fun r hr => pR r (by omega))
    (fun j hj => ⟨Nat.zero_le _, by have := pR (T + j) (by omega); omega⟩)
    (fun j hj => by
      rw [pC, show T + j + 1 = T + (j + 1) by omega, pC]
      exact ys_mono.monotone (hmono j (by omega)))
    le_rfl (by omega) G
  set S := x (T + 2) + p (T + 2) with hS
  have csum : ∀ j < 3, x (T + j) + p (T + j) ≤ S := fun j hj => by
    rcases Nat.eq_or_lt_of_le (show j ≤ 2 by omega) with rfl | hlt
    · exact le_rfl
    · have h1 := hx2 j hj 2 (by omega) hlt
      have h2 := ys_mono.monotone (show pc j ≤ pc 2 by
        interval_cases j
        · exact (hmono 0 (by omega)).trans (hmono 1 (by omega))
        · exact hmono 1 (by omega))
      rw [hS, pC, pC]; omega
  have rsum : ∀ r < T + 3, x r + p r ≤ S := fun r hr => by
    by_cases hrT : r < T
    · exact (hx3 r hrT 2 (by omega)).2.le
    · obtain ⟨j, rfl⟩ : ∃ j, r = T + j := ⟨r - T, by omega⟩
      exact csum j (by omega)
  have Sge : q' + R ≤ S := hF.low (T + 2) (by omega)
  have hGS : #(G.filter (· < R)) + #(G.filter (fun z => q + R ≤ z ∧ z < b + 1)) +
      #(G.filter fun z => q' + R ≤ z ∧ z < S) + #(G.filter (S < ·)) ≤ K := by
    have d1 : Disjoint (G.filter (· < R)) (G.filter (fun z => q + R ≤ z ∧ z < b + 1)) :=
      disjoint_left.2 fun z h1 h2 => by simp only [mem_filter] at h1 h2; omega
    have d2 : Disjoint (G.filter (· < R) ∪ G.filter (fun z => q + R ≤ z ∧ z < b + 1))
        (G.filter fun z => q' + R ≤ z ∧ z < S) := disjoint_left.2 fun z h1 h2 => by
      simp only [mem_union, mem_filter] at h1 h2; omega
    have d3 : Disjoint (G.filter (· < R) ∪ G.filter (fun z => q + R ≤ z ∧ z < b + 1) ∪
        G.filter fun z => q' + R ≤ z ∧ z < S) (G.filter (S < ·)) :=
      disjoint_left.2 fun z h1 h2 => by simp only [mem_union, mem_filter] at h1 h2; omega
    have := card_union_of_disjoint d1
    have := card_union_of_disjoint d2
    have := card_union_of_disjoint d3
    have := card_le_card (union_subset (union_subset (union_subset (filter_subset (· < R) G)
      (filter_subset (fun z => q + R ≤ z ∧ z < b + 1) G))
      (filter_subset (fun z => q' + R ≤ z ∧ z < S) G)) (filter_subset (S < ·) G))
    omega
  have hgk : #(G.filter (· < R)) + #(G.filter (fun z => q + R ≤ z ∧ z < b + 1)) +
      Stage.gk q' R G ≤ K := by
    have d1 : Disjoint (G.filter (· < R)) (G.filter (fun z => q + R ≤ z ∧ z < b + 1)) :=
      disjoint_left.2 fun z h1 h2 => by simp only [mem_filter] at h1 h2; omega
    have d2 : Disjoint (G.filter (· < R) ∪ G.filter (fun z => q + R ≤ z ∧ z < b + 1))
        (G.filter (q' + R ≤ ·)) := disjoint_left.2 fun z h1 h2 => by
      simp only [mem_union, mem_filter] at h1 h2; omega
    have := card_union_of_disjoint d1
    have := card_union_of_disjoint d2
    have := card_le_card (union_subset (union_subset (filter_subset (· < R) G)
      (filter_subset (fun z => q + R ≤ z ∧ z < b + 1) G)) (filter_subset (q' + R ≤ ·) G))
    unfold Stage.gk; omega
  -- the three last leaves
  set J := R + (b - a) with hJ
  set Hc := L + 4 + K with hHc
  have hcnt : ∀ l < 3, 2 + min l 1 ≤
      #((Ico J Hc).filter (fun r => (fun s => s ∉ G ∧ S < s) (x (T + l) + r))) := by
    intro l hl
    have fc := filt_count J Hc Hc (x (T + l)) S (x (T + l) + Hc) G
    have e1 : (Ico J Hc).filter (· = Hc) = ∅ := filter_eq_empty_iff.2 fun r hr => by
      simp only [mem_Ico] at hr; omega
    rw [e1, card_empty] at fc
    have hsub : (Ico J Hc).filter (fun r => r ≠ Hc ∧ x (T + l) + r ∉ G ∧ S < x (T + l) + r ∧
        x (T + l) + r < x (T + l) + Hc) ⊆
        (Ico J Hc).filter (fun r => (fun s => s ∉ G ∧ S < s) (x (T + l) + r)) := fun r hr => by
      simp only [mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩
    have hc := card_le_card hsub
    have h1 : b + 1 + T + l ≤ x (T + l) := by have := (hx1 l hl).1; omega
    have h4 : x (T + 2) ≤ b + 1 + T + 2 + #(G.filter fun z => q' + R ≤ z ∧ z < S) := by
      have := hx4 2 (by omega); rw [← hS] at this; omega
    have hp2 := pR (T + 2) (by omega)
    have hSe : S = x (T + 2) + p (T + 2) := hS
    have hJe : J = R + (b - a) := hJ
    have hHe : Hc = L + 4 + K := hHc
    clear_value S J Hc
    omega
  obtain ⟨r0, r1, r2, m0, m1, m2, n01, n12, n02, s01, s12, s02⟩ :=
    three_pick (fun s => s ∉ G ∧ S < s) (R := J) (H := Hc) (x0 := x (T + 0)) (x1 := x (T + 1))
      (x2 := x (T + 2)) (hx2 0 (by omega) 1 (by omega) (by omega))
      (hx2 1 (by omega) 2 (by omega) (by omega)) (by simpa using hcnt 0 (by omega))
      (by simpa using hcnt 1 (by omega)) (by simpa using hcnt 2 (by omega))
  have hlpX : ∃ lp : ℕ → ℕ, (∀ l < 3, J ≤ lp l ∧ lp l < Hc ∧ x (T + l) + lp l ∉ G ∧
      S < x (T + l) + lp l) ∧ (∀ l < 3, ∀ l' < 3, l ≠ l' →
      lp l ≠ lp l' ∧ lp l + x (T + l) ≠ lp l' + x (T + l')) ∧ lp 3 = R - 1 + (b - a) := by
    refine ⟨fun l => if l = 0 then r0 else if l = 1 then r1 else if l = 2 then r2
      else R - 1 + (b - a), fun l hl => ?_, fun l hl l' hl' hne => ?_, by simp⟩
    · have g0 := m0; have g1 := m1; have g2 := m2
      simp only [mem_filter, mem_Ico] at g0 g1 g2
      interval_cases l
      · simp only [↓reduceIte]; exact ⟨g0.1.1, g0.1.2, g0.2.1, g0.2.2⟩
      · simp only [↓reduceIte, one_ne_zero]; exact ⟨g1.1.1, g1.1.2, g1.2.1, g1.2.2⟩
      · simp only [↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
        exact ⟨g2.1.1, g2.1.2, g2.2.1, g2.2.2⟩
    · interval_cases l <;> interval_cases l' <;>
        simp only [↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, OfNat.ofNat_ne_one, ne_eq,
          not_false_eq_true, true_and, and_true] <;> omega
  obtain ⟨lp, hΛ, hlpi, lp3⟩ := hlpX
  have hX : q' + (R + T + 3 - 0) + Stage.gk q' R G ≤ q + (L + T + 5 + K) := by omega
  have hY3 : R - 1 + (b - (a + 1)) + 1 < L + 4 + K := by omega
  have hRL : R - 1 + 1 ≤ L + K := by omega
  refine ⟨ys, fun r => if r < T + 3 then x r else a - (R - 1), lp,
    layE4 (R1 := R - 1) (d := b - (a + 1)) (xs := a - (R - 1)) (a := a) (b := b) (S := S)
      ppL hlcid (fun i hi => by have := ys_R i hi; omega) (fun i _ i' _ e' => ys_mono.injective e')
      ys_G hRL (by omega) (by omega) (by omega) (by omega) haG hbG p3
      (fun r hr => by have := (hF.pos r hr).1; omega) (fun r hr => (hF.pos r hr).2.trans_le hX)
      (fun r hr => by have := hF.low r hr; have e : p r = ys (pp r) := rfl; omega) rsum hF.inj hF.sinj hF.avoid
      (fun l hl => by
        obtain ⟨h1, h2, h3, h4⟩ := hΛ l hl
        have eJ : J = R + (b - a) := hJ
        have eH : Hc = L + 4 + K := hHc
        exact ⟨by omega, by omega, h3, h4⟩) hlpi (by rw [lp3]; omega) hY3
      (fun r hr => if_pos hr) (if_neg (by omega))⟩

theorem profE4 {L T : ℕ} {pb pc lc' : ℕ → ℕ} (hpb : ∀ r < T, pb r < L) (hpc : ∀ j < 4, pc j < L)
    (hpc3 : pc 3 = L - 1) (hmono : ∀ j, j + 1 < 4 → pc j ≤ pc (j + 1))
    (hlcid : ∀ l < 4, lc' l = l) (t q : ℕ) (Z : Finset ℕ) :
    ∃ dl yp xp lp, Lay q Z (L + T + 5 + #Z) (t + (L + 4) + #Z) t L (T + 4) 4
      (fun r => if r < T then pb r else pc (r - T)) (fun l => T + lc' l) dl yp xp lp := by
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z t
  obtain ⟨yp, xp, lp, hl⟩ := coreE4 (q := q) (G := downG Z a) (K := #(downG Z a)) hpb hpc hpc3
    hmono hlcid le_rfl
  have hs := hl.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hl.yp_G i hi))
    (fun r hr => not_mem_of_downG (hl.row_G r hr)) (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
  have hc := card_downG Z a
  exact ⟨dl, _, xp, _, hs.mono (by omega) (by omega)⟩

/-- `p = 4`, `e = 0`: score `formula + 12` at the widths `(T + L + 6, t + L + 5)`. -/
theorem scE_eq (τ : Tup) (hP : τ.P = 4) (he : τ.e = 0) :
    scT τ (τ.h + τ.s + (τ.h + τ.l + τ.ρ) + 5 + 1) (τ.t + (τ.h + τ.s + 4) + 1) =
      Scr.formula τ + 6 * ((2 : ℕ) : ℤ) := by
  unfold scT Scr.formula Tup.n0 Tup.M Tup.E Tup.eta Tup.T
  simp only [hP, he]
  split_ifs <;> push_cast <;> omega

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

theorem olc_id4 (u : V) (g : ℕ) (hP : #(cents T u) = 4) (hD : #(fLv T u) = 4) :
    ∀ l < 4, olc T u g l = l := by
  have hone : ∀ w ∈ cents T u, #(T.ch w) = 1 := by
    have hpos : ∀ w ∈ cents T u, 1 ≤ #(T.ch w) := fun w hw =>
      card_pos.2 (nonempty_iff_ne_empty.2 (mem_filter.1 hw).2)
    have hsum := card_fLv_sum T u
    rw [hD] at hsum
    have hle : ∑ w ∈ cents T u, 1 ≤ ∑ w ∈ cents T u, #(T.ch w) := sum_le_sum hpos
    rw [sum_const, smul_eq_mul, mul_one, hP] at hle
    have heq := (sum_eq_sum_iff_of_le hpos).1 (by rw [sum_const, smul_eq_mul, mul_one, hP]; omega)
    exact fun w hw => (heq w hw).symm
  have hE := enumOf_enum (fLv T u) fun x => oC T u g (T.par x)
  have hC := enumOf_enum (cents T u) fun w => toLex (oP T u g (T.par w), #(T.ch w))
  have inj : ∀ l < 4, ∀ l' < 4, olc T u g l = olc T u g l' → l = l' := by
    intro l hl l' hl' e
    have h1 := finv_spec hE u (show l < #(fLv T u) by omega)
    have h2 := finv_spec hE u (show l' < #(fLv T u) by omega)
    have hc1 := fLv_cent T h1.1
    have hc2 := fLv_cent T h2.1
    have hpar := hC.inj _ hc1 _ hc2 e
    have hx := (fLv_par T h1.1).2
    have hx' := (fLv_par T h2.1).2
    rw [← hpar] at hx'
    obtain ⟨z, hz⟩ := card_eq_one.1 (hone _ hc1)
    rw [hz, mem_singleton] at hx hx'
    have hxx := hx.trans hx'.symm
    have := congrArg (enumOf (fLv T u) fun x => oC T u g (T.par x)) hxx
    exact h1.2.symm.trans (this.trans h2.2)
  have ge : ∀ l < 4, l ≤ olc T u g l := fun l hl => by
    have := leaf_rows T u g (show l < #(fLv T u) by omega)
    rw [hP, hD] at this; omega
  have lt : ∀ l < 4, olc T u g l < 4 := fun l hl => by
    have h1 := finv_spec hE u (show l < #(fLv T u) by omega)
    have := oC_lt T g (fLv_cent T h1.1)
    rw [hP] at this; exact this
  intro l hl
  have g0 := ge 0 (by omega); have g1 := ge 1 (by omega); have g2 := ge 2 (by omega)
  have g3 := ge 3 (by omega)
  have t0 := lt 0 (by omega); have t1 := lt 1 (by omega); have t2 := lt 2 (by omega)
  have t3 := lt 3 (by omega)
  have i01 := inj 0 (by omega) 1 (by omega); have i02 := inj 0 (by omega) 2 (by omega)
  have i03 := inj 0 (by omega) 3 (by omega); have i12 := inj 1 (by omega) 2 (by omega)
  have i13 := inj 1 (by omega) 3 (by omega); have i23 := inj 2 (by omega) 3 (by omega)
  interval_cases l <;> omega

/-- With `g = 0` the last centre has the last parent (a height-two one). -/
theorem opc_last (u : V) {P : ℕ} (hP : #(cents T u) = P) (hP1 : 1 ≤ P) :
    opc T u 0 (P - 1) = #(hch T u) + s2 T u - 1 := by
  obtain ⟨w0, hw0⟩ : (cents T u).Nonempty := card_pos.1 (by omega)
  have hs1 : 1 ≤ s2 T u := by
    have := par_cent T hw0
    exact card_pos.2 ⟨_, this⟩
  obtain ⟨c, hc, hcr⟩ := (enumOf_enum (sch T u) (omean T u)).surj (show s2 T u - 1 < #(sch T u) by
    show s2 T u - 1 < s2 T u; omega)
  obtain ⟨hcu, h2, h3⟩ := (mem_sch T).1 hc
  obtain ⟨w, hwc, hw1⟩ := (htGe_succ T).1 h2
  have hw : w ∈ cents T u := mem_filter.2 ⟨(mem_gS T).2 ⟨c, hcu, h3, hwc⟩, (htGe_one T).1 hw1⟩
  have hpw : T.par w = c := ch_par T hwc
  have hfin := finv_spec (S := cents T u) (e := oC T u 0) (enumOf_enum _ _) u
    (show P - 1 < #(cents T u) by omega)
  set w' := finv (cents T u) (oC T u 0) u (P - 1) with hw'
  have hle : oP T u 0 (T.par w) ≤ oP T u 0 (T.par w') := by
    have hlt := oC_lt T 0 hw
    rcases Nat.eq_or_lt_of_le (show oC T u 0 w ≤ oC T u 0 w' by rw [hfin.2]; omega) with e | e
    · rw [(enumOf_enum (cents T u) _).inj w hw w' hfin.1 e]
    · rcases oC_key_le T hw hfin.1 e with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
  have hup := oP_lt T 0 (sch_pars T (par_cent T hfin.1))
  have hcP : oP T u 0 c = #(hch T u) + s2 T u - 1 := by
    have e : oR2 T u c = s2 T u - 1 := hcr
    rw [oP_sch T hc, e]; omega
  show oP T u 0 (T.par w') = _
  rw [hpw, hcP] at hle
  omega

/-- **Lemma `early`** at `p = 4`, `e = 0`, `β = 0`, `u = 1`: terminal profile at
`(T + L + 5, t + L + 4)`. -/
theorem earlyT (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hP : (tupOf T u).P = 4) (he : (tupOf T u).e = 0) :
    UProf T.par col (shortT T u) u
      ((tupOf T u).h + (tupOf T u).s + ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) + 5)
      ((tupOf T u).t + ((tupOf T u).h + (tupOf T u).s + 4)) := by
  have eT : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = #(bareG T u) := (card_bareG T u).symm
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have eP : (tupOf T u).P = #(cents T u) := rfl
  have es : (tupOf T u).s = s2 T u := rfl
  have et : (tupOf T u).t = tLv T u := rfl
  have hP4 : #(cents T u) = 4 := by rw [← eP, hP]
  have hD4 : #(fLv T u) = 4 := by rw [← eD, hP, he]
  have nn : ∀ n m cap : ℕ, ∀ x ∈ (Scr.cutV n m cap true).map (· - ((0 : ℕ) : ℤ)), 0 ≤ x := by
    intro n m cap x hx
    simp only [Scr.cutV, List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hx
    obtain ⟨i, -, rfl⟩ := hx
    simp only [↓reduceIte, Nat.cast_zero, sub_zero]
    exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hO := ordhyp_gen T u (g := 0) (b := 0) (c := 0) (by omega) (by omega) (by omega)
    (Scr.listOK_nonneg (nn _ _ _)) (Scr.listOK_nonneg (nn _ _ _))
  have hpc3 := opc_last T u hP4 (by omega)
  have he' := enum_gen T u 0
  rw [hP4, hD4] at he'
  have eA : (tupOf T u).h + (tupOf T u).s + ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) + 5 =
      #(hch T u) + s2 T u + #(bareG T u) + 5 := by omega
  have eB : (tupOf T u).t + ((tupOf T u).h + (tupOf T u).s + 4) =
      tLv T u + (#(hch T u) + s2 T u + 4) := by omega
  rw [eA, eB]
  refine fun q Z _ => ?_
  obtain ⟨dl, yp, xp, lp, hl⟩ := profE4 (L := #(hch T u) + s2 T u) (T := #(bareG T u))
    (pb := opb T u 0) (pc := opc T u 0) (lc' := olc T u 0) hO.hpb
    (fun j hj => by have := (hO.hpc j (by omega)).2; omega) hpc3
    (fun j hj => hO.hmono j (by omega)) (olc_id4 T u 0 hP4 hD4) (tLv T u) q Z
  obtain ⟨pos, hfit, -, -⟩ := bridge T col hcol u hl _ _ _ _ he'.hD he'.hDi he'.hP he'.hPi
    he'.hG he'.hGi he'.hL he'.hLi
  exact ⟨pos, hfit⟩

/-- The terminal saving `2` of `rates` at `P = 4`, `E = 0` (V1). -/
theorem early_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hP : (tupOf T u).P = 4) (he : (tupOf T u).e = 0) :
    ∃ A B, Sav T col u .term A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta =
      Scr.formula (tupOf T u) + 6 * ((2 : ℕ) : ℤ) :=
  ⟨_, _, earlyT T col hcol u hP he, by rw [sc_eq]; exact scE_eq _ hP he⟩

end Tree

end SevenFifths
