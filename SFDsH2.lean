import SFDsH1
import SFScT9

/-!
# Two parents, centres with one and two leaves, virtual widths (`high.tex` Theorem 1 at
`a = b = 0`, `d = 2`)

Tuple `(0, 2, 2, 1, 0, 0, t)`. Core at `(3 + k, 5 + k)` for `k ≥ 1` guards, `0` not a guard
(`work/desc/hs2b.py`, `hs2c.py`): parents `0` (two-leaf centre `p`, the largest non-guard `≠ w`)
and `w` (one-leaf centre `c`, the SMALLEST admissible). Explicit layouts for `F` and for the
three sets `{q+5}`, `{q+6}`, `{q+6, q+7}`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace H2

/-- `fromSets` with the two-leaf centre `(pa, xa)` and leaf set `A`, the one-leaf centre
`(pb, xb)` and `B`, whichever row is which. -/
theorem lay21 {q : ℕ} {G : Finset ℕ} {X Y D pa pb xa xb : ℕ} {lc : ℕ → ℕ} {A B : Finset ℕ}
    (hD : D = 3) (hlc : ∀ l < D, lc l < 2) (hm0 : 1 ≤ #((range D).filter (lc · = 0)))
    (hm1 : 1 ≤ #((range D).filter (fun l => ¬ lc l = 0)))
    (hp : pa ≠ pb ∧ pa < Y ∧ pb < Y ∧ pa ∉ G ∧ pb ∉ G)
    (hx : xa ≠ xb ∧ q + 1 ≤ xa ∧ q + 1 ≤ xb ∧ xa < q + X ∧ xb < q + X)
    (hs : xa + pa ∉ G ∧ xb + pb ∉ G ∧ xa + pa ≠ xb + pb ∧ xa + pa ≠ pb ∧ xb + pb ≠ pa)
    (hA : 2 ≤ #A) (hB : 1 ≤ #B)
    (hAy : ∀ y ∈ A, y < Y ∧ y ≠ pa ∧ y ≠ pb ∧ y + xa ∉ G ∧ y + xa ≠ pa ∧ y + xa ≠ pb ∧
      y + xa ≠ xa + pa ∧ y + xa ≠ xb + pb)
    (hBy : ∀ y ∈ B, y < Y ∧ y ≠ pb ∧ y ≠ pa ∧ y + xb ∉ G ∧ y + xb ≠ pb ∧ y + xb ≠ pa ∧
      y + xb ≠ xb + pb ∧ y + xb ≠ xa + pa)
    (hX : ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ a + xa ≠ b + xb) :
    ∃ yp xp lp, Lay2 q G X Y 0 2 2 D (fun r => r) lc (fun _ => 0) yp xp lp := by
  classical
  have e := card_filter_add_card_filter_not (s := range D) (fun l => lc l = 0)
  rw [card_range] at e
  by_cases h2 : #((range D).filter (lc · = 0)) = 2
  · exact N2.fromSets (p0 := pa) (p1 := pb) (x0 := xa) (x1 := xb) (S0 := A) (S1 := B)
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩ hx hs hlc (by omega) (by omega)
      (fun y hy => hAy y hy) (fun y hy => by
        obtain ⟨a, b, c, d, e, f, g, i⟩ := hBy y hy; exact ⟨a, c, b, d, f, e, i, g⟩) hX
  · exact N2.fromSets (p0 := pb) (p1 := pa) (x0 := xb) (x1 := xa) (S0 := B) (S1 := A)
      ⟨fun h => hp.1 h.symm, hp.2.2.1, hp.2.1, hp.2.2.2.2, hp.2.2.2.1⟩
      ⟨fun h => hx.1 h.symm, hx.2.2.1, hx.2.1, hx.2.2.2.2, hx.2.2.2.1⟩
      ⟨hs.2.1, hs.1, fun h => hs.2.2.1 h.symm, hs.2.2.2.2, hs.2.2.2.1⟩ hlc (by omega) (by omega)
      (fun y hy => hBy y hy) (fun y hy => by
        obtain ⟨a, b, c, d, e, f, g, i⟩ := hAy y hy; exact ⟨a, c, b, d, f, e, i, g⟩)
      (fun b hb a ha => ⟨fun h => (hX a ha b hb).1 h.symm, fun h => (hX a ha b hb).2 h.symm⟩)

/-- Two leaves from `A` at offset `s` and one from `B` at offset `t`. -/
theorem pick21 {A B : Finset ℕ} {s t : ℕ} (hst : s ≠ t)
    (h : (4 ≤ #A ∧ 1 ≤ #B) ∨ (3 ≤ #A ∧ 3 ≤ #B)) :
    ∃ S ⊆ A, 2 ≤ #S ∧ ∃ b ∈ B, ∀ a ∈ S, a ≠ b ∧ a + s ≠ b + t := by
  classical
  have key : ∀ b ∈ B, 2 ≤ #(A.filter (fun a => a ≠ b ∧ a + s ≠ b + t)) →
      ∃ S ⊆ A, 2 ≤ #S ∧ ∃ b ∈ B, ∀ a ∈ S, a ≠ b ∧ a + s ≠ b + t := fun b hb h2 =>
    ⟨_, filter_subset _ _, h2, b, hb, fun a ha => (mem_filter.1 ha).2⟩
  have bad : ∀ b, #A ≤ #(A.filter (fun a => a ≠ b ∧ a + s ≠ b + t)) + 2 := fun b => by
    have hsub : A ⊆ A.filter (fun a => a ≠ b ∧ a + s ≠ b + t) ∪ {b} ∪
        A.filter (fun a => a + s = b + t) := fun a ha => by
      by_cases e1 : a = b
      · exact mem_union_left _ (mem_union_right _ (mem_singleton.2 e1))
      by_cases e2 : a + s = b + t
      · exact mem_union_right _ (mem_filter.2 ⟨ha, e2⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨ha, e1, e2⟩))
    have h1 : #(A.filter (fun a => a + s = b + t)) ≤ 1 :=
      card_le_one.2 fun x hx y hy => by simp only [mem_filter] at hx hy; omega
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_singleton] at this
    omega
  rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · obtain ⟨b, hb⟩ := card_pos.1 hB
    exact key b hb (by have := bad b; omega)
  · by_cases hA4 : 4 ≤ #A
    · obtain ⟨b, hb⟩ := card_pos.1 (show 0 < #B by omega)
      exact key b hb (by have := bad b; omega)
    by_contra hn
    have all : ∀ b ∈ B, b ∈ A ∧ ∃ a ∈ A, a + s = b + t := fun b hb => by
      by_contra hc
      have h2 : 2 ≤ #(A.filter (fun a => a ≠ b ∧ a + s ≠ b + t)) := by
        rcases not_and_or.1 hc with hc | hc
        · have hsub : A ⊆ A.filter (fun a => a ≠ b ∧ a + s ≠ b + t) ∪
              A.filter (fun a => a + s = b + t) := fun a ha => by
            by_cases e2 : a + s = b + t
            · exact mem_union_right _ (mem_filter.2 ⟨ha, e2⟩)
            · exact mem_union_left _ (mem_filter.2 ⟨ha, fun e => hc (e ▸ ha), e2⟩)
          have h1 : #(A.filter (fun a => a + s = b + t)) ≤ 1 :=
            card_le_one.2 fun x hx y hy => by simp only [mem_filter] at hx hy; omega
          have := (card_le_card hsub).trans (card_union_le _ _)
          omega
        · push_neg at hc
          have hsub : A ⊆ A.filter (fun a => a ≠ b ∧ a + s ≠ b + t) ∪ {b} := fun a ha => by
            by_cases e1 : a = b
            · exact mem_union_right _ (mem_singleton.2 e1)
            · exact mem_union_left _ (mem_filter.2 ⟨ha, e1, hc a ha⟩)
          have := (card_le_card hsub).trans (card_union_le _ _)
          rw [card_singleton] at this
          omega
      exact hn (key b hb h2)
    have hBA : B ⊆ A := fun b hb => (all b hb).1
    have hAB : A = B := (eq_of_subset_of_card_le hBA (by omega)).symm
    have hAn : A.Nonempty := card_pos.1 (by omega)
    rcases lt_or_gt_of_ne hst with h | h
    · obtain ⟨-, a, ha, e⟩ := all (A.max' hAn) (hAB ▸ max'_mem A hAn)
      have := le_max' A a ha; omega
    · obtain ⟨-, a, ha, e⟩ := all (A.min' hAn) (hAB ▸ min'_mem A hAn)
      have := min'_le A a ha; omega

theorem two_of {A : Finset ℕ} {a b : ℕ} (h : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) : 2 ≤ #A := by
  classical
  have : ({a, b} : Finset ℕ) ⊆ A := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have := card_le_card this
  rwa [card_pair h] at this

theorem ne_shift {y p x : ℕ} (h : y ≠ p) : y + x ≠ x + p := by omega

macro "arith" : tactic => `(tactic| (constructorm* _ ∧ _ <;> omega))

/-- Explicit layouts: the two-leaf centre at `(pa, xa)` with leaves `a1 ≠ a2`, the one-leaf centre
at `(pb, xb)` with leaf `b`. -/
theorem lay21x {q : ℕ} {G : Finset ℕ} {X Y D pa pb xa xb a1 a2 b : ℕ} {lc : ℕ → ℕ}
    (hD : D = 3) (hlc : ∀ l < D, lc l < 2) (hm0 : 1 ≤ #((range D).filter (lc · = 0)))
    (hm1 : 1 ≤ #((range D).filter (fun l => ¬ lc l = 0)))
    (hp : pa ≠ pb ∧ pa < Y ∧ pb < Y)
    (hx : xa ≠ xb ∧ q + 1 ≤ xa ∧ q + 1 ≤ xb ∧ xa < q + X ∧ xb < q + X)
    (hs : xa + pa ≠ xb + pb ∧ xa + pa ≠ pb ∧ xb + pb ≠ pa)
    (hA1 : a1 < Y ∧ a1 ≠ pa ∧ a1 ≠ pb ∧ a1 + xa ≠ pa ∧ a1 + xa ≠ pb ∧ a1 + xa ≠ xb + pb)
    (hA2 : a2 < Y ∧ a2 ≠ pa ∧ a2 ≠ pb ∧ a2 + xa ≠ pa ∧ a2 + xa ≠ pb ∧ a2 + xa ≠ xb + pb)
    (hB : b < Y ∧ b ≠ pb ∧ b ≠ pa ∧ b + xb ≠ pb ∧ b + xb ≠ pa ∧ b + xb ≠ xa + pa)
    (hab : a1 ≠ a2 ∧ a1 ≠ b ∧ a1 + xa ≠ b + xb ∧ a2 ≠ b ∧ a2 + xa ≠ b + xb)
    (hG : pa ∉ G ∧ pb ∉ G ∧ xa + pa ∉ G ∧ xb + pb ∉ G ∧ a1 + xa ∉ G ∧ a2 + xa ∉ G ∧ b + xb ∉ G) :
    ∃ yp xp lp, Lay2 q G X Y 0 2 2 D (fun r => r) lc (fun _ => 0) yp xp lp := by
  classical
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hG
  refine lay21 (A := {a1, a2}) (B := {b}) hD hlc hm0 hm1 ⟨hp.1, hp.2.1, hp.2.2, g1, g2⟩ hx
    ⟨g3, g4, hs.1, hs.2.1, hs.2.2⟩ (by rw [card_pair hab.1]) (by simp) ?_ ?_ ?_
  · intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨hA1.1, hA1.2.1, hA1.2.2.1, g5, hA1.2.2.2.1, hA1.2.2.2.2.1, ne_shift hA1.2.1,
        hA1.2.2.2.2.2⟩
    · exact ⟨hA2.1, hA2.2.1, hA2.2.2.1, g6, hA2.2.2.2.1, hA2.2.2.2.2.1, ne_shift hA2.2.1,
        hA2.2.2.2.2.2⟩
  · intro y hy; simp only [mem_singleton] at hy; subst hy
    exact ⟨hB.1, hB.2.1, hB.2.2.1, g7, hB.2.2.2.1, hB.2.2.2.2.1, ne_shift hB.2.1, hB.2.2.2.2.2⟩
  · intro a ha b' hb'; simp only [mem_insert, mem_singleton] at ha hb'; subst hb'
    rcases ha with rfl | rfl
    · exact ⟨hab.2.1, hab.2.2.1⟩
    · exact ⟨hab.2.2.2.1, hab.2.2.2.2⟩

set_option maxHeartbeats 4000000 in
/-- **The core** (`0 ∉ G`, `G ≠ ∅`): lengths `(3 + k, 5 + k)`. -/
theorem core2 (q : ℕ) (G : Finset ℕ) {D : ℕ} {lc : ℕ → ℕ} (hD : D = 3) (hlc : ∀ l < D, lc l < 2)
    (hm0 : 1 ≤ #((range D).filter (lc · = 0)))
    (hm1 : 1 ≤ #((range D).filter (fun l => ¬ lc l = 0))) (h0 : 0 ∉ G) (hne : G.Nonempty) :
    ∃ yp xp lp, Lay2 q G (3 + #G) (5 + #G) 0 2 2 D (fun r => r) lc (fun _ => 0) yp xp lp := by
  classical
  set k := #G with hk
  have hk1 : 1 ≤ k := card_pos.2 hne
  have hex : ∃ n, 0 < n ∧ n ∉ G := by
    refine ⟨G.sup id + 1, by omega, fun h => ?_⟩
    have := Finset.le_sup (f := id) h; simp only [id] at this; omega
  set w := Nat.find hex with hwdef
  have hw : 0 < w ∧ w ∉ G := Nat.find_spec hex
  have hlow : ∀ n, 0 < n → n < w → n ∈ G := fun n h1 h2 => by
    have := Nat.find_min hex h2
    by_contra h; exact this ⟨h1, h⟩
  have glw : ∀ x, w ≤ x + 1 → w - 1 ≤ #(G.filter (· ≤ x)) := fun x hx => by
    have : Ico 1 w ⊆ G.filter (· ≤ x) := fun n hn => by
      simp only [mem_Ico] at hn; exact mem_filter.2 ⟨hlow n (by omega) hn.2, by omega⟩
    have := card_le_card this; rw [Nat.card_Ico] at this; omega
  have hGk : ∀ x, #(G.filter (· ≤ x)) ≤ k := fun x => card_filter_le _ _
  have hwk : w ≤ k + 1 := by have := glw w (by omega); have := hGk w; omega
  have L := @lay21x q G (3 + k) (5 + k) D
  -- explicit families
  by_cases hF : G = Ico (q + 2) (q + k + 2)
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · refine L (pa := k + 2) (pb := 0) (xa := 3) (xb := 1) (a1 := k) (a2 := k + 4) (b := k + 3)
        hD hlc hm0 hm1 (by arith) (by arith) (by arith) (by arith) (by arith) (by arith) (by arith) ?_
      rw [hF]; simp only [mem_Ico]; omega
    · refine L (pa := 1) (pb := 0) (xa := q + 1 + k) (xb := q + 1) (a1 := k + 3) (a2 := k + 4)
        (b := k + 2) hD hlc hm0 hm1 (by arith) (by arith) (by arith) (by arith) (by arith) (by arith) (by arith) ?_
      rw [hF]; simp only [mem_Ico]; omega
  by_cases hE1 : G = {q + 5}
  · have hk' : k = 1 := by rw [hk, hE1, card_singleton]
    refine L (pa := 1) (pb := 0) (xa := q + 1) (xb := q + 3) (a1 := 3) (a2 := 5) (b := 4)
      hD hlc hm0 hm1 (by arith) (by arith) (by arith) (by arith) (by arith) (by arith) (by arith) ?_
    rw [hE1]; simp only [mem_singleton]; omega
  by_cases hE2 : G = {q + 6}
  · have hk' : k = 1 := by rw [hk, hE2, card_singleton]
    refine L (pa := 1) (pb := 0) (xa := q + 3) (xb := q + 2) (a1 := 4) (a2 := 5) (b := 3)
      hD hlc hm0 hm1 (by arith) (by arith) (by arith) (by arith) (by arith) (by arith) (by arith) ?_
    rw [hE2]; simp only [mem_singleton]; omega
  by_cases hE3 : G = Ico (q + 6) (q + 8)
  · have hk' : k = 2 := by rw [hk, hE3, Nat.card_Ico]; omega
    refine L (pa := 1) (pb := 0) (xa := q + 3) (xb := q + 2) (a1 := 5) (a2 := 6) (b := 3)
      hD hlc hm0 hm1 (by arith) (by arith) (by arith) (by arith) (by arith) (by arith) (by arith) ?_
    rw [hE3]; simp only [mem_Ico]; omega
  set M := q + 2 + k with hM
  set H := k + 5 with hH
  -- the centre `p` (two leaves) under the parent `0`
  set Sp := (Icc (q + 1) M).filter (fun x => x ∉ G ∧ x ≠ w) with hSp
  have cSp : Sp.Nonempty := by
    have h1 : Icc (q + 1) M ⊆ Sp ∪ (Icc (q + 1) M).filter (· ∈ G) ∪ {w} := fun x hx => by
      by_cases a : x ∈ G
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, a⟩))
      by_cases b : x = w
      · exact mem_union_right _ (mem_singleton.2 b)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx, a, b⟩))
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have h3 : #((Icc (q + 1) M).filter (· ∈ G)) ≤ k := card_le_card fun x hx => (mem_filter.1 hx).2
    rw [Nat.card_Icc, card_singleton] at h2
    exact card_pos.1 (by omega)
  set p := Sp.max' cSp with hpdef
  have hpS : p ∈ Sp := max'_mem _ _
  simp only [hSp, mem_filter, mem_Icc] at hpS
  obtain ⟨⟨hp1, hp2⟩, hpG, hpw⟩ := hpS
  have hwp : w < p := by
    by_contra hn
    exact hpG (hlow p (by omega) (by omega))
  have f1 : ∀ x, p < x → x ≤ M → x ∈ G := fun x h1 h2 => by
    by_contra hx
    have : x ∈ Sp := mem_filter.2 ⟨mem_Icc.2 ⟨by omega, h2⟩, hx, by omega⟩
    have := le_max' Sp x this
    omega
  -- the centre `c` (one leaf) under the parent `w`: the smallest admissible
  set Sc := (Icc (q + 1) M).filter (fun x => x ≠ p ∧ x + w ∉ G ∧ x + w ≠ p) with hSc
  have cSc : Sc.Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty] at hE
    set T := ((Icc (q + 1) M).erase p).filter (fun x => x + w ≠ p) with hT
    have hTG : ∀ x ∈ T, x + w ∈ G := fun x hx => by
      simp only [hT, mem_filter, mem_erase] at hx
      by_contra hn
      have : x ∈ Sc := mem_filter.2 ⟨hx.1.2, hx.1.1, hn, hx.2⟩
      rw [hE] at this; simp at this
    have cT : k ≤ #T := by
      have e1 : #((Icc (q + 1) M).erase p) = k + 2 - 1 := by
        rw [card_erase_of_mem (mem_Icc.2 ⟨hp1, hp2⟩), Nat.card_Icc]; omega
      have e2 : #T + #(((Icc (q + 1) M).erase p).filter (fun x => ¬ x + w ≠ p)) =
          #((Icc (q + 1) M).erase p) :=
        card_filter_add_card_filter_not (s := (Icc (q + 1) M).erase p) (fun x => x + w ≠ p)
      have e3 : #(((Icc (q + 1) M).erase p).filter (fun x => ¬ x + w ≠ p)) ≤ 1 :=
        card_le_one.2 fun a ha b hb => by simp only [mem_filter] at ha hb; omega
      omega
    have hinj : #(T.image (· + w)) = #T := card_image_of_injective _ (fun a b h => by simpa using h)
    have hsub : T.image (· + w) ⊆ G := fun g hg => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hg; exact hTG x hx
    have hcard : #G ≤ #(T.image (· + w)) := by omega
    have heq := eq_of_subset_of_card_le hsub hcard
    have memG : ∀ g ∈ G, ∃ x ∈ T, x + w = g := fun g hg => by
      rw [← heq] at hg; simpa using hg
    have hw1 : w = 1 := by
      by_contra hn
      obtain ⟨x, hx, e⟩ := memG 1 (hlow 1 (by omega) (by omega))
      simp only [hT, mem_filter, mem_erase, mem_Icc] at hx
      omega
    have hpM : p = M := by
      by_contra hn
      obtain ⟨x, hx, e⟩ := memG (p + 1) (f1 (p + 1) (by omega) (by omega))
      simp only [hT, mem_filter, mem_erase, mem_Icc] at hx
      omega
    have hsub2 : G ⊆ Ico (q + 2) (q + k + 2) := fun g hg => by
      obtain ⟨x, hx, e⟩ := memG g hg
      simp only [hT, mem_filter, mem_erase, mem_Icc] at hx
      rw [mem_Ico]; omega
    exact hF (eq_of_subset_of_card_le hsub2 (by rw [Nat.card_Ico]; omega))
  set c := Sc.min' cSc with hcdef
  have hcS : c ∈ Sc := min'_mem _ _
  simp only [hSc, mem_filter, mem_Icc] at hcS
  obtain ⟨⟨hc1, hc2⟩, hcp, hcG, hcwp⟩ := hcS
  have cmin : ∀ x, q + 1 ≤ x → x < c → x = p ∨ x + w ∈ G ∨ x + w = p := fun x h1 h2 => by
    by_contra hn
    push_neg at hn
    have : x ∈ Sc := mem_filter.2 ⟨mem_Icc.2 ⟨h1, by omega⟩, hn.1, hn.2.1, hn.2.2⟩
    have := min'_le Sc x this
    omega
  -- the leaves
  set P := (Ico 1 H).erase w with hPdef
  have hP : ∀ y ∈ P, 1 ≤ y ∧ y < H ∧ y ≠ w := fun y hy => by
    simp only [hPdef, mem_erase, mem_Ico] at hy; omega
  have cP : #P = k + 3 := by
    rw [hPdef, card_erase_of_mem (mem_Ico.2 ⟨by omega, by omega⟩), Nat.card_Ico]; omega
  set Lp := P.filter (fun y => p + y ∉ G ∧ p + y ∉ ({c + w} : Finset ℕ)) with hLp
  set Lc := P.filter (fun y => c + y ∉ G ∧ c + y ∉ ({p, w} : Finset ℕ)) with hLc
  have Wp : #P + #(G.filter (fun g => g ∉ P.image (p + ·))) ≤ #Lp + #G +
      #(({c + w} : Finset ℕ).filter (fun s => s ∈ P.image (p + ·))) := H1.win P G {c + w} p
  have Wc : #P + #(G.filter (fun g => g ∉ P.image (c + ·))) ≤ #Lc + #G +
      #(({p, w} : Finset ℕ).filter (fun s => s ∈ P.image (c + ·))) := H1.win P G {p, w} c
  have Op := H1.out3 G P p w H ⟨hw.1, by omega⟩ hP
  have Oc := H1.out3 G P c w H ⟨hw.1, by omega⟩ hP
  rw [if_neg hcG] at Oc
  have Ep : #(({c + w} : Finset ℕ).filter (· ∈ P.image (p + ·))) ≤ if p < c + w then 1 else 0 := by
    split_ifs with h
    · exact (card_le_card (filter_subset _ _)).trans (by simp)
    · apply Nat.le_of_eq
      rw [card_eq_zero, filter_eq_empty_iff]
      intro s hs hi
      obtain ⟨y, hy, e⟩ := H1.img_mem hi
      simp only [mem_singleton] at hs
      have := hP y hy; omega
  have Ec := H1.card_pair p w c (P.image (c + ·)) fun s hs => by
    obtain ⟨y, hy, e⟩ := H1.img_mem hs; have := hP y hy; omega
  rw [← hk] at Wp Wc
  have glc_lt : c < w → c ≤ #(G.filter (· ≤ c)) := fun h => by
    have : Icc 1 c ⊆ G.filter (· ≤ c) := fun n hn => by
      simp only [mem_Icc] at hn; exact mem_filter.2 ⟨hlow n (by omega) (by omega), hn.2⟩
    have := card_le_card this; rw [Nat.card_Icc] at this; omega
  have pw1 : p < M → w = 1 → p + w ∈ G := fun h1 h2 => by rw [h2]; exact f1 (p + 1) (by omega) (by omega)
  have glp := glw p (by omega)
  have glc := fun h : w ≤ c => glw c (by omega)
  -- `|Lp| ≥ 3 + Ap - ep`, `|Lc| ≥ 3 + Ac - ec`
  have sA : (if p < c + w then 1 else 0) ≤ #(G.filter (fun g => g ∉ P.image (p + ·))) := by
    split_ifs with h
    · by_cases hw1 : w = 1
      · have := pw1 (by omega) hw1; rw [if_pos this] at Op; omega
      · split_ifs at Op <;> omega
    · omega
  have cond : (4 ≤ #Lp ∧ 1 ≤ #Lc) ∨ (3 ≤ #Lp ∧ 3 ≤ #Lc) := by
    by_cases hpc : p < c
    · rw [if_neg (show ¬ c < p by omega), if_neg (show ¬ c < w by omega)] at Ec
      split_ifs at Ep sA <;> omega
    have hcp' : c < p := by omega
    rw [if_pos hcp'] at Ec
    by_cases hcw : c < w
    · have := glc_lt hcw
      rw [if_pos hcw] at Ec
      have hep : ¬ p < c + w ∨ 2 ≤ w := by omega
      split_ifs at Op Ep sA <;> omega
    · rw [if_neg hcw] at Ec
      have := glc (by omega)
      by_cases hAp : 1 ≤ #(G.filter (fun g => g ∉ P.image (p + ·))) - (if p < c + w then 1 else 0)
      · left; split_ifs at Ep sA hAp <;> omega
      by_cases hAc : 1 ≤ #(G.filter (fun g => g ∉ P.image (c + ·)))
      · right; split_ifs at Ep sA hAp <;> omega
      exfalso
      have Ac0 : #(G.filter (fun g => g ∉ P.image (c + ·))) = 0 := by omega
      have hw1 : w = 1 := by omega
      have Ep0 : ¬ p < c + w := by omega
      rw [if_neg Ep0] at Ep sA hAp
      have Ap0 : #(G.filter (fun g => g ∉ P.image (p + ·))) = 0 := by omega
      rw [card_eq_zero, filter_eq_empty_iff] at Ap0 Ac0
      have inP : ∀ g ∈ G, p < g ∧ g < p + H ∧ g ≠ p + w := fun g hg => by
        have := Ap0 hg; push_neg at this
        obtain ⟨y, hy, e⟩ := H1.img_mem this; have := hP y hy; omega
      have inC : ∀ g ∈ G, c < g ∧ g < c + H := fun g hg => by
        have := Ac0 hg; push_neg at this
        obtain ⟨y, hy, e⟩ := H1.img_mem this; have := hP y hy; omega
      have hpM : p = M := by
        by_contra hn
        have := inP (p + 1) (f1 (p + 1) (by omega) (by omega)); omega
      have hcq : c = q + 1 := by
        by_contra hn
        rcases cmin (q + 1) le_rfl (by omega) with h | h | h
        · omega
        · have := inP _ h; omega
        · omega
      have hsub : G ⊆ Ico (q + k + 4) (q + k + 6) := fun g hg => by
        have := inP g hg; have := inC g hg; rw [mem_Ico]; omega
      have hc := card_le_card hsub
      rw [Nat.card_Ico] at hc
      rcases (show k = 1 ∨ k = 2 by omega) with hk1' | hk2
      · obtain ⟨g, hg⟩ := card_eq_one.1 (show #G = 1 by omega)
        have := hsub (hg ▸ mem_singleton_self g)
        rw [mem_Ico] at this
        rcases (show g = q + 5 ∨ g = q + 6 by omega) with e | e
        · exact hE1 (by rw [hg, e])
        · exact hE2 (by rw [hg, e])
      · apply hE3
        refine eq_of_subset_of_card_le (fun g hg => ?_) (by rw [Nat.card_Ico]; omega)
        have := hsub hg; rw [mem_Ico] at this ⊢; omega
  obtain ⟨S, hSL, hS2, b, hb, hSb⟩ := pick21 (show p ≠ c by omega) cond
  simp only [hLc, mem_filter, mem_insert, mem_singleton, not_or] at hb
  have hb' := hP b hb.1
  refine lay21 (pa := 0) (pb := w) (xa := p) (xb := c) (A := S) (B := {b}) hD hlc hm0 hm1 ⟨by omega, by omega, by omega, h0, hw.2⟩
    ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by simpa using hpG, hcG, by omega,
      by omega, by omega⟩ hS2 (by simp) (fun y hy => ?_) (fun y hy => ?_) (fun a ha b' hb'' => ?_)
  · have hy' := hSL hy
    simp only [hLp, mem_filter, mem_singleton] at hy'
    have := hP y hy'.1
    exact ⟨by omega, by omega, by omega, by rw [Nat.add_comm]; exact hy'.2.1, by omega, by omega,
      by omega, by omega⟩
  · simp only [mem_singleton] at hy; subst hy
    exact ⟨by omega, by omega, by omega, by rw [Nat.add_comm]; exact hb.2.1, by omega, by omega,
      by omega, by omega⟩
  · simp only [mem_singleton] at hb''; subst hb''
    have := hSb a ha
    exact ⟨this.1, by omega⟩

/-- Any guards: strip the initial run; without guards `(4, 5)`. -/
theorem coreV (q : ℕ) (G : Finset ℕ) {D : ℕ} {lc : ℕ → ℕ} (hD : D = 3) (hlc : ∀ l < D, lc l < 2)
    (hm0 : 1 ≤ #((range D).filter (lc · = 0)))
    (hm1 : 1 ≤ #((range D).filter (fun l => ¬ lc l = 0))) :
    ∃ yp xp lp, Lay2 q G (3 + #G + if G = ∅ then 1 else 0) (5 + #G) 0 2 2 D (fun r => r) lc
      (fun _ => 0) yp xp lp := by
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
  have key : ∃ X0 yp xp lp, Lay2 q (downG G a) X0 (5 + #(downG G a)) 0 2 2 D (fun r => r) lc
      (fun _ => 0) yp xp lp ∧ X0 ≤ 3 + #(downG G a) + (if downG G a = ∅ then 1 else 0) := by
    by_cases hE : downG G a = ∅
    · obtain ⟨yp, xp, lp, hl⟩ := lay21x (q := q) (G := downG G a) (X := 4) (Y := 5 + #(downG G a))
        (pa := 0) (pb := 1) (xa := q + 3) (xb := q + 1) (a1 := 2) (a2 := 4) (b := 3) hD hlc hm0 hm1
        (by arith) (by arith) (by arith) (by arith) (by arith) (by arith) (by arith) (by simp [hE])
      exact ⟨_, yp, xp, lp, hl, by rw [if_pos hE]; omega⟩
    · obtain ⟨yp, xp, lp, hl⟩ := core2 q (downG G a) hD hlc hm0 hm1 (Spd.zero_downG G ha)
        (nonempty_iff_ne_empty.2 hE)
      exact ⟨_, yp, xp, lp, hl, by omega⟩
  obtain ⟨X0, yp, xp, lp, hl, hX⟩ := key
  have hs := hl.shift (G := G) (t := 0) (a := a) (dl := fun _ => 0) (fun j hj => absurd hj (by omega))
    (fun j hj => absurd hj (by omega)) (fun j hj => absurd hj (by omega))
    (fun i hi => not_mem_of_downG (hl.yp_G i hi)) (fun r hr => not_mem_of_downG (hl.row_G r hr))
    (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
  refine ⟨_, _, _, hs.mono ?_ (by omega)⟩
  by_cases hG : G = ∅
  · have : downG G a = ∅ := by rw [hG]; simp [downG]
    rw [if_pos hG]; rw [if_pos this] at hX; omega
  · rw [if_neg hG]
    have : 1 ≤ #G := card_pos.2 (nonempty_iff_ne_empty.2 hG)
    split_ifs at hX with hE
    · rw [hE, card_empty] at hX; omega
    · omega

end H2

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem H2.lc_zero (u : V) (hs : s2 T u = 2) :
    1 ≤ #((range #(fLv T u)).filter (fun l => T9.lc T u l = 0)) := by
  have hs' : #(sch T u) = 2 := hs
  have eE := enumOf_enum (sch T u) (fun _ => (0 : ℕ))
  have eLE := enumOf_enum (fLv T u) (fun _ => (0 : ℕ))
  obtain ⟨c, hc, hc1⟩ := eE.surj (show 0 < #(sch T u) by omega)
  obtain ⟨w, hw, hwc⟩ := T9.sch_cent T hc
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 (mem_filter.1 hw).2
  have hxf : x ∈ fLv T u := mem_biUnion.2 ⟨w, cent_gS T hw, hx⟩
  refine card_pos.2 ⟨T9.eL T u x, mem_filter.2 ⟨mem_range.2 (eLE.lt x hxf), ?_⟩⟩
  show T9.eP T u (T.par (T.par (finv (fLv T u) (T9.eL T u) u (T9.eL T u x)))) = 0
  have e : finv (fLv T u) (T9.eL T u) u (T9.eL T u x) = x := finv_e eLE u hxf
  rw [e, ch_par T hx, hwc]
  exact hc1

/-- **[G] Corollary 2** for `(0, 2, 2, 1, 0, 0, t)`: the virtual member at `(A, B) = (3, 5 + t)`,
score `formula + 12`. -/
theorem h2_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 0) (hs : (tupOf T u).s = 2) (hP : (tupOf T u).P = 2)
    (he : (tupOf T u).e = 1) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Sav T col u .virt 3 (5 + (tupOf T u).t) ∧
      sc T u (3 + 1) (5 + (tupOf T u).t + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 12 := by
  have eT := card_bareG T u
  have eD := card_fLv T u
  unfold Tup.T at eT; unfold Tup.D at eD
  have hen := T9.enum T u (by exact hh) (by exact hs) (by exact hP) (by omega)
  have hD3 : #(fLv T u) = 3 := by rw [eD, hP, he]
  refine ⟨?_, ?_⟩
  · show Chain T col false u ∅ (3 + 1 - 1) (5 + (tupOf T u).t + 1 - 1) false
    refine ⟨fun q Z hZ => ?_, fun h => absurd h (by simp)⟩
    have hZ1 : 1 ≤ #Z := hZ.1
    obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
    have hc := card_downG Z a
    obtain ⟨yp, xp, lp, hlay⟩ := H2.coreV q (downG Z a) hD3 (T9.lc_lt T u hs)
      (H2.lc_zero T u hs) (T9.lc_one T u hs)
    have hsh := hlay.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hlay.yp_G i hi))
      (fun r hr => not_mem_of_downG (hlay.row_G r hr)) (fun l hl' => not_mem_of_downG (hlay.lf_G l hl'))
    have hX : 3 + #(downG Z a) + (if downG Z a = ∅ then 1 else 0) ≤ 3 + 1 - 1 + #Z := by
      split_ifs with hE
      · rw [hE, card_empty]; omega
      · omega
    have hm := hsh.mono (X' := 3 + 1 - 1 + #Z)
      (Y' := allow (enH false) Z (5 + (tupOf T u).t + 1 - 1 + #Z)) hX
      (le_trans (by show 5 + #(downG Z a) + a ≤ 5 + tLv T u + 1 - 1 + #Z; omega) (le_allow _ _ _))
    obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm (oD T u) (T9.eP T u)
      (fun w => T9.eP T u (T.par w)) (T9.eL T u) hen.hD hen.hDi hen.hP hen.hPi hen.hG hen.hGi
      hen.hL hen.hLi
    rw [piece_empty]
    exact ⟨pos, hfit⟩
  · have hn := tup_n0' T u
    have zs : ((s2 T u : ℕ) : ℤ) = (tupOf T u).s := rfl
    unfold sc Scr.formula
    simp only
    rw [hn, zs]
    unfold Tup.n0 Tup.M Tup.E Tup.eta Tup.T
    simp only [hh, hs, hP, he, hl, hρ]
    norm_num
    ring

end Tree

end SevenFifths
