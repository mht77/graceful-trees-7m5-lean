import SFScN2

/-!
# Two parents with one centre each (`h = T = 0`, `s = P = 2`): `source-18b/arc/proof.tex`
Theorem `p2` case 1, profile `(3, D + 3)`

`cases2` is the case analysis of `coreN2`; `thresh` splits the leaf range at a threshold, the
lower centre's leaves below it; `coreT9` adds the exception (parents `0, K + 2`, centres
`1, K + 2`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace N2

theorem mkL {Q : Prop} {q K : ℕ} {G : Finset ℕ} {R p p' x x' : ℕ} (hR2 : 2 ≤ R)
    (hz : R - 2 ≤ #(G.filter (· < R))) (hp : p < R ∧ p' < R ∧ p ≠ p' ∧ p ∉ G ∧ p' ∉ G)
    (hx : x ≠ x' ∧ q + 1 ≤ x ∧ q + 1 ≤ x' ∧ x < q + (3 + K) ∧ x' < q + (3 + K))
    (hs : x + p ∉ G ∧ x' + p' ∉ G ∧ x + p ≠ x' + p' ∧ R ≤ x + p ∧ R ≤ x' + p') :
    (∃ R p p' x x', 2 ≤ R ∧ R - 2 ≤ #(G.filter (· < R)) ∧
      (p < R ∧ p' < R ∧ p ≠ p' ∧ p ∉ G ∧ p' ∉ G) ∧
      (x ≠ x' ∧ q + 1 ≤ x ∧ q + 1 ≤ x' ∧ x < q + (3 + K) ∧ x' < q + (3 + K)) ∧
      (x + p ∉ G ∧ x' + p' ∉ G ∧ x + p ≠ x' + p' ∧ R ≤ x + p ∧ R ≤ x' + p')) ∨ Q :=
  Or.inl ⟨R, p, p', x, x', hR2, hz, hp, hx, hs⟩

/-- The case analysis of `coreN2`: two layered arms, or the exception `q = 0`, `G ⊆ [2, K + 2)`. -/
theorem cases2 {q : ℕ} {G : Finset ℕ} {K : ℕ} (hK : #G ≤ K) :
    (∃ R p p' x x', 2 ≤ R ∧ R - 2 ≤ #(G.filter (· < R)) ∧
      (p < R ∧ p' < R ∧ p ≠ p' ∧ p ∉ G ∧ p' ∉ G) ∧
      (x ≠ x' ∧ q + 1 ≤ x ∧ q + 1 ≤ x' ∧ x < q + (3 + K) ∧ x' < q + (3 + K)) ∧
      (x + p ∉ G ∧ x' + p' ∉ G ∧ x + p ≠ x' + p' ∧ R ≤ x + p ∧ R ≤ x' + p')) ∨
    (q = 0 ∧ (0 : ℕ) ∉ G ∧ (1 : ℕ) ∉ G ∧ ∀ n, K + 2 ≤ n → n ∉ G) := by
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
  · exact mkL (p := v) (p' := w) (x := a1 - v) (x' := a2 - w) hR2 hz ⟨hvR, hwR, hvw, hvG, hwG⟩
      ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by rw [show a1 - v + v = a1 by omega]; exact ha1G,
        by rw [show a2 - w + w = a2 by omega]; exact ha2G, by omega, by omega, by omega⟩
  push Not at c1
  by_cases c2 : 1 ≤ v
  · exact mkL (p := v) (p' := w) (x := a2 - v) (x' := a1 - w) hR2 hz ⟨hvR, hwR, hvw, hvG, hwG⟩
      ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by rw [show a2 - v + v = a2 by omega]; exact ha2G,
        by rw [show a1 - w + w = a1 by omega]; exact ha1G, by omega, by omega, by omega⟩
  have hv0 : v = 0 := by omega
  by_cases c3 : 2 * w - 1 + (a1 - (q + R)) ≤ K
  · exact mkL (p := v) (p' := w) (x := a2) (x' := a1 - w) hR2 hz ⟨hvR, hwR, hvw, hvG, hwG⟩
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
    exact mkL (p := v) (p' := w) (x := a1) (x' := a1 + 1) hR2 hz ⟨hvR, hwR, hvw, hvG, hwG⟩
      ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by rw [show a1 + v = a1 by omega]; exact ha1G,
        by rw [show a1 + 1 + w = a2 + 1 by omega]; exact hfree, by omega, by omega, by omega⟩
  have hw1' : w = 1 := by omega
  by_cases c5 : 1 ≤ q
  · have hfree : q + 1 ∉ G := tight _ (by simp only [mem_filter]; omega)
      (by simp only [mem_filter]; omega)
    exact mkL (p := v) (p' := w) (x := q + 1) (x' := a1) hR2 hz ⟨hvR, hwR, hvw, hvG, hwG⟩
      ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by rw [show q + 1 + v = q + 1 by omega]; exact hfree,
        by rw [show a1 + w = a2 by omega]; exact ha2G, by omega, by omega, by omega⟩
  have hq0 : q = 0 := by omega
  refine Or.inr ⟨hq0, by have := hvG; rw [hv0] at this; exact this,
    by have := hwG; rw [hw1'] at this; exact this, fun n hn => ?_⟩
  by_cases hna : n = a1
  · rw [hna]; exact ha1G
  · exact tight _ (by simp only [mem_filter]; omega) (by simp only [mem_filter]; omega)

theorem filt_le (G : Finset ℕ) (x c d : ℕ) :
    #((Ico c d).filter (fun y => x + y ∈ G)) ≤ #(G.filter (fun z => x + c ≤ z ∧ z < x + d)) := by
  rw [← card_image_of_injective _ (add_right_injective x)]
  refine card_le_card fun z hz => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
  simp only [mem_filter, mem_Ico] at hy ⊢
  exact ⟨hy.2, by omega, by omega⟩

/-- Leaves of two centres `xb < xc`: the lower centre's below a threshold, the upper's above. -/
theorem thresh {G : Finset ℕ} {R Y0 xb xc s m1 m2 : ℕ} (hlt : xb < xc)
    (hc : #(G.filter (fun z => xb + R ≤ z)) + 1 + m1 + m2 + R ≤ Y0) :
    ∃ A B : Finset ℕ, m1 ≤ #A ∧ m2 ≤ #B ∧
      (∀ a ∈ A, R ≤ a ∧ a < Y0 ∧ xb + a ∉ G ∧ xb + a ≠ s) ∧
      (∀ b ∈ B, R ≤ b ∧ b < Y0 ∧ xc + b ∉ G) ∧ ∀ a ∈ A, ∀ b ∈ B, a < b := by
  classical
  set Gf := G.filter (fun z => xb + R ≤ z) with hGf
  set Sa := (Ico R Y0).filter (fun y => xb + y ∉ G ∧ xb + y ≠ s) with hSa
  have low : ∀ c, c ≤ Y0 → c - R ≤ #(Sa.filter (· < c)) +
      #((Ico R c).filter (fun y => xb + y ∈ G)) + 1 := by
    intro c hc'
    have h1 : Ico R c ⊆ Sa.filter (· < c) ∪ (Ico R c).filter (fun y => xb + y ∈ G) ∪
        (Ico R c).filter (fun y => xb + y = s) := by
      intro y hy
      simp only [mem_union, mem_filter, mem_Ico, hSa] at hy ⊢
      by_cases h1 : xb + y ∈ G
      · exact Or.inl (Or.inr ⟨hy, h1⟩)
      · by_cases h2 : xb + y = s
        · exact Or.inr ⟨hy, h2⟩
        · exact Or.inl (Or.inl ⟨⟨⟨hy.1, by omega⟩, h1, h2⟩, hy.2⟩)
    have h2 : #((Ico R c).filter (fun y => xb + y = s)) ≤ 1 :=
      card_le_one.2 fun a ha b hb => by simp only [mem_filter] at ha hb; omega
    have := card_le_card h1
    have := card_union_le (Sa.filter (· < c) ∪ (Ico R c).filter (fun y => xb + y ∈ G))
      ((Ico R c).filter (fun y => xb + y = s))
    have := card_union_le (Sa.filter (· < c)) ((Ico R c).filter (fun y => xb + y ∈ G))
    have := Nat.card_Ico R c
    omega
  have sub : ∀ c d, #(G.filter (fun z => xb + R ≤ z ∧ z < xb + d)) ≤ #Gf + 0 * c := fun c d => by
    have := card_le_card (s := G.filter (fun z => xb + R ≤ z ∧ z < xb + d)) (t := Gf)
      (fun z hz => by simp only [mem_filter, hGf] at hz ⊢; exact ⟨hz.1, hz.2.1⟩)
    omega
  have ex : ∃ c, m1 ≤ #(Sa.filter (· < c)) := ⟨Y0, by
    have := low Y0 le_rfl
    have := filt_le G xb R Y0
    have := sub 0 Y0
    omega⟩
  have hcA : m1 ≤ #(Sa.filter (· < Nat.find ex)) := Nat.find_spec ex
  have hcY : Nat.find ex ≤ Y0 := Nat.find_min' ex (by
    have := low Y0 le_rfl
    have := filt_le G xb R Y0
    have := sub 0 Y0
    omega)
  set c := Nat.find ex with hcdef
  set B := (Ico (max c R) Y0).filter (fun y => ¬ xc + y ∈ G) with hB
  have hBc : #((Ico (max c R) Y0).filter (fun y => xc + y ∈ G)) + #B = Y0 - max c R := by
    rw [hB, card_filter_add_card_filter_not, Nat.card_Ico]
  have hU2 := filt_le G xc (max c R) Y0
  refine ⟨Sa.filter (· < c), B, hcA, ?_, fun a ha => ?_, fun b hb => ?_, fun a ha b hb => ?_⟩
  · by_cases hcR : c ≤ R
    · have : #(G.filter (fun z => xc + max c R ≤ z ∧ z < xc + Y0)) ≤ #Gf :=
        card_le_card fun z hz => by
          simp only [mem_filter, hGf] at hz ⊢; exact ⟨hz.1, by omega⟩
      omega
    · have hmin : ¬ m1 ≤ #(Sa.filter (· < c - 1)) := Nat.find_min ex (by omega)
      have := low (c - 1) (by omega)
      have hU1 := filt_le G xb R (c - 1)
      have hd : Disjoint (G.filter (fun z => xb + R ≤ z ∧ z < xb + (c - 1)))
          (G.filter (fun z => xc + max c R ≤ z ∧ z < xc + Y0)) :=
        disjoint_left.2 fun z h1 h2 => by simp only [mem_filter] at h1 h2; omega
      have := card_union_of_disjoint hd
      have := card_le_card (s := G.filter (fun z => xb + R ≤ z ∧ z < xb + (c - 1)) ∪
          G.filter (fun z => xc + max c R ≤ z ∧ z < xc + Y0)) (t := Gf) (union_subset
        (fun z hz => by simp only [mem_filter, hGf] at hz ⊢; exact ⟨hz.1, hz.2.1⟩)
        (fun z hz => by simp only [mem_filter, hGf] at hz ⊢; exact ⟨hz.1, by omega⟩))
      omega
  · simp only [mem_filter, mem_Ico, hSa] at ha; exact ⟨ha.1.1.1, ha.1.1.2, ha.1.2.1, ha.1.2.2⟩
  · simp only [mem_filter, mem_Ico, hB] at hb; exact ⟨by omega, hb.1.2, hb.2⟩
  · simp only [mem_filter, mem_Ico, hB] at ha hb; omega

theorem rank_lt {I : Finset ℕ} {l : ℕ} (hl : l ∈ I) : #(I.filter (· < l)) < #I :=
  card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _, fun e => by
    have : l ∈ I.filter (· < l) := by rw [e]; exact hl
    simp at this⟩)

theorem rank_mono {I : Finset ℕ} {l l' : ℕ} (hl : l ∈ I) (h : l < l') :
    #(I.filter (· < l)) < #(I.filter (· < l')) := by
  refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun e => ?_⟩)
  · simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
  · have : l ∈ I.filter (· < l') := mem_filter.2 ⟨hl, h⟩
    rw [← e] at this; simp at this

theorem rank_inj {I : Finset ℕ} {l l' : ℕ} (hl : l ∈ I) (hl' : l' ∈ I)
    (e : #(I.filter (· < l)) = #(I.filter (· < l'))) : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  · have := rank_mono hl h; omega
  · exact h
  · have := rank_mono hl' h; omega

theorem fill2 {D : ℕ} {lc : ℕ → ℕ} {S0 S1 : Finset ℕ}
    (h0 : #((range D).filter (lc · = 0)) ≤ #S0)
    (h1 : #((range D).filter (fun l => ¬ lc l = 0)) ≤ #S1) :
    ∃ lp : ℕ → ℕ, (∀ l < D, (lc l = 0 → lp l ∈ S0) ∧ (lc l ≠ 0 → lp l ∈ S1)) ∧
      ∀ l < D, ∀ l' < D, (lc l = 0 ↔ lc l' = 0) → lp l = lp l' → l = l' := by
  classical
  set I0 := (range D).filter (lc · = 0) with hI0
  set I1 := (range D).filter (fun l => ¬ lc l = 0) with hI1
  obtain ⟨e0, he0, he0i⟩ := pickD h0
  obtain ⟨e1, he1, he1i⟩ := pickD h1
  refine ⟨fun l => if lc l = 0 then e0 #(I0.filter (· < l)) else e1 #(I1.filter (· < l)),
    fun l hl => ⟨fun h => ?_, fun h => ?_⟩, fun l hl l' hl' hiff e => ?_⟩
  · have m : l ∈ I0 := mem_filter.2 ⟨mem_range.2 hl, h⟩
    simp only [if_pos h]; exact he0 _ (rank_lt m)
  · have m : l ∈ I1 := mem_filter.2 ⟨mem_range.2 hl, h⟩
    simp only [if_neg h]; exact he1 _ (rank_lt m)
  · by_cases h : lc l = 0
    · have h' := hiff.1 h
      simp only [if_pos h, if_pos h'] at e
      have m : l ∈ I0 := mem_filter.2 ⟨mem_range.2 hl, h⟩
      have m' : l' ∈ I0 := mem_filter.2 ⟨mem_range.2 hl', h'⟩
      exact rank_inj m m' (he0i _ (rank_lt m) _ (rank_lt m') e)
    · have h' : ¬ lc l' = 0 := fun a => h (hiff.2 a)
      simp only [if_neg h, if_neg h'] at e
      have m : l ∈ I1 := mem_filter.2 ⟨mem_range.2 hl, h⟩
      have m' : l' ∈ I1 := mem_filter.2 ⟨mem_range.2 hl', h'⟩
      exact rank_inj m m' (he1i _ (rank_lt m) _ (rank_lt m') e)

/-- Two arms `(p₀, x₀)`, `(p₁, x₁)`, leaf `l` at centre `lc l`. -/
theorem mk2v {q : ℕ} {G : Finset ℕ} {X Y D p0 p1 x0 x1 : ℕ} {lc lp : ℕ → ℕ}
    (hp : p0 ≠ p1 ∧ p0 < Y ∧ p1 < Y ∧ p0 ∉ G ∧ p1 ∉ G)
    (hx : x0 ≠ x1 ∧ q + 1 ≤ x0 ∧ q + 1 ≤ x1 ∧ x0 < q + X ∧ x1 < q + X)
    (hs : x0 + p0 ∉ G ∧ x1 + p1 ∉ G ∧ x0 + p0 ≠ x1 + p1 ∧ x0 + p0 ≠ p1 ∧ x1 + p1 ≠ p0)
    (hlc : ∀ l < D, lc l < 2)
    (hl : ∀ l < D, lp l < Y ∧ lp l ≠ p0 ∧ lp l ≠ p1 ∧
      lp l + (if lc l = 0 then x0 else x1) ∉ G ∧ lp l + (if lc l = 0 then x0 else x1) ≠ p0 ∧
      lp l + (if lc l = 0 then x0 else x1) ≠ p1 ∧
      lp l + (if lc l = 0 then x0 else x1) ≠ x0 + p0 ∧
      lp l + (if lc l = 0 then x0 else x1) ≠ x1 + p1)
    (hli : ∀ l < D, ∀ l' < D, lp l = lp l' → l = l')
    (hlf : ∀ l < D, ∀ l' < D, lp l + (if lc l = 0 then x0 else x1) =
      lp l' + (if lc l' = 0 then x0 else x1) → l = l') :
    Lay2 q G X Y 0 2 2 D (fun r => r) lc (fun _ => 0) (fun i => if i = 0 then p0 else p1)
      (fun r => if r = 0 then x0 else x1) lp := by
  obtain ⟨p1', p2', p3', p4', p5'⟩ := hp
  obtain ⟨x1', x2', x3', x4', x5'⟩ := hx
  obtain ⟨s1, s2, s3, s4, s5⟩ := hs
  refine
    { pp_lt := fun r hr => hr
      lc_lt := hlc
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
      lf_inj := hlf
      lf_G := fun l hl' => (hl l hl').2.2.2.1 }
  · interval_cases i <;> simp only [↓reduceIte, one_ne_zero] <;> omega
  · interval_cases i <;> interval_cases i' <;> simp only [↓reduceIte, one_ne_zero] at e ⊢ <;> omega
  · interval_cases i <;> simp only [↓reduceIte, one_ne_zero] <;> assumption
  · have := hl l hl'
    interval_cases i <;> simp only [↓reduceIte, one_ne_zero] <;> omega
  · interval_cases i <;> interval_cases r <;> simp only [↓reduceIte, one_ne_zero] <;> omega
  · have := hl l hl'
    try beta_reduce
    generalize (if lc l = 0 then x0 else x1) = xx at this ⊢
    interval_cases i <;> simp only [↓reduceIte, one_ne_zero] <;> omega
  · interval_cases r <;> simp only [↓reduceIte, one_ne_zero] <;> omega
  · interval_cases r <;> interval_cases r' <;> simp only [↓reduceIte, one_ne_zero] at e ⊢ <;> omega
  · interval_cases r <;> interval_cases r' <;> simp only [↓reduceIte, one_ne_zero] at e ⊢ <;> omega
  · interval_cases r <;> simp only [↓reduceIte, one_ne_zero] <;> assumption
  · have := hl l hl'
    try beta_reduce
    generalize (if lc l = 0 then x0 else x1) = xx at this ⊢
    interval_cases r <;> simp only [↓reduceIte, one_ne_zero] <;> omega

theorem fromSets {q : ℕ} {G : Finset ℕ} {X Y D p0 p1 x0 x1 : ℕ} {lc : ℕ → ℕ}
    {S0 S1 : Finset ℕ}
    (hp : p0 ≠ p1 ∧ p0 < Y ∧ p1 < Y ∧ p0 ∉ G ∧ p1 ∉ G)
    (hx : x0 ≠ x1 ∧ q + 1 ≤ x0 ∧ q + 1 ≤ x1 ∧ x0 < q + X ∧ x1 < q + X)
    (hs : x0 + p0 ∉ G ∧ x1 + p1 ∉ G ∧ x0 + p0 ≠ x1 + p1 ∧ x0 + p0 ≠ p1 ∧ x1 + p1 ≠ p0)
    (hlc : ∀ l < D, lc l < 2)
    (h0 : #((range D).filter (lc · = 0)) ≤ #S0)
    (h1 : #((range D).filter (fun l => ¬ lc l = 0)) ≤ #S1)
    (hS0 : ∀ y ∈ S0, y < Y ∧ y ≠ p0 ∧ y ≠ p1 ∧ y + x0 ∉ G ∧ y + x0 ≠ p0 ∧ y + x0 ≠ p1 ∧
      y + x0 ≠ x0 + p0 ∧ y + x0 ≠ x1 + p1)
    (hS1 : ∀ y ∈ S1, y < Y ∧ y ≠ p0 ∧ y ≠ p1 ∧ y + x1 ∉ G ∧ y + x1 ≠ p0 ∧ y + x1 ≠ p1 ∧
      y + x1 ≠ x0 + p0 ∧ y + x1 ≠ x1 + p1)
    (hX : ∀ a ∈ S0, ∀ b ∈ S1, a ≠ b ∧ a + x0 ≠ b + x1) :
    ∃ yp xp lp, Lay2 q G X Y 0 2 2 D (fun r => r) lc (fun _ => 0) yp xp lp := by
  obtain ⟨lp, hm, hi⟩ := fill2 h0 h1
  refine ⟨_, _, lp, mk2v hp hx hs hlc (fun l hl => ?_) (fun l hl l' hl' e => ?_)
    (fun l hl l' hl' e => ?_)⟩
  · by_cases h : lc l = 0
    · simp only [if_pos h]; exact hS0 _ ((hm l hl).1 h)
    · simp only [if_neg h]; exact hS1 _ ((hm l hl).2 h)
  · by_cases h : lc l = 0 <;> by_cases h' : lc l' = 0
    · exact hi l hl l' hl' ⟨fun _ => h', fun _ => h⟩ e
    · exact absurd e (hX _ ((hm l hl).1 h) _ ((hm l' hl').2 h')).1
    · exact absurd e.symm (hX _ ((hm l' hl').1 h') _ ((hm l hl).2 h)).1
    · exact hi l hl l' hl' ⟨fun a => absurd a h, fun a => absurd a h'⟩ e
  · by_cases h : lc l = 0 <;> by_cases h' : lc l' = 0
    · simp only [if_pos h, if_pos h'] at e
      exact hi l hl l' hl' ⟨fun _ => h', fun _ => h⟩ (by omega)
    · simp only [if_pos h, if_neg h'] at e
      exact absurd e (hX _ ((hm l hl).1 h) _ ((hm l' hl').2 h')).2
    · simp only [if_neg h, if_pos h'] at e
      exact absurd e.symm (hX _ ((hm l' hl').1 h') _ ((hm l hl).2 h)).2
    · simp only [if_neg h, if_neg h'] at e
      exact hi l hl l' hl' ⟨fun a => absurd a h, fun a => absurd a h'⟩ (by omega)

/-- **[A] Theorem `p2` case 1**: two parents with one centre each, `D` leaves (both centres
used), lengths `(3 + K, 3 + D + K)`. -/
theorem coreT9 {q : ℕ} {G : Finset ℕ} {K D : ℕ} {lc : ℕ → ℕ} (hK : #G ≤ K)
    (hlc : ∀ l < D, lc l < 2) (hm1 : 1 ≤ #((range D).filter (fun l => ¬ lc l = 0))) :
    ∃ yp xp lp, Lay2 q G (3 + K) (3 + D + K) 0 2 2 D (fun r => r) lc (fun _ => 0) yp xp lp := by
  classical
  set m0 := #((range D).filter (lc · = 0)) with hm0
  set m1 := #((range D).filter (fun l => ¬ lc l = 0)) with hm1'
  have hmD : m0 + m1 = D := by
    rw [hm0, hm1', card_filter_add_card_filter_not, card_range]
  rcases cases2 (q := q) hK with ⟨R, p, p', x, x', hR2, hz, ⟨a1, a2, a3, a4, a5⟩,
    ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2, c3, c4, c5⟩⟩ | ⟨hq, h0G, h1G, hfree⟩
  · have hGf : ∀ xb, #(G.filter (fun z => xb + R ≤ z)) + (R - 2) ≤ K := by
      intro xb
      have hd : Disjoint (G.filter (· < R)) (G.filter (fun z => xb + R ≤ z)) :=
        disjoint_left.2 fun z h1 h2 => by simp only [mem_filter] at h1 h2; omega
      have := card_union_of_disjoint hd
      have := card_le_card (union_subset (filter_subset (· < R) G)
        (filter_subset (fun z => xb + R ≤ z) G))
      omega
    rcases lt_or_gt_of_ne b1 with h | h
    · have := hGf x
      obtain ⟨A, B, hA, hB, hAp, hBp, hAB⟩ := thresh (G := G) (R := R) (Y0 := 3 + D + K)
        (xb := x) (xc := x') (s := x' + p') (m1 := m0) (m2 := m1) h (by omega)
      exact fromSets (S0 := A) (S1 := B) ⟨a3, by omega, by omega, a4, a5⟩
        ⟨b1, b2, b3, b4, b5⟩ ⟨c1, c2, c3, by omega, by omega⟩ hlc hA hB
        (fun y hy => by
          have := hAp y hy
          exact ⟨by omega, by omega, by omega, by rw [Nat.add_comm]; exact this.2.2.1, by omega,
            by omega, by omega, by omega⟩)
        (fun y hy => by
          have := hBp y hy
          exact ⟨by omega, by omega, by omega, by rw [Nat.add_comm]; exact this.2.2, by omega,
            by omega, by omega, by omega⟩)
        (fun a ha b hb => by have := hAB a ha b hb; exact ⟨by omega, by omega⟩)
    · have := hGf x'
      obtain ⟨A, B, hA, hB, hAp, hBp, hAB⟩ := thresh (G := G) (R := R) (Y0 := 3 + D + K)
        (xb := x') (xc := x) (s := x + p) (m1 := m1) (m2 := m0) h (by omega)
      exact fromSets (S0 := B) (S1 := A) ⟨a3, by omega, by omega, a4, a5⟩
        ⟨b1, b2, b3, b4, b5⟩ ⟨c1, c2, c3, by omega, by omega⟩ hlc hB hA
        (fun y hy => by
          have := hBp y hy
          exact ⟨by omega, by omega, by omega, by rw [Nat.add_comm]; exact this.2.2, by omega,
            by omega, by omega, by omega⟩)
        (fun y hy => by
          have := hAp y hy
          exact ⟨by omega, by omega, by omega, by rw [Nat.add_comm]; exact this.2.2.1, by omega,
            by omega, by omega, by omega⟩)
        (fun a ha b hb => by have := hAB b hb a ha; exact ⟨by omega, by omega⟩)
  · subst hq
    have hp : (0 : ℕ) ≠ K + 2 ∧ 0 < 3 + D + K ∧ K + 2 < 3 + D + K ∧ (0 : ℕ) ∉ G ∧ K + 2 ∉ G :=
      ⟨by omega, by omega, by omega, h0G, hfree _ le_rfl⟩
    have hx : (1 : ℕ) ≠ K + 2 ∧ 0 + 1 ≤ 1 ∧ 0 + 1 ≤ K + 2 ∧ 1 < 0 + (3 + K) ∧
        K + 2 < 0 + (3 + K) := ⟨by omega, by omega, by omega, by omega, by omega⟩
    have hs : 1 + 0 ∉ G ∧ K + 2 + (K + 2) ∉ G ∧ 1 + 0 ≠ K + 2 + (K + 2) ∧ 1 + 0 ≠ K + 2 ∧
        K + 2 + (K + 2) ≠ 0 := ⟨h1G, hfree _ (by omega), by omega, by omega, by omega⟩
    by_cases hk : m1 ≤ K
    · refine fromSets (S0 := (Ico (m1 + K + 2) (3 + D + K)).erase (2 * K + 3))
        (S1 := Ico 1 (m1 + 1)) hp hx hs hlc ?_ (by rw [Nat.card_Ico]; omega)
        (fun y hy => ?_) (fun y hy => ?_) (fun a ha b hb => ?_)
      · have := pred_card_le_card_erase (s := Ico (m1 + K + 2) (3 + D + K)) (a := 2 * K + 3)
        rw [Nat.card_Ico] at this; omega
      · simp only [mem_erase, mem_Ico] at hy
        exact ⟨by omega, by omega, by omega, hfree _ (by omega), by omega, by omega, by omega,
          by omega⟩
      · simp only [mem_Ico] at hy
        exact ⟨by omega, by omega, by omega, hfree _ (by omega), by omega, by omega, by omega,
          by omega⟩
      · simp only [mem_erase, mem_Ico] at ha hb; exact ⟨by omega, by omega⟩
    · refine fromSets (S0 := Ico (m1 + K + 3) (3 + D + K))
        (S1 := (Ico 1 (m1 + 2)).erase (K + 2)) hp hx hs hlc (by rw [Nat.card_Ico]; omega) ?_
        (fun y hy => ?_) (fun y hy => ?_) (fun a ha b hb => ?_)
      · have := pred_card_le_card_erase (s := Ico 1 (m1 + 2)) (a := K + 2)
        rw [Nat.card_Ico] at this; omega
      · simp only [mem_Ico] at hy
        exact ⟨by omega, by omega, by omega, hfree _ (by omega), by omega, by omega, by omega,
          by omega⟩
      · simp only [mem_erase, mem_Ico] at hy
        exact ⟨by omega, by omega, by omega, hfree _ (by omega), by omega, by omega, by omega,
          by omega⟩
      · simp only [mem_erase, mem_Ico] at ha hb; exact ⟨by omega, by omega⟩

end N2

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

namespace T9

theorem injOn_of_onto {s t : Finset V} (f : V → V) (hm : ∀ x ∈ s, f x ∈ t)
    (hs : ∀ y ∈ t, ∃ x ∈ s, f x = y) (hc : #s = #t) : Set.InjOn f s := by
  have : s.image f = t := by
    ext y; simp only [mem_image]
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ hm x hx, fun hy => hs y hy⟩
  exact card_image_iff.1 (by rw [this, hc])

noncomputable def eP (u : V) : V → ℕ := enumOf (sch T u) fun _ => (0 : ℕ)
noncomputable def eL (u : V) : V → ℕ := enumOf (fLv T u) fun _ => (0 : ℕ)
noncomputable def lc (u : V) (l : ℕ) : ℕ := eP T u (T.par (T.par (finv (fLv T u) (eL T u) u l)))

theorem sch_cent {u c : V} (hc : c ∈ sch T u) : ∃ w ∈ cents T u, T.par w = c := by
  obtain ⟨hcu, h2, h3⟩ := (mem_sch T).1 hc
  obtain ⟨w, hw, h1⟩ := (htGe_succ T).1 h2
  exact ⟨w, mem_filter.2 ⟨(mem_gS T).2 ⟨c, hcu, h3, hw⟩, (htGe_one T).1 h1⟩, ch_par T hw⟩

theorem enum (u : V) (hh : #(hch T u) = 0) (hs : s2 T u = 2) (hP : #(cents T u) = 2)
    (hT : #(bareG T u) = 0) :
    Enum T u (tLv T u) 2 2 #(fLv T u) (fun r => r) (lc T u) (oD T u) (eP T u)
      (fun w => eP T u (T.par w)) (eL T u) := by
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
  have eLE := enumOf_enum (fLv T u) (fun _ => (0 : ℕ))
  have inj1 : Set.InjOn T.par (cents T u) := injOn_of_onto T.par (fun w hw => par_cent T hw)
    (fun c hc => sch_cent T hc) (by rw [hP, hs'])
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
    hL := fun x hx => ⟨eLE.lt x hx, by
      have e : finv (fLv T u) (eL T u) u (eL T u x) = x := finv_e eLE u hx
      show eP T u (T.par (T.par (finv (fLv T u) (eL T u) u (eL T u x)))) = _
      rw [e]⟩
    hLi := eLE.inj }

theorem lc_lt (u : V) (hs : s2 T u = 2) : ∀ l < #(fLv T u), lc T u l < 2 := fun l hl => by
  have hs' : #(sch T u) = 2 := hs
  have := finv_spec (enumOf_enum (fLv T u) (fun _ => (0 : ℕ))) u hl
  have h := (enumOf_enum (sch T u) (fun _ => (0 : ℕ))).lt _ (par_cent T (fLv_cent T this.1))
  rw [hs'] at h
  exact h

theorem lc_one (u : V) (hs : s2 T u = 2) :
    1 ≤ #((range #(fLv T u)).filter (fun l => ¬ lc T u l = 0)) := by
  have hs' : #(sch T u) = 2 := hs
  have eE := enumOf_enum (sch T u) (fun _ => (0 : ℕ))
  have eLE := enumOf_enum (fLv T u) (fun _ => (0 : ℕ))
  obtain ⟨c, hc, hc1⟩ := eE.surj (show 1 < #(sch T u) by omega)
  obtain ⟨w, hw, hwc⟩ := sch_cent T hc
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 (mem_filter.1 hw).2
  have hxf : x ∈ fLv T u := mem_biUnion.2 ⟨w, cent_gS T hw, hx⟩
  refine card_pos.2 ⟨eL T u x, mem_filter.2 ⟨mem_range.2 (eLE.lt x hxf), ?_⟩⟩
  show ¬ eP T u (T.par (T.par (finv (fLv T u) (eL T u) u (eL T u x)))) = 0
  have e : finv (fLv T u) (eL T u) u (eL T u x) = x := finv_e eLE u hxf
  rw [e, ch_par T hx, hwc]
  show ¬ enumOf (sch T u) (fun _ => (0 : ℕ)) c = 0
  omega

end T9

/-- **[A] Theorem `p2` case 1** (`h = T = 0`, `s = P = 2`): terminal profile `(3, t + 3 + D)`. -/
theorem t9T (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).l, (tupOf T u).ρ) =
      (0, 2, 2, 0, 0)) :
    UProf T.par col (shortT T u) u 3 ((tupOf T u).t + (3 + ((tupOf T u).P + (tupOf T u).e))) := by
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h1, h2, h3, h5, h6⟩ := hτ
  have eT := card_bareG T u
  have eD := card_fLv T u
  unfold Tup.T at eT; unfold Tup.D at eD
  have he := T9.enum T u (by exact h1) (by exact h2) (by exact h3) (by omega)
  refine fun q Z _ => ?_
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
  have hc := card_downG Z a
  obtain ⟨yp, xp, lp, hl⟩ := N2.coreT9 (q := q) (G := downG Z a) (K := #(downG Z a))
    (D := #(fLv T u)) (lc := T9.lc T u) le_rfl (T9.lc_lt T u h2) (T9.lc_one T u h2)
  have hs := hl.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hl.yp_G i hi))
    (fun r hr => not_mem_of_downG (hl.row_G r hr)) (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
  have hm := hs.mono (X' := 3 + #Z)
    (Y' := (tupOf T u).t + (3 + ((tupOf T u).P + (tupOf T u).e)) + #Z) (by omega)
    (by have : tLv T u = (tupOf T u).t := rfl; omega)
  obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm (oD T u) (T9.eP T u)
    (fun w => T9.eP T u (T.par w)) (T9.eL T u) he.hD he.hDi he.hP he.hPi he.hG he.hGi he.hL he.hLi
  exact ⟨pos, hfit⟩

theorem scT9_eq (τ : Tup) (hh : τ.h = 0) (hs : τ.s = 2) (hP : τ.P = 2) (hl : τ.l = 0)
    (hρ : τ.ρ = 0) :
    scT τ (3 + 1) (τ.t + (3 + (τ.P + τ.e)) + 1) = Scr.formula τ + 6 * ((1 : ℕ) : ℤ) := by
  unfold scT Scr.formula Tup.n0 Tup.M Tup.E Tup.eta Tup.T
  simp only [hh, hs, hP, hl, hρ]
  split_ifs <;> push_cast <;> omega

/-- `rates` branches V3 (`s = P = 2`, `h = T = 0`): saving one. -/
theorem t9_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).l, (tupOf T u).ρ) =
      (0, 2, 2, 0, 0)) :
    ∃ A B, Sav T col u .term A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta =
      Scr.formula (tupOf T u) + 6 * ((1 : ℕ) : ℤ) := by
  refine ⟨_, _, t9T T col hcol u hτ, ?_⟩
  simp only [Prod.mk.injEq] at hτ
  rw [sc_eq]
  exact scT9_eq _ hτ.1 hτ.2.1 hτ.2.2.1 hτ.2.2.2.1 hτ.2.2.2.2

end Tree

end SevenFifths
