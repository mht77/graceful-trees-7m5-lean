import SFDsHF
import SFDsHigh

/-!
# Theorem 1 of `high.tex` from the certificate tables and the hand part

`HL.caseA` is case (a) of the proof (`r ≥ 2`, or `r = 1` with `M + 1` permitted). `HL.coreB`:
the remaining guard sets (`r = 0`, or `r = 1` with `M + 1` a guard) from the tables.
`HL.coreAll`: any guards, lengths `(n + 1 + k + [G = ∅], D + 2 + k)`, given the tables and the
hand part `HandA`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace SevenFifths

theorem Lay2.qdown {q : ℕ} {G : Finset ℕ} {X Y t L N D : ℕ} {pp lc dl yp xp lp : ℕ → ℕ}
    (h : Lay2 (q + 1) G X Y t L N D pp lc dl yp xp lp) : Lay2 q G (X + 1) Y t L N D pp lc dl yp xp lp :=
  { h with xp_rng := fun r hr => by have := h.xp_rng r hr; omega }

namespace HL

/-- Guards outside `[1, w)` and `(q + w, M]`. -/
def rG (n q : ℕ) (G : Finset ℕ) (w : ℕ) : ℕ :=
  #(G.filter fun g => ¬ g < w ∧ ¬ (q + w < g ∧ g ≤ q + n + #G))

/-- Case (a) of the proof of Theorem 1. -/
def caseA (n q : ℕ) (G : Finset ℕ) (w : ℕ) : Prop :=
  2 ≤ rG n q G w ∨ (rG n q G w = 1 ∧ q + n + #G + 1 ∉ G)

/-- The hand part for the shape `(a, b, d)`: case (a) with `0 ∉ G`. -/
def HandA (a b d : ℕ) : Prop :=
  ∀ q (G : Finset ℕ) w, 0 ∉ G → 0 < w → (∀ g, 0 < g → g < w → g ∈ G) → w ∉ G →
    caseA (2 + a + b) q G w →
    ∃ yp xp lp, Lay2 q G (2 + a + b + 1 + #G) (1 + d + 2 + #G) 0 2 (2 + a + b) (1 + d)
      (Shp.pp ⟨a, b, d, 0⟩) (Shp.lc ⟨a, b, d, 0⟩) (fun _ => 0) yp xp lp

/-- The table hypotheses for the shape `(a, b, d)`. -/
def Tabs (a b d : ℕ) : Prop :=
  (∀ p, (Shp.mk a b d 0).key p ≠ List.replicate (Shp.mk a b d 0).m 0 → ∀ G : Finset ℕ,
    (∀ g ∈ G, ¬ (Shp.mk a b d 0).Perm p g) →
    ∃ yp xp lp, Lay2 (p 0) G ((Shp.mk a b d 0).n + 1 + (Shp.mk a b d 0).K p)
      ((Shp.mk a b d 0).D + 2 + (Shp.mk a b d 0).K p) 0 2 (Shp.mk a b d 0).n (Shp.mk a b d 0).D
      (Shp.mk a b d 0).pp (Shp.mk a b d 0).lc (fun _ => 0) yp xp lp) ∧
  (∀ p (G : Finset ℕ), (∀ g ∈ G, ¬ (Shp.mk a b d 1).Perm p g) →
    ∃ yp xp lp, Lay2 (p 0) G ((Shp.mk a b d 1).n + 1 + (Shp.mk a b d 1).K p)
      ((Shp.mk a b d 1).D + 2 + (Shp.mk a b d 1).K p) 0 2 (Shp.mk a b d 1).n (Shp.mk a b d 1).D
      (Shp.mk a b d 1).pp (Shp.mk a b d 1).lc (fun _ => 0) yp xp lp)

theorem getD_rep (m i : ℕ) : (List.replicate m 0).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl

theorem key_ne (s : Shp) (hr : s.r = 0) (p : ℕ → ℕ) (h : 1 ≤ s.K p) :
    s.key p ≠ List.replicate s.m 0 := fun e => by
  have z : ∀ i < s.m, (if i = 0 then 0 else p i) = 0 := fun i hi => by
    have := s.key_get p hi
    rw [e, getD_rep] at this
    split_ifs with h0
    · rfl
    · unfold Shp.cap at this; rw [if_neg h0] at this; omega
  unfold Shp.K at h
  rw [lsum_zero z] at h
  omega

/-- **Case (b)**: `r = 0`, or `r = 1` with `M + 1` a guard. -/
theorem coreB {a b d : ℕ} (hT : Tabs a b d) (q : ℕ) (G : Finset ℕ) (h0 : 0 ∉ G) (hne : G.Nonempty)
    (w : ℕ) (hw0 : 0 < w) (hlow : ∀ g, 0 < g → g < w → g ∈ G) (hw : w ∉ G)
    (hb : ¬ caseA (2 + a + b) q G w) :
    ∃ yp xp lp, Lay2 q G (2 + a + b + 1 + #G) (1 + d + 2 + #G) 0 2 (2 + a + b) (1 + d)
      (Shp.pp ⟨a, b, d, 0⟩) (Shp.lc ⟨a, b, d, 0⟩) (fun _ => 0) yp xp lp := by
  classical
  set n := 2 + a + b with hn
  set M := q + n + #G with hM
  have hk1 : 1 ≤ #G := card_pos.2 hne
  have eLo : G.filter (· < w) = Ioo 0 w := by
    ext g; simp only [mem_filter, mem_Ioo]
    exact ⟨fun h => ⟨Nat.pos_of_ne_zero fun e => h0 (e ▸ h.1), h.2⟩, fun h => ⟨hlow g h.1 h.2, h.2⟩⟩
  have cLo : #(G.filter (· < w)) = w - 1 := by rw [eLo, Nat.card_Ioo]; omega
  set GI := G.filter fun g => ¬ g < w ∧ q + w < g ∧ g ≤ M with hGI
  set R := G.filter fun g => ¬ g < w ∧ ¬ (q + w < g ∧ g ≤ M) with hR
  have hrG : rG n q G w = #R := rfl
  have split : #G = (w - 1) + #GI + #R := by
    have e1 := card_filter_add_card_filter_not (s := G) (· < w)
    have e2 : #GI + #R = #(G.filter fun g => ¬ g < w) := by
      have := card_filter_add_card_filter_not (s := G.filter fun g => ¬ g < w)
        (fun g => q + w < g ∧ g ≤ M)
      simp only [filter_filter] at this
      exact this
    rw [cLo] at e1
    omega
  have hT' : #((Icc (q + w + 1) M).filter (· ∉ G)) = n - 1 + #R := by
    have e := card_filter_add_card_filter_not (s := Icc (q + w + 1) M) (· ∈ G)
    have : (Icc (q + w + 1) M).filter (· ∈ G) = GI := by
      ext g; simp only [hGI, mem_filter, mem_Icc]; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, by omega, by omega, h1.2⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by omega, h4⟩, h1⟩
    rw [this, Nat.card_Icc] at e
    omega
  unfold caseA at hb
  rw [hrG] at hb
  push Not at hb
  have hcase : #R = 0 ∨ (#R = 1 ∧ M + 1 ∈ G) := by
    rcases Nat.lt_or_ge #R 2 with h | h
    · rcases Nat.lt_or_ge #R 1 with h' | h'
      · left; omega
      · right; exact ⟨by omega, hb.2 (by omega)⟩
    · exact absurd hb.1 (by omega)
  rcases hcase with hr | ⟨hr, hM1⟩
  · have hR0 : R = ∅ := card_eq_zero.1 hr
    obtain ⟨p, hp0, hK, hG⟩ := form ⟨a, b, d, 0⟩ (by simp) q G w hw0 hlow h0 hw
      (fun g hg => by
        by_contra hc; push Not at hc
        have : g ∈ R := mem_filter.2 ⟨hg, by omega, by
          intro h; have := hc.2.1 h.1; simp only [Shp.n] at this; omega⟩
        rw [hR0] at this; simp at this)
      (by show #((Icc (q + w + 1) M).filter (· ∉ G)) = n - 1 + 0; rw [hT', hr])
    obtain ⟨yp, xp, lp, hl⟩ := hT.1 p (key_ne _ rfl p (by rw [hK]; exact hk1)) G hG
    rw [hp0, hK] at hl
    exact ⟨yp, xp, lp, hl⟩
  · have hMR : M + 1 ∈ R := mem_filter.2 ⟨hM1, by omega, by omega⟩
    obtain ⟨p, hp0, hK, hG⟩ := form ⟨a, b, d, 1⟩ (by simp) q G w hw0 hlow h0 hw
      (fun g hg => by
        by_cases hc : g < w ∨ (q + w < g ∧ g ≤ M)
        · rcases hc with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · push Not at hc
          have hgR : g ∈ R := mem_filter.2 ⟨hg, by omega, by
            intro h; have := hc.2 h.1; omega⟩
          have := card_le_one.1 (show #R ≤ 1 by omega) g hgR (M + 1) hMR
          exact Or.inr (Or.inr ⟨rfl, this⟩))
      (by show #((Icc (q + w + 1) M).filter (· ∉ G)) = n - 1 + 1; rw [hT', hr])
    obtain ⟨yp, xp, lp, hl⟩ := hT.2 p G hG
    rw [hp0, hK] at hl
    exact ⟨yp, xp, lp, hl⟩

/-- No guards: the extra first position (`q + 1` from the tables). -/
theorem coreE {a b d : ℕ} (hT : Tabs a b d) (q : ℕ) :
    ∃ yp xp lp, Lay2 q ∅ (2 + a + b + 1 + 0 + 1) (1 + d + 2 + 0) 0 2 (2 + a + b) (1 + d)
      (Shp.pp ⟨a, b, d, 0⟩) (Shp.lc ⟨a, b, d, 0⟩) (fun _ => 0) yp xp lp := by
  obtain ⟨p, hp0, hK, hG⟩ := form ⟨a, b, d, 0⟩ (by simp) (q + 1) ∅ 1 (by omega)
    (fun g h1 h2 => by omega) (by simp) (by simp) (by simp) (by simp [Shp.n]; omega)
  have hnz : (Shp.mk a b d 0).key p ≠ List.replicate (Shp.mk a b d 0).m 0 := fun e => by
    have := (Shp.mk a b d 0).key_get p (i := 0) (by simp [Shp.m])
    rw [e, getD_rep, hp0] at this
    rw [show (Shp.mk a b d 0).cap 0 = 2 from rfl] at this; omega
  obtain ⟨yp, xp, lp, hl⟩ := hT.1 p hnz ∅ hG
  rw [hp0, hK] at hl
  exact ⟨yp, xp, lp, hl.qdown⟩

/-- **Theorem 1 of `high.tex`**, any guards (initial guard run stripped). -/
theorem coreAll {a b d : ℕ} (hT : Tabs a b d) (hA : HandA a b d) (q : ℕ) (G : Finset ℕ) :
    ∃ yp xp lp, Lay2 q G (2 + a + b + 1 + #G + if G = ∅ then 1 else 0) (1 + d + 2 + #G) 0 2
      (2 + a + b) (1 + d) (Shp.pp ⟨a, b, d, 0⟩) (Shp.lc ⟨a, b, d, 0⟩) (fun _ => 0) yp xp lp := by
  classical
  have hex : ∃ n, n ∉ G := by
    refine ⟨G.sup id + 1, fun h => ?_⟩
    have := Finset.le_sup (f := id) h; simp only [id] at this; omega
  set a0 := Nat.find hex
  have ha : a0 ∉ G := Nat.find_spec hex
  have hlow : range a0 ⊆ G.filter (· < a0) := fun n hn => by
    simp only [mem_range] at hn
    exact mem_filter.2 ⟨by have := Nat.find_min hex hn; simpa using this, hn⟩
  have c1 := card_le_card hlow
  rw [card_range] at c1
  have c2 := card_downG G a0
  set G' := downG G a0
  have h0' : 0 ∉ G' := Spd.zero_downG G ha
  have key : ∃ X0 yp xp lp, Lay2 q G' X0 (1 + d + 2 + #G') 0 2 (2 + a + b) (1 + d)
      (Shp.pp ⟨a, b, d, 0⟩) (Shp.lc ⟨a, b, d, 0⟩) (fun _ => 0) yp xp lp ∧
      X0 ≤ 2 + a + b + 1 + #G' + (if G' = ∅ then 1 else 0) := by
    by_cases hE : G' = ∅
    · obtain ⟨yp, xp, lp, hl⟩ := coreE hT q
      rw [← hE] at hl
      refine ⟨_, yp, xp, lp, ?_, le_refl _⟩
      rw [if_pos hE, hE, card_empty]
      rw [hE] at hl
      exact hl
    · have hne : G'.Nonempty := nonempty_iff_ne_empty.2 hE
      have hex' : ∃ n, 0 < n ∧ n ∉ G' := by
        refine ⟨G'.sup id + 1, by omega, fun h => ?_⟩
        have := Finset.le_sup (f := id) h; simp only [id] at this; omega
      set w := Nat.find hex'
      have hw : 0 < w ∧ w ∉ G' := Nat.find_spec hex'
      have hlw : ∀ g, 0 < g → g < w → g ∈ G' := fun g h1 h2 => by
        have := Nat.find_min hex' h2
        by_contra h; exact this ⟨h1, h⟩
      by_cases hc : caseA (2 + a + b) q G' w
      · obtain ⟨yp, xp, lp, hl⟩ := hA q G' w h0' hw.1 hlw hw.2 hc
        exact ⟨_, yp, xp, lp, hl, by omega⟩
      · obtain ⟨yp, xp, lp, hl⟩ := coreB hT q G' h0' hne w hw.1 hlw hw.2 hc
        exact ⟨_, yp, xp, lp, hl, by omega⟩
  obtain ⟨X0, yp, xp, lp, hl, hX⟩ := key
  have hs := hl.shift (G := G) (t := 0) (a := a0) (dl := fun _ => 0) (fun j hj => absurd hj (by omega))
    (fun j hj => absurd hj (by omega)) (fun j hj => absurd hj (by omega))
    (fun i hi => not_mem_of_downG (hl.yp_G i hi)) (fun r hr => not_mem_of_downG (hl.row_G r hr))
    (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
  refine ⟨_, _, _, hs.mono ?_ (by omega)⟩
  by_cases hG : G = ∅
  · have : G' = ∅ := by simp only [G', hG]; simp [downG]
    rw [if_pos hG]; rw [if_pos this] at hX; omega
  · rw [if_neg hG]
    have : 1 ≤ #G := card_pos.2 (nonempty_iff_ne_empty.2 hG)
    split_ifs at hX with hE
    · rw [hE, card_empty] at hX; omega
    · omega

end HL

end SevenFifths
