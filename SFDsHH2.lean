import SFDsHH

/-!
# `HL.HandA` for the eight shapes (`high.tex` Theorem 1, case (a))

`handP0`: one parent without bare leaves at `0` as Lay2 parent `0` (S3, S5, S6, S9);
`handP1`: as Lay2 parent `1` (S7, S10); `handBB`: both parents with one bare leaf (S4, S8).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SevenFifths

namespace HH

/-- Targets, `r ≥ 1`, `w ≤ k`, and a guard counted by `r`. -/
theorem setup (n q : ℕ) {G : Finset ℕ} {w : ℕ} (h0 : 0 ∉ G) (hw0 : 0 < w)
    (hlow : ∀ g, 0 < g → g < w → g ∈ G) (hw : w ∉ G) (hc : HL.caseA n q G w) (hn : 2 ≤ n) :
    #((Icc (q + w + 1) (q + n + #G)).filter (· ∉ G)) = n - 1 + HL.rG n q G w ∧
    1 ≤ HL.rG n q G w ∧ (HL.rG n q G w = 1 → q + n + #G + 1 ∉ G) ∧ w ≤ #G ∧
    ∃ g0 ∈ G, w < g0 ∧ ¬ (q + w < g0 ∧ g0 ≤ q + n + #G) := by
  classical
  set M := q + n + #G with hM
  have eLo : G.filter (· < w) = Ioo 0 w := by
    ext g; simp only [mem_filter, mem_Ioo]
    exact ⟨fun h => ⟨Nat.pos_of_ne_zero fun e => h0 (e ▸ h.1), h.2⟩, fun h => ⟨hlow g h.1 h.2, h.2⟩⟩
  have cLo : #(G.filter (· < w)) = w - 1 := by rw [eLo, Nat.card_Ioo]; omega
  set GI := G.filter fun g => ¬ g < w ∧ q + w < g ∧ g ≤ M with hGI
  set R := G.filter fun g => ¬ g < w ∧ ¬ (q + w < g ∧ g ≤ M) with hR
  have hrG : HL.rG n q G w = #R := rfl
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
  have h1 : 1 ≤ #R := by
    unfold HL.caseA at hc; rw [hrG] at hc; omega
  obtain ⟨g0, hg0⟩ := card_pos.1 (show 0 < #R by omega)
  obtain ⟨hg0G, hg0w, hg0o⟩ := mem_filter.1 hg0
  have hwg : w < g0 := by
    rcases Nat.lt_or_ge w g0 with h | h
    · exact h
    · exact absurd (show g0 = w by omega) fun e => hw (e ▸ hg0G)
  refine ⟨by rw [hrG]; exact hT', by rw [hrG]; exact h1, fun h => ?_, gpos hlow hg0G hwg,
    g0, hg0G, hwg, hg0o⟩
  unfold HL.caseA at hc; rw [hrG] at hc h
  rcases hc with h' | h'
  · omega
  · exact h'.2

theorem ioc_full {G : Finset ℕ} {p : ℕ} (h : ∀ g ∈ G, p < g ∧ g ≤ p + #G) :
    ∀ x, p < x → x ≤ p + #G → x ∈ G := by
  have hs : G ⊆ Ioc p (p + #G) := fun g hg => mem_Ioc.2 (h g hg)
  have := eq_of_subset_of_card_le hs (by rw [Nat.card_Ioc]; omega)
  intro x h1 h2; rw [this]; exact mem_Ioc.2 ⟨h1, h2⟩

theorem pp_eq (a b d r : ℕ) : HL.Shp.pp ⟨a, b, d, 0⟩ r = if r ≤ a then 0 else 1 := rfl

theorem fmono_le {f : ℕ → ℕ} {m : ℕ} (h : ∀ i j, i < j → j < m → f i < f j) {i j : ℕ}
    (hij : i ≤ j) (hj : j < m) : f i ≤ f j := by
  rcases Nat.lt_or_ge i j with h' | h'
  · exact (h i j h' hj).le
  · rw [show i = j by omega]

theorem fmono_inj {f : ℕ → ℕ} {m : ℕ} (h : ∀ i j, i < j → j < m → f i < f j) {i j : ℕ}
    (hi : i < m) (hj : j < m) (e : f i = f j) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd e (h i j h' hj).ne
  · exact h'
  · exact absurd e (h j i h' hi).ne'

/-- S3, S5, S6, S9: Lay2 parent `0` (no bare leaf, one-leaf centre `p`) at `0`. -/
theorem handP0 (b d : ℕ) (hb : b = 1 ∨ b = 2) (hd : d = 1 ∨ d = 2) : HL.HandA 0 b d := by
  intro q G w h0 hw0 hlow hw hc
  classical
  obtain ⟨hS, hr1, hrM, hwk, g0, hg0, hwg0, hg0o⟩ := setup (2 + 0 + b) q h0 hw0 hlow hw hc (by omega)
  obtain ⟨M, hM⟩ : ∃ M, M = q + (2 + 0 + b) + #G := ⟨_, rfl⟩
  rw [← hM] at hS hrM hg0o
  obtain ⟨S, hSd⟩ : ∃ S, S = (Icc (q + w + 1) M).filter (· ∉ G) := ⟨_, rfl⟩
  rw [← hSd] at hS
  obtain ⟨rr, hr⟩ : ∃ rr, rr = HL.rG (2 + 0 + b) q G w := ⟨_, rfl⟩
  rw [← hr] at hS hr1 hrM
  have memS : ∀ x ∈ S, q + w + 1 ≤ x ∧ x ≤ M ∧ x ∉ G := fun x hx => by
    rw [hSd] at hx; simp only [mem_filter, mem_Icc] at hx; exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have hSne : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨top, htS, hle⟩ : ∃ top ∈ S, ∀ x ∈ S, x ≤ top :=
    ⟨S.max' hSne, max'_mem _ _, fun x hx => le_max' _ _ hx⟩
  obtain ⟨ht1, ht2, ht3⟩ := memS top htS
  obtain ⟨gp, hgp1, hgp2⟩ : ∃ gp, 1 ≤ gp ∧ gp ≤ rr ∧ (gp = 1 → rr = 1) ∧ gp ≤ 2 :=
    if h : 2 ≤ rr then ⟨2, by omega, h, by omega, le_rfl⟩ else ⟨1, le_rfl, hr1, fun _ => by omega,
      by omega⟩
  obtain ⟨hgp2, hgp3, hgp4⟩ := hgp2
  have cS' : 1 + b ≤ #(S.filter (· + gp ≤ top)) := by
    have hsub : S ⊆ S.filter (· + gp ≤ top) ∪ Ioc (top - gp) top := fun x hx => by
      by_cases h : x + gp ≤ top
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
      · exact mem_union_right _ (mem_Ioc.2 ⟨by omega, hle x hx⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Ioc] at this
    omega
  obtain ⟨f, fmono, fmem, -⟩ := sortedN (S.filter (· + gp ≤ top))
  have fS : ∀ i ≤ b, (q + w + 1 ≤ f i ∧ f i ≤ M ∧ f i ∉ G) ∧ f i + gp ≤ top := fun i hi => by
    have := mem_filter.1 (fmem i (by omega)); exact ⟨memS _ this.1, this.2⟩
  have fm : ∀ i j, i < j → j ≤ b → f i < f j := fun i j h1 h2 => fmono i j h1 (by omega)
  obtain ⟨yp, hy⟩ : ∃ yp : ℕ → ℕ, ∀ i, yp i = if i = 0 then 0 else w := ⟨_, fun _ => rfl⟩
  obtain ⟨xp, hx⟩ : ∃ xp : ℕ → ℕ, ∀ r, xp r = if r = 0 then top else f (r - 1) - w :=
    ⟨_, fun _ => rfl⟩
  have x0 : xp 0 = top := by rw [hx, if_pos rfl]
  have xr : ∀ r, r ≠ 0 → xp r = f (r - 1) - w := fun r h => by rw [hx, if_neg h]
  have sr : ∀ r < 2 + 0 + b, xp r + yp (HL.Shp.pp ⟨0, b, d, 0⟩ r) =
      if r = 0 then top else f (r - 1) := by
    intro r hr'
    rw [pp_eq]
    by_cases h : r = 0
    · rw [if_pos h, if_pos (by omega), h, x0, hy, if_pos rfl, Nat.add_zero]
    · rw [if_neg h, if_neg (by omega), xr r h, hy, if_neg one_ne_zero]
      have := (fS (r - 1) (by omega)).1.1; omega
  have hR : Rows q G w (2 + 0 + b) (q + (2 + 0 + b) + #G) (HL.Shp.pp ⟨0, b, d, 0⟩) yp xp := by
    refine ⟨Or.inl ⟨by rw [hy, if_pos rfl], by rw [hy, if_neg one_ne_zero]⟩,
      fun r _ => by rw [pp_eq]; split_ifs <;> omega, fun r hr' => ?_, fun r hr' r' hr'' e => ?_,
      fun r hr' r' hr'' e => ?_, fun r hr' => ?_, fun r hr' => ?_⟩
    · by_cases h : r = 0
      · rw [h, x0]; omega
      · rw [xr r h]; have := fS (r - 1) (by omega); omega
    · by_cases h : r = 0 <;> by_cases h' : r' = 0
      · omega
      · rw [h, x0, xr r' h'] at e; have := fS (r' - 1) (by omega); omega
      · rw [h', x0, xr r h] at e; have := fS (r - 1) (by omega); omega
      · rw [xr r h, xr r' h'] at e
        have := fS (r - 1) (by omega); have := fS (r' - 1) (by omega)
        have := fmono_inj (m := 1 + b) (fun i j h1 h2 => fm i j h1 (by omega)) (i := r - 1)
          (j := r' - 1) (by omega) (by omega) (by omega)
        omega
    · rw [sr r hr', sr r' hr''] at e
      by_cases h : r = 0 <;> by_cases h' : r' = 0
      · omega
      · rw [if_pos h, if_neg h'] at e; have := fS (r' - 1) (by omega); omega
      · rw [if_neg h, if_pos h'] at e; have := fS (r - 1) (by omega); omega
      · rw [if_neg h, if_neg h'] at e
        have := fmono_inj (m := 1 + b) (fun i j h1 h2 => fm i j h1 (by omega)) (i := r - 1)
          (j := r' - 1) (by omega) (by omega) e
        omega
    · rw [sr r hr']; split_ifs with h
      · exact ht3
      · exact (fS (r - 1) (by omega)).1.2.2
    · rw [sr r hr']; split_ifs with h
      · omega
      · have := fS (r - 1) (by omega); omega
  have fb := fS b le_rfl
  obtain ⟨lp, hl⟩ := leavesII (c := f b - w) (p := top) hR h0 hw hw0
    hlow hwk hd (by rw [xr _ (by omega), show 1 + 0 + b - 1 = b by omega]) x0 ht3
    (fun r hr' => by
      rw [sr r hr']; split_ifs with h
      · exact le_rfl
      · have := fS (r - 1) (by omega); omega)
    ((card_le_card (show ((range (2 + 0 + b)).filter fun r =>
        f b - w + w < xp r + yp (HL.Shp.pp ⟨0, b, d, 0⟩ r)) ⊆ {0} from fun r hr' => by
      obtain ⟨hr', h⟩ := mem_filter.1 hr'
      rw [mem_range] at hr'; rw [sr r hr'] at h
      rw [mem_singleton]
      by_contra h0'
      rw [if_neg h0'] at h
      have := fmono_le (m := 1 + b) (fun i j h1 h2 => fm i j h1 (by omega)) (i := r - 1) (j := b)
        (by omega) (by omega)
      omega)).trans (by simp))
    (by omega)
    (fun hd2 hp hw1 hall => by
      have hgp : gp = 1 := by omega
      have hr1' := hgp3 hgp
      have hM1 := hrM hr1'
      have := hall g0 hg0
      have hg0M : M < g0 := by
        by_contra hn; exact hg0o ⟨by omega, by omega⟩
      exact hM1 (ioc_full hall (M + 1) (by omega) (by omega)))
  exact ⟨yp, xp, lp, hl⟩

/-- S7, S10: Lay2 parent `1` (no bare leaf, centre `p`) at `0`, Lay2 parent `0` at `w`. -/
theorem handP1 (a d : ℕ) (ha : a = 1 ∨ a = 2) (hd : d = 1 ∨ d = 2) : HL.HandA a 0 d := by
  intro q G w h0 hw0 hlow hw hc
  classical
  obtain ⟨hS, hr1, hrM, hwk, g0, hg0, hwg0, hg0o⟩ := setup (2 + a + 0) q h0 hw0 hlow hw hc (by omega)
  obtain ⟨M, hM⟩ : ∃ M, M = q + (2 + a + 0) + #G := ⟨_, rfl⟩
  rw [← hM] at hS hrM hg0o
  obtain ⟨S, hSd⟩ : ∃ S, S = (Icc (q + w + 1) M).filter (· ∉ G) := ⟨_, rfl⟩
  rw [← hSd] at hS
  have memS : ∀ x ∈ S, q + w + 1 ≤ x ∧ x ≤ M ∧ x ∉ G := fun x hx => by
    rw [hSd] at hx; simp only [mem_filter, mem_Icc] at hx; exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have hSne : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨top, htS, hle⟩ : ∃ top ∈ S, ∀ x ∈ S, x ≤ top :=
    ⟨S.max' hSne, max'_mem _ _, fun x hx => le_max' _ _ hx⟩
  obtain ⟨ht1, ht2, ht3⟩ := memS top htS
  have cS' : 1 + a ≤ #(S.filter (· + 1 ≤ top)) := by
    have hsub : S ⊆ S.filter (· + 1 ≤ top) ∪ {top} := fun x hx => by
      by_cases h : x + 1 ≤ top
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
      · exact mem_union_right _ (mem_singleton.2 (by have := hle x hx; omega))
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_singleton] at this
    omega
  obtain ⟨f, fmono, fmem, -⟩ := sortedN (S.filter (· + 1 ≤ top))
  have fS : ∀ i ≤ a, (q + w + 1 ≤ f i ∧ f i ≤ M ∧ f i ∉ G) ∧ f i + 1 ≤ top := fun i hi => by
    have := mem_filter.1 (fmem i (by omega)); exact ⟨memS _ this.1, this.2⟩
  have fm : ∀ i j, i < j → j ≤ a → f i < f j := fun i j h1 h2 => fmono i j h1 (by omega)
  obtain ⟨yp, hy⟩ : ∃ yp : ℕ → ℕ, ∀ i, yp i = if i = 0 then w else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨xp, hx⟩ : ∃ xp : ℕ → ℕ, ∀ r, xp r = if r ≤ a then f r - w else top :=
    ⟨_, fun _ => rfl⟩
  have xt : xp (1 + a + 0) = top := by rw [hx, if_neg (by omega)]
  have xr : ∀ r, r ≤ a → xp r = f r - w := fun r h => by rw [hx, if_pos h]
  have sr : ∀ r < 2 + a + 0, xp r + yp (HL.Shp.pp ⟨a, 0, d, 0⟩ r) =
      if r ≤ a then f r else top := by
    intro r hr'
    rw [pp_eq]
    by_cases h : r ≤ a
    · rw [if_pos h, if_pos h, xr r h, hy, if_pos rfl]
      have := (fS r h).1.1; omega
    · rw [if_neg h, if_neg h, show r = 1 + a + 0 by omega, xt, hy, if_neg one_ne_zero,
        Nat.add_zero]
  have hR : Rows q G w (2 + a + 0) (q + (2 + a + 0) + #G) (HL.Shp.pp ⟨a, 0, d, 0⟩) yp xp := by
    refine ⟨Or.inr ⟨by rw [hy, if_pos rfl], by rw [hy, if_neg one_ne_zero]⟩,
      fun r _ => by rw [pp_eq]; split_ifs <;> omega, fun r hr' => ?_, fun r hr' r' hr'' e => ?_,
      fun r hr' r' hr'' e => ?_, fun r hr' => ?_, fun r hr' => ?_⟩
    · by_cases h : r ≤ a
      · rw [xr r h]; have := fS r h; omega
      · rw [show r = 1 + a + 0 by omega, xt]; omega
    · by_cases h : r ≤ a <;> by_cases h' : r' ≤ a
      · rw [xr r h, xr r' h'] at e
        have := fS r h; have := fS r' h'
        exact fmono_inj (m := 1 + a) (fun i j h1 h2 => fm i j h1 (by omega)) (by omega)
          (by omega) (by omega)
      · rw [xr r h, show r' = 1 + a + 0 by omega, xt] at e; have := fS r h; omega
      · rw [xr r' h', show r = 1 + a + 0 by omega, xt] at e; have := fS r' h'; omega
      · omega
    · rw [sr r hr', sr r' hr''] at e
      by_cases h : r ≤ a <;> by_cases h' : r' ≤ a
      · rw [if_pos h, if_pos h'] at e
        exact fmono_inj (m := 1 + a) (fun i j h1 h2 => fm i j h1 (by omega)) (by omega)
          (by omega) e
      · rw [if_pos h, if_neg h'] at e; have := fS r h; omega
      · rw [if_neg h, if_pos h'] at e; have := fS r' h'; omega
      · omega
    · rw [sr r hr']; split_ifs with h
      · exact (fS r h).1.2.2
      · exact ht3
    · rw [sr r hr']; split_ifs with h
      · have := fS r h; omega
      · omega
  have fa := fS a le_rfl
  obtain ⟨lp, hl⟩ := leavesI (j := 1) (c := f a - w) (p := top) hR h0 hw hw0 hlow hwk hd
    (xr a le_rfl) xt
    (fun r hr' => by
      rw [sr r hr']; split_ifs with h
      · have := fS r h; omega
      · exact le_rfl)
    ((card_le_card (show ((range (2 + a + 0)).filter fun r =>
        f a - w + w < xp r + yp (HL.Shp.pp ⟨a, 0, d, 0⟩ r)) ⊆ {1 + a + 0} from fun r hr' => by
      obtain ⟨hr', h⟩ := mem_filter.1 hr'
      rw [mem_range] at hr'; rw [sr r hr'] at h
      rw [mem_singleton]
      by_contra hne
      rw [if_pos (by omega)] at h
      have := fmono_le (m := 1 + a) (fun i j h1 h2 => fm i j h1 (by omega)) (i := r) (j := a)
        (by omega) (by omega)
      omega)).trans (by simp))
    (Or.inl ⟨rfl, by omega⟩) (fun h => absurd h (by norm_num))
  exact ⟨yp, xp, lp, hl⟩

theorem rowsBB {q M : ℕ} {G : Finset ℕ} {w d t0 t1 t2 t3 : ℕ} (hw0 : 0 < w)
    (m0 : q + w + 1 ≤ t0 ∧ t0 ≤ M ∧ t0 ∉ G) (m1 : q + w + 1 ≤ t1 ∧ t1 ≤ M ∧ t1 ∉ G)
    (m2 : q + w + 1 ≤ t2 ∧ t2 ≤ M ∧ t2 ∉ G) (m3 : q + w + 1 ≤ t3 ∧ t3 ≤ M ∧ t3 ∉ G)
    (h01 : t0 < t1) (h13 : t1 < t3) (h23 : t2 < t3) (h02 : t0 ≠ t2) (h12 : t1 ≠ t2)
    (n20 : t2 + w ≠ t0) (n21 : t2 + w ≠ t1) :
    ∃ yp xp, Rows q G w (2 + 1 + 1) M (HL.Shp.pp ⟨1, 1, d, 0⟩) yp xp ∧ xp 1 = t1 - w ∧
      xp (1 + 1 + 1) = t3 ∧ (∀ r < 2 + 1 + 1, xp r + yp (HL.Shp.pp ⟨1, 1, d, 0⟩ r) ≤ t3) ∧
      #((range (2 + 1 + 1)).filter fun r => t1 - w + w < xp r + yp (HL.Shp.pp ⟨1, 1, d, 0⟩ r)) ≤
        (if t2 < t1 then 1 else 2) := by
  obtain ⟨yp, y0, y1⟩ : ∃ yp : ℕ → ℕ, yp 0 = w ∧ yp 1 = 0 :=
    ⟨fun i => if i = 0 then w else 0, rfl, rfl⟩
  obtain ⟨xp, x0, x1, x2, x3⟩ : ∃ xp : ℕ → ℕ, xp 0 = t0 - w ∧ xp 1 = t1 - w ∧ xp 2 = t2 ∧
      xp 3 = t3 :=
    ⟨fun r => if r = 0 then t0 - w else if r = 1 then t1 - w else if r = 2 then t2 else t3,
      rfl, rfl, rfl, rfl⟩
  have p0 : HL.Shp.pp ⟨1, 1, d, 0⟩ 0 = 0 := rfl
  have p1 : HL.Shp.pp ⟨1, 1, d, 0⟩ 1 = 0 := rfl
  have p2 : HL.Shp.pp ⟨1, 1, d, 0⟩ 2 = 1 := rfl
  have p3 : HL.Shp.pp ⟨1, 1, d, 0⟩ 3 = 1 := rfl
  obtain ⟨a0, a1, a2⟩ := m0
  obtain ⟨b0, b1, b2⟩ := m1
  obtain ⟨c0, c1, c2⟩ := m2
  obtain ⟨e0, e1, e2⟩ := m3
  refine ⟨yp, xp, ⟨Or.inr ⟨y0, y1⟩, fun r hr => ?_, fun r hr => ?_, fun r hr r' hr' e => ?_,
    fun r hr r' hr' e => ?_, fun r hr => ?_, fun r hr => ?_⟩, x1, x3, fun r hr => ?_, ?_⟩
  · interval_cases r <;> simp only [p0, p1, p2, p3] <;> omega
  · interval_cases r <;> simp only [x0, x1, x2, x3] <;> omega
  · interval_cases r <;> interval_cases r' <;> simp only [x0, x1, x2, x3] at e <;> omega
  · interval_cases r <;> interval_cases r' <;> simp only [x0, x1, x2, x3, p0, p1, p2, p3, y0, y1] at e <;>
      omega
  · interval_cases r <;> simp only [x0, x1, x2, x3, p0, p1, p2, p3, y0, y1] <;>
      first | (rw [Nat.sub_add_cancel (by omega)]; assumption) | (rw [Nat.add_zero]; assumption)
  · interval_cases r <;> simp only [x0, x1, x2, x3, p0, p1, p2, p3, y0, y1] <;> omega
  · interval_cases r <;> simp only [x0, x1, x2, x3, p0, p1, p2, p3, y0, y1] <;> omega
  · split_ifs with h
    · refine (card_le_card (show _ ⊆ ({3} : Finset ℕ) from fun r hr => ?_)).trans (by simp)
      obtain ⟨hr, h'⟩ := mem_filter.1 hr
      rw [mem_range] at hr; rw [mem_singleton]
      interval_cases r <;> simp only [x0, x1, x2, x3, p0, p1, p2, p3, y0, y1] at h' <;> omega
    · refine (card_le_card (show _ ⊆ ({2, 3} : Finset ℕ) from fun r hr => ?_)).trans card_le_two
      obtain ⟨hr, h'⟩ := mem_filter.1 hr
      rw [mem_range] at hr; simp only [mem_insert, mem_singleton]
      interval_cases r <;> simp only [x0, x1, x2, x3, p0, p1, p2, p3, y0, y1] at h' <;> omega

/-- S4, S8: both parents with one bare leaf; one-leaf centre under `w`. -/
theorem handBB (d : ℕ) (hd : d = 1 ∨ d = 2) : HL.HandA 1 1 d := by
  intro q G w h0 hw0 hlow hw hc
  classical
  obtain ⟨hS, hr1, hrM, hwk, g0, hg0, hwg0, hg0o⟩ := setup (2 + 1 + 1) q h0 hw0 hlow hw hc (by omega)
  obtain ⟨M, hM⟩ : ∃ M, M = q + (2 + 1 + 1) + #G := ⟨_, rfl⟩
  rw [← hM] at hS hrM hg0o
  obtain ⟨S, hSd⟩ : ∃ S, S = (Icc (q + w + 1) M).filter (· ∉ G) := ⟨_, rfl⟩
  rw [← hSd] at hS
  obtain ⟨rr, hr⟩ : ∃ rr, rr = HL.rG (2 + 1 + 1) q G w := ⟨_, rfl⟩
  rw [← hr] at hS hr1 hrM
  have memS : ∀ x ∈ S, q + w + 1 ≤ x ∧ x ≤ M ∧ x ∉ G := fun x hx => by
    rw [hSd] at hx; simp only [mem_filter, mem_Icc] at hx; exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have inS : ∀ x, q + w + 1 ≤ x → x ≤ M → x ∉ G → x ∈ S := fun x h1 h2 h3 => by
    rw [hSd]; exact mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h3⟩
  obtain ⟨f, fmono, fmem, fsurj⟩ := sortedN S
  have fS : ∀ i < #S, q + w + 1 ≤ f i ∧ f i ≤ M ∧ f i ∉ G := fun i hi => memS _ (fmem i hi)
  have f01 := fmono 0 1 (by omega) (by omega)
  have f12 := fmono 1 2 (by omega) (by omega)
  have f23 := fmono 2 3 (by omega) (by omega)
  have m0 := fS 0 (by omega); have m1 := fS 1 (by omega); have m2 := fS 2 (by omega)
  have m3 := fS 3 (by omega)
  have fin : ∀ {t1 t3 j : ℕ}, (∃ yp xp, Rows q G w (2 + 1 + 1) M (HL.Shp.pp ⟨1, 1, d, 0⟩) yp xp ∧
      xp 1 = t1 - w ∧ xp (1 + 1 + 1) = t3 ∧
      (∀ r < 2 + 1 + 1, xp r + yp (HL.Shp.pp ⟨1, 1, d, 0⟩ r) ≤ t3) ∧
      #((range (2 + 1 + 1)).filter fun r => t1 - w + w < xp r + yp (HL.Shp.pp ⟨1, 1, d, 0⟩ r)) ≤
        j) → ((j = 1 ∧ t1 - w + 2 ≤ t3) ∨ (j = 2 ∧ t1 - w + 3 ≤ t3)) →
      (j = 2 → d = 1 → (∀ g ∈ G, w < g → t1 - w + w < g ∧ g < t1 - w + (1 + d + 2 + #G)) →
        False) →
      ∃ yp xp lp, Lay2 q G (2 + 1 + 1 + 1 + #G) (1 + d + 2 + #G) 0 2 (2 + 1 + 1) (1 + d)
        (HL.Shp.pp ⟨1, 1, d, 0⟩) (HL.Shp.lc ⟨1, 1, d, 0⟩) (fun _ => 0) yp xp lp := by
    rintro t1 t3 j ⟨yp, xp, hR, hx1, hx3, hUp, hj⟩ hcfg hbad
    rw [hM] at hR
    obtain ⟨lp, hl⟩ := leavesI hR h0 hw hw0 hlow hwk hd hx1 hx3 hUp hj hcfg hbad
    exact ⟨yp, xp, lp, hl⟩
  rcases Nat.lt_or_ge 1 rr with hr2 | hr2
  · have m4 := fS 4 (by omega)
    have f34 := fmono 3 4 (by omega) (by omega)
    by_cases h13 : f 1 + w ≠ f 3
    · obtain ⟨yp, xp, hR, h1, h3, hU, hj⟩ := rowsBB (d := d) (t0 := f 0) (t1 := f 3) (t2 := f 1)
        (t3 := f 4) hw0 m0 m3 m1 m4 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) h13
      rw [if_pos (by omega)] at hj
      exact fin ⟨yp, xp, hR, h1, h3, hU, hj⟩ (Or.inl ⟨rfl, by omega⟩) (fun h => by omega)
    · obtain ⟨yp, xp, hR, h1, h3, hU, hj⟩ := rowsBB (d := d) (t0 := f 0) (t1 := f 3) (t2 := f 2)
        (t3 := f 4) hw0 m0 m3 m2 m4 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      rw [if_pos (by omega)] at hj
      exact fin ⟨yp, xp, hR, h1, h3, hU, hj⟩ (Or.inl ⟨rfl, by omega⟩) (fun h => by omega)
  have hr1' : rr = 1 := by omega
  have hM1 := hrM hr1'
  by_cases hA : f 1 + w ≠ f 2
  · obtain ⟨yp, xp, hR, h1, h3, hU, hj⟩ := rowsBB (d := d) (t0 := f 0) (t1 := f 2) (t2 := f 1)
      (t3 := f 3) hw0 m0 m2 m1 m3 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hA
    rw [if_pos (by omega)] at hj
    exact fin ⟨yp, xp, hR, h1, h3, hU, hj⟩ (Or.inl ⟨rfl, by omega⟩) (fun h => by omega)
  by_cases hB : f 0 + w ≠ f 1
  · obtain ⟨yp, xp, hR, h1, h3, hU, hj⟩ := rowsBB (d := d) (t0 := f 1) (t1 := f 2) (t2 := f 0)
      (t3 := f 3) hw0 m1 m2 m0 m3 (by omega) (by omega) (by omega) (by omega) (by omega)
      hB (by omega)
    rw [if_pos (by omega)] at hj
    exact fin ⟨yp, xp, hR, h1, h3, hU, hj⟩ (Or.inl ⟨rfl, by omega⟩) (fun h => by omega)
  obtain ⟨yp, xp, hR, h1, h3, hU, hj⟩ := rowsBB (d := d) (t0 := f 0) (t1 := f 1) (t2 := f 2)
    (t3 := f 3) hw0 m0 m1 m2 m3 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  rw [if_neg (by omega)] at hj
  refine fin ⟨yp, xp, hR, h1, h3, hU, hj⟩ (Or.inr ⟨rfl, by omega⟩) fun _ hd1 hall => ?_
  have hx : q + w + 1 ∉ G := fun h => by have := hall _ h (by omega); omega
  obtain ⟨i, hi, ei⟩ := fsurj _ (inS _ le_rfl (by omega) hx)
  have hf0 : f 0 = q + w + 1 := by
    have := fmono_le fmono (Nat.zero_le i) hi; omega
  have hy : q + w + 2 ∉ G := fun h => by have := hall _ h (by omega); omega
  obtain ⟨i', hi', ei'⟩ := fsurj _ (inS _ (by omega) (by omega) hy)
  have hi1 : 1 ≤ i' := by
    by_contra h; rw [show i' = 0 by omega] at ei'; omega
  have hf1 : f 1 = q + w + 2 := by
    have := fmono_le fmono hi1 hi'; omega
  have hw1 : w = 1 := by omega
  have := hall g0 hg0 hwg0
  have hgM : M < g0 := by
    by_contra hn; exact hg0o ⟨by omega, by omega⟩
  exact hM1 (by rw [show M + 1 = g0 by omega]; exact hg0)

end HH

end SevenFifths
