import SFDsHB
import SFDsHP

/-!
# The hand part of `high.tex` Theorem 1: rows and the last leaves

`Rows`: two parents at `0` and `w`, every row sum a target in `(q + w, M]`. `leavesI`: one leaf at
the centre `c` (row `a`, under `w`) and `d` leaves at `p` (row `n - 1`, under `0`); `leavesII`:
one leaf at `p` (row `a`) and `d` leaves at `c` (row `n - 1`). Both follow "Placing the last
leaves", with the exceptional cases left to the caller (`hbad`).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace HH

theorem sortedN (S : Finset ℕ) : ∃ f : ℕ → ℕ, (∀ i j, i < j → j < #S → f i < f j) ∧
    (∀ i < #S, f i ∈ S) ∧ (∀ x ∈ S, ∃ i < #S, f i = x) := by
  refine ⟨fun i => if h : i < #S then S.orderEmbOfFin rfl ⟨i, h⟩ else 0, fun i j hij hj => ?_,
    fun i hi => ?_, fun x hx => ?_⟩
  · simp only [dif_pos (hij.trans hj), dif_pos hj]
    exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hij)
  · simp only [dif_pos hi]; exact S.orderEmbOfFin_mem rfl _
  · have : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨⟨i, hi⟩, e⟩ := this
    exact ⟨i, hi, by simp only [dif_pos hi]; exact e⟩

theorem cnt (G U : Finset ℕ) (x lo hi : ℕ) :
    hi - lo ≤ #((Ico lo hi).filter fun y => x + y ∉ G ∧ x + y ∉ U) +
      #(G.filter fun g => x + lo ≤ g ∧ g < x + hi) +
      #(U.filter fun u => x + lo ≤ u ∧ u < x + hi) := by
  classical
  have hsub : Ico lo hi ⊆ ((Ico lo hi).filter fun y => x + y ∉ G ∧ x + y ∉ U) ∪
      (Ico lo hi).filter (fun y => x + y ∈ G) ∪ (Ico lo hi).filter (fun y => x + y ∈ U) :=
    fun y hy => by simp only [mem_union, mem_filter]; tauto
  have h1 : #((Ico lo hi).filter (fun y => x + y ∈ G)) ≤
      #(G.filter fun g => x + lo ≤ g ∧ g < x + hi) :=
    card_le_card_of_injOn (x + ·) (fun y hy => by
      simp only [mem_coe, mem_filter, mem_Ico] at hy ⊢; exact ⟨hy.2, by omega, by omega⟩)
      (fun a _ b _ h => by simpa using h)
  have h2 : #((Ico lo hi).filter (fun y => x + y ∈ U)) ≤
      #(U.filter fun u => x + lo ≤ u ∧ u < x + hi) :=
    card_le_card_of_injOn (x + ·) (fun y hy => by
      simp only [mem_coe, mem_filter, mem_Ico] at hy ⊢; exact ⟨hy.2, by omega, by omega⟩)
      (fun a _ b _ h => by simpa using h)
  have := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [Nat.card_Ico] at this
  omega

/-- Two disjoint windows above `w` and the initial guards `[1, w)`. -/
theorem gab2 {G : Finset ℕ} {w : ℕ} (hlow : ∀ g, 0 < g → g < w → g ∈ G) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ g, P g → Q g → False) (hP : ∀ g, P g → w < g)
    (hQ : ∀ g, Q g → w < g) : #(G.filter P) + #(G.filter Q) + (w - 1) ≤ #G := by
  have d1 : Disjoint (G.filter P) (G.filter Q) :=
    disjoint_left.2 fun g h1 h2 => hPQ g (mem_filter.1 h1).2 (mem_filter.1 h2).2
  have d2 : Disjoint (G.filter P ∪ G.filter Q) (Ico 1 w) := disjoint_left.2 fun g h1 h2 => by
    simp only [mem_union, mem_filter, mem_Ico] at h1 h2
    rcases h1 with h | h
    · have := hP g h.2; omega
    · have := hQ g h.2; omega
  have hs : G.filter P ∪ G.filter Q ∪ Ico 1 w ⊆ G := fun g hg => by
    simp only [mem_union, mem_filter, mem_Ico] at hg
    rcases hg with (h | h) | h
    · exact h.1
    · exact h.1
    · exact hlow g (by omega) h.2
  have := card_le_card hs
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, Nat.card_Ico] at this
  exact this

theorem gab {G : Finset ℕ} {w : ℕ} (hlow : ∀ g, 0 < g → g < w → g ∈ G) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ g, P g → w < g) : #(G.filter P) + (w - 1) ≤ #G := by
  have := gab2 hlow P (fun _ => False) (fun _ _ h => h) hP (fun _ h => h.elim)
  rw [show G.filter (fun _ => False) = ∅ from filter_eq_empty_iff.2 fun _ _ h => h,
    card_empty] at this
  omega

/-- A window holding as many guards as there are above `w` holds all of them. -/
theorem gall {G : Finset ℕ} {w : ℕ} (hlow : ∀ g, 0 < g → g < w → g ∈ G) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ g, P g → w < g) (h : #G ≤ #(G.filter P) + (w - 1)) :
    ∀ g ∈ G, w < g → P g := by
  intro g hg hwg
  by_contra hn
  have := gab2 hlow P (· = g) (fun x h1 h2 => hn (h2 ▸ h1)) hP (fun x h => h ▸ hwg)
  rw [filter_eq', if_pos hg, card_singleton] at this
  omega

theorem gpos {G : Finset ℕ} {w g : ℕ} (hlow : ∀ g, 0 < g → g < w → g ∈ G) (hg : g ∈ G)
    (hwg : w < g) : w ≤ #G := by
  have := gab2 hlow (· = g) (fun _ => False) (fun _ _ h => h) (fun x h => h ▸ hwg)
    (fun _ h => h.elim)
  rw [filter_eq', if_pos hg, card_singleton,
    show G.filter (fun _ => False) = ∅ from filter_eq_empty_iff.2 fun _ _ h => h,
    card_empty] at this
  omega

/-- Row data: parents at `0` and `w`, every row sum a target in `(q + w, M]`. -/
structure Rows (q : ℕ) (G : Finset ℕ) (w N M : ℕ) (pp yp xp : ℕ → ℕ) : Prop where
  yp01 : (yp 0 = 0 ∧ yp 1 = w) ∨ (yp 0 = w ∧ yp 1 = 0)
  pp_lt : ∀ r < N, pp r < 2
  rng : ∀ r < N, q + 1 ≤ xp r ∧ xp r ≤ M
  inj : ∀ r < N, ∀ r' < N, xp r = xp r' → r = r'
  sinj : ∀ r < N, ∀ r' < N, xp r + yp (pp r) = xp r' + yp (pp r') → r = r'
  sG : ∀ r < N, xp r + yp (pp r) ∉ G
  slo : ∀ r < N, q + w < xp r + yp (pp r)

theorem assemble {q : ℕ} {G : Finset ℕ} {w N M X Y D : ℕ} {pp lc yp xp lp : ℕ → ℕ}
    (hR : Rows q G w N M pp yp xp) (h0 : 0 ∉ G) (hwG : w ∉ G) (hw0 : 0 < w) (hX : M < q + X)
    (hY : w < Y) (hlc : ∀ l < D, lc l < N) (hlp : ∀ l < D, w < lp l ∧ lp l < Y)
    (hli : ∀ l < D, ∀ l' < D, lp l = lp l' → l = l')
    (hfi : ∀ l < D, ∀ l' < D, lp l + xp (lc l) = lp l' + xp (lc l') → l = l')
    (hfG : ∀ l < D, lp l + xp (lc l) ∉ G)
    (hfU : ∀ l < D, ∀ r < N, lp l + xp (lc l) ≠ xp r + yp (pp r)) :
    Lay2 q G X Y 0 2 N D pp lc (fun _ => 0) yp xp lp := by
  have hy : ∀ i < 2, yp i = 0 ∨ yp i = w := fun i hi => by
    interval_cases i <;> rcases hR.yp01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  exact {
    pp_lt := hR.pp_lt
    lc_lt := hlc
    dl_lt := fun j hj => absurd hj (Nat.not_lt_zero _)
    dl_inj := fun j hj => absurd hj (Nat.not_lt_zero _)
    dl_G := fun j hj => absurd hj (Nat.not_lt_zero _)
    dl_yp := fun j hj => absurd hj (Nat.not_lt_zero _)
    dl_lp := fun j hj => absurd hj (Nat.not_lt_zero _)
    yp_lt := fun i hi => by rcases hy i hi with h | h <;> omega
    yp_inj := fun i hi i' hi' e => by
      interval_cases i <;> interval_cases i' <;> rcases hR.yp01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    yp_G := fun i hi => by rcases hy i hi with h | h <;> rw [h] <;> assumption
    yp_lp := fun i hi l hl => by have := hlp l hl; rcases hy i hi with h | h <;> omega
    yp_row := fun i hi r hr => by have := hR.slo r hr; rcases hy i hi with h | h <;> omega
    yp_lf := fun i hi l hl => by have := hlp l hl; rcases hy i hi with h | h <;> omega
    xp_rng := fun r hr => by have := hR.rng r hr; omega
    xp_inj := hR.inj
    row_inj := hR.sinj
    row_G := hR.sG
    row_lf := fun r hr l hl e => hfU l hl r hr e.symm
    lp_lt := fun l hl => (hlp l hl).2
    lp_inj := hli
    lf_inj := hfi
    lf_G := hfG }

theorem lc0 (a b d : ℕ) : HL.Shp.lc ⟨a, b, d, 0⟩ 0 = a := rfl
theorem lc1 (a b d : ℕ) {l : ℕ} (hl : l ≠ 0) : HL.Shp.lc ⟨a, b, d, 0⟩ l = 1 + a + b := by
  simp only [HL.Shp.lc, HL.Shp.n, if_neg hl]; omega

/-- The leaf windows: counts of `A`, `B` and the top part of `B`. -/
theorem counts {G U : Finset ℕ} {w c p H j T : ℕ} (hlow : ∀ g, 0 < g → g < w → g ∈ G)
    (hcp : c ≤ p) (hUp : ∀ u ∈ U, u ≤ p) (hUj : #(U.filter fun u => c + w < u) ≤ j)
    (hT1 : w + 1 ≤ T) (hT2 : c + H ≤ p + T) :
    ∃ gc gt gp, H - (w + 1) ≤ #((Ico (w + 1) H).filter fun y => c + y ∉ G ∧ c + y ∉ U) + gc + j ∧
      H - (w + 1) ≤ #((Ico (w + 1) H).filter fun y => p + y ∉ G ∧ p + y ∉ U) + gp ∧
      H - T ≤ #(((Ico (w + 1) H).filter fun y => p + y ∉ G ∧ p + y ∉ U).filter (T ≤ ·)) + gt ∧
      gc + gt + (w - 1) ≤ #G ∧ gp + (w - 1) ≤ #G ∧
      gc = #(G.filter fun g => c + (w + 1) ≤ g ∧ g < c + H) := by
  classical
  have cA := cnt G U c (w + 1) H
  have cB := cnt G U p (w + 1) H
  have cT := cnt G U p T H
  have uA : #(U.filter fun u => c + (w + 1) ≤ u ∧ u < c + H) ≤ j :=
    (card_le_card fun u hu => by
      simp only [mem_filter] at hu ⊢; exact ⟨hu.1, by omega⟩).trans hUj
  have u0 : ∀ lo, w + 1 ≤ lo → #(U.filter fun u => p + lo ≤ u ∧ u < p + H) = 0 := fun lo hlo =>
    card_eq_zero.2 (filter_eq_empty_iff.2 fun u hu h => by have := hUp u hu; omega)
  have eT : (Ico T H).filter (fun y => p + y ∉ G ∧ p + y ∉ U) =
      ((Ico (w + 1) H).filter fun y => p + y ∉ G ∧ p + y ∉ U).filter (T ≤ ·) := by
    ext y; simp only [mem_filter, mem_Ico]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨by omega, h2⟩, h3⟩, h1⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h4, h2⟩, h3⟩
  rw [u0 _ le_rfl] at cB
  rw [u0 _ hT1, eT] at cT
  have g2 := gab2 hlow (fun g => c + (w + 1) ≤ g ∧ g < c + H) (fun g => p + T ≤ g ∧ g < p + H)
    (fun g h1 h2 => by omega) (fun g h => by omega) (fun g h => by omega)
  have g1 := gab hlow (fun g => p + (w + 1) ≤ g ∧ g < p + H) (fun g h => by omega)
  exact ⟨_, _, _, by omega, cB, cT, g2, g1, rfl⟩

/-- Common data of the leaf phase: used sums `U`, windows `A`, `B`, top start `T`. -/
theorem prep {q : ℕ} {G : Finset ℕ} {w a b d j c p : ℕ} {yp xp : ℕ → ℕ}
    (hlow : ∀ g, 0 < g → g < w → g ∈ G) (hcp : c + 1 ≤ p)
    (hUp : ∀ r < 2 + a + b, xp r + yp (HL.Shp.pp ⟨a, b, d, 0⟩ r) ≤ p)
    (hj : #((range (2 + a + b)).filter fun r => c + w < xp r + yp (HL.Shp.pp ⟨a, b, d, 0⟩ r)) ≤ j) :
    ∃ (U A B : Finset ℕ) (T gc gt gp : ℕ),
      (∀ r < 2 + a + b, xp r + yp (HL.Shp.pp ⟨a, b, d, 0⟩ r) ∈ U) ∧ (∀ u ∈ U, u ≤ p) ∧
      #(U.filter fun u => c + w < u) ≤ j ∧
      A = (Ico (w + 1) (1 + d + 2 + #G)).filter (fun y => c + y ∉ G ∧ c + y ∉ U) ∧
      B = (Ico (w + 1) (1 + d + 2 + #G)).filter (fun y => p + y ∉ G ∧ p + y ∉ U) ∧
      w + 1 ≤ T ∧ 1 + d + 2 + #G ≤ T + (p - c) ∧ (T = w + 1 ∨ T + (p - c) = 1 + d + 2 + #G) ∧
      1 + d + 2 + #G - (w + 1) ≤ #A + gc + j ∧ 1 + d + 2 + #G - (w + 1) ≤ #B + gp ∧
      1 + d + 2 + #G - T ≤ #(B.filter (T ≤ ·)) + gt ∧ #(B.filter (T ≤ ·)) ≤ #B ∧
      gc + gt + (w - 1) ≤ #G ∧ gp + (w - 1) ≤ #G ∧
      (#G ≤ gc + (w - 1) → ∀ g ∈ G, w < g → c + w < g ∧ g < c + (1 + d + 2 + #G)) := by
  classical
  set H := 1 + d + 2 + #G with hH
  refine ⟨(range (2 + a + b)).image fun r => xp r + yp (HL.Shp.pp ⟨a, b, d, 0⟩ r), ?_⟩
  set U := (range (2 + a + b)).image fun r => xp r + yp (HL.Shp.pp ⟨a, b, d, 0⟩ r) with hU
  have hσU : ∀ r < 2 + a + b, xp r + yp (HL.Shp.pp ⟨a, b, d, 0⟩ r) ∈ U :=
    fun r hr => mem_image.2 ⟨r, mem_range.2 hr, rfl⟩
  have hUp' : ∀ u ∈ U, u ≤ p := fun u hu => by
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hu; exact hUp r (mem_range.1 hr)
  have hUj : #(U.filter fun u => c + w < u) ≤ j := by
    have : U.filter (fun u => c + w < u) ⊆ ((range (2 + a + b)).filter fun r =>
        c + w < xp r + yp (HL.Shp.pp ⟨a, b, d, 0⟩ r)).image
          fun r => xp r + yp (HL.Shp.pp ⟨a, b, d, 0⟩ r) := fun u hu => by
      obtain ⟨hu, h⟩ := mem_filter.1 hu
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hu
      exact mem_image.2 ⟨r, mem_filter.2 ⟨hr, h⟩, rfl⟩
    exact (card_le_card this).trans (card_image_le.trans hj)
  obtain ⟨T, hT1, hT2, hT3⟩ : ∃ T, w + 1 ≤ T ∧ H ≤ T + (p - c) ∧ (T = w + 1 ∨ T + (p - c) = H) := by
    by_cases h : w + 1 ≤ H - (p - c)
    · exact ⟨H - (p - c), h, by omega, by omega⟩
    · exact ⟨w + 1, le_rfl, by omega, Or.inl rfl⟩
  obtain ⟨gc, gt, gp, cA, cB, cT, g2, g1, egc⟩ :=
    counts (H := H) (G := G) hlow (by omega) hUp' hUj hT1 (by omega)
  refine ⟨_, _, T, gc, gt, gp, hσU, hUp', hUj, rfl, rfl, hT1, hT2, hT3, cA, cB, cT,
    card_le_card (filter_subset _ _), g2, g1, fun hk g hg hwg => ?_⟩
  have := gall hlow (fun g => c + (w + 1) ≤ g ∧ g < c + H) (fun g h => by omega)
    (by rw [← egc]; exact hk) g hg hwg
  exact ⟨by omega, this.2⟩

theorem condI {nA nB nT gc gt gp k w d j T H Δ : ℕ} (hH : H = 1 + d + 2 + k) (hw0 : 0 < w)
    (hwk : w ≤ k) (hd : d = 1 ∨ d = 2) (hcfg : (j = 1 ∧ 2 ≤ Δ) ∨ (j = 2 ∧ 3 ≤ Δ))
    (hT1 : w + 1 ≤ T) (hT2 : H ≤ T + Δ) (hT3 : T = w + 1 ∨ T + Δ = H)
    (cA : H - (w + 1) ≤ nA + gc + j) (cB : H - (w + 1) ≤ nB + gp) (cT : H - T ≤ nT + gt)
    (hBT : nT ≤ nB) (g2 : gc + gt + (w - 1) ≤ k) (g1 : gp + (w - 1) ≤ k)
    (hbad : nA = 0 → j = 2 → d = 1 → k ≤ gc + (w - 1) → False) :
    (1 ≤ nA ∧ d + 2 ≤ nB) ∨ (d + 1 ≤ nA ∧ d + 1 ≤ nB) ∨ (1 ≤ nA ∧ d + 1 ≤ nT) ∨
      (d = 2 ∧ 2 ≤ nA ∧ 3 ≤ nB ∧ 2 ≤ nT) := by
  rcases Nat.eq_zero_or_pos nA with h | h
  · rcases hd with rfl | rfl <;> rcases hcfg with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · omega
    · by_cases hk : k ≤ gc + (w - 1)
      · exact (hbad h rfl rfl hk).elim
      · omega
    · omega
    · omega
  · omega

theorem condII {nA nB nT gc gt gp k w T H Δ : ℕ} (hH : H = 5 + k) (hw0 : 0 < w)
    (hwk : w ≤ k) (hΔ : 2 ≤ Δ) (hT1 : w + 1 ≤ T) (hT2 : H ≤ T + Δ) (hT3 : T = w + 1 ∨ T + Δ = H)
    (cA : H - (w + 1) ≤ nA + gc + 1) (cB : H - (w + 1) ≤ nB + gp) (cT : H - T ≤ nT + gt)
    (hBT : nT ≤ nB) (g2 : gc + gt + (w - 1) ≤ k) (g1 : gp + (w - 1) ≤ k) :
    (3 ≤ nA ∧ 3 ≤ nB) ∨ (2 ≤ nA ∧ 3 ≤ nT) ∨ (2 ≤ nA ∧ 2 ≤ nT ∧ Δ = 2 ∧ T = 3 + k) := by
  omega

theorem arI {c p y y1 y2 j : ℕ} (hcfg : (j = 1 ∧ c + 2 ≤ p) ∨ (j = 2 ∧ c + 3 ≤ p))
    (d1 : y ≠ y1 + (p - c)) (d2 : y ≠ y2 + (p - c)) : c + y ≠ p + y1 ∧ c + y ≠ p + y2 := by
  omega

theorem arII1 {c p y y1 : ℕ} (hcfg : c + 2 ≤ p) (d1 : y ≠ y1 + (p - c)) : p + y1 ≠ c + y := by
  omega

theorem arII2 {c p y y1 : ℕ} (hcfg : c + 2 ≤ p) (d1 : y + (p - c) ≠ y1) : p + y ≠ c + y1 := by
  omega

/-- Leaves `z₀` at the centre `X₀` (row `a`) and `z₁, z₂` at `X₁` (row `n - 1`). -/
theorem leafLay {q : ℕ} {G U : Finset ℕ} {w a b d X0 X1 z0 z1 z2 : ℕ} {yp xp : ℕ → ℕ}
    (hR : Rows q G w (2 + a + b) (q + (2 + a + b) + #G) (HL.Shp.pp ⟨a, b, d, 0⟩) yp xp)
    (h0 : 0 ∉ G) (hwG : w ∉ G) (hw0 : 0 < w) (hd : d = 1 ∨ d = 2)
    (hx0 : xp a = X0) (hx1 : xp (1 + a + b) = X1)
    (hU : ∀ r < 2 + a + b, xp r + yp (HL.Shp.pp ⟨a, b, d, 0⟩ r) ∈ U)
    (r0 : w < z0 ∧ z0 < 1 + d + 2 + #G) (r1 : w < z1 ∧ z1 < 1 + d + 2 + #G)
    (r2 : w < z2 ∧ z2 < 1 + d + 2 + #G)
    (n01 : z0 ≠ z1) (n02 : z0 ≠ z2) (n12 : d = 2 → z1 ≠ z2)
    (s01 : X0 + z0 ≠ X1 + z1) (s02 : X0 + z0 ≠ X1 + z2)
    (g0 : X0 + z0 ∉ G) (g1 : X1 + z1 ∉ G) (g2 : X1 + z2 ∉ G)
    (u0 : X0 + z0 ∉ U) (u1 : X1 + z1 ∉ U) (u2 : X1 + z2 ∉ U) :
    ∃ lp, Lay2 q G (2 + a + b + 1 + #G) (1 + d + 2 + #G) 0 2 (2 + a + b) (1 + d)
      (HL.Shp.pp ⟨a, b, d, 0⟩) (HL.Shp.lc ⟨a, b, d, 0⟩) (fun _ => 0) yp xp lp := by
  obtain ⟨lp, hlp⟩ : ∃ lp : ℕ → ℕ, ∀ l, lp l = if l = 0 then z0 else if l = 1 then z1 else z2 :=
    ⟨_, fun _ => rfl⟩
  have hl : ∀ l < 1 + d, (l = 0 ∧ lp l = z0 ∧ xp (HL.Shp.lc ⟨a, b, d, 0⟩ l) = X0) ∨
      (l = 1 ∧ lp l = z1 ∧ xp (HL.Shp.lc ⟨a, b, d, 0⟩ l) = X1) ∨
      (l = 2 ∧ d = 2 ∧ lp l = z2 ∧ xp (HL.Shp.lc ⟨a, b, d, 0⟩ l) = X1) := fun l hl => by
    rcases Nat.lt_or_ge l 1 with h | h
    · left; obtain rfl : l = 0 := by omega
      exact ⟨rfl, by rw [hlp]; rfl, by rw [lc0, hx0]⟩
    rcases Nat.lt_or_ge l 2 with h' | h'
    · right; left; obtain rfl : l = 1 := by omega
      exact ⟨rfl, by rw [hlp]; rfl, by rw [lc1 a b d one_ne_zero, hx1]⟩
    · right; right; obtain rfl : l = 2 := by omega
      exact ⟨rfl, by omega, by rw [hlp]; rfl, by rw [lc1 a b d two_ne_zero, hx1]⟩
  refine ⟨lp, assemble hR h0 hwG hw0 (by omega) (by omega) (fun l hl' => ?_) (fun l hl' => ?_)
    (fun l hl' l' hl'' e => ?_) (fun l hl' l' hl'' e => ?_) (fun l hl' => ?_)
    (fun l hl' r hr e => ?_)⟩
  · by_cases h : l = 0
    · rw [h, lc0]; omega
    · rw [lc1 a b d h]; omega
  · rcases hl l hl' with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ | ⟨-, -, e1, -⟩ <;> rw [e1] <;> omega
  · rcases hl l hl' with ⟨rfl, e1, -⟩ | ⟨rfl, e1, -⟩ | ⟨rfl, hd2, e1, -⟩ <;>
      rcases hl l' hl'' with ⟨rfl, e2, -⟩ | ⟨rfl, e2, -⟩ | ⟨rfl, hd2', e2, -⟩ <;>
      first | rfl | (rw [e1, e2] at e; first | (exfalso; omega) | exact absurd e (n12 hd2) |
        exact absurd e (n12 hd2').symm)
  · rcases hl l hl' with ⟨rfl, e1, f1⟩ | ⟨rfl, e1, f1⟩ | ⟨rfl, hd2, e1, f1⟩ <;>
      rcases hl l' hl'' with ⟨rfl, e2, f2⟩ | ⟨rfl, e2, f2⟩ | ⟨rfl, hd2', e2, f2⟩ <;>
      first | rfl | (rw [e1, e2, f1, f2] at e; first | (exfalso; omega) |
        exact absurd (Nat.add_right_cancel e) (n12 hd2) |
        exact absurd (Nat.add_right_cancel e) (n12 hd2').symm)
  · rcases hl l hl' with ⟨-, e1, f1⟩ | ⟨-, e1, f1⟩ | ⟨-, -, e1, f1⟩ <;> rw [e1, f1, Nat.add_comm] <;>
      assumption
  · have hu := hU r hr
    rw [← e] at hu
    rcases hl l hl' with ⟨-, e1, f1⟩ | ⟨-, e1, f1⟩ | ⟨-, -, e1, f1⟩ <;> rw [e1, f1, Nat.add_comm] at hu
    · exact u0 hu
    · exact u1 hu
    · exact u2 hu

/-- **Last leaves, one leaf at `c`**: `c` at row `a` under `w`, `p` at row `n - 1` under `0`. -/
theorem leavesI {q : ℕ} {G : Finset ℕ} {w a b d j c p : ℕ} {yp xp : ℕ → ℕ}
    (hR : Rows q G w (2 + a + b) (q + (2 + a + b) + #G) (HL.Shp.pp ⟨a, b, d, 0⟩) yp xp)
    (h0 : 0 ∉ G) (hwG : w ∉ G) (hw0 : 0 < w) (hlow : ∀ g, 0 < g → g < w → g ∈ G) (hwk : w ≤ #G)
    (hd : d = 1 ∨ d = 2) (hc : xp a = c) (hp : xp (1 + a + b) = p)
    (hUp : ∀ r < 2 + a + b, xp r + yp (HL.Shp.pp ⟨a, b, d, 0⟩ r) ≤ p)
    (hj : #((range (2 + a + b)).filter fun r => c + w < xp r + yp (HL.Shp.pp ⟨a, b, d, 0⟩ r)) ≤ j)
    (hcfg : (j = 1 ∧ c + 2 ≤ p) ∨ (j = 2 ∧ c + 3 ≤ p))
    (hbad : j = 2 → d = 1 → (∀ g ∈ G, w < g → c + w < g ∧ g < c + (1 + d + 2 + #G)) → False) :
    ∃ lp, Lay2 q G (2 + a + b + 1 + #G) (1 + d + 2 + #G) 0 2 (2 + a + b) (1 + d)
      (HL.Shp.pp ⟨a, b, d, 0⟩) (HL.Shp.lc ⟨a, b, d, 0⟩) (fun _ => 0) yp xp lp := by
  classical
  obtain ⟨U, A, B, T, gc, gt, gp, hσU, hUp', hUj, hA, hB, hT1, hT2, hT3, cA, cB, cT, hBT, g2, g1,
    hall⟩ := prep (q := q) (j := j) hlow (by omega) hUp hj
  have hcond := condI (nA := #A) (nB := #B) (nT := #(B.filter (T ≤ ·))) (Δ := p - c) rfl hw0 hwk
    hd (by omega) hT1 hT2 hT3 cA cB cT hBT g2 g1
    (fun hA0 hj2 hd1 hk => hbad hj2 hd1 (hall hk))
  have mA : ∀ y ∈ A, (w + 1 ≤ y ∧ y < 1 + d + 2 + #G) ∧ c + y ∉ G ∧ c + y ∉ U := fun y h => by
    rw [hA] at h; have := mem_filter.1 h; exact ⟨mem_Ico.1 this.1, this.2.1, this.2.2⟩
  have mB : ∀ y ∈ B, (w + 1 ≤ y ∧ y < 1 + d + 2 + #G) ∧ p + y ∉ G ∧ p + y ∉ U := fun y h => by
    rw [hB] at h; have := mem_filter.1 h; exact ⟨mem_Ico.1 this.1, this.2.1, this.2.2⟩
  obtain ⟨y, hyA, Yb, hYb, hcY, hyY, hΔ⟩ := HP.pickOne (Δ := p - c) (β := d)
    (H := 1 + d + 2 + #G) (T := T) (by omega) (fun y hy => (mA y hy).1.2)
    (fun y hy => (mB y hy).1.2) hT2 hcond
  obtain ⟨y1, y2, h1, h2, h12, hy1, hy2⟩ : ∃ y1 y2, y1 ∈ Yb ∧ y2 ∈ Yb ∧ (d = 2 → y1 ≠ y2) ∧
      y ≠ y1 ∧ y ≠ y2 := by
    rcases hd with rfl | rfl
    · obtain ⟨y1, rfl⟩ := card_eq_one.1 hcY
      exact ⟨y1, y1, mem_singleton_self _, mem_singleton_self _, by omega,
        fun e => hyY (e ▸ mem_singleton_self _), fun e => hyY (e ▸ mem_singleton_self _)⟩
    · obtain ⟨y1, y2, hne, rfl⟩ := card_eq_two.1 hcY
      exact ⟨y1, y2, by simp, by simp, fun _ => hne, fun e => hyY (by simp [e]),
        fun e => hyY (by simp [e])⟩
  obtain ⟨⟨a0, a1⟩, aG, aU⟩ := mA y hyA
  obtain ⟨⟨b0, b1⟩, bG, bU⟩ := mB y1 (hYb h1)
  obtain ⟨⟨c0, c1⟩, cG, cU⟩ := mB y2 (hYb h2)
  have d1 := hΔ y1 h1
  have d2 := hΔ y2 h2
  obtain ⟨s1, s2⟩ := arI hcfg d1 d2
  exact leafLay (U := U) (X0 := c) (X1 := p) (z0 := y) (z1 := y1) (z2 := y2) hR h0 hwG hw0 hd hc hp
    hσU ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩ hy1 hy2 h12 s1 s2 aG bG cG aU bU cU

theorem badII {G U A : Finset ℕ} {w c p : ℕ} (hlow : ∀ g, 0 < g → g < w → g ∈ G) (h0 : 0 ∉ G)
    (hwG : w ∉ G) (hpG : p ∉ G) (hw0 : 0 < w) (hwk : w ≤ #G)
    (hA : A = (Ico (w + 1) (1 + 2 + 2 + #G)).filter (fun y => c + y ∉ G ∧ c + y ∉ U))
    (hUp : ∀ u ∈ U, u ≤ p) (hUj : #(U.filter fun u => c + w < u) ≤ 1) (hp : p = c + 2)
    (hn : ∀ y ∈ A, 3 + #G ≤ y) : w = 1 ∧ ∀ g ∈ G, p < g ∧ g ≤ p + #G := by
  classical
  have cL := cnt G U c (w + 1) (3 + #G)
  have e0 : ((Ico (w + 1) (3 + #G)).filter fun y => c + y ∉ G ∧ c + y ∉ U) = ∅ :=
    filter_eq_empty_iff.2 fun y hy h => by
      have := hn y (by rw [hA]; exact mem_filter.2 ⟨by simp only [mem_Ico] at hy ⊢; omega, h⟩)
      simp only [mem_Ico] at hy; omega
  rw [e0, card_empty] at cL
  have gL := gab hlow (fun g => c + (w + 1) ≤ g ∧ g < c + (3 + #G)) (fun g h => by omega)
  have uL : #(U.filter fun u => c + (w + 1) ≤ u ∧ u < c + (3 + #G)) ≤ 1 :=
    (card_le_card fun u hu => by
      simp only [mem_filter] at hu ⊢; exact ⟨hu.1, by omega⟩).trans hUj
  obtain ⟨u, hu⟩ := card_pos.1 (show 0 < #(U.filter fun u => c + (w + 1) ≤ u ∧
    u < c + (3 + #G)) by omega)
  obtain ⟨huU, hu1, hu2⟩ := mem_filter.1 hu
  have := hUp u huU
  have hw1 : w = 1 := by omega
  refine ⟨hw1, fun g hg => ?_⟩
  have hg0 : g ≠ 0 := fun e => h0 (e ▸ hg)
  have hg1 : g ≠ w := fun e => hwG (e ▸ hg)
  have hgw : c + (w + 1) ≤ g ∧ g < c + (3 + #G) :=
    gall hlow (fun g => c + (w + 1) ≤ g ∧ g < c + (3 + #G)) (fun g h => by omega)
      (by omega) g hg (by omega)
  have : g ≠ p := fun e => hpG (e ▸ hg)
  omega

/-- **Last leaves, one leaf at `p`**: `p` at row `a` under `0`, `c` at row `n - 1` under `w`. -/
theorem leavesII {q : ℕ} {G : Finset ℕ} {w a b d c p : ℕ} {yp xp : ℕ → ℕ}
    (hR : Rows q G w (2 + a + b) (q + (2 + a + b) + #G) (HL.Shp.pp ⟨a, b, d, 0⟩) yp xp)
    (h0 : 0 ∉ G) (hwG : w ∉ G) (hw0 : 0 < w) (hlow : ∀ g, 0 < g → g < w → g ∈ G) (hwk : w ≤ #G)
    (hd : d = 1 ∨ d = 2) (hc : xp (1 + a + b) = c) (hp : xp a = p) (hpG : p ∉ G)
    (hUp : ∀ r < 2 + a + b, xp r + yp (HL.Shp.pp ⟨a, b, d, 0⟩ r) ≤ p)
    (hj : #((range (2 + a + b)).filter fun r => c + w < xp r + yp (HL.Shp.pp ⟨a, b, d, 0⟩ r)) ≤ 1)
    (hcfg : c + 2 ≤ p)
    (hbad : d = 2 → p = c + 2 → w = 1 → (∀ g ∈ G, p < g ∧ g ≤ p + #G) → False) :
    ∃ lp, Lay2 q G (2 + a + b + 1 + #G) (1 + d + 2 + #G) 0 2 (2 + a + b) (1 + d)
      (HL.Shp.pp ⟨a, b, d, 0⟩) (HL.Shp.lc ⟨a, b, d, 0⟩) (fun _ => 0) yp xp lp := by
  classical
  obtain ⟨U, A, B, T, gc, gt, gp, hσU, hUp', hUj, hA, hB, hT1, hT2, hT3, cA, cB, cT, hBT, g2, g1,
    -⟩ := prep (q := q) (j := 1) hlow (by omega) hUp hj
  have mA : ∀ y ∈ A, (w + 1 ≤ y ∧ y < 1 + d + 2 + #G) ∧ c + y ∉ G ∧ c + y ∉ U := fun y h => by
    rw [hA] at h; have := mem_filter.1 h; exact ⟨mem_Ico.1 this.1, this.2.1, this.2.2⟩
  have mB : ∀ y ∈ B, (w + 1 ≤ y ∧ y < 1 + d + 2 + #G) ∧ p + y ∉ G ∧ p + y ∉ U := fun y h => by
    rw [hB] at h; have := mem_filter.1 h; exact ⟨mem_Ico.1 this.1, this.2.1, this.2.2⟩
  rcases hd with rfl | rfl
  · have hcond := condI (nA := #A) (nB := #B) (nT := #(B.filter (T ≤ ·))) (Δ := p - c) (j := 1)
      rfl hw0 hwk (Or.inl rfl) (by omega) hT1 hT2 hT3 cA cB cT hBT g2 g1
      (fun _ h _ _ => absurd h (by norm_num))
    obtain ⟨y, hyA, Yb, hYb, hcY, hyY, hΔ⟩ := HP.pickOne (Δ := p - c) (β := 1)
      (H := 1 + 1 + 2 + #G) (T := T) (by omega) (fun y hy => (mA y hy).1.2)
      (fun y hy => (mB y hy).1.2) hT2 hcond
    obtain ⟨y1, rfl⟩ := card_eq_one.1 hcY
    have hy1 : y ≠ y1 := fun e => hyY (e ▸ mem_singleton_self _)
    have d1 := hΔ y1 (mem_singleton_self _)
    obtain ⟨⟨a0, a1⟩, aG, aU⟩ := mA y hyA
    obtain ⟨⟨b0, b1⟩, bG, bU⟩ := mB y1 (hYb (mem_singleton_self _))
    have s1 : p + y1 ≠ c + y := arII1 hcfg d1
    exact leafLay (U := U) (X0 := p) (X1 := c) (z0 := y1) (z1 := y) (z2 := y) hR h0 hwG hw0
      (Or.inl rfl) hp hc hσU ⟨b0, b1⟩ ⟨a0, a1⟩ ⟨a0, a1⟩ (Ne.symm hy1)
      (Ne.symm hy1) (fun h => absurd h (by norm_num)) s1 s1 bG aG aG bU aU aU
  · have hc2 := condII (nA := #A) (nB := #B) (nT := #(B.filter (T ≤ ·))) (Δ := p - c) rfl hw0 hwk
      (by omega) hT1 hT2 hT3 cA cB cT hBT g2 g1
    have hcond : (3 ≤ #A ∧ 3 ≤ #B) ∨ (2 ≤ #A ∧ 3 ≤ #(B.filter (T ≤ ·))) ∨
        (2 ≤ #A ∧ 2 ≤ #(B.filter (T ≤ ·)) ∧ ∃ y ∈ A, y < T) := by
      rcases hc2 with h | h | ⟨h1, h2, h3, h4⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      refine Or.inr (Or.inr ⟨h1, h2, ?_⟩)
      by_contra hn
      push Not at hn
      obtain ⟨hw1, hG⟩ := badII hlow h0 hwG hpG hw0 hwk hA hUp' hUj (by omega)
        (fun y hy => by have := hn y hy; omega)
      exact hbad rfl (by omega) hw1 hG
    obtain ⟨y1, h1, y2, h2, h12, y', hy', n1, n2, d1, d2⟩ :=
      HP.pickTwo (Δ := p - c) (H := 1 + 2 + 2 + #G) (T := T) (by omega)
        (fun y hy => (mA y hy).1.2) hT2 hcond
    obtain ⟨⟨a0, a1⟩, aG, aU⟩ := mA y1 h1
    obtain ⟨⟨b0, b1⟩, bG, bU⟩ := mA y2 h2
    obtain ⟨⟨c0, c1⟩, cG, cU⟩ := mB y' hy'
    have s1 : p + y' ≠ c + y1 := arII2 hcfg d1
    have s2 : p + y' ≠ c + y2 := arII2 hcfg d2
    exact leafLay (U := U) (X0 := p) (X1 := c) (z0 := y') (z1 := y1) (z2 := y2) hR h0 hwG hw0
      (Or.inr rfl) hp hc hσU ⟨c0, c1⟩ ⟨a0, a1⟩ ⟨b0, b1⟩ n1 n2 (fun _ => h12)
      s1 s2 cG aG bG cU aU bU

end HH

end SevenFifths
