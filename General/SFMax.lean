import SFEnum

/-!
# Lemma 1 of `source-18b/zerop/profiles.tex` for any core layout, and case M

`CoreP` is the conclusion of a core construction without direct leaves (as `coreO`); `profC`,
`slotC`, `lemma1_core` are `profO`, `slotO`, `lemma1_ord` over it. Case M (maximal lists,
`Stage.stage_max` with the credits of profiles.tex l.150–205) is `coreM`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- A core construction (`source-18b/zerop/profiles.tex` Lemma 1 at `t = 0`, any case): for every
guard set `G` with `#G ≤ K`, `H = B + K` and the slot data `y` (`[y, H) ⊆ G`), a layout of lengths
`(X0 + K, H + [cont])` avoiding `y`, with all sums below `q + X0 + K + y`. -/
def CoreP (X0 B L N D : ℕ) (pp lc : ℕ → ℕ) : Prop :=
  ∀ (q : ℕ) (G : Finset ℕ) (K H y : ℕ) (cont : Bool), #G ≤ K → H = B + K → y ≤ H →
    (∀ z, y ≤ z → z < H → z ∈ G) → (cont = true → y < H ∧ y ∈ G) → (cont = false → y = H) →
    ∃ yp xp lp, Lay q G (X0 + K) (H + if cont then 1 else 0) 0 L N D pp lc (fun _ => 0) yp xp lp ∧
      LayNe 0 L D (fun _ => 0) yp lp y ∧
      LayLt 0 L N D pp lc (fun _ => 0) yp xp lp (q + (X0 + K) + y)

/-- Terminal profile `(X0 + k, t + B + k)` from a core. -/
theorem profC {X0 B L N D : ℕ} {pp lc : ℕ → ℕ} (hC : CoreP X0 B L N D pp lc) (t q : ℕ)
    (Z : Finset ℕ) :
    ∃ dl yp xp lp, Lay q Z (X0 + #Z) (t + B + #Z) t L N D pp lc dl yp xp lp := by
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z t
  obtain ⟨yp, xp, lp, hl, -, -⟩ := hC q (downG Z a) #(downG Z a) (B + #(downG Z a))
    (B + #(downG Z a)) false le_rfl rfl le_rfl (fun z h1 h2 => absurd h2 (by omega))
    (fun h => absurd h (by simp)) (fun _ => rfl)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hl
  have hs := hl.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hl.yp_G i hi))
    (fun r hr => not_mem_of_downG (hl.row_G r hr)) (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
  have hc := card_downG Z a
  exact ⟨dl, _, xp, _, hs.mono (by omega) (by omega)⟩

/-- Forced continuation slot from a core (`slotO` for any case). -/
theorem slotC {X0 B L N D : ℕ} {pp lc : ℕ → ℕ} (hC : CoreP X0 B L N D pp lc) (hX : 1 ≤ X0)
    (t q : ℕ) (Z : Finset ℕ) :
    ∃ dl yp xp lp y W lam, Lay q (insert y Z) (W - q) (y + lam + 1) t L N D pp lc dl yp xp lp ∧
      LayNe t L D dl yp lp y ∧ LayLt t L N D pp lc dl yp xp lp (W + y) ∧
      q + 1 ≤ W ∧ y ∉ Z ∧ W ≤ q + (X0 + 1) + #(Z.filter (· < W + y)) ∧
      y + lam ≤ t + B + 1 + #(Z.filter (· < W + y)) ∧ 1 ≤ lam := by
  classical
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z t
  set Z' := downG Z a with hZ'
  let yf : ℕ → ℕ := fun i => Nat.findGreatest (· ∉ Z') (B + i)
  let f : ℕ → ℕ := fun i => #(Z'.filter (· < q + X0 + i + 1 + yf i))
  have hfm : Monotone f := fun i i' hii => card_le_card fun z hz => by
    simp only [mem_filter] at hz ⊢
    have : yf i ≤ yf i' := Nat.findGreatest_mono_right _ (by omega)
    exact ⟨hz.1, by omega⟩
  obtain ⟨i, hfi, -⟩ := Stage.exists_fix f hfm #Z' (fun _ => card_filter_le _ _)
  set y := yf i with hy
  set W := q + X0 + i + 1 with hW
  have hfi' : #(Z'.filter (· < W + y)) = i := hfi
  have hex : ∃ m ≤ B + i, m ∉ Z' := by
    by_contra hne
    push Not at hne
    have : range (min (B + i + 1) (W + y)) ⊆ Z'.filter (· < W + y) := fun m hm => by
      simp only [mem_range] at hm
      exact mem_filter.2 ⟨hne m (by omega), by omega⟩
    have := card_le_card this
    rw [card_range] at this
    omega
  obtain ⟨m, hm, hmZ⟩ := hex
  have hyZ : y ∉ Z' := Nat.findGreatest_spec (P := (· ∉ Z')) hm hmZ
  have hyle : y ≤ B + i := Nat.findGreatest_le _
  have hgt : ∀ z, y < z → z ≤ B + i → z ∈ Z' := fun z h1 h2 => by
    by_contra hz; exact Nat.findGreatest_is_greatest (P := (· ∉ Z')) h1 h2 hz
  have hHW : B + i < W + y := by
    by_contra hge
    have : Ioo y (W + y) ⊆ Z'.filter (· < W + y) := fun z hz => by
      simp only [mem_Ioo] at hz
      exact mem_filter.2 ⟨hgt z hz.1 (by omega), hz.2⟩
    have := card_le_card this
    rw [Nat.card_Ioo] at this
    omega
  set G' := insert y (Z'.filter (· < W + y)) with hG'
  have hK : #G' ≤ i + 1 := (card_insert_le _ _).trans (by omega)
  obtain ⟨yp, xp, lp, hl, hne, hlt⟩ := hC q G' (i + 1) (B + i + 1) y true hK (by omega) (by omega)
    (fun z h1 h2 => by
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.2 ⟨hgt z h1 (by omega), by omega⟩))
    (fun _ => ⟨by omega, mem_insert_self _ _⟩) (fun h => absurd h (by simp))
  simp only [↓reduceIte] at hl
  have hWy : q + (X0 + (i + 1)) + y = W + y := by omega
  rw [hWy] at hlt
  have av : ∀ s, s ∉ G' → s < W + y → s + a ∉ insert (y + a) Z := fun s hs hsW h => by
    rcases mem_insert.1 h with h | h
    · exact hs (by rw [show s = y by omega]; exact mem_insert_self _ _)
    · exact hs (mem_insert_of_mem (mem_filter.2 ⟨mem_downG h, hsW⟩))
  have hs := hl.shift (G := insert (y + a) Z) hdl hdli
    (fun j hj => by
      rw [mem_insert, not_or]; exact ⟨by have := hdl j hj; omega, hdlG j hj⟩)
    (fun i' hi' => av _ (hl.yp_G i' hi') (hlt.2.1 i' hi'))
    (fun r hr => av _ (hl.row_G r hr) (hlt.2.2.1 r hr))
    (fun l hl' => av _ (hl.lf_G l hl') (hlt.2.2.2 l hl'))
  have c1 := card_downG_lt Z a (W + y)
  rw [← hZ', hfi'] at c1
  refine ⟨dl, _, xp, _, y + a, W, B + i + 1 - y, hs.mono (by omega) (by omega),
    ⟨fun j hj => by have := hdl j hj; beta_reduce at this ⊢; omega, fun i' hi' => by have := hne.2.1 i' hi'; beta_reduce at this ⊢; omega,
      fun l hl' => by have := hne.2.2 l hl'; beta_reduce at this ⊢; omega⟩,
    ⟨fun j hj => by have := hdl j hj; beta_reduce at this ⊢; omega, fun i' hi' => by have := hlt.2.1 i' hi'; beta_reduce at this ⊢; omega,
      fun r hr => by have := hlt.2.2.1 r hr; beta_reduce at this ⊢; omega, fun l hl' => by have := hlt.2.2.2 l hl'; beta_reduce at this ⊢; omega⟩,
    by omega, not_mem_of_downG hyZ, ?_, ?_, by omega⟩
  · rw [show W + (y + a) = W + y + a by omega]; omega
  · rw [show W + (y + a) = W + y + a by omega]; omega

/-! ## Case M -/

/-- **The credits of case M** (`source-18b/zerop/profiles.tex` l.168–195): for the centre `j0` at
`x0`, the guards in `[R, x0 + R)` and the later centre sums below `x0 + R` number at least
`δ + min(g, J)`, `J` the later centres. Centres at `xc j < Ws` with parents `pv j ≤ R - 1 - h`;
`hvac` is the vacancy rule, `hδ` the data when the cutoff `δ` is positive (no shortening). -/
theorem credits {P h g R Ws W H y x0 j0 δ : ℕ} {G : Finset ℕ} {xc pv : ℕ → ℕ}
    (hj0 : j0 < P) (hx0 : xc j0 = x0)
    (hinj : ∀ j < P, ∀ j' < P, xc j = xc j' → j = j')
    (hpos : ∀ j < P, xc j < Ws) (hWs : Ws ≤ W)
    (hpv : ∀ j < P, pv j + h + 1 ≤ R) (hlo : ∀ j < P, R ≤ xc j + pv j)
    (hvac : ∃ e < P, xc e ≤ x0 ∧ ∀ X, x0 < X → X < Ws → (∀ j < P, xc j ≠ X) →
      (X + pv e ∈ G ∨ ∃ e' < P, x0 < xc e' ∧ xc e' + pv e' = X + pv e))
    (hδ : 0 < δ → δ + W + y = H + 1 + x0 ∧ R ≤ y ∧ y ≤ H ∧ h + H + 1 ≤ R + W ∧
      ∀ z, y ≤ z → z < H → z ∈ G)
    (hg : g ≤ (h + 1) / 2) :
    δ + min g #((range P).filter (fun j => x0 < xc j)) ≤
      #(G.filter (fun z => R ≤ z ∧ z < x0 + R)) +
        #((range P).filter (fun j => x0 < xc j ∧ xc j + pv j < x0 + R)) := by
  classical
  set later := (range P).filter (fun j => x0 < xc j) with hlater
  set gx := G.filter (fun z => R ≤ z ∧ z < x0 + R) with hgx
  set cx := (range P).filter (fun j => x0 < xc j ∧ xc j + pv j < x0 + R) with hcx
  have hx0W : x0 < Ws := hx0 ▸ hpos j0 hj0
  have hJW : #later ≤ Ws - 1 - x0 := by
    have : #later ≤ #(Ioo x0 Ws) := card_le_card_of_injOn xc
      (fun j hj => by
        simp only [hlater, coe_filter, mem_range, Set.mem_ofPred_eq] at hj
        simp only [coe_Ioo, Set.mem_Ioo]; exact ⟨hj.2, hpos j hj.1⟩)
      (fun j hj j' hj' e => by
        simp only [hlater, coe_filter, mem_range, Set.mem_ofPred_eq] at hj hj'
        exact hinj j hj.1 j' hj'.1 e)
    rw [Nat.card_Ioo] at this; omega
  by_cases hd : 0 < δ
  · obtain ⟨e1, hRy, hyH, hh, hyG⟩ := hδ hd
    have hsub : Ico y (min H (x0 + R)) ⊆ gx := fun z hz => by
      simp only [mem_Ico, lt_min_iff] at hz
      exact mem_filter.2 ⟨hyG z hz.1 hz.2.1, by omega, hz.2.2⟩
    have := card_le_card hsub
    rw [Nat.card_Ico] at this
    have : min g #later ≤ #later := min_le_right _ _
    have : min g #later ≤ g := min_le_left _ _
    have : g ≤ h := by omega
    omega
  · have hd0 : δ = 0 := by omega
    rw [hd0, Nat.zero_add]
    by_cases hB : Ws ≤ x0 + h
    · have : later ⊆ cx := fun j hj => by
        simp only [hlater, hcx, mem_filter, mem_range] at hj ⊢
        have := hpos j hj.1; have := hpv j hj.1
        exact ⟨hj.1, hj.2, by omega⟩
      have := card_le_card this
      have : min g #later ≤ #later := min_le_right _ _
      omega
    · push Not at hB
      set I := Ioc x0 (x0 + h)
      set occ := I.filter (fun X => ∃ j < P, xc j = X)
      set vac := I.filter (fun X => ¬ ∃ j < P, xc j = X)
      have hI : #occ + #vac = h := by
        rw [card_filter_add_card_filter_not, Nat.card_Ioc]; omega
      have hocc : #occ ≤ #cx := by
        have : occ ⊆ cx.image xc := fun X hX => by
          simp only [occ, I, mem_filter, mem_Ioc] at hX
          obtain ⟨⟨h1, h2⟩, j, hj, rfl⟩ := hX
          have := hpv j hj
          exact mem_image.2 ⟨j, mem_filter.2 ⟨mem_range.2 hj, h1, by omega⟩, rfl⟩
        exact (card_le_card this).trans card_image_le
      have hvac' : #vac ≤ #gx + #cx := by
        obtain ⟨e, he, hex, hv⟩ := hvac
        have := hpv e he; have := hlo e he
        have key : vac.image (· + pv e) ⊆ gx ∪ cx.image (fun j => xc j + pv j) := fun Z hZ => by
          obtain ⟨X, hX, rfl⟩ := mem_image.1 hZ
          simp only [vac, I, mem_filter, mem_Ioc, not_exists, not_and] at hX
          obtain ⟨⟨h1, h2⟩, hn⟩ := hX
          rcases hv X h1 (by omega) (fun j hj e' => hn j hj e') with hG | ⟨e', he', hlt, heq⟩
          · exact mem_union_left _ (mem_filter.2 ⟨hG, by omega, by omega⟩)
          · exact mem_union_right _ (mem_image.2 ⟨e', mem_filter.2 ⟨mem_range.2 he', hlt, by omega⟩, heq⟩)
        have c1 := card_le_card key
        rw [card_image_of_injective _ (add_left_injective (pv e))] at c1
        exact c1.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      have : min g #later ≤ g := min_le_left _ _
      omega

/-- Counting a leaf list of case M: the interval loses at most `y`, the guards and the centre sums
from `xa + R` on, and the sums from `M` on. -/
theorem filt_countM (R Hc y xa M : ℕ) (G S : Finset ℕ) :
    Hc - R ≤ #((Ico R Hc).filter (fun r => r ≠ y ∧ xa + r ∉ G ∧ xa + r ∉ S ∧ xa + r < M)) +
      #((Ico R Hc).filter (· = y)) + #(G.filter (xa + R ≤ ·)) + #(S.filter (xa + R ≤ ·)) +
      (Hc - (M - xa)) := by
  classical
  set I := Ico R Hc
  have h0 := card_filter_add_card_filter_not (s := I)
    (fun r => r ≠ y ∧ xa + r ∉ G ∧ xa + r ∉ S ∧ xa + r < M)
  rw [Nat.card_Ico] at h0
  have hsub : I.filter (fun r => ¬ (r ≠ y ∧ xa + r ∉ G ∧ xa + r ∉ S ∧ xa + r < M)) ⊆
      I.filter (· = y) ∪ I.filter (fun r => xa + r ∈ G) ∪ I.filter (fun r => xa + r ∈ S) ∪
        I.filter (fun r => M ≤ xa + r) := by
    intro r hr
    simp only [mem_filter, mem_union] at hr ⊢
    by_cases a1 : r = y
    · exact Or.inl (Or.inl (Or.inl ⟨hr.1, a1⟩))
    by_cases a2 : xa + r ∈ G
    · exact Or.inl (Or.inl (Or.inr ⟨hr.1, a2⟩))
    by_cases a3 : xa + r ∈ S
    · exact Or.inl (Or.inr ⟨hr.1, a3⟩)
    · exact Or.inr ⟨hr.1, by by_contra a4; exact hr.2 ⟨a1, a2, a3, by omega⟩⟩
  have c1 := card_le_card hsub
  have c2 := card_union_le (I.filter (· = y) ∪ I.filter (fun r => xa + r ∈ G) ∪
    I.filter (fun r => xa + r ∈ S)) (I.filter (fun r => M ≤ xa + r))
  have c3 := card_union_le (I.filter (· = y) ∪ I.filter (fun r => xa + r ∈ G))
    (I.filter (fun r => xa + r ∈ S))
  have c4 := card_union_le (I.filter (· = y)) (I.filter (fun r => xa + r ∈ G))
  have e2 : #(I.filter (fun r => xa + r ∈ G)) ≤ #(G.filter (xa + R ≤ ·)) :=
    card_le_card_of_injOn (xa + ·) (fun r hr => by
      simp only [I, coe_filter, mem_Ico, Set.mem_ofPred_eq, mem_filter] at hr ⊢
      exact ⟨hr.2, by omega⟩) (fun a _ b _ h => by simpa using h)
  have e3 : #(I.filter (fun r => xa + r ∈ S)) ≤ #(S.filter (xa + R ≤ ·)) :=
    card_le_card_of_injOn (xa + ·) (fun r hr => by
      simp only [I, coe_filter, mem_Ico, Set.mem_ofPred_eq, mem_filter] at hr ⊢
      exact ⟨hr.2, by omega⟩) (fun a _ b _ h => by simpa using h)
  have e4 : #(I.filter (fun r => M ≤ xa + r)) ≤ Hc - (M - xa) := by
    have : I.filter (fun r => M ≤ xa + r) ⊆ Ico (M - xa) Hc := fun r hr => by
      simp only [I, mem_filter, mem_Ico] at hr ⊢; omega
    have := card_le_card this; rw [Nat.card_Ico] at this; omega
  omega

/-- **Lemma 1, case M, without direct leaves** (`source-18b/zerop/profiles.tex` l.137–205,
tree-free). Parents at the first `L = s + h` permitted second positions (the `s - ℓ` pure parents
first, then the mixed ones, then the `h` height-one parents); bare rows in nonincreasing parent
order and centres by `Stage.stage_max` (guards shortened by `[y, H)` when `R + W - H - 1 < h`);
leaves of centre `lc' i` from the lists `[R, H + e) ∖ {y}` off the guards and off every centre sum,
with the last test at the position rank of the centre (any rank function, `hd2`). -/
theorem coreM {L h s l g b c T P D : ℕ} {pb pc lc' : ℕ → ℕ} {d1 : List ℤ}
    (hd1 : Scr.ListOK d1) (hd1l : d1.length = P)
    (hd1b : ∀ j < P, d1.getD j 0 ≤ ((min (pc j) (s - l) : ℕ) : ℤ) - b)
    (hd2 : ∀ rk : ℕ → ℕ, (∀ i < D, rk i < P) → (∀ a < P, ∃ i < D, rk i = a) →
      ∃ d2 : List ℤ, Scr.ListOK d2 ∧ d2.length = D ∧
        ∀ i < D, d2.getD i 0 ≤ ((min (rk i) (P - 1 - g) : ℕ) : ℤ) - c)
    (hL : L = s + h)
    (hpb : ∀ r < T, s - l ≤ pb r ∧ pb r < L) (hpbm : ∀ r, r + 1 < T → pb (r + 1) ≤ pb r)
    (hpc : ∀ j < P, pc j < s)
    (hlc : ∀ i < D, lc' i < P) (hlcs : ∀ j < P, ∃ i < D, lc' i = j)
    (hbm : b ≤ s - l) (hbP : b ≤ P) (hg : g ≤ (h + 1) / 2) (hgP : g + c + 1 ≤ P) :
    CoreP (L + (T + P) - b) (L + D + P - 1 - (g + c)) L (T + P) D
      (fun r => if r < T then pb r else pc (r - T)) (fun i => T + lc' i) := by
  intro q G K H y cont hK hH hyH hyG hc hu
  classical
  have hP1 : 1 ≤ P := by omega
  have hs1 : 1 ≤ s := by have := hpc 0 hP1; omega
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
  have hGy : ∀ m ≤ y, #(G.filter (· < m)) + (H - y) ≤ K := fun m hm => by
    have hd : Disjoint (G.filter (· < m)) (Ico y H) := disjoint_left.2 fun z h1 h2 => by
      simp only [mem_filter, mem_Ico] at h1 h2; omega
    have := card_union_of_disjoint hd
    have hs : G.filter (· < m) ∪ Ico y H ⊆ G := union_subset (filter_subset _ _)
      fun z hz => by simp only [mem_Ico] at hz; exact hyG z hz.1 hz.2
    have := card_le_card hs
    rw [Nat.card_Ico] at *
    omega
  have hRy : R ≤ y := by
    by_contra hlt
    have h1 := free_count G (L - 1) y (show y ≤ ys (L - 1) by omega)
    have h2 := hGy y le_rfl
    omega
  have hcb : ys (s - 1) + h + 1 ≤ R := by
    have := smono_add ys_mono (s - 1) h
    rw [show s - 1 + h = L - 1 by omega] at this; omega
  -- shortening
  set X0 := L + (T + P) - b with hX0
  set W := q + (X0 + K) with hW
  set sh : Prop := cont = true ∧ R + W < H + 1 + h with hsh
  set G' : Finset ℕ := if sh then G \ Ico y H else G with hG'
  set K' : ℕ := if sh then K - (H - y) else K with hK'
  have hlK : H - y ≤ K := by have := hGy 0 (Nat.zero_le _); omega
  have hG'sub : G' ⊆ G := by
    simp only [hG']; split_ifs
    · exact sdiff_subset
    · exact subset_rfl
  have hGG' : ∀ z ∈ G, z ∉ G' → sh ∧ y ≤ z ∧ z < H := fun z hz hz' => by
    simp only [hG'] at hz'
    split_ifs at hz' with hs'
    · have h2 : z ∈ Ico y H := by by_contra h3; exact hz' (mem_sdiff.2 ⟨hz, h3⟩)
      rw [mem_Ico] at h2; exact ⟨hs', h2.1, h2.2⟩
    · exact absurd hz hz'
  have hK'le : #G' ≤ K' := by
    simp only [hG', hK']; split_ifs
    · have hsub : Ico y H ⊆ G := fun z hz => by simp only [mem_Ico] at hz; exact hyG z hz.1 hz.2
      rw [card_sdiff_of_subset hsub, Nat.card_Ico]; omega
    · exact hK
  have hK'K : K' ≤ K := by simp only [hK']; split_ifs <;> omega
  have hlowR : #(G.filter (· < R)) ≤ #(G'.filter (· < R)) := card_le_card fun z hz => by
    simp only [mem_filter] at hz ⊢
    refine ⟨by_contra fun h' => ?_, hz.2⟩
    have := (hGG' z hz.1 h').2.1; omega
  have gkle : R + Stage.gk q R G' ≤ L + K' := by
    have : Disjoint (G'.filter (· < R)) (G'.filter (q + R ≤ ·)) := disjoint_left.2 fun z h1 h2 => by
      simp only [mem_filter] at h1 h2; omega
    have := card_union_of_disjoint this
    have := card_le_card (union_subset (filter_subset (· < R) G') (filter_subset (q + R ≤ ·) G'))
    unfold Stage.gk; omega
  -- the stage
  set pp : ℕ → ℕ := fun r => if r < T then pb r else pc (r - T) with hpp
  set p : ℕ → ℕ := fun r => ys (pp r) with hp
  have pT : ∀ r < T, p r = ys (pb r) := fun r hr => by simp only [hp, hpp, if_pos hr]
  have pC : ∀ j, p (T + j) = ys (pc j) := fun j => by
    simp only [hp, hpp, if_neg (show ¬ T + j < T by omega), Nat.add_sub_cancel_left]
  have pCR : ∀ j < P, p (T + j) + h + 1 ≤ R := fun j hj => by
    rw [pC]; have := ys_mono.monotone (show pc j ≤ s - 1 by have := hpc j hj; omega); omega
  obtain ⟨x, hF, -, -, hx3, hvac⟩ := Stage.stage_max (q := q) (R := R) (T := T) (P := P)
    (m := ys (s - l)) (cb := ys (s - 1)) (b := b) (p := p) hd1 hd1l
    (fun j hj => by
      rw [pC]
      have := hd1b j hj
      have h1 : min (pc j) (s - l) ≤ min (ys (pc j)) (ys (s - l)) := min_le_min (ys_ge _) (ys_ge _)
      have h2 : ((min (pc j) (s - l) : ℕ) : ℤ) ≤ ((min (ys (pc j)) (ys (s - l)) : ℕ) : ℤ) := by
        exact_mod_cast h1
      omega)
    (fun r hr => by
      rw [pT r hr]; exact ⟨ys_mono.monotone (hpb r hr).1, ys_R _ (hpb r hr).2⟩)
    (fun r hr => by rw [pT r (by omega), pT (r + 1) hr]; exact ys_mono.monotone (hpbm r hr))
    (fun j hj => by
      rw [pC]
      exact ⟨ys_mono.monotone (by have := hpc j hj; omega), ys_R _ (by have := hpc j hj; omega)⟩)
    (le_trans hbm (ys_ge _)) hbP G'
  set Ws := q + (R + T + P - b) + Stage.gk q R G' with hWs
  have hWsle : Ws ≤ q + (X0 + K') := by omega
  have hWsW : Ws ≤ W := by omega
  have hposW : ∀ i < T + P, x i < Ws := fun i hi => (hF.pos i hi).2
  have hsumlt : ∀ i < T + P, x i + p i + h + 2 ≤ Ws + R := fun i hi => by
    have := hF.up i hi; omega
  have hsumW : ∀ i < T + P, x i + p i < W + y := fun i hi => by have := hsumlt i hi; omega
  have hshW : sh → Ws + R ≤ y + h + 1 := fun hs' => by
    have h1 : K' + (H - y) = K := by simp only [hK', if_pos hs']; omega
    have := hs'.2
    omega
  have hsumG : ∀ i < T + P, x i + p i ∉ G := fun i hi hG => by
    by_cases hin : x i + p i ∈ G'
    · exact hF.avoid i hi hin
    · obtain ⟨hs', hyz, -⟩ := hGG' _ hG hin
      have := hshW hs'; have := hsumlt i hi; omega
  -- ranks of the centres by position
  set rk : ℕ → ℕ := fun j => #((range P).filter (fun j' => x (T + j') < x (T + j))) with hrk
  have hcinj : ∀ j < P, ∀ j' < P, x (T + j) = x (T + j') → j = j' := fun j hj j' hj' e => by
    have := hF.inj (T + j) (by omega) (T + j') (by omega) e; omega
  have rk_lt_of : ∀ j < P, ∀ j' < P, x (T + j) < x (T + j') → rk j < rk j' := fun j hj j' hj' hlt => by
    apply card_lt_card
    refine (ssubset_iff_of_subset fun a ha => ?_).2 ⟨j, ?_, ?_⟩
    · simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.trans hlt⟩
    · simp only [mem_filter, mem_range]; exact ⟨hj, hlt⟩
    · simp
  have hrkE : IsEnum (range P) rk := by
    refine ⟨fun j hj => ?_, fun j hj j' hj' e => ?_⟩
    · rw [card_range]
      have : (range P).filter (fun j' => x (T + j') < x (T + j)) ⊆ (range P).erase j :=
        fun a ha => by
          simp only [mem_filter] at ha
          exact mem_erase.2 ⟨fun e' => by rw [e'] at ha; exact lt_irrefl _ ha.2, ha.1⟩
      have := card_le_card this
      rw [card_erase_of_mem hj, card_range] at this
      have := mem_range.1 hj
      show #((range P).filter (fun j' => x (T + j') < x (T + j))) < P; omega
    · rw [mem_range] at hj hj'
      by_contra hne
      rcases lt_trichotomy (x (T + j)) (x (T + j')) with h1 | h1 | h1
      · have := rk_lt_of j hj j' hj' h1; omega
      · exact hne (hcinj j hj j' hj' h1)
      · have := rk_lt_of j' hj' j hj h1; omega
  have hJ : ∀ j < P, #((range P).filter (fun j' => x (T + j) < x (T + j'))) + rk j + 1 = P := by
    intro j hj
    have h1 := card_filter_add_card_filter_not (s := range P) (fun j' => x (T + j') < x (T + j))
    have h2 : (range P).filter (fun j' => ¬ x (T + j') < x (T + j)) =
        insert j ((range P).filter (fun j' => x (T + j) < x (T + j'))) := by
      ext a
      simp only [mem_filter, mem_insert, mem_range, not_lt]
      constructor
      · rintro ⟨ha, hle⟩
        by_cases e : a = j
        · exact Or.inl e
        · right; refine ⟨ha, lt_of_le_of_ne hle fun e' => e (hcinj a ha j hj e'.symm)⟩
      · rintro (rfl | ⟨ha, hlt⟩)
        · exact ⟨hj, le_rfl⟩
        · exact ⟨ha, hlt.le⟩
    rw [h2, card_insert_of_notMem (by simp), card_range] at h1
    show _ + #((range P).filter (fun j' => x (T + j') < x (T + j))) + 1 = P
    omega
  obtain ⟨d2, hd2ok, hd2l, hd2b⟩ := hd2 (fun i => rk (lc' i))
    (fun i hi => by have := hrkE.lt _ (mem_range.2 (hlc i hi)); rwa [card_range] at this)
    (fun a ha => by
      obtain ⟨j, hj, hja⟩ := hrkE.surj (show a < #(range P) by rwa [card_range])
      obtain ⟨i, hi, hij⟩ := hlcs j (mem_range.1 hj)
      exact ⟨i, hi, by simp only [hij, hja]⟩)
  -- leaf lists
  set e : ℕ := if cont then 1 else 0 with he
  set S : Finset ℕ := (range P).image (fun j => x (T + j) + p (T + j)) with hS
  let Λ : ℕ → Finset ℕ := fun i => (Ico R (H + e)).filter
    (fun r => r ≠ y ∧ x (T + lc' i) + r ∉ G ∧ x (T + lc' i) + r ∉ S ∧ x (T + lc' i) + r < W + y)
  have hcnt : ∀ i < D, (D : ℤ) + d2.getD i 0 ≤ #(Λ i) := by
    intro i hi
    set j0 := lc' i with hj0
    have hj0P := hlc i hi
    set x0 := x (T + j0) with hx0
    set later := (range P).filter (fun j => x0 < x (T + j)) with hlater
    set cx := (range P).filter (fun j => x0 < x (T + j) ∧ x (T + j) + p (T + j) < x0 + R) with hcx
    set gx := G.filter (fun z => R ≤ z ∧ z < x0 + R) with hgx
    have fc := filt_countM R (H + e) y x0 (W + y) G S
    have hyc : #((Ico R (H + e)).filter (· = y)) ≤ e := by
      cases hcont : cont
      · rw [hu hcont]; simp only [he, hcont]
        have : (Ico R (H + 0)).filter (· = H) = ∅ := filter_eq_empty_iff.2 fun r hr => by
          simp only [mem_Ico] at hr; omega
        rw [if_neg (by simp), this]; simp
      · simp only [he, hcont, if_pos]
        exact (card_le_card (show (Ico R (H + 1)).filter (· = y) ⊆ {y} from fun r hr => by
          simp only [mem_filter] at hr; simp [hr.2])).trans (by simp)
    have hSf : #(S.filter (x0 + R ≤ ·)) + #cx ≤ #later := by
      have hsub : S.filter (x0 + R ≤ ·) ⊆
          (later.filter (fun j => ¬ x (T + j) + p (T + j) < x0 + R)).image
            (fun j => x (T + j) + p (T + j)) := fun z hz => by
        simp only [hS, mem_filter, mem_image, mem_range] at hz
        obtain ⟨⟨j, hj, rfl⟩, hle⟩ := hz
        refine mem_image.2 ⟨j, ?_, rfl⟩
        simp only [hlater, mem_filter, mem_range]
        refine ⟨⟨hj, ?_⟩, by omega⟩
        by_contra hn
        have := pCR j hj; omega
      have c1 := (card_le_card hsub).trans card_image_le
      have c2 := card_filter_add_card_filter_not (s := later)
        (fun j => x (T + j) + p (T + j) < x0 + R)
      have e1 : later.filter (fun j => x (T + j) + p (T + j) < x0 + R) = cx := by
        rw [hlater, hcx, filter_filter]
      rw [e1] at c2
      omega
    have hGf : #(G.filter (x0 + R ≤ ·)) + #(G.filter (· < R)) + #gx ≤ K := by
      have d1 : Disjoint (G.filter (x0 + R ≤ ·)) (G.filter (· < R)) :=
        disjoint_left.2 fun z h1 h2 => by simp only [mem_filter] at h1 h2; omega
      have d2 : Disjoint (G.filter (x0 + R ≤ ·) ∪ G.filter (· < R)) gx :=
        disjoint_left.2 fun z h1 h2 => by simp only [hgx, mem_union, mem_filter] at h1 h2; omega
      have := card_union_of_disjoint d1
      have := card_union_of_disjoint d2
      have := card_le_card (union_subset (union_subset (filter_subset (x0 + R ≤ ·) G)
        (filter_subset (· < R) G)) (show gx ⊆ G from filter_subset _ G))
      omega
    have hx0W : x0 < Ws := hposW (T + j0) (by omega)
    have hcr := credits (P := P) (h := h) (g := g) (R := R) (Ws := Ws) (W := W) (H := H) (y := y)
      (x0 := x0) (j0 := j0) (δ := H + e - (W + y - x0)) (G := G) (xc := fun j => x (T + j))
      (pv := fun j => p (T + j)) hj0P rfl hcinj (fun j hj => hposW (T + j) (by omega)) hWsW
      (fun j hj => pCR j hj) (fun j hj => by have := hF.low (T + j) (by omega); omega)
      (by
        obtain ⟨em, hem, hmax⟩ := exists_max_image ((range P).filter (fun e' => x (T + e') ≤ x0))
          (fun e' => p (T + e')) ⟨j0, mem_filter.2 ⟨mem_range.2 hj0P, le_rfl⟩⟩
        obtain ⟨hemP, hemx⟩ := mem_filter.1 hem
        refine ⟨em, mem_range.1 hemP, hemx, fun X hX1 hX2 hXv => ?_⟩
        rcases hvac j0 hj0P em (mem_range.1 hemP) hemx
          (fun e' he' hle => hmax e' (mem_filter.2 ⟨mem_range.2 he', hle⟩)) X hX1 hX2
          (fun i' hi' => by
            by_cases hT : i' < T
            · have := (hx3 i' hT j0 hj0P).1; omega
            · obtain ⟨j', rfl⟩ : ∃ j', i' = T + j' := ⟨i' - T, by omega⟩
              exact hXv j' (by omega)) with hG | hs'
        · exact Or.inl (hG'sub hG)
        · exact Or.inr hs')
      (fun hd => by
        have hcont : cont = true := by
          cases hc' : cont
          · have := hu hc'; simp only [he, hc', Bool.false_eq_true, ↓reduceIte] at hd; omega
          · rfl
        have hns : ¬ sh := fun hs' => by
          have h1 : K' + (H - y) = K := by simp only [hK', if_pos hs']; omega
          simp only [he, hcont, ↓reduceIte] at hd; omega
        simp only [hsh, hcont, true_and, not_lt] at hns
        obtain ⟨h1, h2⟩ := hc hcont
        simp only [he, hcont, ↓reduceIte] at hd ⊢
        refine ⟨by omega, hRy, hyH, by omega, hyG⟩)
      hg
    replace hcr : H + e - (W + y - x0) + min g #later ≤ #gx + #cx := hcr
    have hJ0 : #later + rk j0 + 1 = P := hJ j0 hj0P
    have hd : d2.getD i 0 ≤ ((min (rk j0) (P - 1 - g) : ℕ) : ℤ) - c := hd2b i hi
    have hmin3 : (min (rk j0) (P - 1 - g) : ℕ) ≤ P - 1 - g := min_le_right _ _
    have hmin4 : (min (rk j0) (P - 1 - g) : ℕ) ≤ rk j0 := min_le_left _ _
    have hmg1 : min g #later ≤ g := min_le_left _ _
    have hmg2 : min g #later ≤ #later := min_le_right _ _
    have hmg3 : min g #later = g ∨ min g #later = #later := by omega
    have he1 : e ≤ 1 := by simp only [he]; split_ifs <;> omega
    have key : D + min (rk j0) (P - 1 - g) - c ≤ #(Λ i) := by
      show D + min (rk j0) (P - 1 - g) - c ≤ #((Ico R (H + e)).filter (fun r => r ≠ y ∧
        x0 + r ∉ G ∧ x0 + r ∉ S ∧ x0 + r < W + y))
      omega
    have : ((D + min (rk j0) (P - 1 - g) - c : ℕ) : ℤ) ≤ #(Λ i) := by exact_mod_cast key
    have : ((D + min (rk j0) (P - 1 - g) - c : ℕ) : ℤ) ≥
        (D : ℤ) + ((min (rk j0) (P - 1 - g) : ℕ) : ℤ) - c := by push_cast; omega
    omega
  obtain ⟨lp, hlp, hlpi⟩ := Stage.list_pick hd2ok hd2l Λ (fun i => x (T + lc' i)) hcnt
  have hΛ : ∀ i < D, R ≤ lp i ∧ lp i < H + e ∧ lp i ≠ y ∧ x (T + lc' i) + lp i ∉ G ∧
      x (T + lc' i) + lp i ∉ S ∧ x (T + lc' i) + lp i < W + y := fun i hi => by
    have := hlp i hi
    simp only [Λ, mem_filter, mem_Ico] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
  have hRH : R ≤ H := hRy.trans hyH
  refine ⟨ys, x, lp, ?_, ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_,
    fun i hi => (hΛ i hi).2.2.1⟩, ⟨fun j hj => absurd hj (Nat.not_lt_zero _),
    fun i hi => ?_, fun r hr => ?_, fun i hi => by
      have := (hΛ i hi).2.2.2.2.2; beta_reduce; omega⟩⟩
  · refine ⟨fun r hr => ?_, fun i hi => by have := hlc i hi; omega,
      fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_,
      fun i hi i' hi' e' => ys_mono.injective e', fun i _ => ys_G i,
      fun i hi l hl => (ys_R i hi).trans_le (hΛ l hl).1, fun i hi r hr => ?_,
      fun r hr => ?_, fun r hr r' hr' e' => hF.inj r hr r' hr' e',
      fun r hr r' hr' e' => hF.sinj r hr r' hr' e', fun r hr => hsumG r hr,
      fun r hr l hl => ?_, fun l hl => ?_, fun l hl l' hl' e' => ?_, fun l hl l' hl' e' => ?_,
      fun l hl => by rw [Nat.add_comm]; exact (hΛ l hl).2.2.2.1⟩
    · show (if r < T then pb r else pc (r - T)) < L
      split_ifs with h'
      · exact (hpb r h').2
      · have := hpc (r - T) (by omega); omega
    · have := ys_R i hi; omega
    · have := hF.low r hr; have := ys_R i hi
      show ys i < x r + p r; omega
    · obtain ⟨h1, -⟩ := hF.pos r hr
      exact ⟨h1, by have := hposW r hr; omega⟩
    · show x r + p r ≠ lp l + x (T + lc' l)
      have hl' := hΛ l hl
      by_cases hT : r < T
      · have := (hx3 r hT (lc' l) (hlc l hl)).2; have := pCR (lc' l) (hlc l hl); omega
      · obtain ⟨j, rfl⟩ : ∃ j, r = T + j := ⟨r - T, by omega⟩
        intro e'
        exact hl'.2.2.2.2.1 (by
          rw [hS, mem_image]
          exact ⟨j, mem_range.2 (by omega), by rw [e', Nat.add_comm]⟩)
    · have := (hΛ l hl).2.1; omega
    · by_contra hne; exact (hlpi l hl l' hl' hne).1 e'
    · by_contra hne; exact (hlpi l hl l' hl' hne).2 (by beta_reduce at e' ⊢; omega)
  · have := ys_R i hi; omega
  · have := ys_R i hi; omega
  · exact hsumW r hr

namespace Scr

theorem getD_map_range (f : ℕ → ℤ) {n i : ℕ} (hi : i < n) : ((List.range n).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

/-- `ListOK` is invariant under reindexing the rows by a bijection of `range n`. -/
theorem listOK_reindex {d : List ℤ} (hd : ListOK d) {σ : ℕ → ℕ} (hσ : IsEnum (range d.length) σ) :
    ListOK ((List.range d.length).map (fun i => d.getD (σ i) 0)) := by
  intro L w hL
  set n := d.length with hn
  have hτ : ∀ k < n, finv (range n) σ 0 k < n ∧ σ (finv (range n) σ 0 k) = k := fun k hk => by
    have := finv_spec hσ 0 (show k < #(range n) by rw [card_range]; exact hk)
    exact ⟨mem_range.1 this.1, this.2⟩
  have hστ : ∀ i < n, finv (range n) σ 0 (σ i) = i := fun i hi => finv_e hσ 0 (mem_range.2 hi)
  have hσlt : ∀ i < n, σ i < n := fun i hi => by
    have := hσ.lt i (mem_range.2 hi); rwa [card_range] at this
  simp only [List.length_map, List.length_range] at hL ⊢
  obtain ⟨x', hx', hd'⟩ := hd (fun k => L (finv (range n) σ 0 k)) (fun k => w (finv (range n) σ 0 k))
    (fun k hk => by
      have h1 := hL _ (hτ k hk).1
      rw [getD_map_range _ (hτ k hk).1, (hτ k hk).2] at h1
      exact h1)
  refine ⟨fun i => x' (σ i), fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · have := hx' (σ i) (hσlt i hi); rwa [hστ i hi] at this
  · have hne : σ i ≠ σ j := fun e => hij (hσ.inj i (mem_range.2 hi) j (mem_range.2 hj) e)
    have := hd' (σ i) (hσlt i hi) (σ j) (hσlt j hj) hne
    rw [hστ i hi, hστ j hj] at this
    exact this

/-- **The last test of case M** (`source-18b/zerop/stage.tex` l.272–275): for any assignment of
the `D = P + e` leaf rows to ranks hitting every rank, the `cut` saving without the mean option
passes on `min(rank, P - 1 - g)`. -/
theorem last_ranks {D P e g : ℕ} (hD : D = P + e) (hg : g + 1 ≤ P) (rk : ℕ → ℕ)
    (hrk : ∀ i < D, rk i < P) (hne : ∀ a < P, ∃ i < D, rk i = a) :
    ∃ d2 : List ℤ, ListOK d2 ∧ d2.length = D ∧ ∀ i < D, d2.getD i 0 ≤
      ((min (rk i) (P - 1 - g) : ℕ) : ℤ) - (cutR D P (P - 1 - g) false : ℕ) := by
  classical
  set c := cutR D P (P - 1 - g) false
  set w := (cutV D P (P - 1 - g) false).map (· - (c : ℤ)) with hw
  have hwl : w.length = D := by simp [hw, cutV_len]
  have hwok : ListOK w := (cutR_spec D P (P - 1 - g) false).1
  set σ := enumOf (range D) rk with hσ
  have hσE : IsEnum (range D) σ := enumOf_enum (range D) rk
  have hσE' : IsEnum (range w.length) σ := by rw [hwl]; exact hσE
  refine ⟨(List.range w.length).map (fun i => w.getD (σ i) 0), listOK_reindex hwok hσE', by simp [hwl],
    fun i hi => ?_⟩
  have hσi : σ i < D := by have := hσE.lt i (mem_range.2 hi); rwa [card_range] at this
  rw [hwl, getD_map_range _ hi, getD_map_sub _ _ (by rw [cutV_len]; exact hσi), cutV_getD hσi]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- σ i ≤ rk i + e
  have hA : #((range D).filter (σ · < σ i + 1)) = σ i + 1 := hσE.card_filter_lt (by
    rw [card_range]; omega)
  have hsub : (range D).filter (σ · < σ i + 1) ⊆ (range D).filter (fun i' => rk i' ≤ rk i) :=
    fun i' hi' => by
      simp only [mem_filter, mem_range] at hi' ⊢
      refine ⟨hi'.1, ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi'.2) with h | h
      · exact enumOf_le (S := range D) (κ := rk) (mem_range.2 hi'.1) (mem_range.2 hi) h
      · rw [hσE.inj i' (mem_range.2 hi'.1) i (mem_range.2 hi) h]
  have hup : P - 1 - rk i ≤ #((range D).filter (fun i' => ¬ rk i' ≤ rk i)) := by
    have : Ioo (rk i) P ⊆ ((range D).filter (fun i' => ¬ rk i' ≤ rk i)).image rk := fun a ha => by
      rw [mem_Ioo] at ha
      obtain ⟨i', hi', e'⟩ := hne a ha.2
      exact mem_image.2 ⟨i', mem_filter.2 ⟨mem_range.2 hi', by omega⟩, e'⟩
    have := (card_le_card this).trans card_image_le
    rw [Nat.card_Ioo] at this; omega
  have hpart := card_filter_add_card_filter_not (s := range D) (fun i' => rk i' ≤ rk i)
  rw [card_range] at hpart
  have := card_le_card hsub
  have := hrk i hi
  have key : σ i + P - D ≤ rk i := by omega
  have : ((σ i + P - D : ℕ) : ℤ) ≤ (rk i : ℤ) := by exact_mod_cast key
  push_cast [Nat.cast_min]
  omega

/-- The vector of `pureR`. -/
def pureV (s l p : ℕ) : List ℤ := (List.range p).map fun i =>
  min ((s - l : ℕ) : ℤ) ((((i + 1) * (s - l) - 1) / (p - l) : ℕ) : ℤ)

theorem pureV_getD {s l p i : ℕ} (hi : i < p) : (pureV s l p).getD i 0 =
    min ((s - l : ℕ) : ℤ) ((((i + 1) * (s - l) - 1) / (p - l) : ℕ) : ℤ) := getD_map_range _ hi

/-- **`pureR` is sound** and at most `s - ℓ`. -/
theorem pureR_spec (s l p : ℕ) :
    ListOK ((pureV s l p).map (· - ((pureR s l p : ℕ) : ℤ))) ∧ pureR s l p ≤ s - l := by
  have hnn : ∀ x ∈ pureV s l p, 0 ≤ x := fun x hx => by
    simp only [pureV, List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact le_min (by positivity) (by positivity)
  have hle : ∀ x ∈ pureV s l p, x ≤ ((s - l : ℕ) : ℤ) := fun x hx => by
    simp only [pureV, List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact min_le_left _ _
  have nonneg0 : ListOK ((pureV s l p).map (· - ((0 : ℕ) : ℤ))) := listOK_nonneg fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; simpa using hnn y hy
  unfold pureR
  split_ifs with h0
  · exact ⟨nonneg0, Nat.zero_le _⟩
  · set k := (sumZ (pureV s l p)).toNat / p
    obtain ⟨hk, hor⟩ := downOK_spec (pureV s l p) k
    refine ⟨?_, hk.trans ?_⟩
    · rcases hor with h | h
      · show ListOK ((pureV s l p).map (· - ((downOK (pureV s l p) k : ℕ) : ℤ)))
        rw [h]; exact nonneg0
      · refine okL_sound ?_ h
        rw [List.pairwise_map]
        unfold pureV
        rw [List.pairwise_map]
        refine List.Pairwise.imp (fun {a b} (hab : a < b) => ?_) List.pairwise_lt_range
        have : ((a + 1) * (s - l) - 1) / (p - l) ≤ ((b + 1) * (s - l) - 1) / (p - l) :=
          Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) _)
        have : ((((a + 1) * (s - l) - 1) / (p - l) : ℕ) : ℤ) ≤ ((((b + 1) * (s - l) - 1) / (p - l) : ℕ) : ℤ) := by
          exact_mod_cast this
        have := min_le_min (le_refl ((s - l : ℕ) : ℤ)) this
        linarith
    · have hs : sumZ (pureV s l p) ≤ p * ((s - l : ℕ) : ℤ) := by
        rw [sumZ_eq]
        have := List.sum_le_card_nsmul (pureV s l p) _ hle
        simpa [pureV] using this
      have hs0 : 0 ≤ sumZ (pureV s l p) := by rw [sumZ_eq]; exact List.sum_nonneg hnn
      have : (sumZ (pureV s l p)).toNat ≤ p * (s - l) := by
        have : ((p * (s - l) : ℕ) : ℤ) = p * ((s - l : ℕ) : ℤ) := by push_cast; ring
        omega
      exact Nat.div_le_of_le_mul this

end Scr

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- **Lemma 1 at the tree for any core**: a forced slot at `(X0 + 1, t + B + 1)` and the terminal
profile `(X0, t + B)`. -/
theorem lemma1_core (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {X0 B L N D t : ℕ} {pp lc : ℕ → ℕ} (hC : CoreP X0 B L N D pp lc) (hX : 1 ≤ X0)
    {eD eP eG eL : V → ℕ} (he : Enum T u t L N D pp lc eD eP eG eL) :
    Slot T.par col (shortT T u) u (X0 + 1) (t + B + 1) true ∧
    UProf T.par col (shortT T u) u X0 (t + B) := by
  refine ⟨fun q Z => ?_, fun q Z _ => ?_⟩
  · obtain ⟨dl, yp, xp, lp, y, W, lam, hl, hne, hlt, hW, hyZ, hWa, hyb, hlam⟩ := slotC hC hX t q Z
    obtain ⟨pos, hfit, hne', hlt'⟩ := bridge T col hcol u hl eD eP eG eL he.hD he.hDi he.hP he.hPi
      he.hG he.hGi he.hL he.hLi
    exact ⟨pos, y, W, lam, hW, hfit, hne' y hne, hlt' _ hlt, hyZ, hWa, hyb, fun _ => hlam⟩
  · obtain ⟨dl, yp, xp, lp, hl⟩ := profC hC t q Z
    obtain ⟨pos, hfit, -, -⟩ := bridge T col hcol u hl eD eP eG eL he.hD he.hDi he.hP he.hPi
      he.hG he.hGi he.hL he.hLi
    exact ⟨pos, hfit⟩

open Classical

/-! ### The orders of case M -/

/-- Pure height-two parents (only centres). -/
noncomputable def pureP (u : V) : Finset V := (sch T u).filter (· ∉ mixd T u)

noncomputable def mR1 (u : V) : V → ℕ := enumOf (pureP T u) fun c => #(T.ch c)
noncomputable def mR2 (u : V) : V → ℕ := enumOf (mixd T u) fun _ => (0 : ℕ)
noncomputable def mR3 (u : V) : V → ℕ := enumOf (hch T u) fun _ => (0 : ℕ)

/-- Parent order of case M: pure parents by centre count, mixed parents, height-one parents. -/
noncomputable def mP (u v : V) : ℕ :=
  if v ∈ pureP T u then mR1 T u v
  else if v ∈ mixd T u then (s2 T u - #(mixd T u)) + mR2 T u v
  else s2 T u + mR3 T u v

noncomputable def mC (u : V) : V → ℕ := enumOf (cents T u) fun w => mP T u (T.par w)
noncomputable def mB (u : V) : V → ℕ :=
  enumOf (bareG T u) fun w => #(hch T u) + s2 T u - mP T u (T.par w)
noncomputable def mG (u w : V) : ℕ := if w ∈ bareG T u then mB T u w else #(bareG T u) + mC T u w
noncomputable def mL (u : V) : V → ℕ := enumOf (fLv T u) fun _ => (0 : ℕ)

noncomputable def mpb (u : V) (r : ℕ) : ℕ := mP T u (T.par (finv (bareG T u) (mB T u) u r))
noncomputable def mpc (u : V) (j : ℕ) : ℕ := mP T u (T.par (finv (cents T u) (mC T u) u j))
noncomputable def mlc (u : V) (i : ℕ) : ℕ := mC T u (T.par (finv (fLv T u) (mL T u) u i))

theorem mixd_sub (u : V) : mixd T u ⊆ sch T u := filter_subset _ _
theorem pureP_sub (u : V) : pureP T u ⊆ sch T u := filter_subset _ _

theorem card_pureP (u : V) : #(pureP T u) + #(mixd T u) = s2 T u := by
  have := card_filter_add_card_filter_not (s := sch T u) (· ∈ mixd T u)
  have e : (sch T u).filter (· ∈ mixd T u) = mixd T u := by
    ext c; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mixd_sub T u h, h⟩⟩
  rw [e] at this; unfold pureP; rw [Nat.add_comm]; exact this

theorem mR1_lt {u c : V} (h : c ∈ pureP T u) : mR1 T u c < #(pureP T u) := (enumOf_enum _ _).lt c h
theorem mR2_lt {u c : V} (h : c ∈ mixd T u) : mR2 T u c < #(mixd T u) := (enumOf_enum _ _).lt c h
theorem mR3_lt {u c : V} (h : c ∈ hch T u) : mR3 T u c < #(hch T u) := (enumOf_enum _ _).lt c h

theorem mP_pure {u c : V} (h : c ∈ pureP T u) : mP T u c = mR1 T u c := by simp only [mP, if_pos h]
theorem mP_mix {u c : V} (h : c ∈ mixd T u) : mP T u c = s2 T u - #(mixd T u) + mR2 T u c := by
  have : c ∉ pureP T u := fun h' => (mem_filter.1 h').2 h
  simp only [mP, if_neg this, if_pos h]
theorem mP_hch {u c : V} (h : c ∈ hch T u) : mP T u c = s2 T u + mR3 T u c := by
  have h1 : c ∉ pureP T u := fun h' => Finset.disjoint_left.1 (hch_sch_disj T u) h (pureP_sub T u h')
  have h2 : c ∉ mixd T u := fun h' => Finset.disjoint_left.1 (hch_sch_disj T u) h (mixd_sub T u h')
  simp only [mP, if_neg h1, if_neg h2]

theorem sch_cases {u c : V} (h : c ∈ sch T u) : c ∈ pureP T u ∨ c ∈ mixd T u := by
  by_cases hm : c ∈ mixd T u
  · exact Or.inr hm
  · exact Or.inl (mem_filter.2 ⟨h, hm⟩)

theorem mP_lt_s {u c : V} (h : c ∈ sch T u) : mP T u c < s2 T u := by
  have := card_pureP T u
  rcases sch_cases T h with h' | h'
  · rw [mP_pure T h']; have := mR1_lt T h'; omega
  · rw [mP_mix T h']; have := mR2_lt T h'; omega

theorem mP_lt {u v : V} (hv : v ∈ pars T u) : mP T u v < #(hch T u) + s2 T u := by
  rcases mem_union.1 ((pars_eq T u) ▸ hv) with h | h
  · rw [mP_hch T h]; have := mR3_lt T h; omega
  · have := mP_lt_s T h; omega

theorem mP_inj {u : V} {v w : V} (hv : v ∈ pars T u) (hw : w ∈ pars T u)
    (h : mP T u v = mP T u w) : v = w := by
  have hc := card_pureP T u
  have i1 : ∀ v ∈ pureP T u, ∀ w ∈ pureP T u, mR1 T u v = mR1 T u w → v = w := (enumOf_enum _ _).inj
  have i2 : ∀ v ∈ mixd T u, ∀ w ∈ mixd T u, mR2 T u v = mR2 T u w → v = w := (enumOf_enum _ _).inj
  have i3 : ∀ v ∈ hch T u, ∀ w ∈ hch T u, mR3 T u v = mR3 T u w → v = w := (enumOf_enum _ _).inj
  have cls : ∀ v ∈ pars T u, v ∈ pureP T u ∨ v ∈ mixd T u ∨ v ∈ hch T u := fun v hv => by
    rcases mem_union.1 ((pars_eq T u) ▸ hv) with h | h
    · exact Or.inr (Or.inr h)
    · rcases sch_cases T h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
  rcases cls v hv with a | a | a <;> rcases cls w hw with b | b | b
  · rw [mP_pure T a, mP_pure T b] at h; exact i1 v a w b h
  · rw [mP_pure T a, mP_mix T b] at h; have := mR1_lt T a; omega
  · rw [mP_pure T a, mP_hch T b] at h; have := mR1_lt T a; omega
  · rw [mP_mix T a, mP_pure T b] at h; have := mR1_lt T b; omega
  · rw [mP_mix T a, mP_mix T b] at h; exact i2 v a w b (by omega)
  · rw [mP_mix T a, mP_hch T b] at h; have := mR2_lt T a; omega
  · rw [mP_hch T a, mP_pure T b] at h; have := mR1_lt T b; omega
  · rw [mP_hch T a, mP_mix T b] at h; have := mR2_lt T b; omega
  · rw [mP_hch T a, mP_hch T b] at h; exact i3 v a w b (by omega)

/-- The parent of a bare grandchild is height-one or mixed. -/
theorem bare_par {u w : V} (hw : w ∈ bareG T u) : T.par w ∈ hch T u ∨ T.par w ∈ mixd T u := by
  obtain ⟨hp, hwc, -⟩ := gS_par T (bare_gS T hw)
  rcases mem_union.1 ((pars_eq T u) ▸ hp) with h | h
  · exact Or.inl h
  · exact Or.inr ((mem_mixd T).2 ⟨h, w, hwc, (mem_filter.1 hw).2⟩)

theorem mP_bare {u w : V} (hw : w ∈ bareG T u) :
    s2 T u - #(mixd T u) ≤ mP T u (T.par w) ∧ mP T u (T.par w) < #(hch T u) + s2 T u := by
  have := card_pureP T u
  rcases bare_par T hw with h | h
  · rw [mP_hch T h]; have := mR3_lt T h; omega
  · rw [mP_mix T h]; have := mR2_lt T h; omega

theorem mB_lt {u w : V} (hw : w ∈ bareG T u) : mB T u w < #(bareG T u) :=
  (enumOf_enum (bareG T u) _).lt w hw
theorem mC_lt {u w : V} (hw : w ∈ cents T u) : mC T u w < #(cents T u) :=
  (enumOf_enum (cents T u) _).lt w hw

theorem mpb_eq {u w : V} (hw : w ∈ bareG T u) : mpb T u (mB T u w) = mP T u (T.par w) := by
  unfold mpb; rw [finv_e (S := bareG T u) (e := mB T u) (enumOf_enum _ _) u hw]
theorem mpc_eq {u w : V} (hw : w ∈ cents T u) : mpc T u (mC T u w) = mP T u (T.par w) := by
  unfold mpc; rw [finv_e (S := cents T u) (e := mC T u) (enumOf_enum _ _) u hw]
theorem mlc_eq {u x : V} (hx : x ∈ fLv T u) : mlc T u (mL T u x) = mC T u (T.par x) := by
  unfold mlc; rw [finv_e (S := fLv T u) (e := mL T u) (enumOf_enum _ _) u hx]

theorem mG_bare {u w : V} (hw : w ∈ bareG T u) : mG T u w = mB T u w := by
  simp only [mG, if_pos hw]
theorem mG_cent {u w : V} (hw : w ∈ cents T u) : mG T u w = #(bareG T u) + mC T u w := by
  simp only [mG, if_neg (cent_not_bare T hw)]

/-- The enumerations of case M realise the row data. -/
theorem enum_max (u : V) :
    Enum T u (tLv T u) (#(hch T u) + s2 T u) (#(bareG T u) + #(cents T u)) #(fLv T u)
      (fun r => if r < #(bareG T u) then mpb T u r else mpc T u (r - #(bareG T u)))
      (fun i => #(bareG T u) + mlc T u i) (oD T u) (mP T u) (mG T u) (mL T u) where
  hD v hv := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
  hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
  hP v hv := mP_lt T hv
  hPi v hv w hw h := mP_inj T hv hw h
  hG w hw := by
    by_cases hb : w ∈ bareG T u
    · have := mB_lt T hb
      rw [mG_bare T hb, if_pos this, mpb_eq T hb]
      exact ⟨by omega, rfl⟩
    · have hc := bare_or_cent T hw hb
      have := mC_lt T hc
      rw [mG_cent T hc, if_neg (by omega), Nat.add_sub_cancel_left, mpc_eq T hc]
      exact ⟨by omega, rfl⟩
  hGi v hv w hw h := by
    have iB : ∀ v ∈ bareG T u, ∀ w ∈ bareG T u, mB T u v = mB T u w → v = w :=
      (enumOf_enum (bareG T u) _).inj
    have iC : ∀ v ∈ cents T u, ∀ w ∈ cents T u, mC T u v = mC T u w → v = w :=
      (enumOf_enum (cents T u) _).inj
    by_cases hbv : v ∈ bareG T u <;> by_cases hbw : w ∈ bareG T u
    · rw [mG_bare T hbv, mG_bare T hbw] at h; exact iB v hbv w hbw h
    · have hcw := bare_or_cent T hw hbw
      have := mB_lt T hbv
      rw [mG_bare T hbv, mG_cent T hcw] at h; omega
    · have hcv := bare_or_cent T hv hbv
      have := mB_lt T hbw
      rw [mG_cent T hcv, mG_bare T hbw] at h; omega
    · have hcv := bare_or_cent T hv hbv
      have hcw := bare_or_cent T hw hbw
      rw [mG_cent T hcv, mG_cent T hcw] at h; exact iC v hcv w hcw (by omega)
  hL x hx := ⟨(enumOf_enum (fLv T u) _).lt x hx, by rw [mlc_eq T hx, mG_cent T (fLv_cent T hx)]⟩
  hLi := (enumOf_enum (fLv T u) _).inj

theorem pure_cent {u c w : V} (hc : c ∈ pureP T u) (hw : w ∈ T.ch c) : w ∈ cents T u := by
  obtain ⟨hs, hm⟩ := mem_filter.1 hc
  obtain ⟨hcu, -, h3⟩ := (mem_sch T).1 hs
  refine mem_filter.2 ⟨(mem_gS T).2 ⟨c, hcu, h3, hw⟩, fun h0 => hm ((mem_mixd T).2 ⟨hs, w, hw, h0⟩)⟩

theorem mpb_rng (u : V) {r : ℕ} (hr : r < #(bareG T u)) :
    s2 T u - #(mixd T u) ≤ mpb T u r ∧ mpb T u r < #(hch T u) + s2 T u :=
  mP_bare T (finv_spec (S := bareG T u) (e := mB T u) (enumOf_enum _ _) u hr).1

theorem mpb_mono (u : V) {r : ℕ} (hr : r + 1 < #(bareG T u)) : mpb T u (r + 1) ≤ mpb T u r := by
  have h := rows_mono (S := bareG T u) (κ := fun w => #(hch T u) + s2 T u - mP T u (T.par w)) u
    (show r ≤ r + 1 by omega) hr
  have a := mpb_rng T u (show r < #(bareG T u) by omega)
  have b := mpb_rng T u hr
  unfold mpb at a b ⊢
  unfold mB at a b ⊢
  omega

theorem mpc_lt (u : V) {j : ℕ} (hj : j < #(cents T u)) : mpc T u j < s2 T u :=
  mP_lt_s T (par_cent T (finv_spec (S := cents T u) (e := mC T u) (enumOf_enum _ _) u hj).1)

theorem mpc_mono (u : V) {j j' : ℕ} (hjj : j ≤ j') (hj' : j' < #(cents T u)) :
    mpc T u j ≤ mpc T u j' :=
  rows_mono (S := cents T u) (κ := fun w => mP T u (T.par w)) u hjj hj'

theorem mlc_lt (u : V) {i : ℕ} (hi : i < #(fLv T u)) : mlc T u i < #(cents T u) :=
  mC_lt T (fLv_cent T (finv_spec (S := fLv T u) (e := mL T u) (enumOf_enum _ _) u hi).1)

theorem mlc_surj (u : V) {j : ℕ} (hj : j < #(cents T u)) : ∃ i < #(fLv T u), mlc T u i = j := by
  obtain ⟨hw, hwj⟩ := finv_spec (S := cents T u) (e := mC T u) (enumOf_enum _ _) u hj
  set w := finv (cents T u) (mC T u) u j
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 (mem_filter.1 hw).2
  have hxf : x ∈ fLv T u := by rw [fLv_eq]; exact mem_biUnion.2 ⟨w, hw, hx⟩
  refine ⟨mL T u x, (enumOf_enum (fLv T u) _).lt x hxf, ?_⟩
  rw [mlc_eq T hxf, ch_par T hx]; exact hwj

/-- Centres in the first `t` pure groups. -/
theorem pure_rows (u : V) {t : ℕ} (ht : t ≤ #(pureP T u)) :
    #((range #(cents T u)).filter (fun j => mpc T u j < t)) =
      ∑ c ∈ (pureP T u).filter (mR1 T u · < t), #(T.ch c) := by
  unfold mpc mC
  rw [card_rows (enumOf_enum (cents T u) _) u (fun w => mP T u (T.par w) < t), ← card_biUnion_ch]
  congr 1
  ext w
  simp only [mem_filter, mem_biUnion]
  constructor
  · rintro ⟨hw, hlt⟩
    have hs := par_cent T hw
    rcases sch_cases T hs with h | h
    · rw [mP_pure T h] at hlt
      exact ⟨T.par w, ⟨h, hlt⟩, (gS_par T (cent_gS T hw)).2.1⟩
    · rw [mP_mix T h] at hlt; have := card_pureP T u; omega
  · rintro ⟨c, ⟨hc, hlt⟩, hwc⟩
    refine ⟨pure_cent T hc hwc, ?_⟩
    rw [ch_par T hwc, mP_pure T hc]; exact hlt

theorem pure_sum (u : V) : ∑ c ∈ pureP T u, #(T.ch c) + #(mixd T u) ≤ #(cents T u) := by
  rw [← card_biUnion_ch]
  set B := (mixd T u).biUnion fun c => (T.ch c).filter (T.ch · ≠ ∅)
  have hB : #(mixd T u) ≤ #B := card_le_biUnion T _ _
    (fun c hc => by
      obtain ⟨-, h2, -⟩ := (mem_sch T).1 (mixd_sub T u hc)
      obtain ⟨w, hw, h1⟩ := (htGe_succ T).1 h2
      exact ⟨w, mem_filter.2 ⟨hw, (htGe_one T).1 h1⟩⟩)
    (fun _ _ => filter_subset _ _)
  have hd : Disjoint ((pureP T u).biUnion T.ch) B := disjoint_left.2 fun w h1 h2 => by
    obtain ⟨c, hc, hwc⟩ := mem_biUnion.1 h1
    obtain ⟨c', hc', hwc', -⟩ := by simpa only [B, mem_biUnion, mem_filter] using h2
    have := (ch_par T hwc).symm.trans (ch_par T hwc'); subst this
    exact (mem_filter.1 hc).2 hc'
  have hsub : (pureP T u).biUnion T.ch ∪ B ⊆ cents T u := union_subset
    (fun w hw => by obtain ⟨c, hc, hwc⟩ := mem_biUnion.1 hw; exact pure_cent T hc hwc)
    (fun w hw => by
      simp only [B, mem_biUnion, mem_filter] at hw
      obtain ⟨c, hc, hwc, hne⟩ := hw
      obtain ⟨hcu, -, h3⟩ := (mem_sch T).1 (mixd_sub T u hc)
      exact mem_filter.2 ⟨(mem_gS T).2 ⟨c, hcu, h3, hwc⟩, hne⟩)
  have := card_le_card hsub
  rw [card_union_of_disjoint hd] at this
  omega

/-- Prefix means of the pure groups (sorted by centre count). -/
theorem pure_pre (u : V) {t : ℕ} (ht : t ≤ #(pureP T u)) :
    #(pureP T u) * ∑ c ∈ (pureP T u).filter (mR1 T u · < t), #(T.ch c) ≤
      t * ∑ c ∈ pureP T u, #(T.ch c) := by
  have hd := downset_sum (pureP T u) (mR1 T u) t (fun c => (#(T.ch c) : ℚ))
    (fun v hv w hw h1 h2 => by
      have := enumOf_le (κ := fun c => #(T.ch c)) hv hw (show mR1 T u v < mR1 T u w by omega)
      exact_mod_cast this)
  have hI : #((pureP T u).filter (mR1 T u · < t)) = t :=
    (enumOf_enum (pureP T u) fun c => #(T.ch c)).card_filter_lt ht
  rw [hI] at hd
  exact_mod_cast hd

/-- **First test of case M, regular choice** (`stage.tex` l.249–250): saving `⌊(s-ℓ)/3⌋` on
`min(i, s - ℓ)` by the grouped lists. -/
theorem firstA (u : V) (hs : 0 < s2 T u) :
    Scr.ListOK ((List.range #(cents T u)).map (fun j =>
      ((min (mpc T u j) (s2 T u - #(mixd T u)) : ℕ) : ℤ) - (((s2 T u - #(mixd T u)) / 3 : ℕ) : ℤ))) := by
  have hcp := card_pureP T u
  have hps := pure_sum T u
  refine Stage.listOK_groups (gr := mpc T u) (r := s2 T u - #(mixd T u)) (a := (s2 T u - #(mixd T u)) / 3)
    (z := s2 T u - #(mixd T u)) (by omega) (by omega) (fun t ht => ?_) (fun t ht => ?_)
    (fun j hj => ?_)
  · obtain ⟨c, hc, hct⟩ := (enumOf_enum (pureP T u) fun c => #(T.ch c)).surj (show t < #(pureP T u) by omega)
    obtain ⟨-, h2, -⟩ := (mem_sch T).1 (pureP_sub T u hc)
    obtain ⟨w, hw, -⟩ := (htGe_succ T).1 h2
    have hwc := pure_cent T hc hw
    refine ⟨mC T u w, by simpa using mC_lt T hwc, ?_⟩
    rw [mpc_eq T hwc, ch_par T hw, mP_pure T hc]; exact hct
  · simp only [List.length_map, List.length_range]
    rw [pure_rows T u (by omega)]
    have := pure_pre T u (t := t) (by omega)
    rw [show s2 T u - #(mixd T u) = #(pureP T u) by omega]
    calc #(pureP T u) * ∑ c ∈ (pureP T u).filter (mR1 T u · < t), #(T.ch c)
        ≤ t * ∑ c ∈ pureP T u, #(T.ch c) := this
      _ ≤ t * #(cents T u) := Nat.mul_le_mul_left _ (by omega)
  · simp only [List.length_map, List.length_range] at hj
    rw [Scr.getD_map_range _ hj]

/-- **First test of case M, `pure` choice** (`stage.tex` l.262–268): row `j` has group index at
least `min(s - ℓ, I(P - ℓ, s - ℓ)_j)`. -/
theorem firstB (u : V) {j : ℕ} (hj : j < #(cents T u)) :
    (Scr.pureV (s2 T u) #(mixd T u) #(cents T u)).getD j 0 ≤
      ((min (mpc T u j) (s2 T u - #(mixd T u)) : ℕ) : ℤ) := by
  rw [Scr.pureV_getD hj]
  have hcp := card_pureP T u
  have hps := pure_sum T u
  by_cases hge : s2 T u - #(mixd T u) ≤ mpc T u j
  · rw [Nat.min_eq_right hge]; exact min_le_left _ _
  · push Not at hge
    -- rows up to `j` are pure, so `j < P - ℓ`
    set n := #(cents T u) - #(mixd T u)
    have hjn : j < n := by
      have hsub : range (j + 1) ⊆ (range #(cents T u)).filter (fun j' => mpc T u j' < #(pureP T u)) :=
        fun j' hj' => by
          simp only [mem_range] at hj'
          simp only [mem_filter, mem_range]
          exact ⟨by omega, by have := mpc_mono T u (show j' ≤ j by omega) hj; omega⟩
      have := card_le_card hsub
      rw [card_range, pure_rows T u le_rfl] at this
      have e : (pureP T u).filter (mR1 T u · < #(pureP T u)) = pureP T u :=
        filter_true_of_mem fun c hc => mR1_lt T hc
      rw [e] at this
      omega
    have hI := Scr.group_index (n := n) (m := s2 T u - #(mixd T u)) (fun j' => mpc T u j')
      (fun i i' h h' => mpc_mono T u h (by omega))
      (fun t ht => by
        have h1 : #((range n).filter (fun j' => mpc T u j' < t)) ≤
            #((range #(cents T u)).filter (fun j' => mpc T u j' < t)) :=
          card_le_card fun j' hj' => by
            simp only [mem_filter, mem_range] at hj' ⊢; exact ⟨by omega, hj'.2⟩
        rw [pure_rows T u (by omega)] at h1
        have := pure_pre T u (t := t) (by omega)
        rw [show s2 T u - #(mixd T u) = #(pureP T u) by omega]
        calc #(pureP T u) * #((range n).filter (fun j' => mpc T u j' < t))
            ≤ #(pureP T u) * ∑ c ∈ (pureP T u).filter (mR1 T u · < t), #(T.ch c) :=
              Nat.mul_le_mul_left _ h1
          _ ≤ t * ∑ c ∈ pureP T u, #(T.ch c) := this
          _ ≤ t * n := Nat.mul_le_mul_left _ (by omega)) hjn
    have : ((((j + 1) * (s2 T u - #(mixd T u)) - 1) / n : ℕ) : ℤ) ≤ (mpc T u j : ℤ) := by
      exact_mod_cast hI
    push_cast [Nat.cast_min]
    omega

/-- **Second refinement at the tree** (profiles.tex Lemma 1 case M with the orders above): for
any first saving `b ≤ s - ℓ` passing the first test of case M, a forced continuation and a
terminal profile of score `formula + 6(b + g + c)`, `c` the last `cut` saving without the mean
option. -/
theorem max_savc (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {g b c : ℕ}
    (hg : g ≤ ((tupOf T u).h + 1) / 2) (hgP : g + c + 1 ≤ (tupOf T u).P)
    (hbm : b ≤ (tupOf T u).s - (tupOf T u).l) (hbP : b ≤ (tupOf T u).P)
    (hd1 : ∃ d1 : List ℤ, Scr.ListOK d1 ∧ d1.length = #(cents T u) ∧ ∀ j < #(cents T u),
      d1.getD j 0 ≤ ((min (mpc T u j) (s2 T u - #(mixd T u)) : ℕ) : ℤ) - b)
    (hd2 : ∀ rk : ℕ → ℕ, (∀ i < #(fLv T u), rk i < #(cents T u)) →
      (∀ a < #(cents T u), ∃ i < #(fLv T u), rk i = a) →
      ∃ d2 : List ℤ, Scr.ListOK d2 ∧ d2.length = #(fLv T u) ∧
        ∀ i < #(fLv T u), d2.getD i 0 ≤ ((min (rk i) (#(cents T u) - 1 - g) : ℕ) : ℤ) - c) :
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * ((b + g + c : ℕ) : ℤ) := by
  obtain ⟨d1, hd1ok, hd1l, hd1b⟩ := hd1
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have eT : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = #(bareG T u) := (card_bareG T u).symm
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have eP : (tupOf T u).P = #(cents T u) := rfl
  have es : s2 T u = (tupOf T u).s := rfl
  have el : #(mixd T u) = (tupOf T u).l := rfl
  have et : tLv T u = (tupOf T u).t := rfl
  have hcl : #(cents T u) ≤ #(fLv T u) := by rw [fLv_eq]; exact cents_le T u
  have hC := coreM (L := #(hch T u) + s2 T u) (h := #(hch T u)) (s := s2 T u) (l := #(mixd T u))
    (g := g) (b := b) (c := c) (T := #(bareG T u)) (P := #(cents T u)) (D := #(fLv T u))
    (pb := mpb T u) (pc := mpc T u) (lc' := mlc T u) hd1ok hd1l hd1b hd2
    (by omega) (fun r hr => mpb_rng T u hr) (fun r hr => mpb_mono T u hr) (fun j hj => mpc_lt T u hj)
    (fun i hi => mlc_lt T u hi) (fun j hj => mlc_surj T u hj) (by omega) (by omega) hg (by omega)
  obtain ⟨hS, hU⟩ := lemma1_core T col hcol u hC (by omega) (enum_max T u)
  refine ⟨_, _, cont_of_slot' T col hcol u hS, hU, ?_⟩
  have hn := tup_n0' T u
  have hz : ((tupOf T u).eta : ℤ) = (if 0 < (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ ∨
      (tupOf T u).e < (tupOf T u).P then 1 else 0) := by
    unfold Tup.eta Tup.T; split_ifs <;> simp
  have hbL : b ≤ #(hch T u) + s2 T u + (#(bareG T u) + #(cents T u)) := by omega
  have hgc : g + c ≤ #(hch T u) + s2 T u + #(fLv T u) + #(cents T u) - 1 := by omega
  have h1X : 1 ≤ #(hch T u) + s2 T u + #(fLv T u) + #(cents T u) := by omega
  have zT : ((#(bareG T u) : ℕ) : ℤ) = (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ := by
    rw [← eT]; push_cast; ring
  have zD : ((#(fLv T u) : ℕ) : ℤ) = (tupOf T u).P + (tupOf T u).e := by
    rw [← eD]; push_cast; ring
  have zh : ((#(hch T u) : ℕ) : ℤ) = (tupOf T u).h := rfl
  have zP : ((#(cents T u) : ℕ) : ℤ) = (tupOf T u).P := rfl
  have zs : ((s2 T u : ℕ) : ℤ) = (tupOf T u).s := rfl
  have zt : ((tLv T u : ℕ) : ℤ) = (tupOf T u).t := rfl
  unfold sc Scr.formula
  simp only
  rw [hn, ← hz]
  unfold Tup.n0 Tup.M Tup.E
  push_cast [Nat.cast_sub hbL, Nat.cast_sub hgc, Nat.cast_sub h1X]
  simp only [zT, zD, zh, zP, zs, zt]
  ring

theorem max_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {g b : ℕ}
    (hg : g ≤ ((tupOf T u).h + 1) / 2) (hgP : g + 1 ≤ (tupOf T u).P)
    (hbm : b ≤ (tupOf T u).s - (tupOf T u).l) (hbP : b ≤ (tupOf T u).P)
    (hd1 : ∃ d1 : List ℤ, Scr.ListOK d1 ∧ d1.length = #(cents T u) ∧ ∀ j < #(cents T u),
      d1.getD j 0 ≤ ((min (mpc T u j) (s2 T u - #(mixd T u)) : ℕ) : ℤ) - b) :
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) +
        6 * ((b + g + Scr.cutR ((tupOf T u).P + (tupOf T u).e) (tupOf T u).P
          ((tupOf T u).P - 1 - g) false : ℕ) : ℤ) := by
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have eP : (tupOf T u).P = #(cents T u) := rfl
  have hcl : #(cents T u) ≤ #(fLv T u) := by rw [fLv_eq]; exact cents_le T u
  rw [eD, eP]
  have hc : Scr.cutR #(fLv T u) #(cents T u) (#(cents T u) - 1 - g) false ≤ #(cents T u) - 1 - g :=
    (Scr.cutR_spec _ _ _ _).2 (by rw [eP] at hgP; omega)
  exact max_savc T col hcol u hg (by rw [eP] at hgP ⊢; omega) hbm hbP hd1
    (fun rk hrk hne => Scr.last_ranks (e := #(fLv T u) - #(cents T u)) (by omega)
      (by rw [eP] at hgP; omega) rk hrk hne)

/-- **`generic`'s second refinement** (`mb + cut(J) + g`), forced and terminal. -/
theorem gen2_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) {g : ℕ} (hg1 : g ≤ min (tupOf T u).h ((tupOf T u).P - 1))
    (hg2 : g ≤ ((tupOf T u).h + 1) / 2) :
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) +
        6 * ((max (((tupOf T u).s - (tupOf T u).l) / 3)
          (Scr.pureR (tupOf T u).s (tupOf T u).l (tupOf T u).P) + Scr.cutR ((tupOf T u).P + (tupOf T u).e)
          (tupOf T u).P ((tupOf T u).P - 1 - g) false + g : ℕ) : ℤ) := by
  have hv := tup_valid' T u
  have hP : 1 ≤ (tupOf T u).P := le_trans hs hv.1
  have hsP := hv.1
  have es : s2 T u = (tupOf T u).s := rfl
  have el : #(mixd T u) = (tupOf T u).l := rfl
  have eP : (tupOf T u).P = #(cents T u) := rfl
  obtain ⟨hpR, hpRs⟩ := Scr.pureR_spec (tupOf T u).s (tupOf T u).l (tupOf T u).P
  set a := ((tupOf T u).s - (tupOf T u).l) / 3
  set pr := Scr.pureR (tupOf T u).s (tupOf T u).l (tupOf T u).P
  have key : ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) +
        6 * ((max a pr + g + Scr.cutR ((tupOf T u).P + (tupOf T u).e) (tupOf T u).P
          ((tupOf T u).P - 1 - g) false : ℕ) : ℤ) := by
    refine max_sav T col hcol u hg2 (by omega) (by omega) (by omega) ?_
    rcases le_total pr a with h | h
    · rw [max_eq_left h]
      refine ⟨_, firstA T u hs, by simp, fun j hj => ?_⟩
      rw [Scr.getD_map_range _ hj, es, el]
    · rw [max_eq_right h]
      refine ⟨_, hpR, by simp only [Scr.pureV, List.length_map, List.length_range]; rfl, fun j hj => ?_⟩
      rw [getD_map_sub _ _ (by simp [Scr.pureV]; exact hj)]
      have := firstB T u hj
      rw [es, el, ← eP] at this
      rw [es, el]
      linarith
  obtain ⟨A, B, hf, ht, hsc⟩ := key
  exact ⟨A, B, hf, ht, by rw [hsc]; push_cast; ring⟩

end Tree




end SevenFifths
