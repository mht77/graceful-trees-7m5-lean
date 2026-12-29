import SFMax

/-!
# The sum-order test (`source-18b/shiftswork/s2.tex` Lemma 1) as a core

`coreW`: a `CoreP (N + L - b) (L + D + P - 1 - u)` from word data. Parents at the first `L`
permitted second positions, `ys (L - 1 - π p)` for the parent of index `π p`; the grandchild
of row `r` takes the `τ r`-th permitted sum from `q + R` on (after the shortening of l.80–82);
leaf lists as in l.101–130. The words enter only through `hW`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-- Word data: `τ` sends rows to slots, `π` parents to indices; letter bounds and the list test. -/
def WordOK (L N D P T b u : ℕ) (pp lc : ℕ → ℕ) (τ π : ℕ → ℕ) : Prop :=
  (∀ r < N, τ r < N) ∧ (∀ r < N, ∀ r' < N, τ r = τ r' → r = r') ∧
  (∀ r < N, b + τ r + π (pp r) + 2 ≤ N + L) ∧
  (∀ p < L, ∀ p' < L, π p = π p' → p = p') ∧ (∀ p < L, π p < L) ∧
  Scr.ListOK ((List.range D).map fun l =>
    min ((P : ℤ) - 1) ((τ (lc l) : ℤ) - T + (min (π (pp (lc l))) (L - b) : ℕ)) - u)

/-- **s2.tex Lemma 1 (tree-free core)**. -/
theorem coreW {L N D P T b u : ℕ} {pp lc : ℕ → ℕ} (hN : N = T + P) (hN1 : 1 ≤ N) (hbL : b < L) (huP : u < P)
    (hpp : ∀ r < N, pp r < L) (hlc : ∀ l < D, lc l < N)
    (hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < L → yv j < yv i) →
      ∃ τ π, WordOK L N D P T b u pp lc τ π ∧
        ∀ r < N, ∀ r' < N, r ≠ r' → f (τ r) + yv (π (pp r')) ≠ f (τ r') + yv (π (pp r))) :
    CoreP (N + L - b) (L + D + P - 1 - u) L N D pp lc := by
  classical
  intro q G K H y cont hK hH hyH hyG hc hu
  have hL1 : 1 ≤ L := by omega
  -- parents
  set ys := Stage.grd G 0 (fun _ => 0) with hys
  have ys_ge : ∀ i, i ≤ ys i := fun i => by simpa using Stage.grd_ge G 0 (fun _ => 0) i
  have ys_mono : StrictMono ys := Stage.grd_mono G 0 _
  have ys_G : ∀ i, ys i ∉ G := fun i => by simpa using Stage.grd_avoid G 0 (fun _ => 0) i
  set R := ys (L - 1) + 1 with hR
  have ys_le : ∀ i < L, ys i + (L - 1 - i) ≤ R - 1 := fun i hi => by
    have := smono_add ys_mono i (L - 1 - i)
    rw [show i + (L - 1 - i) = L - 1 by omega] at this; omega
  have hRL : L ≤ R := by have := ys_ge (L - 1); omega
  set z := #(G.filter (· < R)) with hzdef
  have hz : R ≤ L + z := by
    have h1 : ys (L - 1) ≤ 0 + (L - 1) + #(G.filter fun v => 0 ≤ v ∧ v < ys (L - 1)) :=
      Stage.grd0_cnt G 0 (L - 1)
    have h2 : #(G.filter fun v => 0 ≤ v ∧ v < ys (L - 1)) ≤ z :=
      card_le_card fun v hv => by simp only [mem_filter] at hv ⊢; exact ⟨hv.1, by omega⟩
    omega
  have hGy : ∀ m ≤ y, #(G.filter (· < m)) + (H - y) ≤ K := fun m hm => by
    have hd : Disjoint (G.filter (· < m)) (Ico y H) := disjoint_left.2 fun v h1 h2 => by
      simp only [mem_filter, mem_Ico] at h1 h2; omega
    have := card_union_of_disjoint hd
    have hs : G.filter (· < m) ∪ Ico y H ⊆ G := union_subset (filter_subset _ _)
      fun v hv => by simp only [mem_Ico] at hv; exact hyG v hv.1 hv.2
    have := card_le_card hs
    rw [Nat.card_Ico] at *
    omega
  have hRy : R ≤ y := by
    by_contra hlt
    have h1 := free_count G (L - 1) y (show y ≤ ys (L - 1) by omega)
    have h2 := hGy y le_rfl
    omega
  have hzK := hGy R hRy
  -- shortening
  set W := q + (N + L - b + K) with hWdef
  obtain ⟨G', K', hG'G, hG'lo, hK', hKK, hsh, hnsh⟩ : ∃ (G' : Finset ℕ) (K' : ℕ), G' ⊆ G ∧
      (∀ v < y, v ∈ G → v ∈ G') ∧ #G' ≤ K' ∧ K' ≤ K ∧
      ((cont = true ∧ W + b ≤ H) → K' + (H - y) ≤ K) ∧
      (¬ (cont = true ∧ W + b ≤ H) → G' = G ∧ K' = K) := by
    by_cases hs : cont = true ∧ W + b ≤ H
    · refine ⟨G \ Ico y H, K - (H - y), sdiff_subset, fun v hv hvG => mem_sdiff.2 ⟨hvG, by
        simp only [mem_Ico]; omega⟩, ?_, by omega, fun _ => ?_, fun h => absurd hs h⟩
      · have hsub : Ico y H ⊆ G := fun v hv => by simp only [mem_Ico] at hv; exact hyG v hv.1 hv.2
        rw [card_sdiff_of_subset hsub, Nat.card_Ico]; omega
      · have := hGy 0 (Nat.zero_le _); omega
    · exact ⟨G, K, subset_refl _, fun v _ h => h, hK, le_rfl, fun h => absurd h hs,
        fun _ => ⟨rfl, rfl⟩⟩
  set W' := q + (N + L - b + K') with hW'def
  -- the grandchild sums
  set f := Stage.grd G' (q + R) (fun _ => 0) with hfdef
  have f_ge : ∀ j, q + R + j ≤ f j := fun j => Stage.grd_ge G' (q + R) (fun _ => 0) j
  have f_mono : StrictMono f := Stage.grd_mono G' (q + R) _
  have f_G' : ∀ j, f j ∉ G' := fun j => by simpa using Stage.grd_avoid G' (q + R) (fun _ => 0) j
  set d0 := #(G'.filter fun v => q + R ≤ v ∧ v < f (N - 1)) with hd0
  have hfN : f (N - 1) ≤ q + R + (N - 1) + d0 := Stage.grd0_cnt G' (q + R) (N - 1)
  have f_up : ∀ k < N, f k + (N - 1 - k) ≤ f (N - 1) := fun k hk => by
    have := smono_add f_mono k (N - 1 - k); rwa [show k + (N - 1 - k) = N - 1 by omega] at this
  have hzd : z + d0 ≤ K' := by
    have e1 : G.filter (· < R) ⊆ G'.filter (· < R) := fun v hv => by
      simp only [mem_filter] at hv ⊢; exact ⟨hG'lo v (by omega) hv.1, hv.2⟩
    have hd : Disjoint (G'.filter (· < R)) (G'.filter fun v => q + R ≤ v ∧ v < f (N - 1)) :=
      disjoint_left.2 fun v h1 h2 => by simp only [mem_filter] at h1 h2; omega
    have := card_union_of_disjoint hd
    have := card_le_card (union_subset (filter_subset (· < R) G')
      (filter_subset (fun v => q + R ≤ v ∧ v < f (N - 1)) G'))
    have := card_le_card e1
    omega
  set U := f (N - 1) + 1 with hUdef
  have hGU : #(G.filter (U ≤ ·)) + z + d0 ≤ K := by
    have e2 : G'.filter (fun v => q + R ≤ v ∧ v < f (N - 1)) ⊆
        G.filter (fun v => q + R ≤ v ∧ v < f (N - 1)) := fun v hv => by
      simp only [mem_filter] at hv ⊢; exact ⟨hG'G hv.1, hv.2⟩
    have d1 : Disjoint (G.filter (U ≤ ·)) (G.filter (· < R)) := disjoint_left.2 fun v h1 h2 => by
      simp only [mem_filter] at h1 h2; have := f_ge (N - 1); omega
    have d2 : Disjoint (G.filter (U ≤ ·) ∪ G.filter (· < R))
        (G.filter fun v => q + R ≤ v ∧ v < f (N - 1)) := disjoint_left.2 fun v h1 h2 => by
      simp only [mem_union, mem_filter] at h1 h2; omega
    have := card_union_of_disjoint d1
    have := card_union_of_disjoint d2
    have := card_le_card (union_subset (union_subset (filter_subset (U ≤ ·) G)
      (filter_subset (· < R) G)) (filter_subset (fun v => q + R ≤ v ∧ v < f (N - 1)) G))
    have := card_le_card e2
    omega
  have hUy : (cont = true ∧ W + b ≤ H) → U ≤ y := fun h => by
    have := hsh h; omega
  have f_G : ∀ j < N, f j ∉ G := fun j hj hG => by
    by_cases hs : cont = true ∧ W + b ≤ H
    · have := f_up j hj; have := hUy hs
      exact f_G' j (hG'lo _ (by omega) hG)
    · exact f_G' j ((hnsh hs).1 ▸ hG)
  -- the words
  obtain ⟨τ, π, ⟨hτ, hτi, hlet, hπi, hπ, hlist⟩, hdist⟩ := hW f (fun i => ys (L - 1 - i)) f_mono
    (fun i j hij hj => ys_mono (by omega))
  set yp : ℕ → ℕ := fun p => ys (L - 1 - π p) with hyp
  have yp_lt : ∀ p < L, yp p + π p + 1 ≤ R := fun p hp => by
    have := ys_le (L - 1 - π p) (by omega); have := hπ p hp
    simp only [hyp]; rw [show L - 1 - (L - 1 - π p) = π p by omega] at *; omega
  have yp_ge : ∀ p < L, L - 1 - π p ≤ yp p := fun p _ => ys_ge _
  set x : ℕ → ℕ := fun r => f (τ r) - yp (pp r) with hx
  have x_add : ∀ r < N, x r + yp (pp r) = f (τ r) := fun r hr => by
    have := yp_lt _ (hpp r hr); have := f_ge (τ r); simp only [hx]; omega
  have x_lo : ∀ r < N, q + 1 + τ r + π (pp r) ≤ x r := fun r hr => by
    have := yp_lt _ (hpp r hr); have := f_ge (τ r); have := x_add r hr; omega
  have x_hi : ∀ r < N, x r < W' := fun r hr => by
    have h1 := x_add r hr; have h2 := yp_ge _ (hpp r hr); have h3 := f_up _ (hτ r hr)
    have h4 := hlet r hr; have := hπ _ (hpp r hr)
    rw [hW'def]; omega
  have x_inj : ∀ r < N, ∀ r' < N, x r = x r' → r = r' := fun r hr r' hr' e => by
    by_contra hne
    have := hdist r hr r' hr' hne
    have := x_add r hr; have := x_add r' hr'
    simp only [hyp] at *
    omega
  have hW'W : W' ≤ W := by rw [hW'def, hWdef]; omega
  have hUW : U ≤ W' + b := by rw [hW'def]; omega
  -- leaf lists
  set e : ℕ := if cont then 1 else 0 with he
  have hecase : (e = 0 ∧ y = H) ∨ (e = 1 ∧ cont = true ∧ y < H) := by
    cases hcont : cont
    · exact Or.inl ⟨by simp [he, hcont], hu hcont⟩
    · exact Or.inr ⟨by simp [he, hcont], rfl, (hc hcont).1⟩
  have cnt : ∀ r < N, H - R ≤ #((Ico R (H + e)).filter (fun Y => Y ≠ y ∧ x r + Y ∉ G ∧
      (∀ r' < N, x r + Y ≠ f (τ r')) ∧ x r + Y < W + y)) + (K - z) +
      (N - 1 - τ r - min (π (pp r)) (L - b)) := by
    intro r hr
    set X := x r with hXdef
    set S := Ico R (H + e) with hSdef
    set Bg := S.filter (fun Y => X + Y ∈ G) with hBg
    set Bf := S.filter (fun Y => ∃ r' < N, X + Y = f (τ r')) with hBf
    set Bc := S.filter (fun Y => W + y ≤ X + Y) with hBc
    set By := S.filter (· = y) with hBy
    have hcov : S ⊆ S.filter (fun Y => Y ≠ y ∧ X + Y ∉ G ∧ (∀ r' < N, X + Y ≠ f (τ r')) ∧
        X + Y < W + y) ∪ (Bg ∪ Bf) ∪ Bc ∪ By := fun Y hY => by
      simp only [hBg, hBf, hBc, hBy, mem_union, mem_filter]
      by_cases a1 : Y = y
      · exact Or.inr ⟨hY, a1⟩
      by_cases a2 : X + Y ∈ G
      · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨hY, a2⟩)))
      by_cases a3 : ∃ r' < N, X + Y = f (τ r')
      · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨hY, a3⟩)))
      by_cases a4 : W + y ≤ X + Y
      · exact Or.inl (Or.inr ⟨hY, a4⟩)
      push_neg at a3
      exact Or.inl (Or.inl (Or.inl ⟨hY, a1, a2, a3, by omega⟩))
    have c0 := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    have cS : #S = H + e - R := Nat.card_Ico _ _
    have cBy : #By ≤ e := by
      rcases hecase with ⟨h1, h2⟩ | ⟨h1, -⟩
      · have : By = ∅ := filter_eq_empty_iff.2 fun Y hY => by
          simp only [hSdef, mem_Ico] at hY; omega
        rw [this, h1]; simp
      · rw [h1]
        exact (card_le_card (show By ⊆ {y} from fun Y hY => by
          simp only [hBy, mem_filter] at hY; simp [hY.2])).trans (by simp)
    have hXlo := x_lo r hr
    have hXW := x_hi r hr
    have hm : min (π (pp r)) (L - b) ≤ π (pp r) := min_le_left _ _
    have hm2 : min (π (pp r)) (L - b) ≤ L - b := min_le_right _ _
    have cBgf0 := card_union_le Bg Bf
    by_cases hA : X + H < W + y
    · have cBc : #Bc = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun Y hY => by
        simp only [hSdef, mem_Ico] at hY; rcases hecase with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega)
      have cBgf : #(Bg ∪ Bf) ≤ #(G.filter (U ≤ ·)) + (U - (X + R)) := by
        have : #(Bg ∪ Bf) ≤ #(G.filter (U ≤ ·) ∪ Ico (X + R) U) :=
          card_le_card_of_injOn (X + ·) (fun Y hY => by
            simp only [hBg, hBf, hSdef, coe_union, coe_filter, Set.mem_union, Set.mem_ofPred_eq,
              mem_Ico, coe_Ico, Set.mem_Ico] at hY ⊢
            rcases hY with ⟨h1, h2⟩ | ⟨h1, r', hr', h2⟩
            · by_cases hU : U ≤ X + Y
              · exact Or.inl ⟨h2, hU⟩
              · exact Or.inr ⟨by omega, by omega⟩
            · have := f_up _ (hτ r' hr'); exact Or.inr ⟨by omega, by omega⟩)
            (fun a _ b _ h => by simpa using h)
        refine this.trans ((card_union_le _ _).trans ?_)
        rw [Nat.card_Ico]
      omega
    · have hcont : cont = true := by
        rcases hecase with ⟨-, hyH'⟩ | ⟨-, h, -⟩
        · exfalso; omega
        · exact h
      have hnot : ¬ (cont = true ∧ W + b ≤ H) := fun hs => by
        have := hsh hs; omega
      have hHW : H < W + b := by by_contra h; exact hnot ⟨hcont, by omega⟩
      have he1 : e = 1 := by simp [he, hcont]
      have cBc : #Bc ≤ X + H + 1 - (W + y) := by
        have : Bc ⊆ Ico (W + y - X) (H + 1) := fun Y hY => by
          simp only [hBc, hSdef, mem_filter, mem_Ico] at hY ⊢; omega
        have := card_le_card this; rw [Nat.card_Ico] at this; omega
      have cBg : #Bg ≤ #(G.filter (X + R ≤ ·)) :=
        card_le_card_of_injOn (X + ·) (fun Y hY => by
          simp only [hBg, hSdef, coe_filter, Set.mem_ofPred_eq, mem_Ico] at hY ⊢
          exact ⟨hY.2, by omega⟩) (fun a _ b _ h => by simpa using h)
      have cGx : #(G.filter (X + R ≤ ·)) + z + (min H (X + R) - y) ≤ K := by
        have d1 : Disjoint (G.filter (X + R ≤ ·)) (G.filter (· < R)) :=
          disjoint_left.2 fun v h1 h2 => by simp only [mem_filter] at h1 h2; omega
        have d2 : Disjoint (G.filter (X + R ≤ ·) ∪ G.filter (· < R)) (Ico y (min H (X + R))) :=
          disjoint_left.2 fun v h1 h2 => by
            simp only [mem_union, mem_filter, mem_Ico] at h1 h2; omega
        have := card_union_of_disjoint d1
        have := card_union_of_disjoint d2
        have := card_le_card (union_subset (union_subset (filter_subset (X + R ≤ ·) G)
          (filter_subset (· < R) G)) (show Ico y (min H (X + R)) ⊆ G from fun v hv => by
            simp only [mem_Ico] at hv; exact hyG v hv.1 (by omega)))
        rw [Nat.card_Ico] at *
        omega
      set Rs := (range N).filter (fun r' => X + R ≤ f (τ r')) with hRs
      have cBf : #Bf ≤ #Rs := by
        have : Bf ⊆ Rs.image (fun r' => f (τ r') - X) := fun Y hY => by
          have hY' : Y ∈ (Ico R (H + e)).filter (fun Y => ∃ r' < N, X + Y = f (τ r')) := hY
          simp only [mem_filter, mem_Ico] at hY'
          obtain ⟨⟨h1, -⟩, r', hr', h2⟩ := hY'
          exact mem_image.2 ⟨r', mem_filter.2 ⟨mem_range.2 hr', by omega⟩, by omega⟩
        exact (card_le_card this).trans card_image_le
      have cRs1 : #Rs ≤ N - 1 - τ r := by
        have := card_le_card_of_injOn τ (s := Rs) (t := Ioo (τ r) N) (fun r' hr' => by
          simp only [hRs, coe_filter, Set.mem_ofPred_eq, mem_range, coe_Ioo, Set.mem_Ioo] at hr' ⊢
          refine ⟨?_, hτ r' hr'.1⟩
          have := x_add r hr; have := yp_lt _ (hpp r hr)
          exact f_mono.lt_iff_lt.1 (by omega))
          (fun a ha b hb h => hτi a (mem_range.1 (mem_filter.1 ha).1) b
            (mem_range.1 (mem_filter.1 hb).1) h)
        rw [Nat.card_Ioo] at this; omega
      have cRs2 : #Rs ≤ W - 1 - X := by
        have := card_le_card_of_injOn x (s := Rs) (t := Ioo X W) (fun r' hr' => by
          simp only [hRs, coe_filter, Set.mem_ofPred_eq, mem_range, coe_Ioo, Set.mem_Ioo] at hr' ⊢
          have := x_add r' hr'.1; have := yp_lt _ (hpp r' hr'.1); have := x_hi r' hr'.1
          exact ⟨by omega, by omega⟩)
          (fun a ha b hb h => x_inj a (mem_range.1 (mem_filter.1 ha).1) b
            (mem_range.1 (mem_filter.1 hb).1) h)
        rw [Nat.card_Ioo] at this; omega
      omega
  have hcnt : ∀ l < D, (D : ℤ) + ((List.range D).map fun l =>
      min ((P : ℤ) - 1) ((τ (lc l) : ℤ) - T + (min (π (pp (lc l))) (L - b) : ℕ)) - u).getD l 0 ≤
      #((Ico R (H + e)).filter (fun Y => Y ≠ y ∧ x (lc l) + Y ∉ G ∧
        (∀ r' < N, x (lc l) + Y ≠ f (τ r')) ∧ x (lc l) + Y < W + y)) := by
    intro l hl
    have h1 := cnt (lc l) (hlc l hl)
    rw [Scr.getD_map_range _ hl]
    have hH' : H = L + D + P - 1 - u + K := hH
    generalize #((Ico R (H + e)).filter (fun Y => Y ≠ y ∧ x (lc l) + Y ∉ G ∧
        (∀ r' < N, x (lc l) + Y ≠ f (τ r')) ∧ x (lc l) + Y < W + y)) = A at h1 ⊢
    generalize min (π (pp (lc l))) (L - b) = m at h1 ⊢
    generalize τ (lc l) = τl at h1 ⊢
    rcases le_or_gt (N - 1) (τl + m) with hc | hc
    · have h3 : D + P - 1 - u ≤ A := by omega
      have h4 := min_le_left ((P : ℤ) - 1) ((τl : ℤ) - T + (m : ℤ))
      omega
    · have h3 : D + τl + m ≤ A + T + u := by omega
      have h4 := min_le_right ((P : ℤ) - 1) ((τl : ℤ) - T + (m : ℤ))
      omega
  obtain ⟨lp, hlp, hlpi⟩ := Stage.list_pick hlist (by simp) (fun l => (Ico R (H + e)).filter
    (fun Y => Y ≠ y ∧ x (lc l) + Y ∉ G ∧ (∀ r' < N, x (lc l) + Y ≠ f (τ r')) ∧ x (lc l) + Y < W + y))
    (fun l => x (lc l)) hcnt
  have hΛm : ∀ l < D, R ≤ lp l ∧ lp l < H + e ∧ lp l ≠ y ∧ x (lc l) + lp l ∉ G ∧
      (∀ r' < N, x (lc l) + lp l ≠ f (τ r')) ∧ x (lc l) + lp l < W + y := fun l hl => by
    have : lp l ∈ (Ico R (H + e)).filter (fun Y => Y ≠ y ∧ x (lc l) + Y ∉ G ∧
      (∀ r' < N, x (lc l) + Y ≠ f (τ r')) ∧ x (lc l) + Y < W + y) := hlp l hl
    simp only [mem_filter, mem_Ico] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
  have hRH : R ≤ H := hRy.trans hyH
  have ypR : ∀ p < L, yp p < R := fun p hp => by have := yp_lt p hp; omega
  refine ⟨yp, x, lp, ?_, ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_,
    fun l hl => (hΛm l hl).2.2.1⟩, ⟨fun j hj => absurd hj (Nat.not_lt_zero _),
    fun i hi => ?_, fun r hr => ?_, fun l hl => by
      have := (hΛm l hl).2.2.2.2.2; rw [hWdef] at this; omega⟩⟩
  · refine ⟨hpp, hlc, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_,
      fun i hi i' hi' e' => ?_, fun i _ => ys_G _,
      fun i hi l hl => (ypR i hi).trans_le (hΛm l hl).1, fun i hi r hr => ?_,
      fun r hr => ?_, x_inj, fun r hr r' hr' e' => ?_, fun r hr => ?_,
      fun r hr l hl => ?_, fun l hl => (hΛm l hl).2.1, fun l hl l' hl' e' => ?_,
      fun l hl l' hl' e' => ?_, fun l hl => by rw [Nat.add_comm]; exact (hΛm l hl).2.2.2.1⟩
    · have := ypR i hi; omega
    · have h1 := ys_mono.injective e'
      have := hπ i hi; have := hπ i' hi'
      exact hπi i hi i' hi' (by omega)
    · have := ypR i hi; have := x_add r hr; have := f_ge (τ r); omega
    · have := x_lo r hr; have := x_hi r hr; omega
    · rw [x_add r hr, x_add r' hr'] at e'
      exact hτi r hr r' hr' (f_mono.injective e')
    · rw [x_add r hr]; exact f_G _ (hτ r hr)
    · rw [x_add r hr]; have := (hΛm l hl).2.2.2.2.1 r hr; omega
    · by_contra hne; exact (hlpi l hl l' hl' hne).1 e'
    · by_contra hne; exact (hlpi l hl l' hl' hne).2 (by omega)
  · have := ypR i hi; omega
  · have := ypR i hi; omega
  · rw [x_add r hr]; have := f_up _ (hτ r hr); rw [hWdef]; omega

end SevenFifths
