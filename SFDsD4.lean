import SFDsD3

/-!
# [R] Theorem 1 as a core: `coreD` (`source-18b/shiftswork/proof.tex` l.21–251, `t = 0`)
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace DsD

set_option maxHeartbeats 4000000 in
theorem coreD {L g N T P M D b c u : ℕ} {pp lc m : ℕ → ℕ} {d1 : List ℤ}
    (hN : N = T + P) (hMP : M ≤ P) (hP1 : 1 ≤ P) (hbc : b + c + g ≤ L) (hbcP : b + c ≤ P - M)
    (huP : u < P)
    (hpp : ∀ r < N, pp r < L) (hmono : ∀ r r', r ≤ r' → r' < N → pp r ≤ pp r')
    (hF : ∀ r < T + M, pp r ≤ g) (hS : ∀ r, T + M ≤ r → r < N → g ≤ pp r)
    (hlc : ∀ l < D, lc l < N)
    (hd1 : Scr.ListOK d1) (hd1l : d1.length = P - M)
    (hd1b : ∀ j < P - M, d1.getD j 0 ≤ min ((L : ℤ) - 1 - pp (T + M + j) - b) c)
    (hm : ∀ A ⊆ Ico (T + M) N, ∀ k, #A = k + 1 → (k + 1) * m k ≤ ∑ r ∈ A, (pp r - g) + k)
    (hd2 : ∀ rk : ℕ → ℕ, (∀ r, T + M ≤ r → r < N → rk r < P - M) →
      (∀ r r', T + M ≤ r → r < N → T + M ≤ r' → r' < N → rk r = rk r' → r = r') →
      Scr.ListOK ((List.range D).map fun l => vD P M T L b c g pp m rk (lc l) - u)) :
    CoreP (N + L - b) (L + D + P - 1 - u) L N D pp lc := by
  intro q G K H y cont hK hH hyH hyG hc hu
  classical
  have hL1 : 1 ≤ L := by have := hpp 0 (by omega); omega
  -- parents
  set ys := Stage.grd G 0 (fun _ => 0) with hys
  have ys_ge : ∀ i, i ≤ ys i := fun i => by simpa using Stage.grd_ge G 0 (fun _ => 0) i
  have ys_mono : StrictMono ys := Stage.grd_mono G 0 _
  have ys_G : ∀ i, ys i ∉ G := fun i => by simpa using Stage.grd_avoid G 0 (fun _ => 0) i
  set R := ys (L - 1) + 1 with hR
  have ys_le : ∀ i < L, ys i + (L - 1 - i) ≤ R - 1 := fun i hi => by
    have := smono_add ys_mono i (L - 1 - i)
    rw [show i + (L - 1 - i) = L - 1 by omega] at this; omega
  set z := #(G.filter (· < R)) with hzdef
  have hz : R ≤ L + z := by
    have h1 : ys (L - 1) ≤ 0 + (L - 1) + #(G.filter fun v => 0 ≤ v ∧ v < ys (L - 1)) :=
      Stage.grd0_cnt G 0 (L - 1)
    have h2 : #(G.filter fun v => 0 ≤ v ∧ v < ys (L - 1)) ≤ z :=
      card_le_card fun v hv => by simp only [mem_filter] at hv ⊢; exact ⟨hv.1, by omega⟩
    omega
  have hz' : L + z ≤ R := by
    have hd : Disjoint ((range L).image ys) (G.filter (· < R)) := disjoint_left.2 fun v h1 h2 => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 h1; exact ys_G i (mem_filter.1 h2).1
    have := card_le_card (show (range L).image ys ∪ G.filter (· < R) ⊆ range R from
      union_subset (fun v hv => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hv; have := ys_le i (mem_range.1 hi)
        exact mem_range.2 (by omega)) (fun v hv => mem_range.2 (mem_filter.1 hv).2))
    rw [card_union_of_disjoint hd, card_image_of_injective _ ys_mono.injective, card_range,
      card_range] at this
    exact this
  have hGy : ∀ m' ≤ y, #(G.filter (· < m')) + (H - y) ≤ K := fun m' hm' => by
    have hd : Disjoint (G.filter (· < m')) (Ico y H) := disjoint_left.2 fun v h1 h2 => by
      simp only [mem_filter, mem_Ico] at h1 h2; omega
    have := card_union_of_disjoint hd
    have hs : G.filter (· < m') ∪ Ico y H ⊆ G := union_subset (filter_subset _ _)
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
      ((cont = true ∧ W + b + c ≤ H) → K' + (H - y) ≤ K) ∧
      (¬ (cont = true ∧ W + b + c ≤ H) → G' = G ∧ K' = K) := by
    by_cases hs : cont = true ∧ W + b + c ≤ H
    · refine ⟨G \ Ico y H, K - (H - y), sdiff_subset, fun v hv hvG => mem_sdiff.2 ⟨hvG, by
        simp only [mem_Ico]; omega⟩, ?_, by omega, fun _ => ?_, fun h => absurd hs h⟩
      · have hsub : Ico y H ⊆ G := fun v hv => by simp only [mem_Ico] at hv; exact hyG v hv.1 hv.2
        rw [card_sdiff_of_subset hsub, Nat.card_Ico]; omega
      · have := hGy 0 (Nat.zero_le _); omega
    · exact ⟨G, K, subset_refl _, fun v _ h => h, hK, le_rfl, fun h => absurd h hs,
        fun _ => ⟨rfl, rfl⟩⟩
  set W' := q + (N + L - b + K') with hW'def
  have hW'W : W' ≤ W := by omega
  have hG'R : #(G'.filter (· < R)) = z := by
    rw [hzdef]; congr 1; ext v; simp only [mem_filter]
    exact ⟨fun h => ⟨hG'G h.1, h.2⟩, fun h => ⟨hG'lo v (by omega) h.1, h.2⟩⟩
  -- parent positions
  set yp : ℕ → ℕ := fun p => ys (L - 1 - p) with hyp
  have yp_lt : ∀ p < L, yp p + p + 1 ≤ R := fun p hp => by
    have := ys_le (L - 1 - p) (by omega)
    simp only [hyp]; rw [show L - 1 - (L - 1 - p) = p by omega] at this; omega
  have yp_ge : ∀ p < L, L - 1 - p ≤ yp p := fun p _ => ys_ge _
  have yp_anti : ∀ p p', p ≤ p' → p' < L → yp p' ≤ yp p := fun p p' h _ =>
    ys_mono.monotone (by omega)
  have yp_inj : ∀ p < L, ∀ p' < L, yp p = yp p' → p = p' := fun p hp p' hp' e => by
    have := ys_mono.injective e; omega
  -- the first part
  set F := T + M with hFdef
  have hFN : F ≤ N := by omega
  set n2 := P - M with hn2
  have hn2F : N = F + n2 := by omega
  set f := Stage.grd G' (q + R) (fun _ => 0) with hfdef
  have f_ge : ∀ j, q + R + j ≤ f j := fun j => Stage.grd_ge G' (q + R) (fun _ => 0) j
  have f_mono : StrictMono f := Stage.grd_mono G' (q + R) _
  have f_G' : ∀ j, f j ∉ G' := fun j => by simpa using Stage.grd_avoid G' (q + R) (fun _ => 0) j
  set S0 := f F with hS0def
  set d0 := #(G'.filter fun v => q + R ≤ v ∧ v < S0) with hd0
  have hS0 : S0 ≤ q + R + F + d0 := Stage.grd0_cnt G' (q + R) F
  have hzd : z + d0 ≤ K' := by
    have hd : Disjoint (G'.filter (· < R)) (G'.filter fun v => q + R ≤ v ∧ v < S0) :=
      disjoint_left.2 fun v h1 h2 => by simp only [mem_filter] at h1 h2; omega
    have := card_union_of_disjoint hd
    have := card_le_card (union_subset (filter_subset (· < R) G')
      (filter_subset (fun v => q + R ≤ v ∧ v < S0) G'))
    omega
  -- the fixed point U
  obtain ⟨l, hl, hlK⟩ := Stage.exists_fix (fun i => #(G'.filter (· < q + N + L + c + i)))
    (fun i i' h => card_le_card fun v hv => by simp only [mem_filter] at hv ⊢; exact ⟨hv.1, by omega⟩)
    #G' (fun _ => card_filter_le _ _)
  obtain ⟨U, hUdef⟩ : ∃ U, U = q + N + L + c + l := ⟨_, rfl⟩
  have hlU : #(G'.filter (· < U)) = l := by rw [hUdef]; exact hl
  have hlK' : l ≤ K' := by omega
  have hRU : R ≤ U := by
    by_contra hlt
    have h1 : G'.filter (· < R) ⊆ G'.filter (· < U) ∪ Ico U R := fun v hv => by
      simp only [mem_filter, mem_union, mem_Ico] at hv ⊢
      by_cases hvU : v < U
      · exact Or.inl ⟨hv.1, hvU⟩
      · exact Or.inr ⟨by omega, hv.2⟩
    have := (card_le_card h1).trans (card_union_le _ _)
    rw [Nat.card_Ico] at this
    omega
  have hzl : z ≤ l := by
    rw [← hG'R, ← hlU]
    exact card_le_card fun v hv => by simp only [mem_filter] at hv ⊢; exact ⟨hv.1, by omega⟩
  have f_lt_U : ∀ j < N, f j < U := fun j hj => by
    by_contra hge
    push Not at hge
    have h1 : (Ico (q + R) U).filter (· ∉ G') ⊆ (range j).image f := fun v hv => by
      simp only [mem_filter, mem_Ico] at hv
      obtain ⟨k, hk, e⟩ := grd_cover G' (q + R) hv.2 j hv.1.1 (le_of_lt (lt_of_lt_of_le hv.1.2 hge))
      rcases Nat.lt_or_eq_of_le hk with hk | hk
      · exact mem_image.2 ⟨k, mem_range.2 hk, e⟩
      · subst hk; have e' : f k = v := e; have := hv.1.2; omega
    have h2 : #((Ico (q + R) U).filter (· ∉ G')) ≤ j := by
      have := (card_le_card h1).trans card_image_le; rwa [card_range] at this
    have h3 : #((Ico (q + R) U).filter (· ∉ G')) + #((Ico (q + R) U).filter fun v => ¬ v ∉ G') =
      U - (q + R) := by rw [card_filter_add_card_filter_not, Nat.card_Ico]
    have h4 : #((Ico (q + R) U).filter fun v => ¬ v ∉ G') ≤ l - z := by
      have hd : Disjoint ((Ico (q + R) U).filter fun v => ¬ v ∉ G') (G'.filter (· < R)) :=
        disjoint_left.2 fun v h1 h2 => by simp only [mem_filter, mem_Ico] at h1 h2; omega
      have := card_union_of_disjoint hd
      have := card_le_card (show ((Ico (q + R) U).filter fun v => ¬ v ∉ G') ∪ G'.filter (· < R) ⊆
        G'.filter (· < U) from union_subset (fun v hv => by
          simp only [mem_filter, mem_Ico, not_not] at hv ⊢; exact ⟨hv.2, hv.1.2⟩)
          (fun v hv => by simp only [mem_filter] at hv ⊢; exact ⟨hv.1, by omega⟩))
      omega
    have h5 : N + c + l - z ≤ U - (q + R) := by omega
    omega
  have hS0U : n2 ≥ 1 → S0 < U := fun h => f_lt_U F (by omega)
  -- the second part
  set p2 : ℕ → ℕ := fun j => yp (pp (F + j)) with hp2
  clear_value p2 S0 d0 f n2 F yp W' W z R ys
  have hsize : ∀ j < n2, (n2 : ℤ) + d1.getD j 0 ≤ #(secList S0 U W' G' (p2 j)) := by
    intro j hj
    have hpj := hpp (F + j) (by omega)
    have hw1 : p2 j + pp (F + j) + 1 ≤ R := by rw [hp2]; exact yp_lt _ hpj
    have hw2 : L - 1 - pp (F + j) ≤ p2 j := by rw [hp2]; exact yp_ge _ hpj
    have hS0U' := hS0U (by omega)
    have hSg : S0 ≥ q + R := by have := f_ge F; omega
    have hcl := Stage.card_list (S0 - p2 j) (min (U - p2 j) W') (p2 j) G'
      (G'.filter fun v => S0 ≤ v ∧ v < U) (fun v h1 h2 h3 => by
        simp only [mem_filter]; refine ⟨h3, by omega, ?_⟩
        have := min_le_left (U - p2 j) W'; omega)
    have hsub : (Ico (S0 - p2 j) (min (U - p2 j) W')).filter (fun v => v + p2 j ∉ G') ⊆
        secList S0 U W' G' (p2 j) := fun v hv => by
      simp only [mem_filter, mem_Ico] at hv
      have := min_le_left (U - p2 j) W'; have := min_le_right (U - p2 j) W'
      simp only [secList, mem_filter, mem_range]
      exact ⟨by omega, by omega, by omega, hv.2⟩
    have hGc : #(G'.filter fun v => S0 ≤ v ∧ v < U) + d0 + z ≤ l := by
      have d1' : Disjoint (G'.filter fun v => S0 ≤ v ∧ v < U) (G'.filter fun v => q + R ≤ v ∧ v < S0) :=
        disjoint_left.2 fun v h1 h2 => by simp only [mem_filter] at h1 h2; omega
      have d2' : Disjoint ((G'.filter fun v => S0 ≤ v ∧ v < U) ∪ (G'.filter fun v => q + R ≤ v ∧ v < S0))
          (G'.filter (· < R)) := disjoint_left.2 fun v h1 h2 => by
        simp only [mem_union, mem_filter] at h1 h2; omega
      have := card_union_of_disjoint d1'
      have := card_union_of_disjoint d2'
      have := card_le_card (show ((G'.filter fun v => S0 ≤ v ∧ v < U) ∪
          (G'.filter fun v => q + R ≤ v ∧ v < S0)) ∪ G'.filter (· < R) ⊆ G'.filter (· < U) from
        union_subset (union_subset (fun v hv => by
            simp only [mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.2⟩)
          (fun v hv => by simp only [mem_filter] at hv ⊢; exact ⟨hv.1, by omega⟩))
          (fun v hv => by simp only [mem_filter] at hv ⊢; exact ⟨hv.1, by omega⟩))
      omega
    have hcs := card_le_card hsub
    have hdb := hd1b j hj
    have hm1 := min_le_left ((L : ℤ) - 1 - pp (T + M + j) - b) (c : ℤ)
    have hm2 := min_le_right ((L : ℤ) - 1 - pp (T + M + j) - b) (c : ℤ)
    rcases le_total (U - p2 j) W' with hmin | hmin
    · rw [min_eq_left hmin] at hcl hcs
      have : n2 + c ≤ #(secList S0 U W' G' (p2 j)) := by omega
      omega
    · rw [min_eq_right hmin] at hcl hcs
      have : n2 + (L - 1 - pp (F + j)) ≤ #(secList S0 U W' G' (p2 j)) + b := by omega
      have e : (pp (T + M + j) : ℤ) = (pp (F + j) : ℤ) := by rw [hFdef]
      omega
  obtain ⟨y2, ⟨hy2a, hy2b⟩, hvac⟩ := stageD hd1 hd1l hsize
  have p2_eq : ∀ j, yp (pp (F + j)) = p2 j := fun j => by rw [hp2]
  have hFdist : ∀ r < F, f r + z ≤ q + R + r + K' := fun r hr => by
    have h1 := Stage.grd0_cnt G' (q + R) r
    rw [← hfdef] at h1
    have hd : Disjoint (G'.filter (· < R)) (G'.filter fun v => q + R ≤ v ∧ v < f r) :=
      disjoint_left.2 fun v h1 h2 => by simp only [mem_filter] at h1 h2; omega
    have := card_union_of_disjoint hd
    have := card_le_card (union_subset (filter_subset (· < R) G')
      (filter_subset (fun v => q + R ≤ v ∧ v < f r) G'))
    omega
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℕ, x = fun r => if r < F then f r - yp (pp r) else y2 (r - F) :=
    ⟨_, rfl⟩
  have x_f : ∀ r < F, x r + yp (pp r) = f r := fun r hr => by
    have := yp_lt _ (hpp r (by omega)); have := f_ge r
    rw [hxdef]; simp only [if_pos hr]; omega
  have x_s : ∀ j < n2, x (F + j) = y2 j := fun j hj => by
    rw [hxdef]; simp only [if_neg (show ¬ F + j < F by omega), show F + j - F = j by omega]
  have x_lo1 : ∀ r < F, q + r + pp r + 1 ≤ x r := fun r hr => by
    have := yp_lt _ (hpp r (by omega)); have := f_ge r; have := x_f r hr; omega
  have x_hi1 : ∀ r < F, x r < W' := fun r hr => by
    have h1 := x_f r hr; have h2 := yp_ge _ (hpp r (by omega)); have h3 := hFdist r hr
    have h4 := hF r hr; have h5 := hpp r (by omega)
    rcases Nat.eq_zero_or_pos b with hb | hb <;> omega
  have x_lt_s : ∀ r < F, ∀ j < n2, x r < y2 j := fun r hr j hj => by
    have h1 := x_f r hr; have h2 := f_mono hr; have h3 := (hy2a j hj).2.1
    have h4 : p2 j ≤ yp (pp r) := by
      rw [← p2_eq]; exact yp_anti _ _ (hmono r (F + j) (by omega) (by omega)) (hpp _ (by omega))
    omega
  have x_mono1 : ∀ r < F, ∀ r' < F, r < r' → x r < x r' := fun r hr r' hr' h => by
    have h1 := x_f r hr; have h2 := x_f r' hr'; have h3 := f_mono h
    have h4 := yp_anti _ _ (hmono r r' h.le (by omega)) (hpp r' (by omega))
    omega
  obtain ⟨sm, hsmdef⟩ : ∃ sm : ℕ → ℕ, sm = fun r => x r + yp (pp r) := ⟨_, rfl⟩
  have sm_f : ∀ r < F, sm r = f r := fun r hr => by rw [hsmdef]; exact x_f r hr
  have sm_s : ∀ j < n2, sm (F + j) = y2 j + p2 j := fun j hj => by
    rw [hsmdef]; simp only; rw [x_s j hj, p2_eq]
  have split : ∀ r < N, r < F ∨ ∃ j < n2, r = F + j := fun r hr => by
    rcases lt_or_ge r F with h | h
    · exact Or.inl h
    · exact Or.inr ⟨r - F, by omega, by omega⟩
  have x_rng : ∀ r < N, q + 1 ≤ x r ∧ x r < W' := fun r hr => by
    rcases split r hr with h | ⟨j, hj, rfl⟩
    · have := x_lo1 r h; have := x_hi1 r h; omega
    · rw [x_s j hj]
      have := (hy2a j hj); have := f_ge F
      have : p2 j + pp (F + j) + 1 ≤ R := by rw [← p2_eq]; exact yp_lt _ (hpp _ (by omega))
      omega
  have x_inj : ∀ r < N, ∀ r' < N, x r = x r' → r = r' := fun r hr r' hr' e => by
    rcases split r hr with h | ⟨j, hj, rfl⟩ <;> rcases split r' hr' with h' | ⟨j', hj', rfl⟩
    · by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · exact absurd e (x_mono1 r h r' h' hl).ne
      · exact absurd e (x_mono1 r' h' r h hl).ne'
    · rw [x_s j' hj'] at e; exact absurd e (x_lt_s r h j' hj').ne
    · rw [x_s j hj] at e; exact absurd e (x_lt_s r' h' j hj).ne'
    · rw [x_s j hj, x_s j' hj'] at e
      by_contra hne; exact (hy2b j hj j' hj' (by omega)).1 e
  have sm_lt_U : ∀ r < N, sm r < U := fun r hr => by
    rcases split r hr with h | ⟨j, hj, rfl⟩
    · rw [sm_f r h]; exact f_lt_U r hr
    · rw [sm_s j hj]; exact (hy2a j hj).2.2.1
  have sm_ge : ∀ r < N, q + R ≤ sm r := fun r hr => by
    rcases split r hr with h | ⟨j, hj, rfl⟩
    · rw [sm_f r h]; have := f_ge r; omega
    · rw [sm_s j hj]; have := (hy2a j hj).2.1; have := f_ge F; omega
  have sm_G' : ∀ r < N, sm r ∉ G' := fun r hr => by
    rcases split r hr with h | ⟨j, hj, rfl⟩
    · rw [sm_f r h]; exact f_G' r
    · rw [sm_s j hj]; exact (hy2a j hj).2.2.2
  have sm_inj : ∀ r < N, ∀ r' < N, sm r = sm r' → r = r' := fun r hr r' hr' e => by
    rcases split r hr with h | ⟨j, hj, rfl⟩ <;> rcases split r' hr' with h' | ⟨j', hj', rfl⟩
    · rw [sm_f r h, sm_f r' h'] at e; exact f_mono.injective e
    · rw [sm_f r h, sm_s j' hj'] at e; have := f_mono h; have := (hy2a j' hj').2.1; omega
    · rw [sm_f r' h', sm_s j hj] at e; have := f_mono h'; have := (hy2a j hj).2.1; omega
    · rw [sm_s j hj, sm_s j' hj'] at e
      by_contra hne; exact (hy2b j hj j' hj' (by omega)).2 e
  have hUy : (cont = true ∧ W + b + c ≤ H) → U ≤ y := fun h => by have := hsh h; omega
  have hUWy : U ≤ W + y := by omega
  have sm_G : ∀ r < N, sm r ∉ G := fun r hr hG => by
    by_cases hs : cont = true ∧ W + b + c ≤ H
    · have := sm_lt_U r hr; have := hUy hs
      exact sm_G' r hr (hG'lo _ (by omega) hG)
    · exact sm_G' r hr ((hnsh hs).1 ▸ hG)
  -- per-row data
  have hlG : l ≤ #(G.filter (· < U)) := by
    rw [← hlU]; exact card_le_card fun v hv => by
      simp only [mem_filter] at hv ⊢; exact ⟨hG'G hv.1, hv.2⟩
  have hRz : R = L + z := by omega
  have yp_ppR : ∀ r < N, yp (pp r) + pp r + 1 ≤ R := fun r hr => yp_lt _ (hpp r hr)
  have sm_x : ∀ r < N, sm r = x r + yp (pp r) := fun r hr => by rw [hsmdef]
  have hecase : ((if cont then 1 else 0) = 0 ∧ y = H) ∨ ((if cont then 1 else 0) = 1 ∧ R ≤ y ∧ y < H) := by
    cases hcont : cont
    · exact Or.inl ⟨by simp, hu hcont⟩
    · exact Or.inr ⟨by simp, hRy, (hc hcont).1⟩
  have hecase' : ∀ X < W, ((if cont then 1 else 0) = 0 ∧ y = H ∧ X < W) ∨
      ((if cont then 1 else 0) = 1 ∧ R ≤ y ∧ y < H) := fun X hX => by
    rcases hecase with h | h
    · exact Or.inl ⟨h.1, h.2, hX⟩
    · exact Or.inr h
  -- the cutoff case: no shortening, guards [y, min H (X+R)) are credits
  have hcutδ : ∀ X < W', 0 < X + H + (if cont then 1 else 0) - (W + y) →
      H + 1 ≤ W + b + c ∧ min H (X + R) - y ≤ #(G.filter fun v => R ≤ v ∧ v < X + R) := by
    intro X hX hcut
    have hcont : cont = true := by
      cases hcont : cont
      · have := hu hcont; simp only [hcont, Bool.false_eq_true, ↓reduceIte] at hcut; omega
      · rfl
    have hns : ¬ (cont = true ∧ W + b + c ≤ H) := fun hs => by
      have := hsh hs; simp only [hcont, ↓reduceIte] at hcut; omega
    refine ⟨by by_contra h; exact hns ⟨hcont, by omega⟩, ?_⟩
    have := card_le_card (show Ico y (min H (X + R)) ⊆ G.filter fun v => R ≤ v ∧ v < X + R from
      fun v hv => by
        simp only [mem_Ico] at hv
        have := min_le_left H (X + R); have := min_le_right H (X + R)
        exact mem_filter.2 ⟨hyG v hv.1 (by omega), by omega, by omega⟩)
    rwa [Nat.card_Ico] at this
  -- ranks of the second part
  obtain ⟨rk, hrkdef⟩ : ∃ rk : ℕ → ℕ, rk = fun r => #((range n2).filter fun j => y2 j < y2 (r - F)) :=
    ⟨_, rfl⟩
  have hy2inj : ∀ j < n2, ∀ j' < n2, y2 j = y2 j' → j = j' := fun j hj j' hj' h => by
    by_contra hne; exact (hy2b j hj j' hj' hne).1 h
  have hrkb : ∀ r, F ≤ r → r < N → rk r < n2 := fun r h1 h2 => by
    rw [hrkdef]; simp only
    have := card_lt_card (s := (range n2).filter fun j => y2 j < y2 (r - F)) (t := range n2)
      (Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _, fun e => by
        have : r - F ∈ (range n2).filter fun j => y2 j < y2 (r - F) := by
          rw [e]; exact mem_range.2 (by omega)
        simp at this⟩)
    rw [card_range] at this; omega
  have hrki : ∀ r r', F ≤ r → r < N → F ≤ r' → r' < N → rk r = rk r' → r = r' := by
    intro r r' h1 h2 h3 h4 e
    rw [hrkdef] at e; simp only at e
    have key : ∀ a < n2, ∀ a' < n2, y2 a < y2 a' →
        #((range n2).filter fun j => y2 j < y2 a) < #((range n2).filter fun j => y2 j < y2 a') :=
      fun a ha a' ha' h => card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => by
        simp only [mem_filter] at hj ⊢; exact ⟨hj.1, by omega⟩, fun e => by
          have : a ∈ (range n2).filter fun j => y2 j < y2 a' := mem_filter.2 ⟨mem_range.2 ha, h⟩
          rw [← e] at this; simp at this⟩)
    rcases lt_trichotomy (y2 (r - F)) (y2 (r' - F)) with h | h | h
    · have := key _ (by omega) _ (by omega) h; omega
    · have := hy2inj _ (by omega) _ (by omega) h; omega
    · have := key _ (by omega) _ (by omega) h; omega
  have hd := hd2 rk hrkb hrki
  -- the leaf bounds
  have hzG : #(G.filter (· < R)) = z := hzdef.symm
  have hXW : ∀ r < N, x r < W := fun r hr => by have := (x_rng r hr).2; omega
  have rowB : ∀ r < N, (D : ℤ) + (vD P M T L b c g pp m rk r - u) ≤
      #((Ico R (H + if cont then 1 else 0)).filter (fun Y => Y ≠ y ∧ x r + Y ∉ G ∧
        x r + Y ∉ (range N).image sm ∧ x r + Y < W + y)) := by
    intro r hr
    rcases split r hr with h | ⟨i, hi, rfl⟩
    · have hvd : vD P M T L b c g pp m rk r = min ((P : ℤ) - 1) (max (min ((M : ℤ) - 1)
          ((r : ℤ) - T + pp r)) ((r : ℤ) - T + pp r - c)) := by
        unfold vD; rw [if_pos (by omega)]
      rw [hvd, ← add_sub_assoc]
      refine rowFirstD (f := f) h hFN hFdef hN hP1 huP hK (hecase' _ (hXW r hr)) sm_G sm_lt_U hlG
        (fun a ha hxa => ?_) (fun a ha hxa => ?_) x_inj (fun a ha hra => ?_) (hXW r hr) hH hRz hzG
        hzl hUdef (x_lo1 r h) (sm_f r h) (by have := f_ge r; omega)
        (by have := x_f r h; have := yp_ppR r hr; omega)
        (by have := smono_add f_mono r (F - 1 - r); rwa [show r + (F - 1 - r) = F - 1 by omega] at this)
        (fun v hv1 hv2 => ?_) (hcutδ _ (x_rng r hr).2) (hF r (by omega)) hbc
      · rcases split a ha with h' | ⟨j, hj, rfl⟩
        · by_contra hle; push Not at hle
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · have := x_mono1 a h' r h hlt; omega
          · subst heq; omega
        · omega
      · have := sm_x a ha; have := yp_ppR a ha; omega
      · rcases split a ha with h' | ⟨j, hj, rfl⟩
        · exact ⟨x_mono1 r h a h' hra, hXW a ha⟩
        · rw [x_s j hj]; exact ⟨x_lt_s r h j hj, by have := hXW (F + j) ha; rwa [x_s j hj] at this⟩
      · by_cases hvG : v ∈ G'
        · exact Or.inl (hG'G hvG)
        · obtain ⟨k, hk, e⟩ := grd_cover G' (q + R) hvG (F - 1) (by have := f_ge r; omega)
            (by rw [← hfdef]; exact hv2)
          have hkr : r < k := by
            by_contra hkr; push Not at hkr
            have := f_mono.monotone hkr; rw [← hfdef] at e; omega
          refine Or.inr ⟨k, hkr, by omega, ?_⟩
          rw [sm_f k (by omega)]; rw [← hfdef] at e; exact e
    · have hvd : vD P M T L b c g pp m rk (F + i) = min ((P : ℤ) - 1) ((M : ℤ) +
          (#((range n2).filter fun j => y2 j < y2 i) : ℕ) +
          max (((g + 1) / 2 : ℕ) : ℤ) (min ((L : ℤ) - b - c)
            ((g : ℤ) + m #((range n2).filter fun j => y2 j < y2 i) - c))) := by
        unfold vD; rw [if_neg (by omega), hrkdef]; simp only [show F + i - F = i by omega]
      rw [hvd, ← add_sub_assoc, x_s i hi]
      have hW' : y2 i < W := by have := hXW (F + i) hr; rwa [x_s i hi] at this
      refine rowSecD (S0 := S0) (pp := pp) hi hn2F hFdef hN hP1 huP hK (hecase' _ hW') sm_G sm_lt_U
        hlG (fun a ha h => ?_) sm_s (fun j hj => ⟨(hy2a j hj).1, (hy2a j hj).2.1, (hy2a j hj).2.2.1⟩)
        hy2b (fun e he h1 h2 X a1 a2 a3 a4 => (hvac i hi e he h1 h2 X a1 a2 a3 a4).imp_left
          (fun h => hG'G h)) hW'W
        (fun j hj => by rw [← p2_eq]; exact yp_lt _ (hpp _ (by omega)))
        (fun j hj => hS (F + j) (by omega) (by omega)) hm
        (by have := f_ge F; omega) hH hRz hzG hzl hUdef
        (hcutδ (y2 i) (hy2a i hi).1) hbc
      rcases split a ha with h' | ⟨j, hj, rfl⟩
      · rw [sm_f a h'] at h
        have := f_mono.monotone (show a ≤ F by omega); have := (hy2a i hi).2.1
        have : p2 i + pp (F + i) + 1 ≤ R := by rw [← p2_eq]; exact yp_lt _ (hpp _ (by omega))
        omega
      · rw [sm_s j hj] at h
        have : p2 j + pp (F + j) + 1 ≤ R := by rw [← p2_eq]; exact yp_lt _ (hpp _ (by omega))
        exact ⟨j, hj, rfl, by omega⟩
  -- assembly
  have hsmI : (range N).image sm = (range N).image (fun r => x r + yp (pp r)) := by rw [hsmdef]
  have hWe : W + y = q + (N + L - b + K) + y := by rw [hWdef]
  rw [hWe]
  refine finishD (yp := yp) (x := x) (X0 := N + L - b) (K := K) (R := R) (cont := cont) hRy hyH hpp hlc (fun p hp => by have := yp_lt p hp; omega) yp_inj
    (fun p _ => by rw [hyp]; exact ys_G _) (fun r hr => ⟨(x_rng r hr).1, by have := hXW r hr; rw [hWdef] at this; omega⟩) x_inj
    (fun r hr r' hr' e => sm_inj r hr r' hr' (by rw [sm_x r hr, sm_x r' hr']; exact e))
    (fun r hr => by rw [← sm_x r hr]; exact sm_G r hr)
    (fun r hr => by rw [← sm_x r hr]; have := sm_ge r hr; omega)
    (fun r hr => by rw [← sm_x r hr]; have := sm_lt_U r hr; omega) hd (by simp) (fun l hl => ?_)
  rw [Scr.getD_map_range _ hl, ← hsmI, ← hWe]
  have := rowB (lc l) (hlc l hl)
  omega


end DsD

end SevenFifths
