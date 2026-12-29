import SFMax

/-!
# The forced savings of `rates` (`source-18b/zerop/stage.tex` Corollary 2)

List lemmas for the ordinary, clipped and paired choices; case E of profiles.tex Lemma 1
(`coreE`); every forced option of `Scr.rates` realised, forced and terminal (`ratesF_sav`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Scr

theorem cutV_avg_getD {n m z i : ℕ} (hi : i < n) :
    (cutV n m z true).getD i 0 = min (z : ℤ) ((((i + 1) * m - 1) / n : ℕ) : ℤ) := by
  rw [cutV_getD hi]; rfl

theorem diag_I {n i : ℕ} (hi : i < n) : ((i + 1) * n - 1) / n = i := by
  have hn : 0 < n := by omega
  apply Nat.div_eq_of_lt_le
  · have : (i + 1) * n = i * n + n := by ring
    omega
  · have : (i + 1) * n = i * n + n := by ring
    omega

/-- **Ordinary lists** (`stage.tex` l.214–232): groups of the mean order, `3a ≤ m`, `2a ≤ z`. -/
theorem ord_ok {n m z a : ℕ} (hmn : m ≤ n) (h3 : 3 * a ≤ m) (h2 : 2 * a ≤ z) :
    ListOK ((cutV n m z true).map (· - (a : ℤ))) := by
  classical
  have hlen : ((cutV n m z true).map (· - (a : ℤ))).length = n := by simp [cutV_len]
  refine Stage.listOK_groups (gr := fun i => ((i + 1) * m - 1) / n) (r := m) h3 h2
    (fun t ht => ?_) (fun t ht => ?_) (fun j hj => ?_)
  · rw [hlen]
    have hn : 0 < n := by omega
    set j := t * n / m
    have h1 : m * j ≤ t * n := Nat.mul_div_le _ _
    have h2' : t * n < m * (j + 1) := Nat.lt_mul_div_succ _ (by omega)
    have e0 : m * (j + 1) = m * j + m := by ring
    refine ⟨j, ?_, ?_⟩
    · by_contra hj
      push Not at hj
      have : m * n ≤ m * j := Nat.mul_le_mul_left _ hj
      have : t * n < m * n := Nat.mul_lt_mul_of_pos_right ht hn
      omega
    · apply Nat.div_eq_of_lt_le
      · have : (j + 1) * m = m * j + m := by ring
        omega
      · have : (j + 1) * m = m * j + m := by ring
        have : (t + 1) * n = t * n + n := by ring
        omega
  · rw [hlen]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    have hsub : (range n).filter (fun i => ((i + 1) * m - 1) / n < t) ⊆ range (t * n / m) :=
      fun i hi => by
        simp only [mem_filter, mem_range] at hi ⊢
        have h1 := (Nat.div_lt_iff_lt_mul hn).1 hi.2
        have h2 : (i + 1) * m ≤ t * n := by
          have : 1 ≤ (i + 1) * m := Nat.mul_pos (by omega) hm
          omega
        have := (Nat.le_div_iff_mul_le hm).2 h2
        omega
    have := card_le_card hsub
    rw [card_range] at this
    calc m * #((range n).filter (fun i => ((i + 1) * m - 1) / n < t))
        ≤ m * (t * n / m) := Nat.mul_le_mul_left _ this
      _ ≤ t * n := Nat.mul_div_le _ _
  · rw [hlen] at hj
    rw [getD_map_sub _ _ (by rw [cutV_len]; exact hj), cutV_avg_getD hj]
    push_cast [Nat.cast_min]
    rw [min_comm]

/-- **Diagonal lists by [H]** (`clip`, `clip2`, `pair` with `T = h`): `I(n, n)_i = i`. -/
theorem diag_ok {n cap c : ℕ} (h1 : c ≤ (n - 1) / 2) (h2 : n - 1 ≤ cap + (n - 1) / 2 - c) :
    ListOK ((cutV n n cap true).map (· - (c : ℤ))) := by
  refine listOK_half fun j hj => ?_
  simp only [List.length_map, cutV_len] at hj ⊢
  rw [getD_map_sub _ _ (by rw [cutV_len]; exact hj), cutV_avg_getD hj, diag_I hj]
  have : ((((n - 1) / 2 : ℕ)) : ℤ) ≥ c := by exact_mod_cast h1
  rcases le_total cap j with h | h
  · rw [min_eq_left (by exact_mod_cast h)]
    have : ((cap + (n - 1) / 2 - c : ℕ) : ℤ) ≥ ((n - 1 : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast [Nat.cast_sub (show c ≤ cap + (n - 1) / 2 by omega),
      Nat.cast_sub (show 1 ≤ n by omega)] at this ⊢
    omega
  · rw [min_eq_right (by exact_mod_cast h)]
    omega

/-- `clip2` at `c₀ = 2` (`stage.tex` l.229–232; [F] Lemma 2). -/
theorem clip2_eight : ListOK ((cutV 8 8 6 true).map (· - (3 : ℤ))) :=
  okL_sound (by decide) (by decide)

/-- **Paired first lists** (`pair` with `T = h + 1`, `stage.tex` l.239–244): `h = 3b - 1 ≥ 5`. -/
theorem pair_ok {b : ℕ} (hb : 2 ≤ b) :
    ListOK ((cutV (3 * b) (3 * b - 1) (3 * b - 2) true).map (· - (b : ℤ))) := by
  classical
  set d := (cutV (3 * b) (3 * b - 1) (3 * b - 2) true).map (· - (b : ℤ)) with hd
  have hlen : d.length = 3 * b := by simp [hd, cutV_len]
  have hget : ∀ i < 3 * b, d.getD i 0 =
      min ((3 * b - 2 : ℕ) : ℤ) ((((i + 1) * (3 * b - 1) - 1) / (3 * b) : ℕ) : ℤ) - b := fun i hi => by
    rw [hd, getD_map_sub _ _ (by rw [cutV_len]; exact hi), cutV_avg_getD hi]
  have hpos : 0 < 3 * b := by omega
  refine Stage.listOK_pairs (u := b) (R := b) (by omega) (fun j hj => ?_) ?_ ?_
  · rw [hlen] at hj; rw [hget j hj]
    have : (0 : ℤ) ≤ min ((3 * b - 2 : ℕ) : ℤ) ((((j + 1) * (3 * b - 1) - 1) / (3 * b) : ℕ) : ℤ) :=
      le_min (by positivity) (by positivity)
    omega
  · rw [hlen]
    have hsub : (range (3 * b)).filter (fun j => d.getD j 0 < 0) ⊆ range b := fun j hj => by
      simp only [mem_filter, mem_range] at hj ⊢
      by_contra hjb
      push Not at hjb
      rw [hget j hj.1] at hj
      have hI : b ≤ ((j + 1) * (3 * b - 1) - 1) / (3 * b) := by
        rw [Nat.le_div_iff_mul_le hpos]
        obtain ⟨k, hk⟩ : ∃ k, 3 * b - 1 = k := ⟨_, rfl⟩
        rw [hk, show 3 * b = k + 1 by omega]
        have : (b + 1) * k ≤ (j + 1) * k := Nat.mul_le_mul_right _ (by omega)
        have e1 : (b + 1) * k = b * k + k := by ring
        have e2 : b * (k + 1) = b * k + b := by ring
        omega
      have h3 : (b : ℤ) ≤ ((3 * b - 2 : ℕ) : ℤ) := by exact_mod_cast (show b ≤ 3 * b - 2 by omega)
      have h4 : (b : ℤ) ≤ ((((j + 1) * (3 * b - 1) - 1) / (3 * b) : ℕ) : ℤ) := by exact_mod_cast hI
      have := le_min h3 h4
      omega
    have := card_le_card hsub
    rwa [card_range] at this
  · rw [hlen]
    have hsub : Ico (2 * b) (3 * b) ⊆ (range (3 * b)).filter (fun j => (b : ℤ) ≤ d.getD j 0) :=
      fun j hj => by
        simp only [mem_Ico] at hj
        simp only [mem_filter, mem_range]
        refine ⟨hj.2, ?_⟩
        rw [hget j hj.2]
        have hI : 2 * b ≤ ((j + 1) * (3 * b - 1) - 1) / (3 * b) := by
          rw [Nat.le_div_iff_mul_le hpos]
          obtain ⟨k, hk⟩ : ∃ k, 3 * b - 1 = k := ⟨_, rfl⟩
          rw [hk, show 3 * b = k + 1 by omega]
          have : (2 * b + 1) * k ≤ (j + 1) * k := Nat.mul_le_mul_right _ (by omega)
          have e1 : (2 * b + 1) * k = 2 * b * k + k := by ring
          have e2 : 2 * b * (k + 1) = 2 * b * k + 2 * b := by ring
          omega
        have h3 : ((2 * b : ℕ) : ℤ) ≤ ((3 * b - 2 : ℕ) : ℤ) := by exact_mod_cast (show 2 * b ≤ 3 * b - 2 by omega)
        have h4 : ((2 * b : ℕ) : ℤ) ≤ ((((j + 1) * (3 * b - 1) - 1) / (3 * b) : ℕ) : ℤ) := by exact_mod_cast hI
        have := le_min h3 h4
        push_cast at this
        omega
    have := card_le_card hsub
    rwa [Nat.card_Ico, show 3 * b - 2 * b = b by omega] at this

end Scr

/-- **Lemma 1, case E, without direct leaves** (`source-18b/zerop/profiles.tex` l.113–121,
tree-free): `3b` parents with one grandchild each, the centre the last row; `Stage.stage_exc`
places the grandchildren and the parents are relabelled so that the centre sits at the largest
position, whose single leaf takes a second position from `[R, H + [cont]) ∖ {y}`. -/
theorem coreE {b : ℕ} (hb : 1 ≤ b) :
    CoreP (3 * b + 3 * b - b) (3 * b + 1) (3 * b) (3 * b) 1 (fun r => r) (fun _ => 3 * b - 1) := by
  intro q G K H y cont hK hH hyH hyG hc hu
  classical
  set L := 3 * b with hL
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
  have gkle : R + Stage.gk q R G ≤ L + K := by
    have : Disjoint (G.filter (· < R)) (G.filter (q + R ≤ ·)) := disjoint_left.2 fun z h1 h2 => by
      simp only [mem_filter] at h1 h2; omega
    have := card_union_of_disjoint this
    have := card_le_card (union_subset (filter_subset (· < R) G) (filter_subset (q + R ≤ ·) G))
    unfold Stage.gk; omega
  obtain ⟨x, c, hcL, hF, -, -, hmax⟩ := Stage.stage_exc (q := q) (R := R) hb (p := ys)
    (fun j hj => ⟨ys_ge j, ys_R j hj⟩) G
  have hxc : ∀ j < L, x j ≤ x c := fun j hj => hmax x (by
    exact ⟨fun j hj => ⟨hF.low j hj, (hF.pos j hj).2, hF.avoid j hj⟩,
      fun j hj j' hj' hne => ⟨fun e => hne (hF.inj j hj j' hj' e),
        fun e => hne (hF.sinj j hj j' hj' e)⟩⟩) j hj
  set W := q + (3 * b + 3 * b - b + K) with hW
  set e : ℕ := if cont then 1 else 0 with he
  clear_value e
  have hxW : x c < W := by have := (hF.pos c hcL).2; omega
  set σ : ℕ → ℕ := fun r => if r = c then L - 1 else if r = L - 1 then c else r with hσ
  have σlt : ∀ r < L, σ r < L := fun r hr => by simp only [hσ]; split_ifs <;> omega
  have σinj : ∀ r < L, ∀ r' < L, σ r = σ r' → r = r' := fun r hr r' hr' h => by
    simp only [hσ] at h; split_ifs at h <;> omega
  have σlast : σ (L - 1) = c := by simp only [hσ]; split_ifs <;> omega
  -- the leaf
  set Λ := (Ico R (H + e)).filter (fun r => r ≠ y ∧ x c + r ∉ G ∧ x c + r ∉ (∅ : Finset ℕ) ∧
    x c + r < W + y) with hΛ
  have hcnt : 1 ≤ #Λ := by
    have fc := filt_countM R (H + e) y (x c) (W + y) G ∅
    have hyc : #((Ico R (H + e)).filter (· = y)) ≤ e := by
      cases hcont : cont
      · rw [hu hcont]; simp only [he, hcont]
        have : (Ico R (H + 0)).filter (· = H) = ∅ := filter_eq_empty_iff.2 fun r hr => by
          simp only [mem_Ico] at hr; omega
        rw [if_neg (by simp), this]; simp
      · simp only [he, hcont, if_pos]
        exact (card_le_card (show (Ico R (H + 1)).filter (· = y) ⊆ {y} from fun r hr => by
          simp only [mem_filter] at hr; simp [hr.2])).trans (by simp)
    set gx := G.filter (fun z => R ≤ z ∧ z < x c + R) with hgx
    have hGf : #(G.filter (x c + R ≤ ·)) + #(G.filter (· < R)) + #gx ≤ K := by
      have d1 : Disjoint (G.filter (x c + R ≤ ·)) (G.filter (· < R)) :=
        disjoint_left.2 fun z h1 h2 => by simp only [mem_filter] at h1 h2; omega
      have d2 : Disjoint (G.filter (x c + R ≤ ·) ∪ G.filter (· < R)) gx :=
        disjoint_left.2 fun z h1 h2 => by simp only [hgx, mem_union, mem_filter] at h1 h2; omega
      have := card_union_of_disjoint d1
      have := card_union_of_disjoint d2
      have := card_le_card (union_subset (union_subset (filter_subset (x c + R ≤ ·) G)
        (filter_subset (· < R) G)) (show gx ⊆ G from filter_subset _ G))
      omega
    have hδ : H + e - (W + y - x c) ≤ #gx := by
      cases hcont : cont
      · have := hu hcont; simp only [he, hcont]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [he, hcont, ↓reduceIte]
        rcases Nat.eq_zero_or_pos (H + 1 - (W + y - x c)) with h0 | h0
        · omega
        · have hsub : Ico y (H + 1 + x c - W) ⊆ gx := fun z hz => by
            simp only [mem_Ico] at hz
            simp only [hgx, mem_filter]
            exact ⟨hyG z hz.1 (by omega), by omega, by omega⟩
          have := card_le_card hsub
          rw [Nat.card_Ico] at this
          omega
    have h0 : #((∅ : Finset ℕ).filter (x c + R ≤ ·)) = 0 := by simp
    have he1 : e ≤ 1 := by simp only [he]; split_ifs <;> omega
    rw [hΛ]
    omega
  obtain ⟨r0, hr0⟩ := card_pos.1 (by omega : 0 < #Λ)
  simp only [hΛ, mem_filter, mem_Ico] at hr0
  obtain ⟨⟨hr0R, hr0H⟩, hr0y, hr0G, -, hr0W⟩ := hr0
  have hsumlt : ∀ j < L, x j + ys j < x c + R := fun j hj => by
    have := hxc j hj; have := ys_R j hj; omega
  have hsumW : ∀ j < L, x j + ys j < W + y := fun j hj => by
    have := hF.up j hj; omega
  refine ⟨fun i => ys (σ i), fun r => x (σ r), fun _ => r0, ⟨fun r hr => hr, fun l hl => by omega,
    fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
    fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
    fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_,
    fun i hi i' hi' h => σinj i hi i' hi' (ys_mono.injective h), fun i _ => ys_G _,
    fun i hi l hl => (ys_R _ (σlt i hi)).trans_le hr0R, fun i hi r hr => ?_,
    fun r hr => ?_, fun r hr r' hr' h => σinj r hr r' hr' (hF.inj _ (σlt r hr) _ (σlt r' hr') h),
    fun r hr r' hr' h => σinj r hr r' hr' (hF.sinj _ (σlt r hr) _ (σlt r' hr') h),
    fun r hr => hF.avoid _ (σlt r hr), fun r hr l hl => ?_, fun l hl => by omega,
    fun l hl l' hl' _ => by omega, fun l hl l' hl' _ => by omega, fun l hl => ?_⟩,
    ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_, fun l hl => hr0y⟩,
    ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_, fun r hr => hsumW _ (σlt r hr),
      fun l hl => ?_⟩⟩
  · have := ys_R _ (σlt i hi); omega
  · have := ys_R _ (σlt i hi); have := hF.low _ (σlt r hr); omega
  · have := hF.pos _ (σlt r hr); omega
  · show x (σ r) + ys (σ r) ≠ r0 + x (σ (L - 1))
    rw [σlast]; have := hsumlt _ (σlt r hr); omega
  · show r0 + x (σ (L - 1)) ∉ G
    rw [σlast, Nat.add_comm]; exact hr0G
  · show ys (σ i) ≠ y
    have := ys_R _ (σlt i hi); omega
  · show ys (σ i) < q + (3 * b + 3 * b - b + K) + y
    have := ys_R _ (σlt i hi); omega
  · show r0 + x (σ (L - 1)) < W + y
    rw [σlast]; omega

/-- Induction over the forced value of `rates`: closed under `max`, true at every option. -/
theorem Scr.ratesF_ind (τ : Tup) (Q : ℤ → Prop) (hmax : ∀ a b, Q a → Q b → Q (max a b))
    (hO1 : τ.P = 1 ∧ τ.h % 3 = 2 ∧ τ.h + τ.l + τ.ρ + τ.e + τ.t > τ.h →
      Q (((τ.h + τ.P) / 3 : ℕ) - 1))
    (hO0 : ¬ (τ.P = 1 ∧ τ.h % 3 = 2 ∧ τ.h + τ.l + τ.ρ + τ.e + τ.t > τ.h) →
      Q (((τ.h + τ.P) / 3 : ℕ) - 0))
    (hA : Q ((τ.h / 3 + min (τ.P - 1) (min ((τ.P - 1 + (τ.h - 2 * (τ.h / 3))) / 2)
      (τ.P / 3 + (τ.h - 2 * (τ.h / 3)))) : ℕ) : ℤ))
    (hB : Q (((τ.s - τ.l) / 3 + min (τ.P - 1) (min ((τ.P - 1 + (τ.h + 1) / 2) / 2)
      ((τ.P - τ.e) / 3 + (τ.h + 1) / 2)) : ℕ) : ℤ))
    (h1 : τ.P % 3 = 2 ∧ τ.P ≥ 5 ∧ τ.e = 0 → Q ((τ.h / 3 + τ.P / 3 + 1 : ℕ) : ℤ))
    (h2 : τ.h % 3 = 1 ∧ τ.h ≥ 7 ∧ τ.h + τ.l + τ.ρ = τ.h ∧ τ.P = 2 → Q ((τ.h / 3 + 2 : ℕ) : ℤ))
    (h3 : τ.h % 3 = 2 ∧ τ.h ≥ 5 ∧ τ.h + τ.l + τ.ρ = τ.h ∧ τ.P = 2 → Q ((τ.h / 3 + 2 : ℕ) : ℤ))
    (h4 : τ.h ≥ 1 ∧ τ.P % 3 = 2 ∧ τ.P ≥ 8 ∧ τ.e = 0 → Q ((τ.h / 3 + τ.P / 3 + 2 : ℕ) : ℤ))
    (h5 : τ.h % 3 = 2 ∧ τ.h ≥ 5 ∧ τ.h + τ.l + τ.ρ = τ.h + 1 ∧ τ.P = 2 →
      Q ((τ.h / 3 + 2 : ℕ) : ℤ)) :
    Q (Scr.rates τ).1 := by
  unfold Scr.rates
  dsimp only
  split_ifs <;> (repeat' apply hmax) <;> first
    | exact hA | exact hB | exact hO1 ‹_› | exact hO0 ‹_› | exact h1 ‹_› | exact h2 ‹_›
    | exact h3 ‹_› | exact h4 ‹_› | exact h5 ‹_›

theorem CoreP.congr {X0 B L N D X0' B' L' N' D' : ℕ} {pp lc lc' : ℕ → ℕ} (h1 : X0 = X0')
    (h2 : B = B') (h3 : L = L') (h4 : N = N') (h5 : D = D') (h6 : lc = lc')
    (h : CoreP X0 B L N D pp lc) : CoreP X0' B' L' N' D' pp lc' := by
  subst h1 h2 h3 h4 h5 h6; exact h

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- Parent order of case E: height-one parents, then the height-two parent. -/
noncomputable def eP (u v : V) : ℕ := if v ∈ hch T u then mR3 T u v else #(hch T u)
noncomputable def eG (u w : V) : ℕ := if w ∈ bareG T u then eP T u (T.par w) else #(hch T u)

theorem eP_hch {u v : V} (h : v ∈ hch T u) : eP T u v = mR3 T u v := by simp only [eP, if_pos h]
theorem eP_sch {u v : V} (h : v ∈ sch T u) : eP T u v = #(hch T u) := by
  have : v ∉ hch T u := fun h' => Finset.disjoint_left.1 (hch_sch_disj T u) h' h
  simp only [eP, if_neg this]

/-- The enumerations of case E (`P = 1`, `ℓ = ρ = 0`, `e = 0`, `s = 1`). -/
theorem enum_exc (u : V) (hP : #(cents T u) = 1) (hs : s2 T u = 1) (hl : #(mixd T u) = 0)
    (hT : #(bareG T u) = #(hch T u)) (hD : #(fLv T u) = 1) :
    Enum T u (tLv T u) (#(hch T u) + s2 T u) (#(bareG T u) + #(cents T u)) #(fLv T u)
      (fun r => r) (fun _ => #(hch T u)) (oD T u) (eP T u) (eG T u) (fun _ => 0) := by
  have hmix : mixd T u = ∅ := card_eq_zero.1 hl
  have bpar : ∀ w ∈ bareG T u, T.par w ∈ hch T u := fun w hw => by
    rcases bare_par T hw with h | h
    · exact h
    · rw [hmix] at h; simp at h
  have hsch : ∀ v ∈ sch T u, ∀ w ∈ sch T u, v = w := fun v hv w hw =>
    card_le_one.1 (by have : #(sch T u) = s2 T u := rfl; omega) v hv w hw
  have hcen : ∀ v ∈ cents T u, ∀ w ∈ cents T u, v = w := fun v hv w hw =>
    card_le_one.1 (by omega) v hv w hw
  have hlf : ∀ v ∈ fLv T u, ∀ w ∈ fLv T u, v = w := fun v hv w hw =>
    card_le_one.1 (by omega) v hv w hw
  have himg : (bareG T u).image T.par = hch T u := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
      exact bpar w hw
    · refine card_le_card fun c hc => ?_
      obtain ⟨hcu, h1, h2⟩ := (mem_hch T).1 hc
      obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 ((htGe_one T).1 h1)
      refine mem_image.2 ⟨w, ?_, ch_par T hw⟩
      simp only [bareG, mem_filter, mem_gS]
      refine ⟨⟨c, hcu, fun h3 => h2 (htGe_mono T h3), hw⟩, ?_⟩
      by_contra hne
      exact h2 (htGe_of_ch T hw ((htGe_one T).2 hne))
  have hinj : Set.InjOn T.par (bareG T u) := by
    rw [← card_image_iff, himg, hT]
  have ePlt : ∀ v ∈ pars T u, eP T u v ≤ #(hch T u) := fun v hv => by
    rcases mem_union.1 ((pars_eq T u) ▸ hv) with h | h
    · rw [eP_hch T h]; exact (mR3_lt T h).le
    · rw [eP_sch T h]
  have ePi : ∀ v ∈ pars T u, ∀ w ∈ pars T u, eP T u v = eP T u w → v = w := fun v hv w hw h => by
    have i3 : ∀ v ∈ hch T u, ∀ w ∈ hch T u, mR3 T u v = mR3 T u w → v = w :=
      (enumOf_enum _ _).inj
    rcases mem_union.1 ((pars_eq T u) ▸ hv) with a | a <;>
      rcases mem_union.1 ((pars_eq T u) ▸ hw) with b | b
    · rw [eP_hch T a, eP_hch T b] at h; exact i3 v a w b h
    · rw [eP_hch T a, eP_sch T b] at h; have := mR3_lt T a; omega
    · rw [eP_sch T a, eP_hch T b] at h; have := mR3_lt T b; omega
    · exact hsch v a w b
  have eGc : ∀ w ∈ cents T u, eG T u w = #(hch T u) := fun w hw => by
    simp only [eG, if_neg (cent_not_bare T hw)]
  have eGb : ∀ w ∈ bareG T u, eG T u w = mR3 T u (T.par w) := fun w hw => by
    simp only [eG, if_pos hw, eP_hch T (bpar w hw)]
  exact {
    hD := fun v hv => (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
    hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
    hP := fun v hv => by have := ePlt v hv; omega
    hPi := ePi
    hG := fun w hw => by
      by_cases hb : w ∈ bareG T u
      · have := mR3_lt T (bpar w hb)
        rw [eGb w hb, eP_hch T (bpar w hb)]
        exact ⟨by omega, rfl⟩
      · have hc := bare_or_cent T hw hb
        rw [eGc w hc, eP_sch T (par_cent T hc)]
        exact ⟨by omega, rfl⟩
    hGi := fun v hv w hw h => by
      by_cases hbv : w ∈ bareG T u <;> by_cases hbw : v ∈ bareG T u
      · rw [eGb w hbv, eGb v hbw] at h
        exact hinj hbw hbv (ePi _ (gS_par T hv).1 _ (gS_par T hw).1
          (by rw [eP_hch T (bpar v hbw), eP_hch T (bpar w hbv)]; exact h))
      · have hc := bare_or_cent T hv hbw
        have := mR3_lt T (bpar w hbv)
        rw [eGb w hbv, eGc v hc] at h; omega
      · have hc := bare_or_cent T hw hbv
        have := mR3_lt T (bpar v hbw)
        rw [eGb v hbw, eGc w hc] at h; omega
      · exact hcen v (bare_or_cent T hv hbw) w (bare_or_cent T hw hbv)
    hL := fun x hx => ⟨by omega, by rw [eGc _ (fLv_cent T hx)]⟩
    hLi := fun v hv w hw _ => hlf v hv w hw }

/-- **Case E at the tree** (`stage.tex` Cor 2, `original` with extra unit): `P = 1`, `h ≡ 2`
mod 3, `T = h`, `e = 0`; saving `⌊h/3⌋ + 1`. -/
theorem exc_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) (hP : (tupOf T u).P = 1) (hh : (tupOf T u).h % 3 = 2)
    (hT : (tupOf T u).l + (tupOf T u).ρ = 0) (he : (tupOf T u).e = 0) :
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta =
        Scr.formula (tupOf T u) + 6 * (((tupOf T u).h / 3 + 1 : ℕ) : ℤ) := by
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have eT : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = #(bareG T u) := (card_bareG T u).symm
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have eP' : (tupOf T u).P = #(cents T u) := rfl
  have es : s2 T u = (tupOf T u).s := rfl
  have el : #(mixd T u) = (tupOf T u).l := rfl
  have hv := tup_valid' T u
  have hsP := hv.1
  set b := (tupOf T u).h / 3 + 1 with hbdef
  have hb3 : 3 * b = #(hch T u) + 1 := by omega
  have hC := CoreP.congr (X0' := #(hch T u) + s2 T u + (#(bareG T u) + #(cents T u)) - b)
    (B' := #(hch T u) + s2 T u + #(fLv T u) + #(cents T u) - 1 - (0 + 0))
    (L' := #(hch T u) + s2 T u) (N' := #(bareG T u) + #(cents T u)) (D' := #(fLv T u))
    (lc' := fun _ => #(hch T u)) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by funext _; omega) (coreE (b := b) (by omega))
  obtain ⟨hS, hU⟩ := lemma1_core T col hcol u hC (by omega)
    (enum_exc T u (by omega) (by omega) (by omega) (by omega) (by omega))
  refine ⟨_, _, cont_of_slot' T col hcol u hS, hU, ?_⟩
  have hn := tup_n0' T u
  have hz : ((tupOf T u).eta : ℤ) = (if 0 < (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ ∨
      (tupOf T u).e < (tupOf T u).P then 1 else 0) := by
    unfold Tup.eta Tup.T; split_ifs <;> simp
  have hbL : b ≤ #(hch T u) + s2 T u + (#(bareG T u) + #(cents T u)) := by omega
  have hgc : 0 + 0 ≤ #(hch T u) + s2 T u + #(fLv T u) + #(cents T u) - 1 := by omega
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

/-- A forced and terminal saving `v` realised at `u`. -/
def FSav (u : V) (v : ℤ) : Prop :=
  ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
    sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * v

theorem FSav.of_nat {u : V} {n : ℕ} {v : ℤ} (h : ∃ A B, Sav T col u .forced A B ∧
    Sav T col u .term A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta =
      Scr.formula (tupOf T u) + 6 * ((n : ℕ) : ℤ)) (hv : (n : ℤ) = v) : FSav T col u v := by
  obtain ⟨A, B, h1, h2, h3⟩ := h; exact ⟨A, B, h1, h2, by rw [h3, hv]⟩

theorem FSav.max {u : V} {a b : ℤ} (ha : FSav T col u a) (hb : FSav T col u b) :
    FSav T col u (max a b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

/-- **Ordinary choices** (`stage.tex` l.214–232) via `gen_sav`. -/
theorem ordF (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {g b c : ℕ}
    (hgh : g ≤ (tupOf T u).h) (hgP : g + c + 1 ≤ (tupOf T u).P) (h3b : 3 * b ≤ (tupOf T u).h)
    (h2b : 2 * b ≤ (tupOf T u).h - g) (h3c : 3 * c ≤ (tupOf T u).P)
    (h2c : 2 * c ≤ (tupOf T u).P - 1 - g) : FSav T col u ((b + g + c : ℕ) : ℤ) :=
  FSav.of_nat T col (gen_sav T col hcol u hgh hgP (by omega)
    (Scr.ord_ok (by omega) h3b h2b) (Scr.ord_ok (by omega) h3c h2c)) rfl

/-- **Second `regular` choice** (`stage.tex` l.246–258): case M with `⌊(s-ℓ)/3⌋` and `I(w, y)`. -/
theorem reg2F (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hs : 0 < (tupOf T u).s)
    {g c : ℕ} (hg : g ≤ ((tupOf T u).h + 1) / 2) (hgP : g + c + 1 ≤ (tupOf T u).P)
    (h3c : c = 0 ∨ 3 * c + (tupOf T u).e ≤ (tupOf T u).P) (h2c : 2 * c + g + 1 ≤ (tupOf T u).P) :
    FSav T col u (((((tupOf T u).s - (tupOf T u).l) / 3) + g + c : ℕ) : ℤ) := by
  have hv := tup_valid' T u
  have hsP := hv.1
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have eP : (tupOf T u).P = #(cents T u) := rfl
  have es : s2 T u = (tupOf T u).s := rfl
  have el : #(mixd T u) = (tupOf T u).l := rfl
  refine FSav.of_nat T col (max_savc T col hcol u (b := ((tupOf T u).s - (tupOf T u).l) / 3)
    hg hgP (by omega) (by omega) ⟨_, firstA T u hs, by simp, fun j hj => ?_⟩
    (fun rk hrk hne => ?_)) rfl
  · rw [Scr.getD_map_range _ hj, es, el]
  · refine ⟨(List.range #(fLv T u)).map fun i => ((min (rk i) (#(cents T u) - 1 - g) : ℕ) : ℤ) - c,
      ?_, by simp, fun i hi => by rw [Scr.getD_map_range _ hi]⟩
    rcases h3c with h0 | h3
    · subst h0
      refine Scr.listOK_nonneg fun x hx => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      simp
    · refine Stage.listOK_ranks (P := #(cents T u)) (e := (tupOf T u).e) (c := c) (g := g) rk
        (by simpa using hrk) (by simpa using hne) (by simp; omega) (by omega) (by omega)
        (fun j hj => ?_)
      simp only [List.length_map, List.length_range] at hj
      rw [Scr.getD_map_range _ hj]

/-- **Every forced option of `rates`** (`stage.tex` Corollary 2), at `t' ≤ t` direct leaves. -/
theorem ratesF_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) {t' : ℕ} (_ht : t' ≤ (tupOf T u).t) :
    FSav T col u (Scr.rates ((tupOf T u).wt t')).1 := by
  have hv := tup_valid' T u
  have hsP := hv.1
  have hP1 : 1 ≤ (tupOf T u).P := le_trans hs hsP
  refine Scr.ratesF_ind ((tupOf T u).wt t') (FSav T col u) (fun a b ha hb => FSav.max T col ha hb)
    (fun hc => ?_) (fun hc => ?_) ?_ ?_ (fun hc => ?_) (fun hc => ?_) (fun hc => ?_) (fun hc => ?_)
    (fun hc => ?_)
  · -- `original`, no extra unit: `P = 1`, `h ≡ 2`
    simp only [Tup.wt] at hc ⊢
    exact FSav.of_nat T col (gen_sav T col hcol u (g := 0) (b := (tupOf T u).h / 3) (c := 0) (by omega)
      (by omega) (by omega) (Scr.ord_ok (by omega) (by omega) (by omega))
      (Scr.ord_ok (by omega) (by omega) (by omega))) (by push_cast; omega)
  · simp only [Tup.wt] at hc ⊢
    by_cases hx : (tupOf T u).P = 1 ∧ (tupOf T u).h % 3 = 2
    · -- `original` with the extra unit: case E
      obtain ⟨A, B, h1, h2, h3⟩ := exc_sav T col hcol u hs hx.1 hx.2 (by omega) (by omega)
      exact ⟨A, B, h1, h2, by rw [h3]; push_cast; omega⟩
    · -- `original`: `b₀`, carry, `c₀`
      have key := ordF T col hcol u (g := if 2 ≤ (tupOf T u).P ∧ 3 ≤ (tupOf T u).h % 3 + (tupOf T u).P % 3 then 1 else 0)
        (b := (tupOf T u).h / 3) (c := (tupOf T u).P / 3) (by split_ifs <;> omega) (by split_ifs <;> omega)
        (by omega) (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega)
      obtain ⟨A, B, h1, h2, h3⟩ := key
      exact ⟨A, B, h1, h2, by rw [h3]; push_cast; split_ifs <;> omega⟩
  · -- first `regular`
    simp only [Tup.wt]
    set x := (tupOf T u).h - 2 * ((tupOf T u).h / 3)
    set I := min ((tupOf T u).P - 1) (min (((tupOf T u).P - 1 + x) / 2) ((tupOf T u).P / 3 + x))
    have key := ordF T col hcol u (g := I - (I - x)) (b := (tupOf T u).h / 3) (c := I - x)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact FSav.of_nat T col key (by push_cast; omega)
  · -- second `regular`
    simp only [Tup.wt]
    set y := ((tupOf T u).h + 1) / 2
    set I := min ((tupOf T u).P - 1) (min (((tupOf T u).P - 1 + y) / 2) (((tupOf T u).P - (tupOf T u).e) / 3 + y))
    have key := reg2F T col hcol u hs (g := I - (I - y)) (c := I - y) (by omega) (by omega)
      (by omega) (by omega)
    exact FSav.of_nat T col key (by push_cast; omega)
  · -- `clip`
    simp only [Tup.wt] at hc ⊢
    have h2 : Scr.ListOK ((Scr.cutV ((tupOf T u).P + (tupOf T u).e) (tupOf T u).P ((tupOf T u).P - 1 - 0) true).map
        (· - (((tupOf T u).P / 3 + 1 : ℕ) : ℤ))) := by
      rw [hc.2.2, Nat.add_zero]; exact Scr.diag_ok (by omega) (by omega)
    exact FSav.of_nat T col (gen_sav T col hcol u (g := 0) (b := (tupOf T u).h / 3) (c := (tupOf T u).P / 3 + 1)
      (by omega) (by omega) (by omega) (Scr.ord_ok (by omega) (by omega) (by omega)) h2)
      (by push_cast; ring)
  · -- `pair`, `h ≡ 1`, `T = h`
    simp only [Tup.wt] at hc ⊢
    have h1 : Scr.ListOK ((Scr.cutV ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) (tupOf T u).h ((tupOf T u).h - 1) true).map
        (· - (((tupOf T u).h / 3 + 1 : ℕ) : ℤ))) := by
      rw [hc.2.2.1]; exact Scr.diag_ok (by omega) (by omega)
    exact FSav.of_nat T col (gen_sav T col hcol u (g := 1) (b := (tupOf T u).h / 3 + 1) (c := 0)
      (by omega) (by omega) (by omega) h1 (Scr.ord_ok (by omega) (by omega) (by omega)))
      (by push_cast; ring)
  · -- `pair`, `h ≡ 2`, `T = h`
    simp only [Tup.wt] at hc ⊢
    have h1 : Scr.ListOK ((Scr.cutV ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) (tupOf T u).h ((tupOf T u).h - 1) true).map
        (· - (((tupOf T u).h / 3 + 1 : ℕ) : ℤ))) := by
      rw [hc.2.2.1]; exact Scr.diag_ok (by omega) (by omega)
    exact FSav.of_nat T col (gen_sav T col hcol u (g := 1) (b := (tupOf T u).h / 3 + 1) (c := 0)
      (by omega) (by omega) (by omega) h1 (Scr.ord_ok (by omega) (by omega) (by omega)))
      (by push_cast; ring)
  · -- `clip2`
    simp only [Tup.wt] at hc ⊢
    have h2 : Scr.ListOK ((Scr.cutV ((tupOf T u).P + (tupOf T u).e) (tupOf T u).P ((tupOf T u).P - 1 - 1) true).map
        (· - (((tupOf T u).P / 3 + 1 : ℕ) : ℤ))) := by
      rw [hc.2.2.2, Nat.add_zero]
      by_cases h8 : (tupOf T u).P = 8
      · rw [h8]; exact Scr.clip2_eight
      · exact Scr.diag_ok (by omega) (by omega)
    exact FSav.of_nat T col (gen_sav T col hcol u (g := 1) (b := (tupOf T u).h / 3) (c := (tupOf T u).P / 3 + 1)
      (by omega) (by omega) (by omega) (Scr.ord_ok (by omega) (by omega) (by omega)) h2)
      (by push_cast; ring)
  · -- `pair`, `T = h + 1`
    simp only [Tup.wt] at hc ⊢
    have h1 : Scr.ListOK ((Scr.cutV ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) (tupOf T u).h ((tupOf T u).h - 1) true).map
        (· - (((tupOf T u).h / 3 + 1 : ℕ) : ℤ))) := by
      have e1 : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = 3 * ((tupOf T u).h / 3 + 1) := by omega
      have e2 : (tupOf T u).h = 3 * ((tupOf T u).h / 3 + 1) - 1 := by omega
      have e3 : (tupOf T u).h - 1 = 3 * ((tupOf T u).h / 3 + 1) - 2 := by omega
      rw [e1, e3]
      conv => arg 1; arg 2; arg 2; rw [e2]
      exact Scr.pair_ok (by omega)
    exact FSav.of_nat T col (gen_sav T col hcol u (g := 1) (b := (tupOf T u).h / 3 + 1) (c := 0)
      (by omega) (by omega) (by omega) h1 (Scr.ord_ok (by omega) (by omega) (by omega)))
      (by push_cast; ring)

end Tree


end SevenFifths
