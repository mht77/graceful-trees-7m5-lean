import SFScOrd
import SFScRatesG

/-!
# [A] Lemma 6 for `s ≥ 2`, `s ≠ 3` (`source-18b/arc/proof.tex` l.575–631)

`coreA`: the ordinary core of Theorem 5 at `h = T = g = 0` with the first saving `b₀ + 1`,
`b₀ = ⌊s/3⌋`: centre lists `[max(q+1, R - y_j), W')`, of size at least `P + min(j, s-2) - b₀`
(the guard `H` lies above every list sum when `q = 0` and `y_j = j ≤ s - 2`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- The leaf-list credit at `g = 0`: only the cutoff `δ`, paid by the guards in `[y, H)`. -/
theorem credit0 {R W H y x0 : ℕ} {G : Finset ℕ} (hx0 : x0 < W) (hRy : R ≤ y)
    (hns : H + 1 ≤ R + W ∨ H + 1 + x0 ≤ W + y) (hyG : ∀ z, y ≤ z → z < H → z ∈ G) :
    H + 1 - (W + y - x0) ≤ #(G.filter (fun z => R ≤ z ∧ z < x0 + R)) := by
  classical
  rcases hns with hns | hns
  · have hsub : Ico y (min H (x0 + R)) ⊆ G.filter (fun z => R ≤ z ∧ z < x0 + R) := fun z hz => by
      simp only [mem_Ico, lt_min_iff] at hz
      exact mem_filter.2 ⟨hyG z hz.1 hz.2.1, by omega, hz.2.2⟩
    have := card_le_card hsub
    rw [Nat.card_Ico] at this
    omega
  · omega

/-- The leaf stage of Theorem 5 at `h = T = g = 0` (lists `[R, H] ∖ {y}` with the last saving `c`
at the centre ranks), after any first stage. -/
theorem finishA {s c P D q K H y R X0 : ℕ} {G : Finset ℕ} {pc lc' ys x : ℕ → ℕ}
    (hd2 : ∀ rk : ℕ → ℕ, (∀ i < D, rk i < P) → (∀ a < P, ∃ i < D, rk i = a) →
      ∃ d2 : List ℤ, Scr.ListOK d2 ∧ d2.length = D ∧
        ∀ i < D, d2.getD i 0 ≤ ((min (rk i) (P - 1) : ℕ) : ℤ) - c)
    (hpc : ∀ j < P, pc j < s)
    (hlc : ∀ i < D, lc' i < P) (hlcs : ∀ j < P, ∃ i < D, lc' i = j)
    (hcP : c + 1 ≤ P) (hcD : c ≤ D)
    (hK : #G ≤ K) (hH : H = s + D + P - 1 - c + K) (hyH : y ≤ H)
    (hyG : ∀ z, y ≤ z → z ≤ H → z ∈ G)
    (ys_R : ∀ i < s, ys i < R) (ys_inj : ∀ i < s, ∀ i' < s, ys i = ys i' → i = i')
    (ys_G : ∀ i < s, ys i ∉ G) (hz : R ≤ s + #(G.filter (· < R))) (hRy : R ≤ y)
    (hx : ∀ j < P, q + 1 ≤ x j ∧ R ≤ x j + ys (pc j) ∧ x j < q + (X0 + K) ∧
      x j + ys (pc j) ∉ G ∧ x j + ys (pc j) < q + (X0 + K) + y ∧
      (H + 1 ≤ R + (q + (X0 + K)) ∨ H + 1 + x j ≤ q + (X0 + K) + y))
    (hxinj : ∀ j < P, ∀ j' < P, x j = x j' → j = j')
    (hsinj : ∀ j < P, ∀ j' < P, x j + ys (pc j) = x j' + ys (pc j') → j = j') :
    ∃ lp, Lay q G (X0 + K) (H + 1) 0 s P D pc lc' (fun _ => 0) ys x lp ∧
      LayNe 0 s D (fun _ => 0) ys lp y ∧
      LayLt 0 s P D pc lc' (fun _ => 0) ys x lp (q + (X0 + K) + y) := by
  classical
  set W := q + (X0 + K) with hW
  set p : ℕ → ℕ := fun j => ys (pc j) with hp
  have pR : ∀ j < P, p j < R := fun j hj => ys_R _ (hpc j hj)
  have hsumW : ∀ j < P, x j + p j < W + y := fun j hj => (hx j hj).2.2.2.2.1
  have hsumG : ∀ j < P, x j + p j ∉ G := fun j hj => (hx j hj).2.2.2.1
  -- ranks of the centres by position
  set rk : ℕ → ℕ := fun j => #((range P).filter (fun j' => x j' < x j)) with hrk
  have rk_lt_of : ∀ j < P, ∀ j' < P, x j < x j' → rk j < rk j' := fun j hj j' hj' hlt => by
    apply card_lt_card
    refine (ssubset_iff_of_subset fun a ha => ?_).2 ⟨j, ?_, ?_⟩
    · simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.trans hlt⟩
    · simp only [mem_filter, mem_range]; exact ⟨hj, hlt⟩
    · simp
  have hrkE : IsEnum (range P) rk := by
    refine ⟨fun j hj => ?_, fun j hj j' hj' e => ?_⟩
    · rw [card_range]
      have : (range P).filter (fun j' => x j' < x j) ⊆ (range P).erase j :=
        fun a ha => by
          simp only [mem_filter] at ha
          exact mem_erase.2 ⟨fun e' => by rw [e'] at ha; exact lt_irrefl _ ha.2, ha.1⟩
      have := card_le_card this
      rw [card_erase_of_mem hj, card_range] at this
      have := mem_range.1 hj
      show #((range P).filter (fun j' => x j' < x j)) < P; omega
    · rw [mem_range] at hj hj'
      by_contra hne
      rcases lt_trichotomy (x j) (x j') with h1 | h1 | h1
      · have := rk_lt_of j hj j' hj' h1; omega
      · exact hne (hxinj j hj j' hj' h1)
      · have := rk_lt_of j' hj' j hj h1; omega
  have hJ : ∀ j < P, #((range P).filter (fun j' => x j < x j')) + rk j + 1 = P := by
    intro j hj
    have h1 := card_filter_add_card_filter_not (s := range P) (fun j' => x j' < x j)
    have h2 : (range P).filter (fun j' => ¬ x j' < x j) =
        insert j ((range P).filter (fun j' => x j < x j')) := by
      ext a
      simp only [mem_filter, mem_insert, mem_range, not_lt]
      constructor
      · rintro ⟨ha, hle⟩
        by_cases e : a = j
        · exact Or.inl e
        · right; refine ⟨ha, lt_of_le_of_ne hle fun e' => e (hxinj a ha j hj e'.symm)⟩
      · rintro (rfl | ⟨ha, hlt⟩)
        · exact ⟨hj, le_rfl⟩
        · exact ⟨ha, hlt.le⟩
    rw [h2, card_insert_of_notMem (by simp), card_range] at h1
    show _ + #((range P).filter (fun j' => x j' < x j)) + 1 = P
    omega
  obtain ⟨d2, hd2ok, hd2l, hd2b⟩ := hd2 (fun i => rk (lc' i))
    (fun i hi => by have := hrkE.lt _ (mem_range.2 (hlc i hi)); rwa [card_range] at this)
    (fun a ha => by
      obtain ⟨j, hj, hja⟩ := hrkE.surj (show a < #(range P) by rwa [card_range])
      obtain ⟨i, hi, hij⟩ := hlcs j (mem_range.1 hj)
      exact ⟨i, hi, by simp only [hij, hja]⟩)
  -- leaf lists
  set S : Finset ℕ := (range P).image (fun j => x j + p j) with hS
  let Λ : ℕ → Finset ℕ := fun i => (Ico R (H + 1)).filter
    (fun r => r ≠ y ∧ x (lc' i) + r ∉ G ∧ x (lc' i) + r ∉ S ∧ x (lc' i) + r < W + y)
  have hcnt : ∀ i < D, (D : ℤ) + d2.getD i 0 ≤ #(Λ i) := by
    intro i hi
    set j0 := lc' i with hj0
    have hj0P := hlc i hi
    set x0 := x j0 with hx0
    set later := (range P).filter (fun j => x0 < x j) with hlater
    set cx := (range P).filter (fun j => x0 < x j ∧ x j + p j < x0 + R) with hcx
    set gx := G.filter (fun z => R ≤ z ∧ z < x0 + R) with hgx
    have fc := filt_countM R (H + 1) y x0 (W + y) G S
    have hyc : #((Ico R (H + 1)).filter (· = y)) ≤ 1 :=
      (card_le_card (show (Ico R (H + 1)).filter (· = y) ⊆ {y} from fun r hr => by
        simp only [mem_filter] at hr; simp [hr.2])).trans (by simp)
    have hSf : #(S.filter (x0 + R ≤ ·)) + #cx ≤ #later := by
      have hsub : S.filter (x0 + R ≤ ·) ⊆
          (later.filter (fun j => ¬ x j + p j < x0 + R)).image (fun j => x j + p j) := fun z hz => by
        simp only [hS, mem_filter, mem_image, mem_range] at hz
        obtain ⟨⟨j, hj, rfl⟩, hle⟩ := hz
        refine mem_image.2 ⟨j, ?_, rfl⟩
        simp only [hlater, mem_filter, mem_range]
        refine ⟨⟨hj, ?_⟩, by omega⟩
        by_contra hn
        have := pR j hj; omega
      have c1 := (card_le_card hsub).trans card_image_le
      have c2 := card_filter_add_card_filter_not (s := later) (fun j => x j + p j < x0 + R)
      have e1 : later.filter (fun j => x j + p j < x0 + R) = cx := by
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
    have hx0W : x0 < W := (hx j0 hj0P).2.2.1
    have hcr : H + 1 - (W + y - x0) ≤ #gx := credit0 hx0W hRy (hx j0 hj0P).2.2.2.2.2
      (fun z h1 h2 => hyG z h1 h2.le)
    have hJ0 : #later + rk j0 + 1 = P := hJ j0 hj0P
    have hd : d2.getD i 0 ≤ ((min (rk j0) (P - 1) : ℕ) : ℤ) - c := hd2b i hi
    have hmin4 : (min (rk j0) (P - 1) : ℕ) ≤ rk j0 := min_le_left _ _
    have key : D + min (rk j0) (P - 1) - c ≤ #(Λ i) := by
      show D + min (rk j0) (P - 1) - c ≤ #((Ico R (H + 1)).filter (fun r => r ≠ y ∧
        x0 + r ∉ G ∧ x0 + r ∉ S ∧ x0 + r < W + y))
      omega
    have : ((D + min (rk j0) (P - 1) - c : ℕ) : ℤ) ≤ #(Λ i) := by exact_mod_cast key
    have : ((D + min (rk j0) (P - 1) - c : ℕ) : ℤ) ≥
        (D : ℤ) + ((min (rk j0) (P - 1) : ℕ) : ℤ) - c := by push_cast; omega
    omega
  obtain ⟨lp, hlp, hlpi⟩ := Stage.list_pick hd2ok hd2l Λ (fun i => x (lc' i)) hcnt
  have hΛ : ∀ i < D, R ≤ lp i ∧ lp i < H + 1 ∧ lp i ≠ y ∧ x (lc' i) + lp i ∉ G ∧
      x (lc' i) + lp i ∉ S ∧ x (lc' i) + lp i < W + y := fun i hi => by
    have := hlp i hi
    simp only [Λ, mem_filter, mem_Ico] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
  have hlay : Lay q G (X0 + K) (H + 1) 0 s P D pc lc' (fun _ => 0) ys x lp :=
    { pp_lt := hpc
      lc_lt := hlc
      dl_lt := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_inj := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_G := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_yp := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_lp := fun j hj => absurd hj (Nat.not_lt_zero _)
      yp_lt := fun i hi => by have := ys_R i hi; omega
      yp_inj := ys_inj
      yp_G := ys_G
      yp_lp := fun i hi l hl => (ys_R i hi).trans_le (hΛ l hl).1
      yp_row := fun i hi r hr => by
        have h1 : R ≤ x r + ys (pc r) := (hx r hr).2.1
        have := ys_R i hi
        omega
      xp_rng := fun r hr => ⟨(hx r hr).1, (hx r hr).2.2.1⟩
      xp_inj := hxinj
      row_inj := hsinj
      row_G := hsumG
      row_lf := fun r hr l hl e' => (hΛ l hl).2.2.2.2.1 (by
        rw [hS, mem_image]
        exact ⟨r, mem_range.2 hr, by show x r + ys (pc r) = _; rw [e', Nat.add_comm]⟩)
      lp_lt := fun l hl => (hΛ l hl).2.1
      lp_inj := fun l hl l' hl' e' => by_contra fun hne => (hlpi l hl l' hl' hne).1 e'
      lf_inj := fun l hl l' hl' e' => by_contra fun hne => (hlpi l hl l' hl' hne).2 (by
        beta_reduce at e' ⊢; omega)
      lf_G := fun l hl => by rw [Nat.add_comm]; exact (hΛ l hl).2.2.2.1 }
  refine ⟨lp, hlay, ⟨fun j hj => absurd hj (Nat.not_lt_zero _),
    fun i hi => by have := ys_R i hi; omega, fun i hi => (hΛ i hi).2.2.1⟩,
    ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => by have := ys_R i hi; omega,
      fun r hr => hsumW r hr, fun i hi => by have := (hΛ i hi).2.2.2.2.2; beta_reduce; omega⟩⟩

theorem coreA {s b0 c P D : ℕ} {pc lc' : ℕ → ℕ} {d1 : List ℤ}
    (hd1 : Scr.ListOK d1) (hd1l : d1.length = P)
    (hd1b : ∀ j < P, d1.getD j 0 ≤ ((min (pc j) (s - 2) : ℕ) : ℤ) - b0)
    (hd2 : ∀ rk : ℕ → ℕ, (∀ i < D, rk i < P) → (∀ a < P, ∃ i < D, rk i = a) →
      ∃ d2 : List ℤ, Scr.ListOK d2 ∧ d2.length = D ∧
        ∀ i < D, d2.getD i 0 ≤ ((min (rk i) (P - 1) : ℕ) : ℤ) - c)
    (hpc : ∀ j < P, pc j < s)
    (hlc : ∀ i < D, lc' i < P) (hlcs : ∀ j < P, ∃ i < D, lc' i = j)
    (hs : 2 ≤ s) (hcP : c + 1 ≤ P) (hcD : c ≤ D) (hDc : s ≤ D - c + b0 + 1) (hbP : b0 + 1 ≤ P) :
    CorePO (s + P - (b0 + 1)) (s + D + P - 1 - c) s P D pc lc' := by
  intro q G K H y hK hH hyH hyG
  classical
  set ys := Stage.grd G 0 (fun _ => 0) with hys
  have ys_ge : ∀ i, i ≤ ys i := fun i => by simpa using Stage.grd_ge G 0 (fun _ => 0) i
  have ys_mono : StrictMono ys := Stage.grd_mono G 0 _
  have ys_G : ∀ i, ys i ∉ G := fun i => by simpa using Stage.grd_avoid G 0 (fun _ => 0) i
  set R := ys (s - 1) + 1 with hR
  have ys_R : ∀ i < s, ys i < R := fun i hi => by
    have := ys_mono.monotone (show i ≤ s - 1 by omega); omega
  have ys_R2 : ∀ i, i + 2 ≤ s → ys i + 2 ≤ R := fun i hi => by
    have := ys_mono (show i < s - 1 by omega); omega
  have hz : R ≤ s + #(G.filter (· < R)) := by
    have h1 : ys (s - 1) ≤ 0 + (s - 1) + #(G.filter fun z => 0 ≤ z ∧ z < ys (s - 1)) :=
      Stage.grd0_cnt G 0 (s - 1)
    have h2 : #(G.filter fun z => 0 ≤ z ∧ z < ys (s - 1)) ≤ #(G.filter (· < R)) :=
      card_le_card fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
    omega
  have hGy : ∀ m ≤ y, #(G.filter (· < m)) + (H + 1 - y) ≤ K := fun m hm => by
    have hd : Disjoint (G.filter (· < m)) (Icc y H) := disjoint_left.2 fun z h1 h2 => by
      simp only [mem_filter, mem_Icc] at h1 h2; omega
    have := card_union_of_disjoint hd
    have hs : G.filter (· < m) ∪ Icc y H ⊆ G := union_subset (filter_subset _ _)
      fun z hz => by simp only [mem_Icc] at hz; exact hyG z hz.1 hz.2
    have := card_le_card hs
    rw [Nat.card_Icc] at *
    omega
  have hRy : R ≤ y := by
    by_contra hlt
    have h1 := free_count G (s - 1) y (show y ≤ ys (s - 1) by omega)
    have h2 := hGy y le_rfl
    omega
  have hHG : H ∈ G := hyG H hyH le_rfl
  -- shortening
  set X0 := s + P - (b0 + 1) with hX0
  set W := q + (X0 + K) with hW
  set sh : Prop := R + W < H + 1 with hsh
  set G' : Finset ℕ := if sh then G \ Ico y H else G with hG'
  set K' : ℕ := if sh then K - (H - y) else K with hK'
  have hlK : H + 1 - y ≤ K := by have := hGy 0 (Nat.zero_le _); omega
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
    · have hsub : Ico y H ⊆ G := fun z hz => by simp only [mem_Ico] at hz; exact hyG z hz.1 hz.2.le
      rw [card_sdiff_of_subset hsub, Nat.card_Ico]; omega
    · exact hK
  have hK'K : K' ≤ K := by simp only [hK']; split_ifs <;> omega
  have hHG' : H ∈ G' := by
    simp only [hG']; split_ifs
    · exact mem_sdiff.2 ⟨hHG, by simp⟩
    · exact hHG
  have hlowR : #(G.filter (· < R)) ≤ #(G'.filter (· < R)) := card_le_card fun z hz => by
    simp only [mem_filter] at hz ⊢
    refine ⟨by_contra fun h' => ?_, hz.2⟩
    have := (hGG' z hz.1 h').2.1; omega
  set W' := q + (X0 + K') with hW'
  have hW'W : W' ≤ W := by omega
  have hshW : sh → W' + R ≤ y := fun hs' => by
    have h1 : K' + (H - y) = K := by simp only [hK', if_pos hs']; omega
    have := hs'
    omega
  have hBX : X0 + s ≤ s + D + P - 1 - c + 1 := by omega
  -- first stage
  set p : ℕ → ℕ := fun j => ys (pc j) with hp
  have pR : ∀ j < P, p j < R := fun j hj => ys_R _ (hpc j hj)
  set lo : ℕ → ℕ := fun j => max (q + 1) (R - p j) with hlo
  set S1 : ℕ → Finset ℕ := fun j => (Ico (lo j) W').filter (fun x => x + p j ∉ G') with hS1
  have hcnt1 : ∀ j < P, (P : ℤ) + d1.getD j 0 ≤ #(S1 j) := by
    intro j hj
    have hpj := pR j hj
    set F := G'.filter (fun z => R ≤ z ∧ z < W' + p j) with hF
    have hcl : W' - lo j ≤ #(S1 j) + #F := Stage.card_list (lo j) W' (p j) G' F (fun x h1 h2 h3 => mem_filter.2 ⟨h3,
      by simp only [hlo] at h1; omega, by omega⟩)
    have hlowF : Disjoint (G'.filter (· < R)) F := disjoint_left.2 fun z h1 h2 => by
      simp only [hF, mem_filter] at h1 h2; omega
    have hc1 := card_union_of_disjoint hlowF
    have hc2 := card_le_card (union_subset (filter_subset (· < R) G') (show F ⊆ G' from filter_subset _ _))
    have hge : pc j ≤ p j := ys_ge _
    have hlo1 : lo j + p j ≤ q + R := by simp only [hlo]; omega
    have key : P + min (pc j) (s - 2) ≤ #(S1 j) + b0 := by
      by_cases hlast : pc j + 2 ≤ s
      · rw [Nat.min_eq_left (by omega)]
        by_cases hq : 1 ≤ q
        · have : p j + 2 ≤ R := ys_R2 _ hlast
          have hlo2 : lo j + p j + 1 ≤ q + R := by simp only [hlo]; omega
          omega
        · by_cases hy : pc j < p j
          · omega
          · -- q = 0 and `y_j = j`: the guard `H` meets no list sum
            have hpe : p j = pc j := by omega
            have hHF : H ∉ F := fun h => by
              simp only [hF, mem_filter] at h
              have : W' + p j ≤ H := by omega
              omega
            have hd3 : Disjoint (G'.filter (· < R) ∪ F) {H} := disjoint_singleton_right.2 fun h => by
              rcases mem_union.1 h with h | h
              · simp only [mem_filter] at h; omega
              · exact hHF h
            have := card_union_of_disjoint hd3
            have := card_le_card (union_subset (union_subset (filter_subset (· < R) G')
              (show F ⊆ G' from filter_subset _ _)) (singleton_subset_iff.2 hHG'))
            simp only [card_singleton] at *
            omega
      · rw [Nat.min_eq_right (by omega)]
        have : pc j = s - 1 := by have := hpc j hj; omega
        omega
    have hb := hd1b j hj
    have : ((min (pc j) (s - 2) : ℕ) : ℤ) + P ≤ #(S1 j) + b0 := by exact_mod_cast (by omega : min (pc j) (s - 2) + P ≤ #(S1 j) + b0)
    omega
  obtain ⟨x, hxS, hxd⟩ := Stage.list_pick hd1 hd1l S1 p hcnt1
  have hx : ∀ j < P, q + 1 ≤ x j ∧ R ≤ x j + p j ∧ x j < W' ∧ x j + p j ∉ G' := fun j hj => by
    have hm := hxS j hj
    simp only [hS1, mem_filter, mem_Ico, hlo] at hm
    have := pR j hj
    exact ⟨by omega, by omega, hm.1.2, hm.2⟩
  have hxinj : ∀ j < P, ∀ j' < P, x j = x j' → j = j' := fun j hj j' hj' e =>
    by_contra fun hne => (hxd j hj j' hj' hne).1 e
  have hsinj : ∀ j < P, ∀ j' < P, x j + p j = x j' + p j' → j = j' := fun j hj j' hj' e =>
    by_contra fun hne => (hxd j hj j' hj' hne).2 e
  have hsumlt : ∀ j < P, x j + p j < W' + R := fun j hj => by
    have := (hx j hj).2.2.1; have := pR j hj; omega
  have hsumW : ∀ j < P, x j + p j < W + y := fun j hj => by have := hsumlt j hj; omega
  have hsumG : ∀ j < P, x j + p j ∉ G := fun j hj hG => by
    by_cases hin : x j + p j ∈ G'
    · exact (hx j hj).2.2.2 hin
    · obtain ⟨hs', hyz, -⟩ := hGG' _ hG hin
      have := hshW hs'; have := hsumlt j hj; omega
  obtain ⟨lp, hlay, hne, hlt⟩ := finishA (X0 := X0) (q := q) hd2 hpc hlc hlcs hcP hcD hK
    (by rw [hH]) hyH hyG ys_R (fun i _ i' _ e => ys_mono.injective e) (fun i _ => ys_G i) hz hRy
    (fun j hj => ⟨(hx j hj).1, (hx j hj).2.1, lt_of_lt_of_le (hx j hj).2.2.1 (by rw [hW']; omega),
      hsumG j hj, hsumW j hj, by
        by_cases hs' : sh
        · right
          have h1 : K' + (H - y) = K := by simp only [hK', if_pos hs']; omega
          have := (hx j hj).2.2.1
          omega
        · left; simp only [hsh, not_lt] at hs'; exact hs'⟩)
    hxinj hsinj
  exact ⟨ys, x, lp, hlay.toLay2, hne, hlt⟩


/-- **[A] Lemma 6, `s = 1`** (`source-18b/arc/proof.tex` l.633–655), any `P ≤ D` with `c = 0`:
the parent at the first permitted position, or, when the `P` centres do not fit there, at
`a - q` with `a = min Z` (then `q > D`, no shortening, leaves anywhere in `[0, H] ∖ {y}`). -/
theorem coreA1 {s b0 c P D : ℕ} {pc lc' : ℕ → ℕ}
    (hd2 : ∀ rk : ℕ → ℕ, (∀ i < D, rk i < P) → (∀ a < P, ∃ i < D, rk i = a) →
      ∃ d2 : List ℤ, Scr.ListOK d2 ∧ d2.length = D ∧
        ∀ i < D, d2.getD i 0 ≤ ((min (rk i) (P - 1) : ℕ) : ℤ) - c)
    (hpc : ∀ j < P, pc j < s)
    (hlc : ∀ i < D, lc' i < P) (hlcs : ∀ j < P, ∃ i < D, lc' i = j)
    (hs : s = 1) (hb0 : b0 = 0) (hc0 : c = 0) (hP : 1 ≤ P) (hPD : P ≤ D) :
    CorePO (s + P - (b0 + 1)) (s + D + P - 1 - c) s P D pc lc' := by
  have hcP : c + 1 ≤ P := by omega
  have hcD : c ≤ D := by omega
  intro q G K H y hK hH hyH hyG
  classical
  set ys := Stage.grd G 0 (fun _ => 0) with hys
  have ys_ge : ∀ i, i ≤ ys i := fun i => by simpa using Stage.grd_ge G 0 (fun _ => 0) i
  have ys_mono : StrictMono ys := Stage.grd_mono G 0 _
  have ys_G : ∀ i, ys i ∉ G := fun i => by simpa using Stage.grd_avoid G 0 (fun _ => 0) i
  set R := ys (s - 1) + 1 with hR
  have ys_R : ∀ i < s, ys i < R := fun i hi => by
    have := ys_mono.monotone (show i ≤ s - 1 by omega); omega
  have ys_R2 : ∀ i, i + 2 ≤ s → ys i + 2 ≤ R := fun i hi => by
    have := ys_mono (show i < s - 1 by omega); omega
  have hz : R ≤ s + #(G.filter (· < R)) := by
    have h1 : ys (s - 1) ≤ 0 + (s - 1) + #(G.filter fun z => 0 ≤ z ∧ z < ys (s - 1)) :=
      Stage.grd0_cnt G 0 (s - 1)
    have h2 : #(G.filter fun z => 0 ≤ z ∧ z < ys (s - 1)) ≤ #(G.filter (· < R)) :=
      card_le_card fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
    omega
  have hGy : ∀ m ≤ y, #(G.filter (· < m)) + (H + 1 - y) ≤ K := fun m hm => by
    have hd : Disjoint (G.filter (· < m)) (Icc y H) := disjoint_left.2 fun z h1 h2 => by
      simp only [mem_filter, mem_Icc] at h1 h2; omega
    have := card_union_of_disjoint hd
    have hs : G.filter (· < m) ∪ Icc y H ⊆ G := union_subset (filter_subset _ _)
      fun z hz => by simp only [mem_Icc] at hz; exact hyG z hz.1 hz.2
    have := card_le_card hs
    rw [Nat.card_Icc] at *
    omega
  have hRy : R ≤ y := by
    by_contra hlt
    have h1 := free_count G (s - 1) y (show y ≤ ys (s - 1) by omega)
    have h2 := hGy y le_rfl
    omega
  have hHG : H ∈ G := hyG H hyH le_rfl
  -- shortening
  set X0 := s + P - (b0 + 1) with hX0
  have hX0P : X0 = P := by omega
  set W := q + (X0 + K) with hW
  set sh : Prop := R + W < H + 1 with hsh
  set G' : Finset ℕ := if sh then G \ Ico y H else G with hG'
  set K' : ℕ := if sh then K - (H - y) else K with hK'
  have hlK : H + 1 - y ≤ K := by have := hGy 0 (Nat.zero_le _); omega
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
    · have hsub : Ico y H ⊆ G := fun z hz => by simp only [mem_Ico] at hz; exact hyG z hz.1 hz.2.le
      rw [card_sdiff_of_subset hsub, Nat.card_Ico]; omega
    · exact hK
  have hK'K : K' ≤ K := by simp only [hK']; split_ifs <;> omega
  have hHG' : H ∈ G' := by
    simp only [hG']; split_ifs
    · exact mem_sdiff.2 ⟨hHG, by simp⟩
    · exact hHG
  have hlowR : #(G.filter (· < R)) ≤ #(G'.filter (· < R)) := card_le_card fun z hz => by
    simp only [mem_filter] at hz ⊢
    refine ⟨by_contra fun h' => ?_, hz.2⟩
    have := (hGG' z hz.1 h').2.1; omega
  set W' := q + (X0 + K') with hW'
  have hW'W : W' ≤ W := by omega
  have hshW : sh → W' + R ≤ y := fun hs' => by
    have h1 : K' + (H - y) = K := by simp only [hK', if_pos hs']; omega
    have := hs'
    omega
  have hBX : X0 + s ≤ s + D + P - 1 - c + 1 := by omega
  -- first stage
  set p : ℕ → ℕ := fun j => ys (pc j) with hp
  have hp0 : ∀ j < P, p j = ys 0 := fun j hj => by
    simp only [hp]; rw [show pc j = 0 by have := hpc j hj; omega]
  have hR0 : R = ys 0 + 1 := by rw [hR, show s - 1 = 0 by omega]
  have pR : ∀ j < P, p j < R := fun j hj => by rw [hp0 j hj]; omega
  set v := ys 0 with hv
  set S1 : Finset ℕ := (Ico (q + 1) W').filter (fun x => x + v ∉ G') with hS1
  have zero_ok : ∀ n, Scr.ListOK ((List.range n).map (fun _ => (0 : ℤ))) := fun n =>
    Scr.listOK_nonneg fun z hz => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz; exact le_rfl
  have zero_get : ∀ n i, i < n → ((List.range n).map (fun _ => (0 : ℤ))).getD i 0 = 0 :=
    fun n i hi => Scr.getD_map_range _ hi
  by_cases hbig : P ≤ #S1
  · obtain ⟨x, hxS, hxd⟩ := Stage.list_pick (n := P) (zero_ok P) (by simp) (fun _ => S1) p
      (fun r hr => by rw [zero_get P r hr]; push_cast; omega)
    have hx : ∀ j < P, q + 1 ≤ x j ∧ R ≤ x j + p j ∧ x j < W' ∧ x j + p j ∉ G' := fun j hj => by
      have hm := hxS j hj
      simp only [hS1, mem_filter, mem_Ico] at hm
      rw [hp0 j hj]
      exact ⟨hm.1.1, by omega, hm.1.2, hm.2⟩
    have hxinj : ∀ j < P, ∀ j' < P, x j = x j' → j = j' := fun j hj j' hj' e =>
      by_contra fun hne => (hxd j hj j' hj' hne).1 e
    have hsinj : ∀ j < P, ∀ j' < P, x j + p j = x j' + p j' → j = j' := fun j hj j' hj' e =>
      by_contra fun hne => (hxd j hj j' hj' hne).2 e
    have hsumlt : ∀ j < P, x j + p j < W' + R := fun j hj => by
      have := (hx j hj).2.2.1; have := pR j hj; omega
    have hsumW : ∀ j < P, x j + p j < W + y := fun j hj => by have := hsumlt j hj; omega
    have hsumG : ∀ j < P, x j + p j ∉ G := fun j hj hG => by
      by_cases hin : x j + p j ∈ G'
      · exact (hx j hj).2.2.2 hin
      · obtain ⟨hs', hyz, -⟩ := hGG' _ hG hin
        have := hshW hs'; have := hsumlt j hj; omega
    obtain ⟨lp, hlay, hne, hlt⟩ := finishA (X0 := X0) (q := q) hd2 hpc hlc hlcs hcP hcD hK
      (by rw [hH]) hyH hyG ys_R (fun i _ i' _ e => ys_mono.injective e) (fun i _ => ys_G i) hz hRy
      (fun j hj => ⟨(hx j hj).1, (hx j hj).2.1, lt_of_lt_of_le (hx j hj).2.2.1 (by rw [hW']; omega),
        hsumG j hj, hsumW j hj, by
          by_cases hs' : sh
          · right
            have h1 : K' + (H - y) = K := by simp only [hK', if_pos hs']; omega
            have := (hx j hj).2.2.1
            omega
          · left; simp only [hsh, not_lt] at hs'; exact hs'⟩)
      hxinj hsinj
    exact ⟨ys, x, lp, hlay.toLay2, hne, hlt⟩
  -- the exceptional placement
  push Not at hbig
  set F := G'.filter (fun z => q + 1 + v ≤ z ∧ z < W' + v) with hF
  have hcl : W' - (q + 1) ≤ #S1 + #F := Stage.card_list (q + 1) W' v G' F
    (fun x h1 h2 h3 => mem_filter.2 ⟨h3, by omega, by omega⟩)
  set lowF := G'.filter (· < q + 1 + v) with hlowF
  set highF := G'.filter (W' + v ≤ ·) with hhighF
  have hd1 : Disjoint lowF F := disjoint_left.2 fun z h1 h2 => by
    simp only [hlowF, hF, mem_filter] at h1 h2; omega
  have hd2' : Disjoint (lowF ∪ F) highF := disjoint_left.2 fun z h1 h2 => by
    simp only [hlowF, hF, hhighF, mem_union, mem_filter] at h1 h2; omega
  have c1 := card_union_of_disjoint hd1
  have c2 := card_union_of_disjoint hd2'
  have c3 := card_le_card (union_subset (union_subset (show lowF ⊆ G' from filter_subset _ _)
    (show F ⊆ G' from filter_subset _ _)) (show highF ⊆ G' from filter_subset _ _))
  have hlowR' : G'.filter (· < R) ⊆ lowF := fun z hz => by
    simp only [hlowF, mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
  have c4 := card_le_card hlowR'
  have hv0 : v = 0 := by omega
  have hHlo : H ∉ lowF := fun h => by
    have := card_pos.2 ⟨H, h⟩; omega
  have hHhi : H ∉ highF := fun h => by
    have := card_pos.2 ⟨H, h⟩; omega
  have hHW : H < W' := by
    simp only [hlowF, hhighF, mem_filter, not_and, not_lt, not_le] at hHlo hHhi
    have := hHhi hHG'; omega
  have hqD : D + 1 ≤ q := by
    have : W' ≤ q + (X0 + K) := by omega
    rw [hH] at hHW; omega
  have hns : ¬ sh := fun hs' => by simp only [hsh] at hs'; rw [hH] at hs'; omega
  have eG : G' = G := by simp only [hG', if_neg hns]
  have eK : K' = K := by simp only [hK', if_neg hns]
  have hGrng : ∀ z ∈ G, q + 1 ≤ z ∧ z < W := fun z hz => by
    have hz' : z ∈ G' := eG ▸ hz
    have h1 : z ∉ lowF := fun h => by have := card_pos.2 ⟨z, h⟩; omega
    have h2 : z ∉ highF := fun h => by have := card_pos.2 ⟨z, h⟩; omega
    simp only [hlowF, hhighF, mem_filter, not_and, not_lt, not_le] at h1 h2
    have := h1 hz'; have := h2 hz'
    constructor <;> omega
  have hGK : #G = K := by
    have : #F ≤ #G := card_le_card fun z hz => eG ▸ (mem_filter.1 hz).1
    omega
  have hGne : G.Nonempty := ⟨H, hHG⟩
  set a := G.min' hGne with ha
  have haG : a ∈ G := min'_mem G hGne
  have hamin : ∀ z ∈ G, a ≤ z := fun z hz => min'_le G z hz
  have haP : a ≤ q + P := by
    by_contra hlt
    have hsub : G ⊆ Ico (q + P + 1) W := fun z hz => by
      have := hamin z hz; have := hGrng z hz
      simp only [mem_Ico]; omega
    have := card_le_card hsub
    rw [Nat.card_Ico] at this; omega
  have haq := (hGrng a haG).1
  set v' := a - q with hv'
  have hv'G : v' ∉ G := fun h => by have := hamin _ h; omega
  have hya : a ≤ y := hamin y (hyG y le_rfl hyH)
  have haH : a ≤ H := hamin H hHG
  -- centres
  set S2 : Finset ℕ := (Ico (q + 1) W).filter (fun x => x + v' ∉ G) with hS2
  have hcnt2 : P ≤ #S2 := by
    have hcl2 : W - (q + 1) ≤ #S2 + #(G.filter (a < ·)) := Stage.card_list (q + 1) W v' G
      (G.filter (a < ·)) (fun x h1 h2 h3 => mem_filter.2 ⟨h3, by omega⟩)
    have : #(G.filter (a < ·)) + 1 ≤ #G := by
      have hd : Disjoint (G.filter (a < ·)) {a} := disjoint_singleton_right.2 fun h => by
        simp at h
      have := card_union_of_disjoint hd
      have := card_le_card (union_subset (filter_subset (a < ·) G) (singleton_subset_iff.2 haG))
      simp only [card_singleton] at *; omega
    omega
  obtain ⟨x, hxS, hxd⟩ := Stage.list_pick (n := P) (zero_ok P) (by simp) (fun _ => S2) (fun _ => v')
    (fun r hr => by rw [zero_get P r hr]; push_cast; omega)
  have hx : ∀ j < P, q + 1 ≤ x j ∧ x j < W ∧ x j + v' ∉ G := fun j hj => by
    have hm := hxS j hj
    simp only [hS2, mem_filter, mem_Ico] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  -- leaves
  set S : Finset ℕ := (range P).image (fun j => x j + v') with hS
  let Λ : ℕ → Finset ℕ := fun i => (Ico 0 (H + 1)).filter
    (fun r => r ≠ y ∧ x (lc' i) + r ∉ G ∧ x (lc' i) + r ∉ S ∧ x (lc' i) + r < W + y)
  have hcnt : ∀ i < D, (D : ℤ) + ((List.range D).map (fun _ => (0 : ℤ))).getD i 0 ≤ #(Λ i) := by
    intro i hi
    rw [zero_get D i hi]
    set x0 := x (lc' i)
    have hx0 := hx (lc' i) (hlc i hi)
    have fc := filt_countM 0 (H + 1) y x0 (W + y) G S
    have hyc : #((Ico 0 (H + 1)).filter (· = y)) ≤ 1 :=
      (card_le_card (show (Ico 0 (H + 1)).filter (· = y) ⊆ {y} from fun r hr => by
        simp only [mem_filter] at hr; simp [hr.2])).trans (by simp)
    have hSP : #(S.filter (x0 + 0 ≤ ·)) ≤ P :=
      (card_le_card (filter_subset _ _)).trans (card_image_le.trans (by simp))
    have hsplit := card_filter_add_card_filter_not (s := G) (x0 + 0 ≤ ·)
    have hlow : H + 1 - (W + y - x0) ≤ #(G.filter (fun z => ¬ x0 + 0 ≤ z)) := by
      have hsub : Ico y (min (H + 1) x0) ⊆ G.filter (fun z => ¬ x0 + 0 ≤ z) := fun z hz => by
        simp only [mem_Ico, lt_min_iff] at hz
        exact mem_filter.2 ⟨hyG z hz.1 (by omega), by omega⟩
      have := card_le_card hsub
      rw [Nat.card_Ico] at this
      omega
    have : D ≤ #(Λ i) := by
      show D ≤ #((Ico 0 (H + 1)).filter (fun r => r ≠ y ∧ x0 + r ∉ G ∧ x0 + r ∉ S ∧ x0 + r < W + y))
      omega
    push_cast; omega
  obtain ⟨lp, hlp, hlpi⟩ := Stage.list_pick (n := D) (zero_ok D) (by simp) Λ (fun i => x (lc' i)) hcnt
  have hΛ : ∀ i < D, lp i < H + 1 ∧ lp i ≠ y ∧ x (lc' i) + lp i ∉ G ∧
      x (lc' i) + lp i ∉ S ∧ x (lc' i) + lp i < W + y := fun i hi => by
    have := hlp i hi
    simp only [Λ, mem_filter, mem_Ico] at this
    exact ⟨this.1.2, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
  have hmemS : ∀ j < P, x j + v' ∈ S := fun j hj => mem_image.2 ⟨j, mem_range.2 hj, rfl⟩
  have hlay : Lay2 q G (X0 + K) (H + 1) 0 s P D pc lc' (fun _ => 0) (fun _ => v') x lp :=
    { pp_lt := hpc
      lc_lt := hlc
      dl_lt := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_inj := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_G := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_yp := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_lp := fun j hj => absurd hj (Nat.not_lt_zero _)
      yp_lt := fun i _ => by omega
      yp_inj := fun i hi i' hi' _ => by omega
      yp_G := fun i _ => hv'G
      yp_lp := fun i _ l hl e' => (hΛ l hl).2.2.2.1 (by rw [← e']; exact hmemS _ (hlc l hl))
      yp_row := fun i _ r hr => by have := (hx r hr).1; omega
      yp_lf := fun i _ l hl => by have := (hx (lc' l) (hlc l hl)).1; omega
      xp_rng := fun r hr => ⟨(hx r hr).1, by have := (hx r hr).2.1; omega⟩
      xp_inj := fun j hj j' hj' e => by_contra fun hne => (hxd j hj j' hj' hne).1 e
      row_inj := fun j hj j' hj' e => by_contra fun hne => (hxd j hj j' hj' hne).2 e
      row_G := fun r hr => (hx r hr).2.2
      row_lf := fun r hr l hl e' => (hΛ l hl).2.2.2.1 (by
        rw [Nat.add_comm, ← e']; exact hmemS r hr)
      lp_lt := fun l hl => (hΛ l hl).1
      lp_inj := fun l hl l' hl' e' => by_contra fun hne => (hlpi l hl l' hl' hne).1 e'
      lf_inj := fun l hl l' hl' e' => by_contra fun hne => (hlpi l hl l' hl' hne).2 (by
        beta_reduce at e' ⊢; omega)
      lf_G := fun l hl => by rw [Nat.add_comm]; exact (hΛ l hl).2.2.1 }
  refine ⟨fun _ => v', x, lp, hlay, ⟨fun j hj => absurd hj (Nat.not_lt_zero _),
    fun i _ => by beta_reduce; omega, fun i hi => (hΛ i hi).2.1⟩,
    ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i _ => by beta_reduce; omega,
      fun r hr => by have := (hx r hr).2.1; beta_reduce; omega,
      fun i hi => by have := (hΛ i hi).2.2.2.2; beta_reduce; omega⟩⟩


section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- First test of Lemma 6 (all parents pure): `min(i, s - 2) - ⌊s/3⌋` by the grouped lists. -/
theorem firstA6 (u : V) (hl : #(mixd T u) = 0) (hs2 : 2 ≤ s2 T u) (hs3 : s2 T u ≠ 3) :
    Scr.ListOK ((List.range #(cents T u)).map (fun j =>
      ((min (mpc T u j) (s2 T u - 2) : ℕ) : ℤ) - ((s2 T u / 3 : ℕ) : ℤ))) := by
  have hcp := card_pureP T u
  have hps := pure_sum T u
  refine Stage.listOK_groups (gr := mpc T u) (r := s2 T u) (a := s2 T u / 3)
    (z := s2 T u - 2) (by omega) (by omega) (fun t ht => ?_) (fun t ht => ?_)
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
    rw [show s2 T u = #(pureP T u) by omega]
    calc #(pureP T u) * ∑ c ∈ (pureP T u).filter (mR1 T u · < t), #(T.ch c)
        ≤ t * ∑ c ∈ pureP T u, #(T.ch c) := this
      _ ≤ t * #(cents T u) := Nat.mul_le_mul_left _ (by omega)
  · simp only [List.length_map, List.length_range] at hj
    rw [Scr.getD_map_range _ hj]

/-- The last lists of Lemma 6: `min(rank, P - 1) - c`, `c = ⌊(P - e)/3⌋`. -/
theorem lastA6 {P D : ℕ} (hPD : P ≤ D) (hP : 1 ≤ P) (rk : ℕ → ℕ) (hrk : ∀ i < D, rk i < P)
    (hne : ∀ a < P, ∃ i < D, rk i = a) :
    ∃ d2 : List ℤ, Scr.ListOK d2 ∧ d2.length = D ∧
      ∀ i < D, d2.getD i 0 ≤ ((min (rk i) (P - 1) : ℕ) : ℤ) - (((P - (D - P)) / 3 : ℕ) : ℤ) := by
  refine ⟨(List.range D).map (fun i => ((min (rk i) (P - 1) : ℕ) : ℤ) - (((P - (D - P)) / 3 : ℕ) : ℤ)),
    ?_, by simp, fun i hi => by rw [Scr.getD_map_range _ hi]⟩
  by_cases h0 : (P - (D - P)) / 3 = 0
  · refine Scr.listOK_nonneg fun z hz => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
    rw [h0]; simp
  · refine Stage.listOK_ranks (P := P) (e := D - P) (c := (P - (D - P)) / 3) (g := 0) rk
      (by simpa using hrk) (by simpa using hne) (by simp; omega) (by omega) (by omega)
      (fun j hj => ?_)
    simp only [List.length_map, List.length_range] at hj
    rw [Scr.getD_map_range _ hj, Nat.sub_zero]

/-- **[A] Lemma 6, `s ≥ 2`, `s ≠ 3`** at explicit widths `(P + s - b, t + s + D + P - 1 - c)`,
`b = 1 + ⌊s/3⌋`, `c = ⌊(P - e)/3⌋`. -/
theorem ordA_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = 0)
    (hcase : (tupOf T u).s = 1 ∧ (tupOf T u).P ≤ 2 ∨ (tupOf T u).s ≥ 2 ∧ (tupOf T u).s ≠ 3) :
    Sav T col u .ord ((tupOf T u).s + (tupOf T u).P - ((tupOf T u).s / 3 + 1))
      ((tupOf T u).t + ((tupOf T u).s + ((tupOf T u).P + (tupOf T u).e) + (tupOf T u).P - 1 -
        ((tupOf T u).P - (tupOf T u).e) / 3)) ∧
    sc T u ((tupOf T u).s + (tupOf T u).P - ((tupOf T u).s / 3 + 1) + 1)
      ((tupOf T u).t + ((tupOf T u).s + ((tupOf T u).P + (tupOf T u).e) + (tupOf T u).P - 1 -
        ((tupOf T u).P - (tupOf T u).e) / 3) + 1) (tupOf T u).eta =
      Scr.formula (tupOf T u) + 6 * ((1 + (tupOf T u).s / 3 + ((tupOf T u).P - (tupOf T u).e) / 3 : ℕ) : ℤ) := by
  have hv := tup_valid' T u
  have eD : #(fLv T u) = (tupOf T u).P + (tupOf T u).e := card_fLv T u
  have eT : #(bareG T u) = (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ := card_bareG T u
  have eh : #(hch T u) = (tupOf T u).h := rfl
  have eP : #(cents T u) = (tupOf T u).P := rfl
  have es : s2 T u = (tupOf T u).s := rfl
  have el : #(mixd T u) = (tupOf T u).l := rfl
  have et : tLv T u = (tupOf T u).t := rfl
  have hsP := hv.1
  have hb0 : #(bareG T u) = 0 := by omega
  have hh0 : #(hch T u) = 0 := by omega
  have hl0 : #(mixd T u) = 0 := by omega
  have he := enum_max T u
  rw [hb0, hh0, eD] at he
  simp only [Nat.zero_add] at he
  have hd2 : ∀ rk : ℕ → ℕ, (∀ i < (tupOf T u).P + (tupOf T u).e, rk i < (tupOf T u).P) →
      (∀ a < (tupOf T u).P, ∃ i < (tupOf T u).P + (tupOf T u).e, rk i = a) →
      ∃ d2 : List ℤ, Scr.ListOK d2 ∧ d2.length = (tupOf T u).P + (tupOf T u).e ∧
        ∀ i < (tupOf T u).P + (tupOf T u).e,
          d2.getD i 0 ≤ ((min (rk i) ((tupOf T u).P - 1) : ℕ) : ℤ) - (((tupOf T u).P - (tupOf T u).e) / 3 : ℕ) :=
    fun rk hrk hne => by
      obtain ⟨d2, h1, h2, h3⟩ := lastA6 (P := (tupOf T u).P) (D := (tupOf T u).P + (tupOf T u).e)
        (by omega) (by omega) rk hrk hne
      refine ⟨d2, h1, h2, fun i hi => ?_⟩
      have := h3 i hi
      rwa [show (tupOf T u).P + (tupOf T u).e - (tupOf T u).P = (tupOf T u).e by omega] at this
  have hpc : ∀ j < (tupOf T u).P, (fun r => if r < 0 then mpb T u r else mpc T u (r - 0)) j < (tupOf T u).s :=
    fun j hj => by simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]; exact mpc_lt T u (by omega)
  have hlc : ∀ i < (tupOf T u).P + (tupOf T u).e, mlc T u i < (tupOf T u).P := fun i hi => mlc_lt T u (by omega)
  have hlcs : ∀ j < (tupOf T u).P, ∃ i < (tupOf T u).P + (tupOf T u).e, mlc T u i = j := fun j hj => by
    obtain ⟨i, hi, hij⟩ := mlc_surj T u (show j < #(cents T u) by omega)
    exact ⟨i, by omega, hij⟩
  have hC : CorePO ((tupOf T u).s + (tupOf T u).P - ((tupOf T u).s / 3 + 1))
      ((tupOf T u).s + ((tupOf T u).P + (tupOf T u).e) + (tupOf T u).P - 1 - ((tupOf T u).P - (tupOf T u).e) / 3)
      (tupOf T u).s (tupOf T u).P ((tupOf T u).P + (tupOf T u).e)
      (fun r => if r < 0 then mpb T u r else mpc T u (r - 0)) (fun i => mlc T u i) := by
    rcases hcase with ⟨hs1, hP2⟩ | ⟨hs2, hs3⟩
    · exact coreA1 hd2 hpc hlc hlcs hs1 (by omega) (by omega) (by omega) (by omega)
    · exact coreA (s := (tupOf T u).s) (b0 := (tupOf T u).s / 3)
        (c := ((tupOf T u).P - (tupOf T u).e) / 3) (P := (tupOf T u).P)
        (D := (tupOf T u).P + (tupOf T u).e)
        (d1 := (List.range #(cents T u)).map (fun j =>
          ((min (mpc T u j) (s2 T u - 2) : ℕ) : ℤ) - ((s2 T u / 3 : ℕ) : ℤ)))
        (firstA6 T u hl0 (by omega) (by omega)) (by simp [eP])
        (fun j hj => by
          simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
          rw [Scr.getD_map_range _ (by omega)]; exact le_rfl)
        hd2 hpc hlc hlcs hs2 (by omega) (by omega) (by omega) (by omega)
  have hS := ord_of_core T col hcol u hC (by omega) he
  refine ⟨by rw [← et]; exact hS, ?_⟩
  have hn := tup_n0' T u
  have hz : ((tupOf T u).eta : ℤ) = (if 0 < (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ ∨
      (tupOf T u).e < (tupOf T u).P then 1 else 0) := by
    unfold Tup.eta Tup.T; split_ifs <;> simp
  have h1 : (tupOf T u).s / 3 + 1 ≤ (tupOf T u).s + (tupOf T u).P := by omega
  have h2 : ((tupOf T u).P - (tupOf T u).e) / 3 ≤
      (tupOf T u).s + ((tupOf T u).P + (tupOf T u).e) + (tupOf T u).P - 1 := by omega
  have h3 : 1 ≤ (tupOf T u).s + ((tupOf T u).P + (tupOf T u).e) + (tupOf T u).P := by omega
  unfold sc Scr.formula
  simp only
  rw [hn, ← hz]
  unfold Tup.n0 Tup.M Tup.E
  have hhz : ((tupOf T u).h : ℤ) = 0 := by omega
  have hlz : ((tupOf T u).l : ℤ) = 0 := by omega
  have hρz : ((tupOf T u).ρ : ℤ) = 0 := by omega
  have zs : ((s2 T u : ℕ) : ℤ) = (tupOf T u).s := rfl
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
  simp only [zs, hhz, hlz, hρz]
  ring

/-- **`hA` of `ratesG_glue`** ([A] Lemma 6). -/
theorem hA_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (h : (tupOf T u).h = 0 ∧ (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = 0 ∧
      ((tupOf T u).s = 1 ∧ (tupOf T u).P ≤ 2 ∨ (tupOf T u).s ≥ 2 ∧ (tupOf T u).s ≠ 3)) :
    OSav T col u ((1 + (tupOf T u).s / 3 + ((tupOf T u).P - (tupOf T u).e) / 3 : ℕ) : ℤ) :=
  ⟨_, _, (ordA_sav T col hcol u h.2.1 h.2.2).1, (ordA_sav T col hcol u h.2.1 h.2.2).2⟩

end Tree

end SevenFifths
