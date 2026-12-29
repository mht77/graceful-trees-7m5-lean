import SFScThree

/-!
# The trailing construction (`source-18b/fifth/proof.tex` Lemma `trailing`, l.465–479)

`coreO3` is `coreO` (SFLay, case O of `zerop/profiles.tex` Lemma 1) at `P = D = 3`, `g = c = 1`,
terminal only, with the last lists (sizes `2, 3, 3`) assigned by `three_pick` instead of a list
lemma.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

theorem coreO3 {q : ℕ} {G : Finset ℕ} {K L h g b c T P D H y : ℕ} {cont : Bool}
    {pb pc lc' : ℕ → ℕ} {d1 : List ℤ}
    (hd1 : Scr.ListOK d1) (hd1l : d1.length = T)
    (hd1b : ∀ r < T, d1.getD r 0 ≤ ((min (pb r) (h - g) : ℕ) : ℤ) - b)
    (hP3 : P = 3) (hD3 : D = 3) (hlcid : ∀ l < D, lc' l = l) (hg1 : g = 1) (hc1 : c = 1)
    (hcf : cont = false)
    (hpb : ∀ r < T, pb r < L) (hpc : ∀ j < P, h - g ≤ pc j ∧ pc j + g + 1 ≤ L)
    (hmono : ∀ j, j + 1 < P → pc j ≤ pc (j + 1)) (hlc : ∀ l < D, lc' l < P)
    (hbh : b ≤ h - g) (hgP : g + c + 1 ≤ P)
    (hK : #G ≤ K) (hH : H = L + D + P - 1 - (g + c) + K)
    (hyH : y ≤ H) (hyG : ∀ z, y ≤ z → z < H → z ∈ G)
    (hc : cont = true → y < H ∧ y ∈ G) (hu : cont = false → y = H) :
    ∃ yp xp lp, Lay q G (L + (T + P) - b + K) (H + if cont then 1 else 0) 0 L (T + P) D
        (fun r => if r < T then pb r else pc (r - T)) (fun l => T + lc' l) (fun _ => 0) yp xp lp ∧
      LayNe 0 L D (fun _ => 0) yp lp y ∧
      LayLt 0 L (T + P) D (fun r => if r < T then pb r else pc (r - T)) (fun l => T + lc' l)
        (fun _ => 0) yp xp lp (q + (L + (T + P) - b + K) + y) := by
  classical
  have hP1 : 1 ≤ P := by omega
  have hL1 : 1 ≤ L := by have := hpc 0 hP1; omega
  have hbL : b < L := by have := hpc 0 hP1; omega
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
  have hzK := hGy R hRy
  -- the stage
  set pp : ℕ → ℕ := fun r => if r < T then pb r else pc (r - T) with hpp
  set p : ℕ → ℕ := fun r => ys (pp r) with hp
  have pT : ∀ r < T, p r = ys (pb r) := fun r hr => by simp only [hp, hpp, if_pos hr]
  have pC : ∀ j, p (T + j) = ys (pc j) := fun j => by
    simp only [hp, hpp, if_neg (show ¬ T + j < T by omega), Nat.add_sub_cancel_left]
  have pcm : ∀ j j', j ≤ j' → j' < P → pc j ≤ pc j' := by
    intro j j' hjj hj'
    induction j' with
    | zero => obtain rfl : j = 0 := by omega
              exact le_rfl
    | succ j' ih =>
      rcases Nat.eq_or_lt_of_le hjj with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hmono j' (by omega))
  obtain ⟨x, hF, hx1, hx2, hx3, hx4, -⟩ := Stage.stage_ord (q := q) (R := R) (T := T) (P := P)
    (a := ys (h - g)) (g := g) (b := b) (p := p) hd1 hd1l
    (fun r hr => by
      rw [pT r hr]
      have := hd1b r hr
      have h1 : min (pb r) (h - g) ≤ min (ys (pb r)) (ys (h - g)) :=
        min_le_min (ys_ge _) (ys_ge _)
      have h2 : ((min (pb r) (h - g) : ℕ) : ℤ) ≤ ((min (ys (pb r)) (ys (h - g)) : ℕ) : ℤ) := by
        exact_mod_cast h1
      omega)
    (fun r hr => by rw [pT r hr]; exact ys_R _ (hpb r hr))
    (fun j hj => by
      rw [pC j]
      refine ⟨ys_mono.monotone (hpc j hj).1, ?_⟩
      have := smono_add ys_mono (pc j) (L - 1 - pc j)
      have e : pc j + (L - 1 - pc j) = L - 1 := by have := hpc j hj; omega
      rw [e] at this
      have := hpc j hj
      omega)
    (fun j hj => by rw [pC, show T + j + 1 = T + (j + 1) by omega, pC]
                    exact ys_mono.monotone (hmono j hj))
    (le_trans hbh (ys_ge _)) (by omega) G
  -- the last centre sum
  set S := x (T + (P - 1)) + p (T + (P - 1)) with hS
  have csum : ∀ j < P, x (T + j) + p (T + j) ≤ S := fun j hj => by
    rcases Nat.eq_or_lt_of_le (show j ≤ P - 1 by omega) with rfl | hlt
    · exact le_rfl
    · have h1 := hx2 j hj (P - 1) (by omega) hlt
      have h2 := ys_mono.monotone (pcm j (P - 1) (by omega) (by omega))
      rw [hS, pC, pC]; omega
  have rsum : ∀ r < T + P, x r + p r ≤ S := fun r hr => by
    by_cases hrT : r < T
    · exact (hx3 r hrT (P - 1) (by omega)).2.le
    · obtain ⟨j, rfl⟩ : ∃ j, r = T + j := ⟨r - T, by omega⟩
      exact csum j (by omega)
  have Sge : q + R ≤ S := (hF.low (T + (P - 1)) (by omega))
  have gkle : R + Stage.gk q R G ≤ L + K := by
    have : Disjoint (G.filter (· < R)) (G.filter (q + R ≤ ·)) := disjoint_left.2 fun z h1 h2 => by
      simp only [mem_filter] at h1 h2; omega
    have := card_union_of_disjoint this
    have := card_le_card (union_subset (filter_subset (· < R) G) (filter_subset (q + R ≤ ·) G))
    unfold Stage.gk; omega
  -- leaf lists
  set e : ℕ := if cont then 1 else 0 with he
  set W := q + (L + (T + P) - b + K) with hW
  let Λ : ℕ → Finset ℕ := fun l => (Ico R (H + e)).filter
    (fun r => r ≠ y ∧ x (T + lc' l) + r ∉ G ∧ S < x (T + lc' l) + r ∧ x (T + lc' l) + r < W + y)
  have hcnt : ∀ l < D, D + min (lc' l) (P - 1 - g) - c ≤ #(Λ l) := by
    intro l hl
    set a := lc' l with ha
    have hla := hlc l hl
    have fc := filt_count R (H + e) y (x (T + a)) S (W + y) G
    have hyc : #((Ico R (H + e)).filter (· = y)) ≤ e := by
      cases hcont : cont
      · rw [hu hcont]; simp only [he, hcont]
        have : (Ico R (H + 0)).filter (· = H) = ∅ := filter_eq_empty_iff.2 fun r hr => by
          simp only [mem_Ico] at hr; omega
        rw [if_neg (by simp), this]; simp
      · simp only [he, hcont, if_pos]
        exact (card_le_card (show (Ico R (H + 1)).filter (· = y) ⊆ {y} from fun r hr => by
          simp only [mem_filter] at hr; simp [hr.2])).trans (by simp)
    have hGS : #(G.filter (S < ·)) + #(G.filter (· < R)) +
        #(G.filter fun z => q + R ≤ z ∧ z < S) ≤ K := by
      have d1 : Disjoint (G.filter (S < ·)) (G.filter (· < R)) := disjoint_left.2 fun z h1 h2 => by
        simp only [mem_filter] at h1 h2; omega
      have d2 : Disjoint (G.filter (S < ·) ∪ G.filter (· < R))
          (G.filter fun z => q + R ≤ z ∧ z < S) := disjoint_left.2 fun z h1 h2 => by
        simp only [mem_union, mem_filter] at h1 h2; omega
      have := card_union_of_disjoint d1
      have := card_union_of_disjoint d2
      have := card_le_card (union_subset (union_subset (filter_subset (S < ·) G)
        (filter_subset (· < R) G)) (filter_subset (fun z => q + R ≤ z ∧ z < S) G))
      omega
    have hxa := hx1 a hla
    have hxa4 := hx4 a hla
    have hxl : x (T + (P - 1)) ≤ q + R + T - b + (P - 1) +
        #(G.filter fun z => q + R ≤ z ∧ z < S) := hx4 (P - 1) (by omega)
    have hsa : #(G.filter fun z => q + R ≤ z ∧ z < x (T + a) + p (T + a)) ≤
        #(G.filter fun z => q + R ≤ z ∧ z < S) :=
      card_le_card fun z hz => by
        simp only [mem_filter] at hz ⊢; have := csum a hla; exact ⟨hz.1, hz.2.1, by omega⟩
    have hpl : p (T + (P - 1)) + g + 1 ≤ R := by
      rw [pC]
      have := smono_add ys_mono (pc (P - 1)) (L - 1 - pc (P - 1))
      have e' : pc (P - 1) + (L - 1 - pc (P - 1)) = L - 1 := by have := hpc (P - 1) (by omega); omega
      rw [e'] at this; have := hpc (P - 1) (by omega); omega
    have hxW : x (T + a) < W := by
      have := (hF.pos (T + a) (by omega)).2; omega
    have hmin : ((min a (P - 1 - g) : ℕ) : ℤ) ≤ a := by exact_mod_cast min_le_left _ _
    have hmin2 : ((min a (P - 1 - g) : ℕ) : ℤ) ≤ ((P - 1 - g : ℕ) : ℤ) := by
      exact_mod_cast min_le_right _ _
    have hmin3 : (min a (P - 1 - g) : ℕ) ≤ P - 1 - g := min_le_right _ _
    have hmin4 : (min a (P - 1 - g) : ℕ) ≤ a := min_le_left _ _
    have key : D + min a (P - 1 - g) - c ≤ #(Λ l) := by
      have hecase : e = 0 ∧ y = H ∨ e = 1 ∧ y < H := by
        cases hcont : cont
        · exact Or.inl ⟨by simp [he, hcont], hu hcont⟩
        · exact Or.inr ⟨by simp [he, hcont], (hc hcont).1⟩
      show D + min a (P - 1 - g) - c ≤ #((Ico R (H + e)).filter (fun r => r ≠ y ∧
        x (T + a) + r ∉ G ∧ S < x (T + a) + r ∧ x (T + a) + r < W + y))
      rcases hecase with ⟨he0, hyH'⟩ | ⟨he0, hyH'⟩ <;> rw [he0] at fc hyc ⊢ <;> omega
    exact key
  obtain ⟨lp, hlp, hlpi⟩ : ∃ lp : ℕ → ℕ, (∀ l < D, lp l ∈ Λ l) ∧ ∀ l < D, ∀ l' < D, l ≠ l' →
      lp l ≠ lp l' ∧ lp l + x (T + lc' l) ≠ lp l' + x (T + lc' l') := by
    have hyH0 : y = H := hu hcf
    have he0 : e = 0 := by simp [he, hcf]
    have hΛe : ∀ l, Λ l = (Ico R H).filter (fun r => (fun s => s ∉ G ∧ S < s ∧ s < W + y)
        (x (T + lc' l) + r)) := fun l => by
      simp only [Λ, he0, Nat.add_zero]
      refine filter_congr fun r hr => ?_
      simp only [mem_Ico] at hr
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    have k0 := hcnt 0 (by omega); have k1 := hcnt 1 (by omega); have k2 := hcnt 2 (by omega)
    rw [hlcid 0 (by omega)] at k0; rw [hlcid 1 (by omega)] at k1; rw [hlcid 2 (by omega)] at k2
    rw [hΛe] at k0 k1 k2
    rw [hlcid 0 (by omega)] at k0; rw [hlcid 1 (by omega)] at k1; rw [hlcid 2 (by omega)] at k2
    obtain ⟨r0, r1, r2, m0, m1, m2, n01, n12, n02, s01, s12, s02⟩ :=
      three_pick (fun s => s ∉ G ∧ S < s ∧ s < W + y) (x0 := x (T + 0)) (x1 := x (T + 1))
        (x2 := x (T + 2)) (hx2 0 (by omega) 1 (by omega) (by omega))
        (hx2 1 (by omega) 2 (by omega) (by omega)) (by subst hD3 hg1 hc1 hP3; simpa using k0)
        (by subst hD3 hg1 hc1 hP3; simpa using k1) (by subst hD3 hg1 hc1 hP3; simpa using k2)
    refine ⟨fun l => if l = 0 then r0 else if l = 1 then r1 else r2, fun l hl => ?_,
      fun l hl l' hl' hne => ?_⟩
    · have hl3 : l < 3 := hD3 ▸ hl
      rw [hΛe, hlcid l hl]
      interval_cases l <;>
        simp only [↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, OfNat.ofNat_ne_one]
      · exact m0
      · exact m1
      · exact m2
    · have hl3 : l < 3 := hD3 ▸ hl
      have hl3' : l' < 3 := hD3 ▸ hl'
      rw [hlcid l hl, hlcid l' hl']
      interval_cases l <;> interval_cases l' <;>
        simp only [↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, OfNat.ofNat_ne_one, ne_eq,
          not_false_eq_true, true_and, and_true] <;> omega
  have hΛ : ∀ l < D, R ≤ lp l ∧ lp l < H + e ∧ lp l ≠ y ∧ x (T + lc' l) + lp l ∉ G ∧
      S < x (T + lc' l) + lp l ∧ x (T + lc' l) + lp l < W + y := fun l hl => by
    have := hlp l hl
    simp only [Λ, mem_filter, mem_Ico] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
  have hRH : R ≤ H := hRy.trans hyH
  refine ⟨ys, x, lp, ?_, ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_,
    fun l hl => (hΛ l hl).2.2.1⟩, ⟨fun j hj => absurd hj (Nat.not_lt_zero _),
    fun i hi => ?_, fun r hr => ?_, fun l hl => by
      have := (hΛ l hl).2.2.2.2.2; beta_reduce; omega⟩⟩
  · refine ⟨fun r hr => ?_, fun l hl => by have := hlc l hl; omega,
      fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_,
      fun i hi i' hi' e' => ys_mono.injective e', fun i _ => ys_G i,
      fun i hi l hl => (ys_R i hi).trans_le (hΛ l hl).1, fun i hi r hr => ?_,
      fun r hr => ?_, fun r hr r' hr' e' => hF.inj r hr r' hr' e',
      fun r hr r' hr' e' => hF.sinj r hr r' hr' e', fun r hr => hF.avoid r hr,
      fun r hr l hl => ?_, fun l hl => ?_, fun l hl l' hl' e' => ?_, fun l hl l' hl' e' => ?_,
      fun l hl => by rw [Nat.add_comm]; exact (hΛ l hl).2.2.2.1⟩
    · show (if r < T then pb r else pc (r - T)) < L
      split_ifs with h'
      · exact hpb r h'
      · have := hpc (r - T) (by omega); omega
    · have := ys_R i hi; omega
    · have := hF.low r hr; have := ys_R i hi
      show ys i < x r + p r; omega
    · obtain ⟨h1, h2⟩ := hF.pos r hr
      refine ⟨h1, ?_⟩
      have := gkle; have := hbL; have := hK
      have : R ≥ L := by have := ys_ge (L - 1); omega
      omega
    · have := rsum r hr; have := (hΛ l hl).2.2.2.2.1
      show x r + p r ≠ lp l + x (T + lc' l); omega
    · have := (hΛ l hl).2.1; omega
    · by_contra hne; exact (hlpi l hl l' hl' hne).1 e'
    · by_contra hne; exact (hlpi l hl l' hl' hne).2 (by omega)
  · cases hcont : cont
    · rw [hu hcont]; exact (ys_R i hi |>.trans_le hRH).ne
    · exact fun e' => ys_G i (e' ▸ (hc hcont).2)
  · have := ys_R i hi; omega
  · have := hF.up r hr; show x r + p r < _; omega

theorem profO3 {L h b T P D : ℕ} {pb pc lc' : ℕ → ℕ} {c0 : ℕ}
    (hO : OrdHyp L h 1 b c0 T P D pb pc lc') (hP3 : P = 3) (hD3 : D = 3)
    (hlcid : ∀ l < D, lc' l = l) (t q : ℕ) (Z : Finset ℕ) :
    ∃ dl yp xp lp, Lay q Z (L + (T + P) - b + #Z) (t + (L + D + P - 1 - (1 + 1)) + #Z) t L (T + P) D
      (fun r => if r < T then pb r else pc (r - T)) (fun l => T + lc' l) dl yp xp lp := by
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z t
  obtain ⟨d1, hd1, hd1l, hd1b⟩ := hO.first
  obtain ⟨yp, xp, lp, hl, -, -⟩ := coreO3 (q := q) (G := downG Z a) (K := #(downG Z a)) (g := 1)
    (c := 1) (H := L + D + P - 1 - (1 + 1) + #(downG Z a))
    (y := L + D + P - 1 - (1 + 1) + #(downG Z a)) (cont := false) hd1 hd1l hd1b hP3 hD3 hlcid rfl
    rfl rfl hO.hpb hO.hpc hO.hmono hO.hlc hO.hbh (by omega) le_rfl rfl le_rfl
    (fun z h1 h2 => absurd h2 (by omega)) (fun h => absurd h (by simp)) (fun _ => rfl)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hl
  have hs := hl.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hl.yp_G i hi))
    (fun r hr => not_mem_of_downG (hl.row_G r hr)) (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
  have hc := card_downG Z a
  exact ⟨dl, _, xp, _, hs.mono (by omega) (by omega)⟩

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- With three centres and three final leaves, the `k`-th leaf sits at the `k`-th centre. -/
theorem olc_id (u : V) (g : ℕ) (hP : #(cents T u) = 3) (hD : #(fLv T u) = 3) :
    ∀ l < 3, olc T u g l = l := by
  have hone : ∀ w ∈ cents T u, #(T.ch w) = 1 := by
    have hpos : ∀ w ∈ cents T u, 1 ≤ #(T.ch w) := fun w hw =>
      card_pos.2 (nonempty_iff_ne_empty.2 (mem_filter.1 hw).2)
    have hsum := card_fLv_sum T u
    rw [hD] at hsum
    have hle : ∑ w ∈ cents T u, 1 ≤ ∑ w ∈ cents T u, #(T.ch w) := sum_le_sum hpos
    rw [sum_const, smul_eq_mul, mul_one, hP] at hle
    have heq := (sum_eq_sum_iff_of_le hpos).1 (by rw [sum_const, smul_eq_mul, mul_one, hP]; omega)
    exact fun w hw => (heq w hw).symm
  have hE := enumOf_enum (fLv T u) fun x => oC T u g (T.par x)
  have hC := enumOf_enum (cents T u) fun w => toLex (oP T u g (T.par w), #(T.ch w))
  have inj : ∀ l < 3, ∀ l' < 3, olc T u g l = olc T u g l' → l = l' := by
    intro l hl l' hl' e
    have h1 := finv_spec hE u (show l < #(fLv T u) by omega)
    have h2 := finv_spec hE u (show l' < #(fLv T u) by omega)
    have hc1 := fLv_cent T h1.1
    have hc2 := fLv_cent T h2.1
    have hpar := hC.inj _ hc1 _ hc2 e
    have hx := (fLv_par T h1.1).2
    have hx' := (fLv_par T h2.1).2
    rw [← hpar] at hx'
    obtain ⟨z, hz⟩ := card_eq_one.1 (hone _ hc1)
    rw [hz, mem_singleton] at hx hx'
    have hxx := hx.trans hx'.symm
    have := congrArg (enumOf (fLv T u) fun x => oC T u g (T.par x)) hxx
    exact h1.2.symm.trans (this.trans h2.2)
  have ge : ∀ l < 3, l ≤ olc T u g l := fun l hl => by
    have := leaf_rows T u g (show l < #(fLv T u) by omega)
    rw [hP, hD] at this; omega
  have lt : ∀ l < 3, olc T u g l < 3 := fun l hl => by
    have h1 := finv_spec hE u (show l < #(fLv T u) by omega)
    have := oC_lt T g (fLv_cent T h1.1)
    rw [hP] at this; exact this
  intro l hl
  have g0 := ge 0 (by omega); have g1 := ge 1 (by omega); have g2 := ge 2 (by omega)
  have t0 := lt 0 (by omega); have t1 := lt 1 (by omega); have t2 := lt 2 (by omega)
  have i01 := inj 0 (by omega) 1 (by omega); have i12 := inj 1 (by omega) 2 (by omega)
  have i02 := inj 0 (by omega) 2 (by omega)
  interval_cases l <;> omega

/-- **Lemma `trailing`** with explicit widths: `P = 3`, `e = 0`, `h ≥ 1`, first saving `b`
(bare lists as in [D] L7 at `g = 1`), widths `(L + T + 3 − b, t + L + 3)`, saving `b + 2`. -/
theorem trailT (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {b : ℕ}
    (hP : (tupOf T u).P = 3) (he : (tupOf T u).e = 0) (hh : 1 ≤ (tupOf T u).h)
    (hb : b ≤ (tupOf T u).h - 1)
    (h1 : Scr.ListOK ((Scr.cutV ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) (tupOf T u).h
      ((tupOf T u).h - 1) true).map (· - (b : ℤ)))) :
    UProf T.par col (shortT T u) u
      ((tupOf T u).h + (tupOf T u).s + ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ + 3) - b)
      ((tupOf T u).t + ((tupOf T u).h + (tupOf T u).s + 3)) := by
  have eT : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = #(bareG T u) := (card_bareG T u).symm
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have eP : (tupOf T u).P = #(cents T u) := rfl
  have es : (tupOf T u).s = s2 T u := rfl
  have et : (tupOf T u).t = tLv T u := rfl
  have hP3 : #(cents T u) = 3 := by rw [← eP, hP]
  have hD3 : #(fLv T u) = 3 := by rw [← eD, hP, he]
  rw [eT, eh] at h1
  have h2 : Scr.ListOK ((Scr.cutV #(fLv T u) #(cents T u) (#(cents T u) - 1 - 1) true).map
      (· - ((0 : ℕ) : ℤ))) := by
    rw [hP3, hD3]; exact Scr.okL_sound (by decide) (by decide)
  have hO := ordhyp_gen T u (g := 1) (b := b) (c := 0) (by omega) (by omega) (by omega) h1 h2
  have he' := enum_gen T u 1
  have eA : (tupOf T u).h + (tupOf T u).s + ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ + 3) - b =
      #(hch T u) + s2 T u + (#(bareG T u) + #(cents T u)) - b := by omega
  have eB : (tupOf T u).t + ((tupOf T u).h + (tupOf T u).s + 3) =
      tLv T u + (#(hch T u) + s2 T u + #(fLv T u) + #(cents T u) - 1 - (1 + 1)) := by omega
  rw [eA, eB]
  refine fun q Z _ => ?_
  obtain ⟨dl, yp, xp, lp, hl⟩ := profO3 hO hP3 hD3 (fun l hl => olc_id T u 1 hP3 hD3 l (hD3 ▸ hl))
    (tLv T u) q Z
  obtain ⟨pos, hfit, -, -⟩ := bridge T col hcol u hl _ _ _ _ he'.hD he'.hDi he'.hP he'.hPi
    he'.hG he'.hGi he'.hL he'.hLi
  exact ⟨pos, hfit⟩

end Tree

end SevenFifths
