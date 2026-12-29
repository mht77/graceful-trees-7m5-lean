import SFScEarly

/-!
# Case E with any list vector `[j − b]` (`source-18b/deeper/proof.tex` Lemma `sharper`, `P = 1`,
`T = h`; `fifth/proof.tex` Lemma `single`)

`Stage.stage_excV`, `coreEV`: `Stage.stage_exc`/`coreE` (SFStage, SFRates) for `n` identical arms
with the list test `[j − b]_{j<n}` (any `n`, `b`) and `D` leaves at the largest grandchild.
`enum_excD`, `armsT`: the tree side, `P = s = 1`, `T = h`, any `e`, `t`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace Stage

theorem stage_excV {q R n b : ℕ} (hn : 1 ≤ n)
    (hd : Scr.ListOK ((List.range n).map (fun j : ℕ => (j : ℤ) - b))) {p : ℕ → ℕ}
    (hp : ∀ j < n, j ≤ p j ∧ p j < R) (Z : Finset ℕ) :
    ∃ x : ℕ → ℕ, ∃ c < n, First q R (R + n - b) (R + n - b + R - 1) (n) Z p x ∧
      ExcOK q R (R + n - b) (n) Z p x ∧ q + n ≤ x c ∧
      ∀ x', ExcOK q R (R + n - b) (n) Z p x' → ∀ j < n, x' j ≤ x c := by
  classical
  set M := q + (R + n - b) + gk q R Z with hM
  obtain ⟨x0, hx0, hx0i⟩ := list_pick (n := n) hd (by simp)
    (fun j => (Ico (q + R - p j) M).filter (fun x => x + p j ∉ Z)) p (fun j hj => by
      have := card_list (q + R - p j) M (p j) Z (Z.filter (q + R ≤ ·)) (fun x h1 h2 h3 => by
        have := hp j hj
        simp only [mem_filter]; exact ⟨h3, by omega⟩)
      rw [getD_mapr _ hj]
      have := hp j hj
      unfold gk at hM
      omega)
  have ok0 : ExcOK q R (R + n - b) (n) Z p x0 := ⟨fun j hj => by
      have h1 := hx0 j hj; have := hp j hj
      simp only [mem_filter, mem_Ico] at h1
      exact ⟨by omega, by omega, h1.2⟩, hx0i⟩
  set Q : ℕ → Prop := fun m => ∃ x, ExcOK q R (R + n - b) (n) Z p x ∧ ∃ j < n, x j = m
  have hQ : ∀ x, ExcOK q R (R + n - b) (n) Z p x → ∀ j < n, Q (x j) ∧ x j ≤ M :=
    fun x hx j hj => ⟨⟨x, hx, j, hj, rfl⟩, (hx.1 j hj).2.1.le⟩
  set m := Nat.findGreatest Q M
  obtain ⟨x, hx, c, hc, hxc⟩ : Q m :=
    Nat.findGreatest_spec (hQ x0 ok0 0 (by omega)).2 (hQ x0 ok0 0 (by omega)).1
  have hmax : ∀ x', ExcOK q R (R + n - b) (n) Z p x' → ∀ j < n, x' j ≤ x c :=
    fun x' hx' j hj => hxc ▸ Nat.le_findGreatest (hQ x' hx' j hj).2 (hQ x' hx' j hj).1
  have hpos : ∀ j < n, q + 1 ≤ x j := fun j hj => by
    have := (hx.1 j hj).1; have := hp j hj; omega
  refine ⟨x, c, hc, ⟨fun j hj => ⟨hpos j hj, (hx.1 j hj).2.1⟩,
    fun j hj j' hj' h => by_contra fun hne => (hx.2 j hj j' hj' hne).1 h,
    fun j hj j' hj' h => by_contra fun hne => (hx.2 j hj j' hj' hne).2 h,
    fun j hj => (hx.1 j hj).2.2, fun j hj => (hx.1 j hj).1, fun j hj => ?_⟩, hx,
    le_of_inj (by omega) (fun j hj => ⟨hpos j hj, hmax x hx j hj⟩) (fun j hj j' hj' h => (hx.2 j hj j' hj' h).1),
    hmax⟩
  have := (hx.1 j hj).2.1; have := hp j hj; omega

end Stage

theorem coreEV {n b D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hDn : D + b + 1 ≤ n + n)
    (hd : Scr.ListOK ((List.range n).map (fun j : ℕ => (j : ℤ) - b))) :
    CoreP (n + n - b) (n + D) n n D (fun r => r) (fun _ => n - 1) := by
  intro q G K H y cont hK hH hyH hyG hc hu
  classical
  set L := n with hL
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
  have hRn : n ≤ R := by have := ys_ge (L - 1); omega
  obtain ⟨x, c, hcL, hF, -, hxcq, hmax⟩ := Stage.stage_excV (q := q) (R := R) hn hd (p := ys)
    (fun j hj => ⟨ys_ge j, ys_R j hj⟩) G
  have hxc : ∀ j < L, x j ≤ x c := fun j hj => hmax x (by
    exact ⟨fun j hj => ⟨hF.low j hj, (hF.pos j hj).2, hF.avoid j hj⟩,
      fun j hj j' hj' hne => ⟨fun e => hne (hF.inj j hj j' hj' e),
        fun e => hne (hF.sinj j hj j' hj' e)⟩⟩) j hj
  set W := q + (n + n - b + K) with hW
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
  have hcnt : D ≤ #Λ := by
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
  obtain ⟨s, hsΛ, hsD⟩ := Finset.exists_subset_card_eq hcnt
  obtain ⟨lp, hlpΛ, hlpi⟩ : ∃ lp : ℕ → ℕ, (∀ l < D, lp l ∈ Λ) ∧
      (∀ l < D, ∀ l' < D, lp l = lp l' → l = l') :=
    ⟨fun l => if h : l < D then s.orderEmbOfFin hsD ⟨l, h⟩ else 0,
      fun l hl => by simp only [dif_pos hl]; exact hsΛ (s.orderEmbOfFin_mem hsD _),
      fun l hl l' hl' h => by
        simp only [dif_pos hl, dif_pos hl'] at h
        have := (s.orderEmbOfFin hsD).injective h
        simpa using this⟩
  have hlpf : ∀ l < D, R ≤ lp l ∧ lp l < H + e ∧ lp l ≠ y ∧ x c + lp l ∉ G ∧
      x c + lp l < W + y := fun l hl => by
    have := hlpΛ l hl
    simp only [hΛ, mem_filter, mem_Ico] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2.1, this.2.2.2.2⟩
  have hsumlt : ∀ j < L, x j + ys j < x c + R := fun j hj => by
    have := hxc j hj; have := ys_R j hj; omega
  have hsumW : ∀ j < L, x j + ys j < W + y := fun j hj => by
    have := hF.up j hj; omega
  refine ⟨fun i => ys (σ i), fun r => x (σ r), lp, ⟨fun r hr => hr, fun l hl => by omega,
    fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
    fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
    fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_,
    fun i hi i' hi' h => σinj i hi i' hi' (ys_mono.injective h), fun i _ => ys_G _,
    fun i hi l hl => (ys_R _ (σlt i hi)).trans_le (hlpf l hl).1, fun i hi r hr => ?_,
    fun r hr => ?_, fun r hr r' hr' h => σinj r hr r' hr' (hF.inj _ (σlt r hr) _ (σlt r' hr') h),
    fun r hr r' hr' h => σinj r hr r' hr' (hF.sinj _ (σlt r hr) _ (σlt r' hr') h),
    fun r hr => hF.avoid _ (σlt r hr), fun r hr l hl => ?_, fun l hl => (hlpf l hl).2.1,
    hlpi, fun l hl l' hl' h => hlpi l hl l' hl' (by omega), fun l hl => ?_⟩,
    ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_, fun l hl => (hlpf l hl).2.2.1⟩,
    ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_, fun r hr => hsumW _ (σlt r hr),
      fun l hl => ?_⟩⟩
  · have := ys_R _ (σlt i hi); omega
  · have := ys_R _ (σlt i hi); have := hF.low _ (σlt r hr); omega
  · have := hF.pos _ (σlt r hr); omega
  · show x (σ r) + ys (σ r) ≠ lp l + x (σ (L - 1))
    rw [σlast]; have := hsumlt _ (σlt r hr); have := (hlpf l hl).1; omega
  · show lp l + x (σ (L - 1)) ∉ G
    rw [σlast, Nat.add_comm]; exact (hlpf l hl).2.2.2.1
  · show ys (σ i) ≠ y
    have := ys_R _ (σlt i hi); have := hRy; omega
  · show ys (σ i) < q + (n + n - b + K) + y
    have := ys_R _ (σlt i hi); omega
  · show lp l + x (σ (L - 1)) < W + y
    rw [σlast]; have := (hlpf l hl).2.2.2.2; omega

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- `enum_exc` for any number of final leaves. -/
theorem enum_excD (u : V) (hP : #(cents T u) = 1) (hs : s2 T u = 1) (hl : #(mixd T u) = 0)
    (hT : #(bareG T u) = #(hch T u)) :
    Enum T u (tLv T u) (#(hch T u) + s2 T u) (#(bareG T u) + #(cents T u)) #(fLv T u)
      (fun r => r) (fun _ => #(hch T u)) (oD T u) (eP T u) (eG T u) (mL T u) := by
  have hmix : mixd T u = ∅ := card_eq_zero.1 hl
  have bpar : ∀ w ∈ bareG T u, T.par w ∈ hch T u := fun w hw => by
    rcases bare_par T hw with h | h
    · exact h
    · rw [hmix] at h; simp at h
  have hsch : ∀ v ∈ sch T u, ∀ w ∈ sch T u, v = w := fun v hv w hw =>
    card_le_one.1 (by have : #(sch T u) = s2 T u := rfl; omega) v hv w hw
  have hcen : ∀ v ∈ cents T u, ∀ w ∈ cents T u, v = w := fun v hv w hw =>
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
    hL := fun x hx => ⟨(enumOf_enum (fLv T u) fun _ => (0 : ℕ)).lt x hx,
      by rw [eGc _ (fLv_cent T hx)]⟩
    hLi := (enumOf_enum (fLv T u) fun _ => (0 : ℕ)).inj }

/-- **`n = h + 1` identical arms** (`P = s = 1`, `T = h`): terminal profile at
`(2n − b, t + n + D)` for any `b` passing the list test `[j − b]_{j<n}`. -/
theorem armsT (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {b : ℕ}
    (hP : (tupOf T u).P = 1) (hs : (tupOf T u).s = 1) (hT : (tupOf T u).l + (tupOf T u).ρ = 0)
    (hbn : b ≤ (tupOf T u).h + 1)
    (hDn : (tupOf T u).P + (tupOf T u).e + b + 1 ≤ (tupOf T u).h + 1 + ((tupOf T u).h + 1))
    (hd : Scr.ListOK ((List.range ((tupOf T u).h + 1)).map (fun j : ℕ => (j : ℤ) - b))) :
    UProf T.par col (shortT T u) u ((tupOf T u).h + 1 + ((tupOf T u).h + 1) - b)
      ((tupOf T u).t + ((tupOf T u).h + 1 + ((tupOf T u).P + (tupOf T u).e))) := by
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have eT : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = #(bareG T u) := (card_bareG T u).symm
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have eP' : (tupOf T u).P = #(cents T u) := rfl
  have es : s2 T u = (tupOf T u).s := rfl
  have el : #(mixd T u) = (tupOf T u).l := rfl
  have et : tLv T u = (tupOf T u).t := rfl
  rw [eh] at hd
  have hC := CoreP.congr (X0' := #(hch T u) + 1 + (#(hch T u) + 1) - b)
    (B' := #(hch T u) + 1 + #(fLv T u))
    (L' := #(hch T u) + s2 T u) (N' := #(bareG T u) + #(cents T u)) (D' := #(fLv T u))
    (lc' := fun _ => #(hch T u)) rfl rfl (by omega) (by omega) rfl
    (by funext _; omega) (coreEV (n := #(hch T u) + 1) (b := b) (D := #(fLv T u)) (by omega)
      (by omega) (by omega) hd)
  obtain ⟨-, hU⟩ := lemma1_core T col hcol u hC (by omega)
    (enum_excD T u (by omega) (by omega) (by omega) (by omega))
  rw [eD, eh, ← et]
  exact hU

end Tree

end SevenFifths
