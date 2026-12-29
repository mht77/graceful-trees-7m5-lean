import SFCont

/-!
# Short-tree layouts

A tree-free layout of a short tree (`source-18b/zerop/profiles.tex` Lemma 1, `source/cut/proof.tex`
l.254–266): the root at zero, `t` direct leaves, `L` parents, `N` grandchild rows (parent index
`pp`) and `D` leaf rows (grandchild row `lc`). Second positions are layered (direct leaves below
parents below final leaves) and so are the edge sums (parents below grandchildren below final
leaves). `bridge` turns a layout and enumerations of the short tree into a placement `FitQ`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- A layered layout with `q` initial holes, guards `G`, lengths `(X, Y)`. -/
structure Lay (q : ℕ) (G : Finset ℕ) (X Y t L N D : ℕ) (pp lc dl yp xp lp : ℕ → ℕ) : Prop where
  pp_lt : ∀ r < N, pp r < L
  lc_lt : ∀ l < D, lc l < N
  dl_lt : ∀ j < t, dl j < Y
  dl_inj : ∀ j < t, ∀ j' < t, dl j = dl j' → j = j'
  dl_G : ∀ j < t, dl j ∉ G
  dl_yp : ∀ j < t, ∀ i < L, dl j < yp i
  dl_lp : ∀ j < t, ∀ l < D, dl j < lp l
  yp_lt : ∀ i < L, yp i < Y
  yp_inj : ∀ i < L, ∀ i' < L, yp i = yp i' → i = i'
  yp_G : ∀ i < L, yp i ∉ G
  yp_lp : ∀ i < L, ∀ l < D, yp i < lp l
  yp_row : ∀ i < L, ∀ r < N, yp i < xp r + yp (pp r)
  xp_rng : ∀ r < N, q + 1 ≤ xp r ∧ xp r < q + X
  xp_inj : ∀ r < N, ∀ r' < N, xp r = xp r' → r = r'
  row_inj : ∀ r < N, ∀ r' < N, xp r + yp (pp r) = xp r' + yp (pp r') → r = r'
  row_G : ∀ r < N, xp r + yp (pp r) ∉ G
  row_lf : ∀ r < N, ∀ l < D, xp r + yp (pp r) ≠ lp l + xp (lc l)
  lp_lt : ∀ l < D, lp l < Y
  lp_inj : ∀ l < D, ∀ l' < D, lp l = lp l' → l = l'
  lf_inj : ∀ l < D, ∀ l' < D, lp l + xp (lc l) = lp l' + xp (lc l') → l = l'
  lf_G : ∀ l < D, lp l + xp (lc l) ∉ G

/-- No second position equals `y`. -/
def LayNe (t L D : ℕ) (dl yp lp : ℕ → ℕ) (y : ℕ) : Prop :=
  (∀ j < t, dl j ≠ y) ∧ (∀ i < L, yp i ≠ y) ∧ (∀ l < D, lp l ≠ y)

/-- Every edge sum is below `M`. -/
def LayLt (t L N D : ℕ) (pp lc dl yp xp lp : ℕ → ℕ) (M : ℕ) : Prop :=
  (∀ j < t, dl j < M) ∧ (∀ i < L, yp i < M) ∧ (∀ r < N, xp r + yp (pp r) < M) ∧
    (∀ l < D, lp l + xp (lc l) < M)

/-- **Direct-leaf reduction** (`source-18b/zerop/profiles.tex` Lemma 1, first paragraph): a layout
without direct leaves, its second positions raised by `a`, takes `t` direct leaves below `a`. -/
theorem Lay.shift {q : ℕ} {G G' : Finset ℕ} {X Y L N D : ℕ} {pp lc dl0 yp xp lp : ℕ → ℕ}
    (h : Lay q G' X Y 0 L N D pp lc dl0 yp xp lp) {t a : ℕ} {dl : ℕ → ℕ}
    (hdl : ∀ j < t, dl j < a) (hdli : ∀ j < t, ∀ j' < t, dl j = dl j' → j = j')
    (hdlG : ∀ j < t, dl j ∉ G) (hyG : ∀ i < L, yp i + a ∉ G)
    (hrG : ∀ r < N, xp r + yp (pp r) + a ∉ G) (hlG : ∀ l < D, lp l + xp (lc l) + a ∉ G) :
    Lay q G X (Y + a) t L N D pp lc dl (fun i => yp i + a) xp (fun l => lp l + a) where
  pp_lt := h.pp_lt
  lc_lt := h.lc_lt
  dl_lt j hj := by have := hdl j hj; omega
  dl_inj := hdli
  dl_G := hdlG
  dl_yp j hj i _ := by have := hdl j hj; omega
  dl_lp j hj l _ := by have := hdl j hj; omega
  yp_lt i hi := by have := h.yp_lt i hi; omega
  yp_inj i hi i' hi' e := h.yp_inj i hi i' hi' (by omega)
  yp_G := hyG
  yp_lp i hi l hl := by have := h.yp_lp i hi l hl; omega
  yp_row i hi r hr := by have := h.yp_row i hi r hr; omega
  xp_rng := h.xp_rng
  xp_inj := h.xp_inj
  row_inj r hr r' hr' e := h.row_inj r hr r' hr' (by omega)
  row_G r hr := by rw [← Nat.add_assoc]; exact hrG r hr
  row_lf r hr l hl := by have := h.row_lf r hr l hl; omega
  lp_lt l hl := by have := h.lp_lt l hl; omega
  lp_inj l hl l' hl' e := h.lp_inj l hl l' hl' (by omega)
  lf_inj l hl l' hl' e := h.lf_inj l hl l' hl' (by omega)
  lf_G l hl := by rw [Nat.add_right_comm]; exact hlG l hl

/-- Shifted avoidance: guards at or above `a` translate into `G'` (or past every sum). -/
theorem avoid_shift {G G' : Finset ℕ} {a M s : ℕ} (hs : s ∉ G') (hsM : s < M)
    (hG : ∀ z ∈ G, a ≤ z → z - a ∈ G' ∨ M ≤ z - a) : s + a ∉ G := fun hz => by
  rcases hG _ hz (Nat.le_add_left _ _) with h | h
  · rw [Nat.add_sub_cancel] at h; exact hs h
  · rw [Nat.add_sub_cancel] at h; omega

/-- The first `t` permitted values and one past the last. -/
theorem first_free (G : Finset ℕ) (t : ℕ) : ∃ (dl : ℕ → ℕ) (a : ℕ),
    (∀ j < t, dl j < a) ∧ (∀ j < t, ∀ j' < t, dl j = dl j' → j = j') ∧ (∀ j < t, dl j ∉ G) ∧
    t + #(G.filter (· < a)) ≥ a := by
  refine ⟨Stage.grd G 0 (fun _ => 0), if t = 0 then 0 else Stage.grd G 0 (fun _ => 0) (t - 1) + 1,
    fun j hj => ?_, fun j _ j' _ e => (Stage.grd_mono G 0 _).injective e,
    fun j _ => by simpa using Stage.grd_avoid G 0 (fun _ => 0) j, ?_⟩
  · rw [if_neg (by omega)]
    have := (Stage.grd_mono G 0 (fun _ => 0)).monotone (show j ≤ t - 1 by omega)
    omega
  · split_ifs with ht
    · omega
    · have h1 := Stage.grd0_cnt G 0 (t - 1)
      have h2 : #(G.filter fun z => 0 ≤ z ∧ z < Stage.grd G 0 (fun _ => 0) (t - 1)) ≤
          #(G.filter (· < Stage.grd G 0 (fun _ => 0) (t - 1) + 1)) :=
        card_le_card fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
      omega

/-! ## Case O of `source-18b/zerop/profiles.tex` Lemma 1 (tree-free) -/

theorem smono_add {f : ℕ → ℕ} (hf : StrictMono f) (i k : ℕ) : f i + k ≤ f (i + k) := by
  induction k with
  | zero => simp
  | succ k ih => have := hf (show i + k < i + (k + 1) by omega); omega

/-- The permitted values below the `j`-th one are the earlier ones. -/
theorem grd0_surj (G : Finset ℕ) {n : ℕ} (hn : n ∉ G) :
    ∀ j, n < Stage.grd G 0 (fun _ => 0) j → ∃ i < j, Stage.grd G 0 (fun _ => 0) i = n := by
  intro j
  induction j with
  | zero =>
    intro h
    exact absurd (by simpa using Stage.nxt_min G (Nat.zero_le n) h) hn
  | succ j ih =>
    intro h
    rcases lt_trichotomy n (Stage.grd G 0 (fun _ => 0) j) with h1 | h1 | h1
    · obtain ⟨i, hi, e⟩ := ih h1; exact ⟨i, by omega, e⟩
    · exact ⟨j, by omega, h1.symm⟩
    · exact absurd (by simpa using Stage.nxt_min G (show Stage.grd G 0 (fun _ => 0) j + 1 ≤ n by omega) h) hn

/-- Fewer than `j` permitted values lie below the `j`-th one. -/
theorem free_count (G : Finset ℕ) (j y : ℕ) (hy : y ≤ Stage.grd G 0 (fun _ => 0) j) :
    y ≤ j + #(G.filter (· < y)) := by
  have h1 : (range y).filter (· ∉ G) ⊆ (range j).image (Stage.grd G 0 (fun _ => 0)) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    obtain ⟨i, hi, e⟩ := grd0_surj G hn.2 j (by omega)
    exact mem_image.2 ⟨i, mem_range.2 hi, e⟩
  have h2 := card_le_card h1
  have h3 := card_image_le (s := range j) (f := Stage.grd G 0 (fun _ => 0))
  have h4 := card_filter_add_card_filter_not (s := range y) (fun n => n ∉ G)
  have h5 : (range y).filter (fun n => ¬ n ∉ G) = G.filter (· < y) := by
    ext n; simp only [mem_filter, mem_range, not_not]; tauto
  rw [h5, card_range] at h4
  rw [card_range] at h3
  omega

/-- Counting a leaf list: the interval loses at most `y`, the sums up to `S`, the guards above `S`,
and the sums from `M` on. -/
theorem filt_count (R Hc y xa S M : ℕ) (G : Finset ℕ) :
    Hc - R ≤ #((Ico R Hc).filter (fun r => r ≠ y ∧ xa + r ∉ G ∧ S < xa + r ∧ xa + r < M)) +
      #((Ico R Hc).filter (· = y)) + (S + 1 - xa - R) + #(G.filter (S < ·)) + (Hc - (M - xa)) := by
  classical
  set I := Ico R Hc
  have h0 := card_filter_add_card_filter_not (s := I)
    (fun r => r ≠ y ∧ xa + r ∉ G ∧ S < xa + r ∧ xa + r < M)
  rw [Nat.card_Ico] at h0
  have hsub : I.filter (fun r => ¬ (r ≠ y ∧ xa + r ∉ G ∧ S < xa + r ∧ xa + r < M)) ⊆
      I.filter (· = y) ∪ I.filter (fun r => xa + r ≤ S) ∪
        I.filter (fun r => xa + r ∈ G ∧ S < xa + r) ∪ I.filter (fun r => M ≤ xa + r) := by
    intro r hr
    simp only [mem_filter, mem_union] at hr ⊢
    by_cases a1 : r = y
    · exact Or.inl (Or.inl (Or.inl ⟨hr.1, a1⟩))
    by_cases a2 : xa + r ≤ S
    · exact Or.inl (Or.inl (Or.inr ⟨hr.1, a2⟩))
    by_cases a3 : xa + r ∈ G
    · exact Or.inl (Or.inr ⟨hr.1, a3, by omega⟩)
    · exact Or.inr ⟨hr.1, by by_contra a4; exact hr.2 ⟨a1, a3, by omega, by omega⟩⟩
  have c1 := card_le_card hsub
  have c2 := card_union_le (I.filter (· = y) ∪ I.filter (fun r => xa + r ≤ S) ∪
    I.filter (fun r => xa + r ∈ G ∧ S < xa + r)) (I.filter (fun r => M ≤ xa + r))
  have c3 := card_union_le (I.filter (· = y) ∪ I.filter (fun r => xa + r ≤ S))
    (I.filter (fun r => xa + r ∈ G ∧ S < xa + r))
  have c4 := card_union_le (I.filter (· = y)) (I.filter (fun r => xa + r ≤ S))
  have e2 : #(I.filter (fun r => xa + r ≤ S)) ≤ S + 1 - xa - R := by
    have : I.filter (fun r => xa + r ≤ S) ⊆ Ico R (S + 1 - xa) := fun r hr => by
      simp only [I, mem_filter, mem_Ico] at hr ⊢; omega
    have := card_le_card this; rw [Nat.card_Ico] at this; omega
  have e3 : #(I.filter (fun r => xa + r ∈ G ∧ S < xa + r)) ≤ #(G.filter (S < ·)) :=
    card_le_card_of_injOn (xa + ·) (fun r hr => by
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter] at hr ⊢; exact hr.2)
      (fun a _ b _ h => by simpa using h)
  have e4 : #(I.filter (fun r => M ≤ xa + r)) ≤ Hc - (M - xa) := by
    have : I.filter (fun r => M ≤ xa + r) ⊆ Ico (M - xa) Hc := fun r hr => by
      simp only [I, mem_filter, mem_Ico] at hr ⊢; omega
    have := card_le_card this; rw [Nat.card_Ico] at this; omega
  omega

/-- **Lemma 1, case O, without direct leaves** (`source-18b/zerop/profiles.tex` l.37–111, tree-free).
Parents at the first `L` permitted second positions of `G`; grandchildren by `Stage.stage_ord`
(bare row `r` under parent `pb r`, centre `j` under `pc j`, inserted before the last `g` of the `h`
parents); leaves of centre `lc' l` from the leaf lists `[R, H + e) \ {y}` above every grandchild
sum. Without a continuation `y = H`, `e = 0`; with one `y < H`, `y ∈ G`, `e = 1`, `[y, H) ⊆ G`,
and the sums stay below `W + y`. -/
theorem coreO {q : ℕ} {G : Finset ℕ} {K L h g b c T P D H y : ℕ} {cont : Bool}
    {pb pc lc' : ℕ → ℕ} {d1 d2 : List ℤ}
    (hd1 : Scr.ListOK d1) (hd1l : d1.length = T)
    (hd1b : ∀ r < T, d1.getD r 0 ≤ ((min (pb r) (h - g) : ℕ) : ℤ) - b)
    (hd2 : Scr.ListOK d2) (hd2l : d2.length = D)
    (hd2b : ∀ l < D, d2.getD l 0 ≤ ((min (lc' l) (P - 1 - g) : ℕ) : ℤ) - c)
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
  have hcnt : ∀ l < D, (D : ℤ) + d2.getD l 0 ≤ #(Λ l) := by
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
    have hd := hd2b l hl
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
    have : ((D + min a (P - 1 - g) - c : ℕ) : ℤ) ≤ #(Λ l) := by exact_mod_cast key
    have : ((D + min a (P - 1 - g) - c : ℕ) : ℤ) ≥ (D : ℤ) + ((min a (P - 1 - g) : ℕ) : ℤ) - c := by
      push_cast; omega
    omega
  obtain ⟨lp, hlp, hlpi⟩ := Stage.list_pick hd2 hd2l Λ (fun l => x (T + lc' l)) hcnt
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

theorem Lay.mono {q : ℕ} {G : Finset ℕ} {X Y X' Y' t L N D : ℕ} {pp lc dl yp xp lp : ℕ → ℕ}
    (h : Lay q G X Y t L N D pp lc dl yp xp lp) (hX : X ≤ X') (hY : Y ≤ Y') :
    Lay q G X' Y' t L N D pp lc dl yp xp lp :=
  { h with
    dl_lt := fun j hj => (h.dl_lt j hj).trans_le hY
    yp_lt := fun i hi => (h.yp_lt i hi).trans_le hY
    lp_lt := fun l hl => (h.lp_lt l hl).trans_le hY
    xp_rng := fun r hr => ⟨(h.xp_rng r hr).1, by have := (h.xp_rng r hr).2; omega⟩ }

/-- The hypotheses of case O on the row data (`source-18b/zerop/stage.tex` (ordinary)). -/
structure OrdHyp (L h g b c T P D : ℕ) (pb pc lc' : ℕ → ℕ) : Prop where
  first : ∃ d1 : List ℤ, Scr.ListOK d1 ∧ d1.length = T ∧
    ∀ r < T, d1.getD r 0 ≤ ((min (pb r) (h - g) : ℕ) : ℤ) - b
  last : ∃ d2 : List ℤ, Scr.ListOK d2 ∧ d2.length = D ∧
    ∀ l < D, d2.getD l 0 ≤ ((min (lc' l) (P - 1 - g) : ℕ) : ℤ) - c
  hpb : ∀ r < T, pb r < L
  hpc : ∀ j < P, h - g ≤ pc j ∧ pc j + g + 1 ≤ L
  hmono : ∀ j, j + 1 < P → pc j ≤ pc (j + 1)
  hlc : ∀ l < D, lc' l < P
  hbh : b ≤ h - g
  hgP : g + c + 1 ≤ P

/-- Guards at or above `a`, translated down by `a`. -/
def downG (Z : Finset ℕ) (a : ℕ) : Finset ℕ := (Z.filter (a ≤ ·)).image (· - a)

theorem not_mem_of_downG {Z : Finset ℕ} {a s : ℕ} (hs : s ∉ downG Z a) : s + a ∉ Z := fun h =>
  hs (mem_image.2 ⟨s + a, mem_filter.2 ⟨h, by omega⟩, by omega⟩)

theorem mem_downG {Z : Finset ℕ} {a s : ℕ} (h : s + a ∈ Z) : s ∈ downG Z a :=
  mem_image.2 ⟨s + a, mem_filter.2 ⟨h, by omega⟩, by omega⟩

theorem card_downG (Z : Finset ℕ) (a : ℕ) : #(downG Z a) + #(Z.filter (· < a)) ≤ #Z := by
  have h1 : #(downG Z a) ≤ #(Z.filter (a ≤ ·)) := card_image_le
  have h2 := card_filter_add_card_filter_not (s := Z) (fun z => a ≤ z)
  have h3 : Z.filter (fun z => ¬ a ≤ z) = Z.filter (· < a) := by
    ext z; simp only [mem_filter, not_le]
  rw [h3] at h2; omega

/-- Guards of `downG` below `m` come from guards in `[a, m + a)`. -/
theorem card_downG_lt (Z : Finset ℕ) (a m : ℕ) :
    #((downG Z a).filter (· < m)) + #(Z.filter (· < a)) ≤ #(Z.filter (· < m + a)) := by
  have h1 : #((downG Z a).filter (· < m)) ≤ #(Z.filter fun z => a ≤ z ∧ z < m + a) := by
    refine card_le_card_of_injOn (· + a) (fun s hs => ?_) (fun x _ y _ h => by simpa using h)
    simp only [coe_filter, Set.mem_ofPred_eq, downG, mem_image, mem_filter] at hs
    obtain ⟨⟨z, ⟨hz, haz⟩, rfl⟩, hlt⟩ := hs
    simp only [coe_filter, Set.mem_ofPred_eq]
    exact ⟨by rw [Nat.sub_add_cancel haz]; exact hz, by omega, by omega⟩
  have d : Disjoint (Z.filter fun z => a ≤ z ∧ z < m + a) (Z.filter (· < a)) :=
    disjoint_left.2 fun z h1 h2 => by simp only [mem_filter] at h1 h2; omega
  have := card_union_of_disjoint d
  have := card_le_card (show (Z.filter fun z => a ≤ z ∧ z < m + a) ∪ Z.filter (· < a) ⊆
    Z.filter (· < m + a) from fun z hz => by
      simp only [mem_union, mem_filter] at hz ⊢
      rcases hz with h | h
      · exact ⟨h.1, h.2.2⟩
      · exact ⟨h.1, by omega⟩)
  omega

/-- **Lemma 1, case O, terminal profile** `(A + k, t + B + k)`. -/
theorem profO {L h g b c T P D : ℕ} {pb pc lc' : ℕ → ℕ} (hO : OrdHyp L h g b c T P D pb pc lc')
    (t q : ℕ) (Z : Finset ℕ) :
    ∃ dl yp xp lp, Lay q Z (L + (T + P) - b + #Z) (t + (L + D + P - 1 - (g + c)) + #Z) t L (T + P) D
      (fun r => if r < T then pb r else pc (r - T)) (fun l => T + lc' l) dl yp xp lp := by
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z t
  obtain ⟨d1, hd1, hd1l, hd1b⟩ := hO.first
  obtain ⟨d2, hd2, hd2l, hd2b⟩ := hO.last
  obtain ⟨yp, xp, lp, hl, -, -⟩ := coreO (q := q) (G := downG Z a) (K := #(downG Z a))
    (H := L + D + P - 1 - (g + c) + #(downG Z a)) (y := L + D + P - 1 - (g + c) + #(downG Z a))
    (cont := false) hd1 hd1l hd1b hd2 hd2l hd2b hO.hpb hO.hpc hO.hmono hO.hlc hO.hbh hO.hgP le_rfl
    rfl le_rfl (fun z h1 h2 => absurd h2 (by omega)) (fun h => absurd h (by simp)) (fun _ => rfl)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hl
  have hs := hl.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hl.yp_G i hi))
    (fun r hr => not_mem_of_downG (hl.row_G r hr)) (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
  have hc := card_downG Z a
  exact ⟨dl, _, xp, _, hs.mono (by omega) (by omega)⟩

/-- **Lemma 1, case O, with a forced continuation slot** (`source-18b/zerop/profiles.tex`, "Common
ranges"): `W = q + A + i + 1`, `H = B + i + 1`, `y` the largest permitted value below `H`, `i` the
guards below `W + y` (a fixed point); then the direct-leaf shift. -/
theorem slotO {L h g b c T P D : ℕ} {pb pc lc' : ℕ → ℕ} (hO : OrdHyp L h g b c T P D pb pc lc')
    (t q : ℕ) (Z : Finset ℕ) :
    ∃ dl yp xp lp y W lam, Lay q (insert y Z) (W - q) (y + lam + 1) t L (T + P) D
        (fun r => if r < T then pb r else pc (r - T)) (fun l => T + lc' l) dl yp xp lp ∧
      LayNe t L D dl yp lp y ∧
      LayLt t L (T + P) D (fun r => if r < T then pb r else pc (r - T)) (fun l => T + lc' l)
        dl yp xp lp (W + y) ∧
      q + 1 ≤ W ∧ y ∉ Z ∧ W ≤ q + (L + (T + P) - b + 1) + #(Z.filter (· < W + y)) ∧
      y + lam ≤ t + (L + D + P - 1 - (g + c)) + 1 + #(Z.filter (· < W + y)) ∧ 1 ≤ lam := by
  classical
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z t
  obtain ⟨d1, hd1, hd1l, hd1b⟩ := hO.first
  obtain ⟨d2, hd2, hd2l, hd2b⟩ := hO.last
  have hbL : b < L := by have := hO.hpc 0 (by have := hO.hgP; omega); have := hO.hbh; omega
  set Z' := downG Z a with hZ'
  set A := L + (T + P) - b with hA
  set B := L + D + P - 1 - (g + c) with hB
  have hA1 : 1 ≤ A := by omega
  let yf : ℕ → ℕ := fun i => Nat.findGreatest (· ∉ Z') (B + i)
  let f : ℕ → ℕ := fun i => #(Z'.filter (· < q + A + i + 1 + yf i))
  have hfm : Monotone f := fun i i' hii => card_le_card fun z hz => by
    simp only [mem_filter] at hz ⊢
    have : yf i ≤ yf i' := Nat.findGreatest_mono_right _ (by omega)
    exact ⟨hz.1, by omega⟩
  obtain ⟨i, hfi, -⟩ := Stage.exists_fix f hfm #Z' (fun _ => card_filter_le _ _)
  set y := yf i with hy
  set W := q + A + i + 1 with hW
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
  obtain ⟨yp, xp, lp, hl, hne, hlt⟩ := coreO (q := q) (G := G') (K := i + 1) (H := B + i + 1)
    (y := y) (cont := true) hd1 hd1l hd1b hd2 hd2l hd2b hO.hpb hO.hpc hO.hmono hO.hlc hO.hbh hO.hgP
    hK (by omega) (by omega)
    (fun z h1 h2 => by
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.2 ⟨hgt z h1 (by omega), by omega⟩))
    (fun _ => ⟨by omega, mem_insert_self _ _⟩) (fun h => absurd h (by simp))
  simp only [↓reduceIte] at hl
  have hWy : q + (A + (i + 1)) + y = W + y := by omega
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

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- Direct leaves. -/
noncomputable def dLv (u : V) : Finset V := (T.ch u).filter fun c => T.ch c = ∅
/-- Parents: children of height one or two. -/
noncomputable def pars (u : V) : Finset V := (T.ch u).filter fun c => ¬ T.HtGe 3 c ∧ T.ch c ≠ ∅
/-- Final leaves (children of centres). -/
noncomputable def fLv (u : V) : Finset V := (gS T u).biUnion T.ch

/-- The five classes of the short tree. -/
theorem shortT_cls {u v : V} (hv : v ∈ shortT T u) :
    v = u ∨ v ∈ dLv T u ∨ v ∈ pars T u ∨ v ∈ gS T u ∨ v ∈ fLv T u := by
  rw [shortT_eq, mem_insert, mem_union, mem_union] at hv
  rcases hv with h | (h | h) | h
  · exact Or.inl h
  · obtain ⟨hc, h3⟩ := mem_filter.1 h
    by_cases hl : T.ch v = ∅
    · exact Or.inr (Or.inl (mem_filter.2 ⟨hc, hl⟩))
    · exact Or.inr (Or.inr (Or.inl (mem_filter.2 ⟨hc, h3, hl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem dLv_sub {u : V} : dLv T u ⊆ shortT T u := fun v hv => by
  rw [shortT_eq, mem_insert, mem_union, mem_union]
  obtain ⟨hc, hl⟩ := mem_filter.1 hv
  exact Or.inr (Or.inl (Or.inl (mem_filter.2 ⟨hc, fun h => ch_ne_of_ht3 T h hl⟩)))

theorem pars_sub {u : V} : pars T u ⊆ shortT T u := fun v hv => by
  rw [shortT_eq, mem_insert, mem_union, mem_union]
  obtain ⟨hc, h3, -⟩ := mem_filter.1 hv
  exact Or.inr (Or.inl (Or.inl (mem_filter.2 ⟨hc, h3⟩)))

theorem gS_sub {u : V} : gS T u ⊆ shortT T u := fun v hv => by
  rw [shortT_eq, mem_insert, mem_union, mem_union]
  exact Or.inr (Or.inl (Or.inr hv))

theorem fLv_sub {u : V} : fLv T u ⊆ shortT T u := fun v hv => by
  rw [shortT_eq, mem_insert, mem_union, mem_union]
  exact Or.inr (Or.inr hv)

/-- Facts about a grandchild: its parent is a parent of the short tree. -/
theorem gS_par {u w : V} (hw : w ∈ gS T u) :
    T.par w ∈ pars T u ∧ w ∈ T.ch (T.par w) ∧ T.par (T.par w) = u := by
  obtain ⟨c, hc, h3, hwc⟩ := (mem_gS T).1 hw
  rw [ch_par T hwc]
  exact ⟨mem_filter.2 ⟨hc, h3, ne_empty_of_mem hwc⟩, hwc, ch_par T hc⟩

theorem fLv_par {u x : V} (hx : x ∈ fLv T u) : T.par x ∈ gS T u ∧ x ∈ T.ch (T.par x) := by
  obtain ⟨w, hw, hxw⟩ := mem_biUnion.1 hx
  rw [ch_par T hxw]; exact ⟨hw, hxw⟩

theorem ch_of_dLv {u v : V} (h : v ∈ dLv T u) : v ∈ T.ch u := (mem_filter.1 h).1
theorem ch_of_pars {u v : V} (h : v ∈ pars T u) : v ∈ T.ch u := (mem_filter.1 h).1

theorem ne_of_ch {a v : V} (h : v ∈ T.ch a) : v ≠ a := fun e => by
  have := ch_key T h; rw [e] at this; omega

theorem not_ch_of_gch {a b v : V} (hb : b ∈ T.ch a) (hv : v ∈ T.ch b) : v ∉ T.ch a := fun h => by
  have e : a = b := (ch_par T h).symm.trans (ch_par T hv)
  subst e; exact ne_of_ch T hb rfl

theorem col_ch (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {a v : V} (h : v ∈ T.ch a) :
    col v ≠ col a := by
  have := hcol v (ch_ne_root T h); rw [ch_par T h] at this; exact Ne.symm this

/-- **The bridge**: a layout and injective enumerations of the classes compatible with the parent
maps give a placement of the short tree, with the transfer of `LayNe` and `LayLt`. -/
theorem bridge (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {q : ℕ} {G : Finset ℕ} {X Y t L N D : ℕ} {pp lc dl yp xp lp : ℕ → ℕ}
    (hl : Lay q G X Y t L N D pp lc dl yp xp lp)
    (eD eP eG eL : V → ℕ)
    (hD : ∀ v ∈ dLv T u, eD v < t) (hDi : ∀ v ∈ dLv T u, ∀ w ∈ dLv T u, eD v = eD w → v = w)
    (hP : ∀ v ∈ pars T u, eP v < L) (hPi : ∀ v ∈ pars T u, ∀ w ∈ pars T u, eP v = eP w → v = w)
    (hG : ∀ w ∈ gS T u, eG w < N ∧ pp (eG w) = eP (T.par w))
    (hGi : ∀ v ∈ gS T u, ∀ w ∈ gS T u, eG v = eG w → v = w)
    (hL : ∀ x ∈ fLv T u, eL x < D ∧ lc (eL x) = eG (T.par x))
    (hLi : ∀ v ∈ fLv T u, ∀ w ∈ fLv T u, eL v = eL w → v = w) :
    ∃ pos, FitQ T.par col (shortT T u) u q G X Y pos ∧
      (∀ y, LayNe t L D dl yp lp y → ∀ v ∈ shortT T u, col v ≠ col u → pos v ≠ y) ∧
      (∀ M, LayLt t L N D pp lc dl yp xp lp M → ∀ v ∈ shortT T u, v ≠ u →
        pos v + pos (T.par v) < M) := by
  let pos : V → ℕ := fun v =>
    if v = u then 0 else if v ∈ dLv T u then dl (eD v) else if v ∈ pars T u then yp (eP v)
    else if v ∈ gS T u then xp (eG v) else lp (eL v)
  -- class facts
  have hDu : ∀ v ∈ dLv T u, v ≠ u := fun v h => ne_of_ch T (ch_of_dLv T h)
  have hPu : ∀ v ∈ pars T u, v ≠ u := fun v h => ne_of_ch T (ch_of_pars T h)
  have hDP : ∀ v ∈ pars T u, v ∉ dLv T u := fun v h h' =>
    (mem_filter.1 h).2.2 (mem_filter.1 h').2
  have hGu : ∀ w ∈ gS T u, w ≠ u := fun w h e => by
    subst e
    obtain ⟨hp, hw, -⟩ := gS_par T h
    have := ch_key T (ch_of_pars T hp); have := ch_key T hw; omega
  have hGc : ∀ w ∈ gS T u, w ∉ T.ch u := fun w h => by
    obtain ⟨hp, hw, -⟩ := gS_par T h
    exact not_ch_of_gch T (ch_of_pars T hp) hw
  have hFu : ∀ x ∈ fLv T u, x ≠ u := fun x h e => by
    subst e
    obtain ⟨hw, hx⟩ := fLv_par T h
    obtain ⟨hp, hw', -⟩ := gS_par T hw
    have := ch_key T (ch_of_pars T hp); have := ch_key T hw'; have := ch_key T hx
    omega
  have hFc : ∀ x ∈ fLv T u, x ∉ T.ch u := fun x h h' => by
    obtain ⟨hw, hx⟩ := fLv_par T h
    have e : u = T.par x := (ch_par T h').symm.trans (ch_par T hx)
    exact hGu _ hw e.symm
  have hFG : ∀ x ∈ fLv T u, x ∉ gS T u := fun x h h' =>
    hGc _ (fLv_par T h).1 (ch_of_pars T (gS_par T h').1)
  have pu : pos u = 0 := by simp only [pos, if_pos rfl]
  have pD : ∀ v ∈ dLv T u, pos v = dl (eD v) := fun v h => by
    simp only [pos, if_neg (hDu v h), if_pos h]
  have pP : ∀ v ∈ pars T u, pos v = yp (eP v) := fun v h => by
    simp only [pos, if_neg (hPu v h), if_neg (hDP v h), if_pos h]
  have pG : ∀ w ∈ gS T u, pos w = xp (eG w) := fun w h => by
    have h1 : w ∉ dLv T u := fun h' => hGc w h (ch_of_dLv T h')
    have h2 : w ∉ pars T u := fun h' => hGc w h (ch_of_pars T h')
    simp only [pos, if_neg (hGu w h), if_neg h1, if_neg h2, if_pos h]
  have pF : ∀ x ∈ fLv T u, pos x = lp (eL x) := fun x h => by
    have h1 : x ∉ dLv T u := fun h' => hFc x h (ch_of_dLv T h')
    have h2 : x ∉ pars T u := fun h' => hFc x h (ch_of_pars T h')
    simp only [pos, if_neg (hFu x h), if_neg h1, if_neg h2, if_neg (hFG x h)]
  -- colours
  have cD : ∀ v ∈ dLv T u, col v ≠ col u := fun v h => col_ch T col hcol (ch_of_dLv T h)
  have cP : ∀ v ∈ pars T u, col v ≠ col u := fun v h => col_ch T col hcol (ch_of_pars T h)
  have cG : ∀ w ∈ gS T u, col w = col u := fun w h => by
    obtain ⟨hp, hw, -⟩ := gS_par T h
    exact bool3 (col_ch T col hcol hw) (Ne.symm (cP _ hp))
  have cF : ∀ x ∈ fLv T u, col x ≠ col u := fun x h => by
    obtain ⟨hw, hx⟩ := fLv_par T h
    rw [← cG _ hw]; exact col_ch T col hcol hx
  -- sums
  have sD : ∀ v ∈ dLv T u, pos v + pos (T.par v) = dl (eD v) := fun v h => by
    rw [pD v h, ch_par T (ch_of_dLv T h), pu, Nat.add_zero]
  have sP : ∀ v ∈ pars T u, pos v + pos (T.par v) = yp (eP v) := fun v h => by
    rw [pP v h, ch_par T (ch_of_pars T h), pu, Nat.add_zero]
  have sG : ∀ w ∈ gS T u, pos w + pos (T.par w) = xp (eG w) + yp (pp (eG w)) := fun w h => by
    rw [pG w h, pP _ (gS_par T h).1, (hG w h).2]
  have sF : ∀ x ∈ fLv T u, pos x + pos (T.par x) = lp (eL x) + xp (lc (eL x)) := fun x h => by
    rw [pF x h, pG _ (fLv_par T h).1, (hL x h).2]
  -- the second side values, for injectivity
  have sec : ∀ v ∈ shortT T u, col v ≠ col u →
      (v ∈ dLv T u ∧ pos v = dl (eD v)) ∨ (v ∈ pars T u ∧ pos v = yp (eP v)) ∨
        (v ∈ fLv T u ∧ pos v = lp (eL v)) := fun v hv hc => by
    rcases shortT_cls T hv with rfl | h | h | h | h
    · exact absurd rfl hc
    · exact Or.inl ⟨h, pD v h⟩
    · exact Or.inr (Or.inl ⟨h, pP v h⟩)
    · exact absurd (cG v h) hc
    · exact Or.inr (Or.inr ⟨h, pF v h⟩)
  have nonroot : ∀ v ∈ shortT T u, v ≠ u →
      (v ∈ dLv T u ∧ pos v + pos (T.par v) = dl (eD v)) ∨
      (v ∈ pars T u ∧ pos v + pos (T.par v) = yp (eP v)) ∨
      (v ∈ gS T u ∧ pos v + pos (T.par v) = xp (eG v) + yp (pp (eG v))) ∨
      (v ∈ fLv T u ∧ pos v + pos (T.par v) = lp (eL v) + xp (lc (eL v))) := fun v hv hvu => by
    rcases shortT_cls T hv with rfl | h | h | h | h
    · exact absurd rfl hvu
    · exact Or.inl ⟨h, sD v h⟩
    · exact Or.inr (Or.inl ⟨h, sP v h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, sG v h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, sF v h⟩))
  refine ⟨pos, ⟨pu, fun v hv w hw hc hp => ?_, fun v hv hc hvu => ?_, fun v hv hc => ?_,
    fun v hv w hw hvu hwu hp => ?_, fun v hv hvu => ?_⟩, fun y hy v hv hc => ?_,
    fun M hM v hv hvu => ?_⟩
  · -- injectivity on each side
    by_cases hcu : col v = col u
    · have hcw : col w = col u := hc ▸ hcu
      have first : ∀ v ∈ shortT T u, col v = col u → v = u ∨ (v ∈ gS T u ∧ pos v = xp (eG v)) :=
        fun v hv hcv => by
          rcases shortT_cls T hv with rfl | h | h | h | h
          · exact Or.inl rfl
          · exact absurd hcv (cD v h)
          · exact absurd hcv (cP v h)
          · exact Or.inr ⟨h, pG v h⟩
          · exact absurd hcv (cF v h)
      rcases first v hv hcu with rfl | ⟨h1, e1⟩ <;> rcases first w hw hcw with rfl | ⟨h2, e2⟩
      · rfl
      · have := (hl.xp_rng _ (hG w h2).1).1; rw [pu, e2] at hp; omega
      · have := (hl.xp_rng _ (hG v h1).1).1; rw [pu, e1] at hp; omega
      · rw [e1, e2] at hp
        exact hGi v h1 w h2 (hl.xp_inj _ (hG v h1).1 _ (hG w h2).1 hp)
    · have hcw : col w ≠ col u := hc ▸ hcu
      rcases sec v hv hcu with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
        rcases sec w hw hcw with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ <;> rw [e1, e2] at hp
      · exact hDi v h1 w h2 (hl.dl_inj _ (hD v h1) _ (hD w h2) hp)
      · exact absurd hp (hl.dl_yp _ (hD v h1) _ (hP w h2)).ne
      · exact absurd hp (hl.dl_lp _ (hD v h1) _ (hL w h2).1).ne
      · exact absurd hp (hl.dl_yp _ (hD w h2) _ (hP v h1)).ne'
      · exact hPi v h1 w h2 (hl.yp_inj _ (hP v h1) _ (hP w h2) hp)
      · exact absurd hp (hl.yp_lp _ (hP v h1) _ (hL w h2).1).ne
      · exact absurd hp (hl.dl_lp _ (hD w h2) _ (hL v h1).1).ne'
      · exact absurd hp (hl.yp_lp _ (hP w h2) _ (hL v h1).1).ne'
      · exact hLi v h1 w h2 (hl.lp_inj _ (hL v h1).1 _ (hL w h2).1 hp)
  · rcases shortT_cls T hv with rfl | h | h | h | h
    · exact absurd rfl hvu
    · exact absurd hc (cD v h)
    · exact absurd hc (cP v h)
    · rw [pG v h]; exact hl.xp_rng _ (hG v h).1
    · exact absurd hc (cF v h)
  · rcases sec v hv hc with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rw [e1]
    · exact hl.dl_lt _ (hD v h1)
    · exact hl.yp_lt _ (hP v h1)
    · exact hl.lp_lt _ (hL v h1).1
  · -- sums injective
    have rowP : ∀ i < L, ∀ r < N, yp i ≠ xp r + yp (pp r) := fun i hi r hr =>
      (hl.yp_row i hi r hr).ne
    have dlrow : ∀ j < t, ∀ r < N, dl j ≠ xp r + yp (pp r) := fun j hj r hr =>
      ((hl.dl_yp j hj _ (hl.pp_lt r hr)).trans_le (Nat.le_add_left _ _)).ne
    have dllf : ∀ j < t, ∀ l < D, dl j ≠ lp l + xp (lc l) := fun j hj l hl' =>
      ((hl.dl_lp j hj l hl').trans_le (Nat.le_add_right _ _)).ne
    have yplf : ∀ i < L, ∀ l < D, yp i ≠ lp l + xp (lc l) := fun i hi l hl' =>
      ((hl.yp_lp i hi l hl').trans_le (Nat.le_add_right _ _)).ne
    rcases nonroot v hv hvu with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
      rcases nonroot w hw hwu with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ <;> rw [e1, e2] at hp
    · exact hDi v h1 w h2 (hl.dl_inj _ (hD v h1) _ (hD w h2) hp)
    · exact absurd hp (hl.dl_yp _ (hD v h1) _ (hP w h2)).ne
    · exact absurd hp (dlrow _ (hD v h1) _ (hG w h2).1)
    · exact absurd hp (dllf _ (hD v h1) _ (hL w h2).1)
    · exact absurd hp (hl.dl_yp _ (hD w h2) _ (hP v h1)).ne'
    · exact hPi v h1 w h2 (hl.yp_inj _ (hP v h1) _ (hP w h2) hp)
    · exact absurd hp (rowP _ (hP v h1) _ (hG w h2).1)
    · exact absurd hp (yplf _ (hP v h1) _ (hL w h2).1)
    · exact absurd hp.symm (dlrow _ (hD w h2) _ (hG v h1).1)
    · exact absurd hp.symm (rowP _ (hP w h2) _ (hG v h1).1)
    · exact hGi v h1 w h2 (hl.row_inj _ (hG v h1).1 _ (hG w h2).1 hp)
    · exact absurd hp (hl.row_lf _ (hG v h1).1 _ (hL w h2).1)
    · exact absurd hp.symm (dllf _ (hD w h2) _ (hL v h1).1)
    · exact absurd hp.symm (yplf _ (hP w h2) _ (hL v h1).1)
    · exact absurd hp.symm (hl.row_lf _ (hG w h2).1 _ (hL v h1).1)
    · exact hLi v h1 w h2 (hl.lf_inj _ (hL v h1).1 _ (hL w h2).1 hp)
  · rcases nonroot v hv hvu with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rw [e1]
    · exact hl.dl_G _ (hD v h1)
    · exact hl.yp_G _ (hP v h1)
    · exact hl.row_G _ (hG v h1).1
    · exact hl.lf_G _ (hL v h1).1
  · rcases sec v hv hc with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rw [e1]
    · exact hy.1 _ (hD v h1)
    · exact hy.2.1 _ (hP v h1)
    · exact hy.2.2 _ (hL v h1).1
  · rcases nonroot v hv hvu with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rw [e1]
    · exact hM.1 _ (hD v h1)
    · exact hM.2.1 _ (hP v h1)
    · exact hM.2.2.1 _ (hG v h1).1
    · exact hM.2.2.2 _ (hL v h1).1

/-- Enumerations of the short tree compatible with row data (`pp`, `lc`). -/
structure Enum (u : V) (t L N D : ℕ) (pp lc : ℕ → ℕ) (eD eP eG eL : V → ℕ) : Prop where
  hD : ∀ v ∈ dLv T u, eD v < t
  hDi : ∀ v ∈ dLv T u, ∀ w ∈ dLv T u, eD v = eD w → v = w
  hP : ∀ v ∈ pars T u, eP v < L
  hPi : ∀ v ∈ pars T u, ∀ w ∈ pars T u, eP v = eP w → v = w
  hG : ∀ w ∈ gS T u, eG w < N ∧ pp (eG w) = eP (T.par w)
  hGi : ∀ v ∈ gS T u, ∀ w ∈ gS T u, eG v = eG w → v = w
  hL : ∀ x ∈ fLv T u, eL x < D ∧ lc (eL x) = eG (T.par x)
  hLi : ∀ v ∈ fLv T u, ∀ w ∈ fLv T u, eL v = eL w → v = w

/-- **`source-18b/zerop/profiles.tex` Lemma 1, case O, at the tree**: with enumerations of the
short tree realising the row data of `OrdHyp`, a forced slot at `(A + 1, t + B + 1)` and the
terminal profile `(A + k, t + B + k)`, where `A = L + N - b`, `B = L + D + P - 1 - (g + c)`. -/
theorem lemma1_ord (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {L h g b c Tb P D t : ℕ} {pb pc lc' : ℕ → ℕ} (hO : OrdHyp L h g b c Tb P D pb pc lc')
    {eD eP eG eL : V → ℕ}
    (he : Enum T u t L (Tb + P) D (fun r => if r < Tb then pb r else pc (r - Tb))
      (fun l => Tb + lc' l) eD eP eG eL) :
    Slot T.par col (shortT T u) u (L + (Tb + P) - b + 1) (t + (L + D + P - 1 - (g + c)) + 1) true ∧
    UProf T.par col (shortT T u) u (L + (Tb + P) - b) (t + (L + D + P - 1 - (g + c))) := by
  refine ⟨fun q Z => ?_, fun q Z _ => ?_⟩
  · obtain ⟨dl, yp, xp, lp, y, W, lam, hl, hne, hlt, hW, hyZ, hWa, hyb, hlam⟩ := slotO hO t q Z
    obtain ⟨pos, hfit, hne', hlt'⟩ := bridge T col hcol u hl eD eP eG eL he.hD he.hDi he.hP he.hPi
      he.hG he.hGi he.hL he.hLi
    exact ⟨pos, y, W, lam, hW, hfit, hne' y hne, hlt' _ hlt, hyZ, hWa, hyb, fun _ => hlam⟩
  · obtain ⟨dl, yp, xp, lp, hl⟩ := profO hO t q Z
    obtain ⟨pos, hfit, -, -⟩ := bridge T col hcol u hl eD eP eG eL he.hD he.hDi he.hP he.hPi
      he.hG he.hGi he.hL he.hLi
    exact ⟨pos, hfit⟩

end Tree

end SevenFifths
