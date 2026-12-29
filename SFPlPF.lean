import SFMax

/-!
# [F] L16, equal initial arms (`source/fifth/proof.tex` Lemma `simple`, l.1061–1112)

`core`: the tree-free layout of `n = h + 1` two-edge arms (first `n` free parents, grandchildren
by the list test `[j − b]`, the arm at the largest grandchild continued by `c` and `d`).
`drop` removes that arm from the layout, `fit_union` glues the path back, and `pathF_I` is the
profile `(2n − b + 1, t + n + 1)` of `piece T u {x}` for the `F2` tuples `(h, 0, 0, 0, 0, 0, t)`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace PF

theorem nf_bound (Z : Finset ℕ) (t m : ℕ) (hm : m ≤ t) :
    nf Z t ≤ t + #(Z.filter (m ≤ ·)) := by
  have hsub : Ico t (nf Z t) ⊆ Z.filter (m ≤ ·) := fun s hs => by
    rw [mem_Ico] at hs
    exact mem_filter.2 ⟨nf_min Z hs.1 hs.2, by omega⟩
  have := card_le_card hsub
  rw [Nat.card_Ico] at this
  have := le_nf Z t
  omega

theorem cnt_split (Z : Finset ℕ) (R : ℕ) : #(Z.filter (· < R)) + #(Z.filter (R ≤ ·)) = #Z := by
  have := card_filter_add_card_filter_not (s := Z) (fun z => z < R)
  simp only [not_lt] at this
  exact this

theorem core0 {n b : ℕ} (hn : 1 ≤ n) (hb : b ≤ n)
    (hd : Scr.ListOK ((List.range n).map (fun j : ℕ => (j : ℤ) - b))) (q : ℕ) (Z : Finset ℕ) :
    ∃ ys xs : ℕ → ℕ, ∃ c0 c d : ℕ, c0 < n ∧
      Lay q Z (2 * n - b + 1 + #Z) (n + 1 + #Z) 0 n n 1 id (fun _ => c0) (fun _ => 0) ys xs
        (fun _ => c) ∧
      (∀ r < n, xs r ≤ xs c0) ∧ q + 1 ≤ d ∧ d < q + (2 * n - b + 1 + #Z) ∧ (∀ r < n, xs r < d) ∧
      d + c ∉ Z ∧ (∀ r < n, xs r + ys r < d + c) ∧ c + xs c0 < d + c := by
  set k := #Z with hk
  set ys := Stage.grd Z 0 (fun _ => 0) with hys
  have ys_ge : ∀ i, i ≤ ys i := fun i => by simpa using Stage.grd_ge Z 0 (fun _ => 0) i
  have ys_mono : StrictMono ys := Stage.grd_mono Z 0 _
  have ys_Z : ∀ i, ys i ∉ Z := fun i => by simpa using Stage.grd_avoid Z 0 (fun _ => 0) i
  set R := ys (n - 1) + 1 with hR
  have ys_R : ∀ i < n, ys i < R := fun i hi => by
    have := ys_mono.monotone (show i ≤ n - 1 by omega); omega
  set z := #(Z.filter (· < R)) with hz
  have hRz : R ≤ n + z := by
    have h1 : ys (n - 1) ≤ 0 + (n - 1) + #(Z.filter fun w => 0 ≤ w ∧ w < ys (n - 1)) :=
      Stage.grd0_cnt Z 0 (n - 1)
    have h2 : #(Z.filter fun w => 0 ≤ w ∧ w < ys (n - 1)) ≤ z :=
      card_le_card fun w hw => by simp only [mem_filter] at hw ⊢; exact ⟨hw.1, by omega⟩
    omega
  have split1 := cnt_split Z R
  set A := 2 * n - b with hA
  set f : ℕ → ℕ := fun i => #(Z.filter (· < q + A + i + R)) with hf
  have hfm : Monotone f := fun i i' h =>
    card_le_card (monotone_filter_right _ fun w _ hw => by omega)
  obtain ⟨i, hfi, hik⟩ := Stage.exists_fix f hfm k (fun _ => card_filter_le _ _)
  set W := q + A + i with hW
  have hiW : #(Z.filter (· < W + R)) = i := hfi
  have split2 := cnt_split Z (W + R)
  set F := Z.filter (fun w => q + R ≤ w ∧ w < W + R) with hF
  have hFz : #F + z ≤ i := by
    have hdj : Disjoint F (Z.filter (· < R)) := disjoint_left.2 fun w h1 h2 => by
      simp only [hF, mem_filter] at h1 h2; omega
    have := card_union_of_disjoint hdj
    have hs : F ∪ Z.filter (· < R) ⊆ Z.filter (· < W + R) := union_subset
      (fun w hw => by simp only [hF, mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.2⟩)
      (fun w hw => by simp only [mem_filter] at hw ⊢; exact ⟨hw.1, by omega⟩)
    have := card_le_card hs
    omega
  obtain ⟨xs, hxS, hxd⟩ := Stage.list_pick (n := n) hd (by simp)
    (fun j => (Ico (q + R - ys j) W).filter (fun x => x + ys j ∉ Z)) ys (fun j hj => by
      have := Stage.card_list (q + R - ys j) W (ys j) Z F (fun x h1 h2 h3 => by
        have := ys_R j hj
        simp only [hF, mem_filter]; exact ⟨h3, by omega, by omega⟩)
      rw [Stage.getD_mapr _ hj]
      have := ys_R j hj; have := ys_ge j
      omega)
  have hx : ∀ j < n, q + R ≤ xs j + ys j ∧ xs j < W ∧ xs j + ys j ∉ Z := fun j hj => by
    have h := hxS j hj
    simp only [mem_filter, mem_Ico] at h
    have := ys_R j hj
    exact ⟨by omega, h.1.2, h.2⟩
  obtain ⟨c0, hc0, hmax⟩ := exists_max_image (range n) xs ⟨0, mem_range.2 hn⟩
  have hc0n : c0 < n := mem_range.1 hc0
  have hmax' : ∀ r < n, xs r ≤ xs c0 := fun r hr => hmax r (mem_range.2 hr)
  set c := nf Z (xs c0 + R) - xs c0 with hc
  have hc1 : xs c0 + R ≤ nf Z (xs c0 + R) := le_nf Z _
  have hc2 : nf Z (xs c0 + R) ≤ xs c0 + R + #(Z.filter (R ≤ ·)) := nf_bound Z _ R (by omega)
  have hcZ : c + xs c0 ∉ Z := by
    rw [show c + xs c0 = nf Z (xs c0 + R) by omega]; exact nf_notMem Z _
  set d := nf Z (W + c) - c with hdd
  have hd1 : W + c ≤ nf Z (W + c) := le_nf Z _
  have hd2 : nf Z (W + c) ≤ W + c + #(Z.filter (W + R ≤ ·)) := nf_bound Z _ (W + R) (by omega)
  have hdZ : d + c ∉ Z := by
    rw [show d + c = nf Z (W + c) by omega]; exact nf_notMem Z _
  have xs_lo : ∀ r < n, q + 1 ≤ xs r := fun r hr => by
    have := (hx r hr).1; have := ys_R r hr; omega
  refine ⟨ys, xs, c0, c, d, hc0n,
    { pp_lt := fun r hr => hr
      lc_lt := fun _ _ => hc0n
      dl_lt := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_inj := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_G := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_yp := fun j hj => absurd hj (Nat.not_lt_zero _)
      dl_lp := fun j hj => absurd hj (Nat.not_lt_zero _)
      yp_lt := fun i' hi' => by have := ys_R i' hi'; omega
      yp_inj := fun i' _ i'' _ e => ys_mono.injective e
      yp_G := fun i' _ => ys_Z i'
      yp_lp := fun i' hi' _ _ => by have := ys_R i' hi'; omega
      yp_row := fun i' hi' r hr => by
        show ys i' < xs r + ys r
        have := ys_R i' hi'; have := (hx r hr).1; omega
      xp_rng := fun r hr => ⟨xs_lo r hr, by have := (hx r hr).2.1; omega⟩
      xp_inj := fun r hr r' hr' e => by_contra fun hne => (hxd r hr r' hr' hne).1 e
      row_inj := fun r hr r' hr' e => by_contra fun hne => (hxd r hr r' hr' hne).2 e
      row_G := fun r hr => (hx r hr).2.2
      row_lf := fun r hr _ _ => by
        show xs r + ys r ≠ c + xs c0
        have := hmax' r hr; have := ys_R r hr; omega
      lp_lt := fun _ _ => by omega
      lp_inj := fun l hl l' hl' _ => by omega
      lf_inj := fun l hl l' hl' _ => by omega
      lf_G := fun _ _ => hcZ },
    hmax', by omega, by omega, fun r hr => by have := (hx r hr).2.1; omega, hdZ,
    fun r hr => by have := (hx r hr).2.1; have := ys_R r hr; omega,
    by have := (hx c0 hc0n).2.1; omega⟩

theorem core {n b : ℕ} (hn : 1 ≤ n) (hb : b ≤ n)
    (hd : Scr.ListOK ((List.range n).map (fun j : ℕ => (j : ℤ) - b))) (t q : ℕ) (Z : Finset ℕ) :
    ∃ dl ys xs : ℕ → ℕ, ∃ c0 c d : ℕ, c0 < n ∧
      Lay q Z (2 * n - b + 1 + #Z) (t + n + 1 + #Z) t n n 1 id (fun _ => c0) dl ys xs
        (fun _ => c) ∧
      (∀ r < n, xs r ≤ xs c0) ∧ q + 1 ≤ d ∧ d < q + (2 * n - b + 1 + #Z) ∧ (∀ r < n, xs r < d) ∧
      d + c ∉ Z ∧ (∀ j < t, dl j < d + c) ∧ (∀ r < n, xs r + ys r < d + c) ∧
      c + xs c0 < d + c := by
  obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z t
  obtain ⟨ys, xs, c0, c, d, hc0, hl, hmax, hd1, hd2, hxd, hdZ, hrow, hlf⟩ :=
    core0 hn hb hd q (downG Z a)
  have hs := hl.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hl.yp_G i hi))
    (fun r hr => not_mem_of_downG (hl.row_G r hr)) (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
  have hc := card_downG Z a
  refine ⟨dl, fun i => ys i + a, xs, c0, c + a, d, hc0, hs.mono (by omega) (by omega), hmax, hd1,
    by omega, hxd, ?_, fun j hj => by have := hdl j hj; omega,
    fun r hr => by have := hrow r hr; show xs r + (ys r + a) < d + (c + a); omega, by omega⟩
  rw [show d + (c + a) = d + c + a by omega]; exact not_mem_of_downG hdZ

/-- Skip index `c0`. -/
def sk (c0 i : ℕ) : ℕ := if i < c0 then i else i + 1

theorem sk_lt {c0 m i : ℕ} (hc0 : c0 < m + 1) (hi : i < m) : sk c0 i < m + 1 := by
  unfold sk; split_ifs <;> omega
theorem sk_ne (c0 i : ℕ) : sk c0 i ≠ c0 := by unfold sk; split_ifs <;> omega
theorem sk_inj {c0 i i' : ℕ} (h : sk c0 i = sk c0 i') : i = i' := by
  unfold sk at h; split_ifs at h <;> omega

/-- The guards of the short-tree part: the four path sums and `Z`. -/
def gP (Z : Finset ℕ) (a b c d : ℕ) : Finset ℕ := insert a (insert (a + b) (insert (b + c) (insert (c + d) Z)))

theorem not_mem_gP {Z : Finset ℕ} {a b c d s : ℕ} (h1 : s ≠ a) (h2 : s ≠ a + b) (h3 : s ≠ b + c)
    (h4 : s ≠ c + d) (h5 : s ∉ Z) : s ∉ gP Z a b c d := by
  simp only [gP, mem_insert, not_or]; exact ⟨h1, h2, h3, h4, h5⟩

theorem drop {q t m c0 c d : ℕ} {Z : Finset ℕ} {X Y : ℕ} {dl ys xs : ℕ → ℕ} (hc0 : c0 < m + 1)
    (hl : Lay q Z X Y t (m + 1) (m + 1) 1 id (fun _ => c0) dl ys xs (fun _ => c))
    (hmax : ∀ r < m + 1, xs r ≤ xs c0) (hxd : ∀ r < m + 1, xs r < d)
    (hdl : ∀ j < t, dl j < d + c) (hrow : ∀ r < m + 1, xs r + ys r < d + c) :
    Lay q (gP Z (ys c0) (xs c0) c d) (xs c0 - q) Y t m m 0 id (fun _ => 0) dl
        (fun i => ys (sk c0 i)) (fun r => xs (sk c0 r)) (fun _ => 0) ∧
      LayNe t m 0 dl (fun i => ys (sk c0 i)) (fun _ => 0) (ys c0) ∧
      LayNe t m 0 dl (fun i => ys (sk c0 i)) (fun _ => 0) c := by
  have hlo : q + 1 ≤ xs c0 := (hl.xp_rng c0 hc0).1
  have ycx : ys c0 < xs c0 + ys c0 := hl.yp_row c0 hc0 c0 hc0
  have yc : ∀ i < m + 1, ys i < c := fun i hi => hl.yp_lp i hi 0 (by omega)
  refine ⟨{ pp_lt := fun r hr => hr
            lc_lt := fun l hl' => absurd hl' (Nat.not_lt_zero _)
            dl_lt := hl.dl_lt
            dl_inj := hl.dl_inj
            dl_G := fun j hj => ?_
            dl_yp := fun j hj i hi => hl.dl_yp j hj _ (sk_lt hc0 hi)
            dl_lp := fun j hj l hl' => absurd hl' (Nat.not_lt_zero _)
            yp_lt := fun i hi => hl.yp_lt _ (sk_lt hc0 hi)
            yp_inj := fun i hi i' hi' e => sk_inj (hl.yp_inj _ (sk_lt hc0 hi) _ (sk_lt hc0 hi') e)
            yp_G := fun i hi => ?_
            yp_lp := fun i hi l hl' => absurd hl' (Nat.not_lt_zero _)
            yp_row := fun i hi r hr => hl.yp_row _ (sk_lt hc0 hi) _ (sk_lt hc0 hr)
            xp_rng := fun r hr => ?_
            xp_inj := fun r hr r' hr' e => sk_inj (hl.xp_inj _ (sk_lt hc0 hr) _ (sk_lt hc0 hr') e)
            row_inj := fun r hr r' hr' e =>
              sk_inj (hl.row_inj _ (sk_lt hc0 hr) _ (sk_lt hc0 hr') e)
            row_G := fun r hr => ?_
            row_lf := fun r hr l hl' => absurd hl' (Nat.not_lt_zero _)
            lp_lt := fun l hl' => absurd hl' (Nat.not_lt_zero _)
            lp_inj := fun l hl' => absurd hl' (Nat.not_lt_zero _)
            lf_inj := fun l hl' => absurd hl' (Nat.not_lt_zero _)
            lf_G := fun l hl' => absurd hl' (Nat.not_lt_zero _) },
    ⟨fun j hj => (hl.dl_yp j hj c0 hc0).ne, fun i hi e => sk_ne c0 i
      (hl.yp_inj _ (sk_lt hc0 hi) _ hc0 e), fun l hl' => absurd hl' (Nat.not_lt_zero _)⟩,
    ⟨fun j hj => (hl.dl_lp j hj 0 (by omega)).ne, fun i hi => (yc _ (sk_lt hc0 hi)).ne,
      fun l hl' => absurd hl' (Nat.not_lt_zero _)⟩⟩
  · have h1 := hl.dl_yp j hj c0 hc0
    have h2 := hl.dl_lp j hj 0 (by omega)
    have h3 := hdl j hj
    exact not_mem_gP (by omega) (by omega) (by omega) (by omega) (hl.dl_G j hj)
  · have hs := sk_lt hc0 hi
    have h0 : ys (sk c0 i) ≠ ys c0 := fun e => sk_ne c0 i (hl.yp_inj _ hs _ hc0 e)
    have h1 : ys (sk c0 i) < xs c0 + ys c0 := hl.yp_row _ hs c0 hc0
    have h2 := yc _ hs
    have h3 : ys (sk c0 i) < xs (sk c0 i) + ys (sk c0 i) := hl.yp_row _ hs _ hs
    have h4 := hrow _ hs
    exact not_mem_gP h0 (by omega) (by omega) (by omega) (hl.yp_G _ hs)
  · have hs := sk_lt hc0 hr
    have h1 := hmax _ hs
    have h2 : xs (sk c0 r) ≠ xs c0 := fun e => sk_ne c0 r (hl.xp_inj _ hs _ hc0 e)
    exact ⟨(hl.xp_rng _ hs).1, by omega⟩
  · have hs := sk_lt hc0 hr
    show xs (sk c0 r) + ys (sk c0 r) ∉ _
    have h0 : ys c0 < xs (sk c0 r) + ys (sk c0 r) := hl.yp_row c0 hc0 _ hs
    have h1 : xs (sk c0 r) + ys (sk c0 r) ≠ xs c0 + ys c0 := fun e =>
      sk_ne c0 r (hl.row_inj _ hs _ hc0 e)
    have h2 : xs (sk c0 r) + ys (sk c0 r) ≠ c + xs c0 := hl.row_lf _ hs 0 (by omega)
    have h3 := hrow _ hs
    exact not_mem_gP (by omega) (by omega) (by omega) (by omega) (hl.row_G _ hs)

end PF

section Glue

variable {V : Type*} [Fintype V] [DecidableEq V] {par : V → V} {col : V → Bool}

/-- Two placements with the same root on disjoint parts, separated on positions and sums. -/
theorem fit_union {S0 S1 : Finset V} {ρ : V} {q q1 : ℕ} {Z G0 G1 : Finset ℕ}
    {X0 Y0 X1 Y1 X Y : ℕ} {p0 p1 : V → ℕ}
    (h0 : FitQ par col S0 ρ q G0 X0 Y0 p0) (hp0 : IsPiece par col S0 ρ)
    (h1 : FitQ par col (insert ρ S1) ρ q1 G1 X1 Y1 p1) (hd : Disjoint S0 S1)
    (hpar : ∀ w ∈ S1, par w ∈ insert ρ S1)
    (hX0 : X0 ≤ X) (hY0 : Y0 ≤ Y) (hq1 : q ≤ q1) (hX1 : q1 + X1 ≤ q + X) (hY1 : Y1 ≤ Y)
    (hZ0 : ∀ z ∈ Z, z ∈ G0) (hZ1 : ∀ z ∈ Z, z ∈ G1)
    (hsep : ∀ v ∈ S0, ∀ w ∈ S1, col v = col w → p0 v ≠ p1 w)
    (hsepS : ∀ v ∈ S0, v ≠ ρ → ∀ w ∈ S1, p0 v + p0 (par v) ≠ p1 w + p1 (par w)) :
    ∃ pos, FitQ par col (S0 ∪ S1) ρ q Z X Y pos := by
  classical
  have hρ1 : ρ ∉ S1 := disjoint_left.1 hd hp0.mem
  let pos : V → ℕ := fun v => if v ∈ S1 then p1 v else p0 v
  have e0 : ∀ v ∈ S0, pos v = p0 v := fun v hv => if_neg (disjoint_left.1 hd hv)
  have e1 : ∀ v ∈ insert ρ S1, pos v = p1 v := fun v hv => by
    rcases mem_insert.1 hv with rfl | hv
    · simp only [pos, if_neg hρ1]; rw [h0.root, h1.root]
    · exact if_pos hv
  have s1 : ∀ w ∈ S1, pos w + pos (par w) = p1 w + p1 (par w) := fun w hw => by
    rw [e1 w (mem_insert_of_mem hw), e1 _ (hpar w hw)]
  have s0 : ∀ v ∈ S0, v ≠ ρ → pos v + pos (par v) = p0 v + p0 (par v) := fun v hv hvρ => by
    rw [e0 v hv, e0 _ (hp0.par_mem v hv hvρ)]
  have hρS : ∀ w ∈ S1, w ≠ ρ := fun w hw e => hρ1 (e ▸ hw)
  refine ⟨pos, glue (h0.congr hp0 e0) hX0 hY0 hρ1 (fun v hv hvρ => ?_)
    (fun v hv w hw hc hp => ?_) (fun v hv w hw hp => ?_) (fun v hv hc => ?_) (fun v hv hc => ?_)
    (fun v hv => ?_) (fun v hv w hw hc => ?_) (fun v hv hvρ w hw => ?_)⟩
  · rw [s0 v hv hvρ]; exact fun h => h0.avoid v hv hvρ (hZ0 _ h)
  · rw [e1 v (mem_insert_of_mem hv), e1 w (mem_insert_of_mem hw)] at hp
    exact h1.inj v (mem_insert_of_mem hv) w (mem_insert_of_mem hw) hc hp
  · rw [s1 v hv, s1 w hw] at hp
    exact h1.sums v (mem_insert_of_mem hv) w (mem_insert_of_mem hw) (hρS v hv) (hρS w hw) hp
  · rw [e1 v (mem_insert_of_mem hv)]
    have := h1.mid v (mem_insert_of_mem hv) hc (hρS v hv); omega
  · rw [e1 v (mem_insert_of_mem hv)]
    have := h1.lt2 v (mem_insert_of_mem hv) hc; omega
  · rw [s1 v hv]; exact fun h => h1.avoid v (mem_insert_of_mem hv) (hρS v hv) (hZ1 _ h)
  · rw [e0 v hv, e1 w (mem_insert_of_mem hw)]; exact hsep v hv w hw hc
  · rw [s0 v hv hvρ, s1 w hw]; exact hsepS v hv hvρ w hw

end Glue

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- Enumerations of the short tree of an `F2` tuple `(h, 0, 0, 0, 0, 0, t)`. -/
theorem enumF (u : V) {h t : ℕ} (htup : tupOf T u = ⟨h, 0, 0, 0, 0, 0, t⟩) :
    Enum T u t h h 0 id (fun _ => 0) (enumOf (dLv T u) fun _ => (0 : ℕ))
      (enumOf (hch T u) fun _ => (0 : ℕ)) (fun w => enumOf (hch T u) (fun _ => (0 : ℕ)) (T.par w))
      (fun _ => 0) := by
  have eh : #(hch T u) = h := congrArg Tup.h htup
  have es : s2 T u = 0 := congrArg Tup.s htup
  have eP : #(cents T u) = 0 := congrArg Tup.P htup
  have el : #(mixd T u) = 0 := congrArg Tup.l htup
  have et : tLv T u = t := congrArg Tup.t htup
  have eT : #(bareG T u) = h := by
    have := card_bareG T u; rw [htup] at this; simpa [Tup.T] using this
  have hsch : sch T u = ∅ := card_eq_zero.1 es
  have hpars : pars T u = hch T u := by rw [pars_eq, hsch, union_empty]
  have hcen : cents T u = ∅ := card_eq_zero.1 eP
  have hmix : mixd T u = ∅ := card_eq_zero.1 el
  have gbare : ∀ w ∈ gS T u, w ∈ bareG T u := fun w hw => by
    by_contra hb; have := bare_or_cent T hw hb; rw [hcen] at this; simp at this
  have bpar : ∀ w ∈ bareG T u, T.par w ∈ hch T u := fun w hw => by
    rcases bare_par T hw with h' | h'
    · exact h'
    · rw [hmix] at h'; simp at h'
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
    rw [← card_image_iff, himg, eT, eh]
  have hE0 := enumOf_enum (hch T u) fun _ => (0 : ℕ)
  have hE : IsEnum (hch T u) (enumOf (hch T u) fun _ => (0 : ℕ)) ∧
      ∀ v ∈ hch T u, enumOf (hch T u) (fun _ => (0 : ℕ)) v < h :=
    ⟨hE0, fun v hv => eh ▸ hE0.lt v hv⟩
  exact {
    hD := fun v hv => et ▸ (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
    hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
    hP := fun v hv => hE.2 v (hpars ▸ hv)
    hPi := fun v hv w hw e => hE.1.inj v (hpars ▸ hv) w (hpars ▸ hw) e
    hG := fun w hw => ⟨hE.2 _ (hpars ▸ (gS_par T hw).1), rfl⟩
    hGi := fun v hv w hw e => hinj (gbare v hv) (gbare w hw)
      (hE.1.inj _ (hpars ▸ (gS_par T hv).1) _ (hpars ▸ (gS_par T hw).1) e)
    hL := fun x hx => by
      obtain ⟨w, hw, hxw⟩ := mem_biUnion.1 hx
      have := (mem_filter.1 (gbare w hw)).2
      rw [this] at hxw; simp at hxw
    hLi := fun v hv => by
      obtain ⟨w, hw, hxw⟩ := mem_biUnion.1 hv
      have := (mem_filter.1 (gbare w hw)).2
      rw [this] at hxw; simp at hxw }

/-- **Equal initial arms** (`source/fifth/proof.tex` l.1084–1112) for `(h, 0, 0, 0, 0, 0, t)` and
any `b` passing `[j − b]_{j ≤ h}`. -/
theorem pathF_I (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {h t b : ℕ}
    (htup : tupOf T u = ⟨h, 0, 0, 0, 0, 0, t⟩) (hb : b ≤ h + 1)
    (hd : Scr.ListOK ((List.range (h + 1)).map (fun j : ℕ => (j : ℤ) - b))) {x : V}
    (hx : x ∈ memb T u) (hP : isP T x) :
    UProf T.par col (piece T u {x}) u (2 * (h + 1) - b + 1) (t + (h + 1) + 1) := by
  intro q Z _
  show ∃ pos, FitQ T.par col (piece T u {x}) u q Z (2 * (h + 1) - b + 1 + #Z)
    (t + (h + 1) + 1 + #Z) pos
  obtain ⟨dl, ys, xs, c0, c, d, hc0, hl, hmax, hd1, hd2, hxd, hdZ, hdl, hrow, hlf⟩ :=
    PF.core (n := h + 1) (by omega) hb hd t q Z
  obtain ⟨hl', hne1, hne2⟩ := PF.drop hc0 hl hmax hxd hdl hrow
  have he := enumF T u htup
  obtain ⟨p0, h0, hsec0, -⟩ := bridge T col hcol u hl' _ _ _ _ he.hD he.hDi he.hP he.hPi he.hG
    he.hGi he.hL he.hLi
  have hlo : q + 1 ≤ xs c0 := (hl.xp_rng c0 hc0).1
  have ycx : ys c0 < xs c0 + ys c0 := hl.yp_row c0 hc0 c0 hc0
  have yc : ys c0 < c := hl.yp_lp c0 hc0 0 (by omega)
  have hxc := hxd c0 hc0
  have hrc := hrow c0 hc0
  obtain ⟨p1, h1, hcl2, hcls⟩ := path_fit T col hcol hx hP (q := xs c0 - 1)
    (X := q + (2 * (h + 1) - b + 1 + #Z) - (xs c0 - 1)) (Y := t + (h + 1) + 1 + #Z) (Z := Z)
    (a := ys c0) (c := xs c0) (b := c) (d := d) (by omega) (by omega) (hl.yp_lt c0 hc0)
    (hl.lp_lt 0 (by omega)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (hl.yp_G c0 hc0)
    (by rw [Nat.add_comm]; exact hl.row_G c0 hc0) (by rw [Nat.add_comm]; exact hl.lf_G 0 (by omega))
    (by rw [Nat.add_comm]; exact hdZ)
  have hp0 : IsPiece T.par col (shortT T u) u := by
    have := piece_isPiece T col hcol u (empty_subset (memb T u)); rwa [piece_empty] at this
  have hpar : ∀ w ∈ T.desc x, T.par w ∈ insert u (T.desc x) := fun w hw => by
    by_cases hwx : w = x
    · rw [hwx, (memb_par T hx).1]; exact mem_insert_self _ _
    · exact mem_insert_of_mem ((RTree.desc_piece (T := T) col hcol x).par_mem w hw hwx)
  have hpc : piece T u {x} = shortT T u ∪ T.desc x := by
    rw [show ({x} : Finset V) = insert x ∅ from rfl, piece_insert, piece_empty]
  rw [hpc]
  refine fit_union h0 hp0 h1 (disj_short T hx) hpar
    (by have := (hl.xp_rng c0 hc0).2; omega) le_rfl (by omega) (by omega) le_rfl
    (fun z hz => by simp only [PF.gP, mem_insert]; exact Or.inr (Or.inr (Or.inr (Or.inr hz))))
    (fun z hz => hz) (fun v hv w hw hc => ?_) (fun v hv hvu w hw => ?_)
  · have hwu : w ≠ u := fun e => (RTree.not_mem_desc_ch ((mem_memb T).1 hx).1) (e ▸ hw)
    by_cases hcu : col w = col u
    · have hm := h1.mid w (mem_insert_of_mem hw) hcu hwu
      by_cases hvu : v = u
      · rw [hvu, h0.root]; omega
      · have := h0.mid v hv (hc.trans hcu) hvu; omega
    · rcases hcl2 w (mem_insert_of_mem hw) hcu with e | e <;> rw [e]
      · exact hsec0 _ hne1 v hv (fun e => hcu (hc.symm.trans e))
      · exact hsec0 _ hne2 v hv (fun e => hcu (hc.symm.trans e))
  · have hwu : w ≠ u := fun e => (RTree.not_mem_desc_ch ((mem_memb T).1 hx).1) (e ▸ hw)
    intro e
    apply h0.avoid v hv hvu
    rw [e]
    rcases hcls w (mem_insert_of_mem hw) hwu with e' | e' | e' | e' <;> rw [e'] <;>
      simp only [PF.gP, mem_insert, true_or, or_true]

end Tree

end SevenFifths
