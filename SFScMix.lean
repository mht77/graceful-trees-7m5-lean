import SFScOrdA

/-!
# [F] Lemma `mixed` (`source-18b/fifth/proof.tex` l.238–311)

`h = 0`, `T = s = 1`, `P = D = 2`: one parent with a bare child and two centres with one leaf
each; ordinary saving one at `(A, B) = (3, 4)` (plus `t`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- Three values by index. -/
def selC3 (a b c r : ℕ) : ℕ := if r = 0 then a else if r = 1 then b else c
/-- Two values by index. -/
def selC2 (a b j : ℕ) : ℕ := if j = 0 then a else b

/-- A wrapper hiding a fact from `omega`. -/
structure HidC (p : Prop) : Prop where
  get : p

theorem selC3_cases {a b c r : ℕ} (hr : r < 3) :
    (r = 0 ∧ selC3 a b c r = a) ∨ (r = 1 ∧ selC3 a b c r = b) ∨ (r = 2 ∧ selC3 a b c r = c) := by
  unfold selC3; split_ifs <;> omega

/-- A layout of the mixed tree from explicit positions: parent `v`, bare `xb`, centres `c0, c1`
with leaves `m0, m1`. -/
theorem layC {q X Y y M v xb c0 c1 m0 m1 : ℕ} {G : Finset ℕ} {pp lc' : ℕ → ℕ}
    (hpp : ∀ r < 3, pp r = 0) (hlc : ∀ i < 2, lc' i < 2) (hlci : lc' 0 ≠ lc' 1)
    (hv : v < Y) (hm0 : m0 < Y) (hm1 : m1 < Y) (h2 : v ≠ m0 ∧ v ≠ m1 ∧ m0 ≠ m1)
    (hx : q + 1 ≤ xb ∧ xb < q + X ∧ q + 1 ≤ c0 ∧ c0 < q + X ∧ q + 1 ≤ c1 ∧ c1 < q + X)
    (h1 : xb ≠ c0 ∧ xb ≠ c1 ∧ c0 ≠ c1)
    (hG : v ∉ G ∧ xb + v ∉ G ∧ c0 + v ∉ G ∧ c1 + v ∉ G ∧ m0 + c0 ∉ G ∧ m1 + c1 ∉ G)
    (hs : v ≠ m0 + c0 ∧ v ≠ m1 + c1 ∧ m0 + c0 ≠ m1 + c1 ∧
      xb + v ≠ m0 + c0 ∧ xb + v ≠ m1 + c1 ∧ c0 + v ≠ m0 + c0 ∧ c0 + v ≠ m1 + c1 ∧
      c1 + v ≠ m0 + c0 ∧ c1 + v ≠ m1 + c1)
    (hy : v ≠ y ∧ m0 ≠ y ∧ m1 ≠ y)
    (hM : v < M ∧ xb + v < M ∧ c0 + v < M ∧ c1 + v < M ∧ m0 + c0 < M ∧ m1 + c1 < M) :
    ∃ yp xp lp, Lay2 q G X Y 0 1 3 2 pp (fun i => 1 + lc' i) (fun _ => 0) yp xp lp ∧
      LayNe 0 1 2 (fun _ => 0) yp lp y ∧
      LayLt 0 1 3 2 pp (fun i => 1 + lc' i) (fun _ => 0) yp xp lp M := by
  have Hs := HidC.mk hs; have H1 := HidC.mk h1; have H2 := HidC.mk h2; have Hy := HidC.mk hy
  clear hs h1 h2 hy
  have hl : ∀ i < 2, lc' i = 0 ∨ lc' i = 1 := fun i hi => by have := hlc i hi; omega
  have hleaf : ∀ i < 2, (selC2 m0 m1 (lc' i) = m0 ∧ selC3 xb c0 c1 (1 + lc' i) = c0) ∨
      (selC2 m0 m1 (lc' i) = m1 ∧ selC3 xb c0 c1 (1 + lc' i) = c1) := fun i hi => by
    rcases hl i hi with h | h <;> rw [h] <;> simp [selC2, selC3]
  have hli : ∀ i < 2, ∀ i' < 2, lc' i = lc' i' → i = i' := fun i hi i' hi' e => by
    by_contra hne
    have : (i = 0 ∧ i' = 1) ∨ (i = 1 ∧ i' = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hlci e
    · exact hlci e.symm
  have xinj : ∀ r < 3, ∀ r' < 3, selC3 xb c0 c1 r = selC3 xb c0 c1 r' → r = r' := by
    intro r hr r' hr' e
    rcases selC3_cases (a := xb) (b := c0) (c := c1) hr with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      rcases selC3_cases (a := xb) (b := c0) (c := c1) hr' with ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ <;>
      rw [h', g'] at e <;> (have := H1.get; omega)
  have lpinj : ∀ i < 2, ∀ i' < 2, selC2 m0 m1 (lc' i) = selC2 m0 m1 (lc' i') → i = i' := by
    intro i hi i' hi' e
    refine hli i hi i' hi' ?_
    rcases hl i hi with c | c <;> rcases hl i' hi' with d | d <;>
      simp [c, d, selC2] at e ⊢ <;> (have := H2.get; omega)
  have lfinj : ∀ i < 2, ∀ i' < 2, selC2 m0 m1 (lc' i) + selC3 xb c0 c1 (1 + lc' i) =
      selC2 m0 m1 (lc' i') + selC3 xb c0 c1 (1 + lc' i') → i = i' := by
    intro i hi i' hi' e
    refine hli i hi i' hi' ?_
    rcases hl i hi with c | c <;> rcases hl i' hi' with d | d <;>
      simp [c, d, selC2, selC3] at e ⊢ <;> (have := Hs.get.2.2.1; omega)
  refine ⟨fun _ => v, selC3 xb c0 c1, fun i => selC2 m0 m1 (lc' i), ?_,
    ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => Hy.get.1, fun i hi => ?_⟩,
    ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => hM.1, fun r hr => ?_, fun i hi => ?_⟩⟩
  · refine
      { pp_lt := fun r hr => by rw [hpp r hr]; omega
        lc_lt := fun l hl' => by have := hlc l hl'; omega
        dl_lt := fun j hj => absurd hj (Nat.not_lt_zero _)
        dl_inj := fun j hj => absurd hj (Nat.not_lt_zero _)
        dl_G := fun j hj => absurd hj (Nat.not_lt_zero _)
        dl_yp := fun j hj => absurd hj (Nat.not_lt_zero _)
        dl_lp := fun j hj => absurd hj (Nat.not_lt_zero _)
        yp_lt := fun _ _ => hv
        yp_inj := fun i hi i' hi' _ => by omega
        yp_G := fun _ _ => hG.1
        yp_lp := fun _ _ l hl' => by
          show v ≠ selC2 m0 m1 (lc' l)
          rcases hleaf l hl' with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
          · exact H2.get.1
          · exact H2.get.2.1
        yp_row := fun _ _ r hr => by
          show v ≠ selC3 xb c0 c1 r + v
          rcases selC3_cases (a := xb) (b := c0) (c := c1) hr with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
            rw [e] <;> omega
        yp_lf := fun _ _ l hl' => by
          show v ≠ selC2 m0 m1 (lc' l) + selC3 xb c0 c1 (1 + lc' l)
          rcases hleaf l hl' with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
          · exact Hs.get.1
          · exact Hs.get.2.1
        xp_rng := fun r hr => by
          rcases selC3_cases (a := xb) (b := c0) (c := c1) hr with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
            rw [e] <;> omega
        xp_inj := xinj
        row_inj := fun r hr r' hr' e => xinj r hr r' hr' (by omega)
        row_G := fun r hr => by
          show selC3 xb c0 c1 r + v ∉ G
          rcases selC3_cases (a := xb) (b := c0) (c := c1) hr with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
          · exact hG.2.1
          · exact hG.2.2.1
          · exact hG.2.2.2.1
        row_lf := fun r hr l hl' => by
          show selC3 xb c0 c1 r + v ≠ selC2 m0 m1 (lc' l) + selC3 xb c0 c1 (1 + lc' l)
          rcases hleaf l hl' with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;>
            rcases selC3_cases (a := xb) (b := c0) (c := c1) hr with ⟨-, f⟩ | ⟨-, f⟩ | ⟨-, f⟩ <;>
            rw [f] <;> (have := Hs.get.2.2.2; omega)
        lp_lt := fun l hl' => by
          show selC2 m0 m1 (lc' l) < Y
          rcases hleaf l hl' with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> assumption
        lp_inj := lpinj
        lf_inj := lfinj
        lf_G := fun l hl' => by
          show selC2 m0 m1 (lc' l) + selC3 xb c0 c1 (1 + lc' l) ∉ G
          rcases hleaf l hl' with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
          · exact hG.2.2.2.2.1
          · exact hG.2.2.2.2.2 }
  · show selC2 m0 m1 (lc' i) ≠ y
    rcases hleaf i hi with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact Hy.get.2.1
    · exact Hy.get.2.2
  · show selC3 xb c0 c1 r + v < M
    rcases selC3_cases (a := xb) (b := c0) (c := c1) hr with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
      rw [e] <;> omega
  · show selC2 m0 m1 (lc' i) + selC3 xb c0 c1 (1 + lc' i) < M
    rcases hleaf i hi with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> omega


/-- Three elements of a set of size at least three: the largest, the next, and a smaller one. -/
theorem threeC_of {S : Finset ℕ} (h : 3 ≤ #S) : ∃ x0 x1 x2, x0 ∈ S ∧ x1 ∈ S ∧ x2 ∈ S ∧
    x0 < x1 ∧ x1 < x2 ∧ (∀ z ∈ S, z ≤ x2) ∧ (∀ z ∈ S, z ≠ x2 → z ≤ x1) := by
  have h1 : S.Nonempty := card_pos.1 (by omega)
  set x2 := S.max' h1
  have hx2 : x2 ∈ S := max'_mem S h1
  have c1 : #(S.erase x2) = #S - 1 := card_erase_of_mem hx2
  have h2 : (S.erase x2).Nonempty := card_pos.1 (by omega)
  set x1 := (S.erase x2).max' h2
  have hx1 : x1 ∈ S.erase x2 := max'_mem _ h2
  have c2 : #((S.erase x2).erase x1) = #S - 2 := by rw [card_erase_of_mem hx1, c1]; omega
  have h3 : ((S.erase x2).erase x1).Nonempty := card_pos.1 (by omega)
  set x0 := ((S.erase x2).erase x1).max' h3
  have hx0 : x0 ∈ (S.erase x2).erase x1 := max'_mem _ h3
  have m2 : ∀ z ∈ S, z ≤ x2 := fun z hz => le_max' S z hz
  have m1 : ∀ z ∈ S, z ≠ x2 → z ≤ x1 := fun z hz hne => le_max' _ z (mem_erase.2 ⟨hne, hz⟩)
  obtain ⟨hx1n, hx1S⟩ := mem_erase.1 hx1
  obtain ⟨hx0n1, hx0'⟩ := mem_erase.1 hx0
  obtain ⟨hx0n2, hx0S⟩ := mem_erase.1 hx0'
  refine ⟨x0, x1, x2, hx0S, hx1S, hx2, lt_of_le_of_ne (m1 x0 hx0S hx0n2) hx0n1,
    lt_of_le_of_ne (m2 x1 hx1S) hx1n, m2, m1⟩

set_option maxHeartbeats 2000000 in
/-- **[F] Lemma `mixed`** as an ordinary core at `(X0, B) = (3, 4)`. -/
theorem coreC {pp lc' : ℕ → ℕ} (hpp : ∀ r < 3, pp r = 0) (hlc : ∀ i < 2, lc' i < 2)
    (hlci : lc' 0 ≠ lc' 1) : CorePO 3 4 1 3 2 pp (fun i => 1 + lc' i) := by
  intro q G K H y hK hH hyH hyG
  classical
  set ys := Stage.grd G 0 (fun _ => 0) with hys
  have ys_G : ∀ i, ys i ∉ G := fun i => by simpa using Stage.grd_avoid G 0 (fun _ => 0) i
  set v := ys 0 with hv
  set R := v + 1 with hR
  have hz : R ≤ 1 + #(G.filter (· < R)) := by
    have h1 : ys 0 ≤ 0 + 0 + #(G.filter fun z => 0 ≤ z ∧ z < ys 0) := Stage.grd0_cnt G 0 0
    have h2 : #(G.filter fun z => 0 ≤ z ∧ z < ys 0) ≤ #(G.filter (· < R)) :=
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
    have h1 := free_count G 0 y (show y ≤ ys 0 by omega)
    have h2 := hGy y le_rfl
    omega
  have hHG : H ∈ G := hyG H hyH le_rfl
  set W := q + (3 + K) with hW
  set sh : Prop := R + W < H + 1 with hsh
  set G' : Finset ℕ := if sh then G \ Ico y H else G with hG'
  set K' : ℕ := if sh then K - (H - y) else K with hK'
  have hlK : H + 1 - y ≤ K := by have := hGy 0 (Nat.zero_le _); omega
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
  set W' := q + (3 + K') with hW'
  have hW'W : W' ≤ W := by omega
  have hshW : sh → W' + R ≤ y := fun hs' => by
    have h1 : K' + (H - y) = K := by simp only [hK', if_pos hs']; omega
    have := hs'
    omega
  have zero_ok : Scr.ListOK ((List.range 2).map (fun _ => (0 : ℤ))) :=
    Scr.listOK_nonneg fun z hz => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz; exact le_rfl
  have zero_get : ∀ i, i < 2 → ((List.range 2).map (fun _ => (0 : ℤ))).getD i 0 = 0 :=
    fun i hi => Scr.getD_map_range _ hi
  -- two leaves from two lists of size two
  have two : ∀ (c0 c1 : ℕ) (L : ℕ → Finset ℕ), 2 ≤ #(L c0) → 2 ≤ #(L c1) →
      ∃ m0 m1, m0 ∈ L c0 ∧ m1 ∈ L c1 ∧ m0 ≠ m1 ∧ m0 + c0 ≠ m1 + c1 := by
    intro c0 c1 L h0 h1
    obtain ⟨m, hm, hmd⟩ := Stage.list_pick (n := 2) zero_ok (by simp)
      (fun j => L (selC2 c0 c1 j)) (fun j => selC2 c0 c1 j)
      (fun r hr => by
        rw [zero_get r hr]
        have : r = 0 ∨ r = 1 := by omega
        rcases this with rfl | rfl <;> simp [selC2] <;> omega)
    have e := hmd 0 (by omega) 1 (by omega) (by omega)
    exact ⟨m 0, m 1, by simpa [selC2] using hm 0 (by omega), by simpa [selC2] using hm 1 (by omega),
      e.1, by simpa [selC2] using e.2⟩
  set S1 : Finset ℕ := (Ico (q + 1) W').filter (fun x => x + v ∉ G') with hS1
  by_cases hbig : 3 ≤ #S1
  · obtain ⟨xb, c0, c1, hb, h0, h1, hb0, h01, -, -⟩ := threeC_of hbig
    have hS : ∀ x ∈ S1, q + 1 ≤ x ∧ x < W' ∧ x + v ∉ G ∧ x + v < W + y := fun x hx => by
      simp only [hS1, mem_filter, mem_Ico] at hx
      refine ⟨hx.1.1, hx.1.2, fun hG => ?_, by omega⟩
      by_cases hin : x + v ∈ G'
      · exact hx.2 hin
      · obtain ⟨hs', hyz, -⟩ := hGG' _ hG hin
        have := hshW hs'; omega
    obtain ⟨b1, b2, b3, b4⟩ := hS xb hb
    obtain ⟨d1, d2, d3, d4⟩ := hS c0 h0
    obtain ⟨e1, e2, e3, e4⟩ := hS c1 h1
    set S : Finset ℕ := {xb + v, c0 + v, c1 + v} with hSdef
    let Λ : ℕ → Finset ℕ := fun c => (Ico R (H + 1)).filter
      (fun r => r ≠ y ∧ c + r ∉ G ∧ c + r ∉ S ∧ c + r < W + y)
    have hcnt : ∀ c, c0 ≤ c → c < W' → 2 ≤ #(Λ c) := by
      intro c hc hcW
      have fc := filt_countM R (H + 1) y c (W + y) G S
      have hyc : #((Ico R (H + 1)).filter (· = y)) ≤ 1 :=
        (card_le_card (show (Ico R (H + 1)).filter (· = y) ⊆ {y} from fun r hr => by
          simp only [mem_filter] at hr; simp [hr.2])).trans (by simp)
      have hSf : #(S.filter (c + R ≤ ·)) ≤ 1 := by
        have : S.filter (c + R ≤ ·) ⊆ {c1 + v} := fun z hz => by
          simp only [hSdef, mem_filter, mem_insert, mem_singleton] at hz
          rcases hz with ⟨rfl | rfl | rfl, hle⟩ <;> first | omega | simp
        exact (card_le_card this).trans (by simp)
      set gx := G.filter (fun z => R ≤ z ∧ z < c + R) with hgx
      have hGf : #(G.filter (c + R ≤ ·)) + #(G.filter (· < R)) + #gx ≤ K := by
        have d1 : Disjoint (G.filter (c + R ≤ ·)) (G.filter (· < R)) :=
          disjoint_left.2 fun z h1 h2 => by simp only [mem_filter] at h1 h2; omega
        have d2 : Disjoint (G.filter (c + R ≤ ·) ∪ G.filter (· < R)) gx :=
          disjoint_left.2 fun z h1 h2 => by simp only [hgx, mem_union, mem_filter] at h1 h2; omega
        have := card_union_of_disjoint d1
        have := card_union_of_disjoint d2
        have := card_le_card (union_subset (union_subset (filter_subset (c + R ≤ ·) G)
          (filter_subset (· < R) G)) (show gx ⊆ G from filter_subset _ G))
        omega
      have hcr : H + 1 - (W + y - c) ≤ #gx := credit0 (by omega) hRy
        (by
          by_cases hs' : sh
          · right
            have h1 : K' + (H - y) = K := by simp only [hK', if_pos hs']; omega
            omega
          · left; simp only [hsh, not_lt] at hs'; exact hs')
        (fun z h1 h2 => hyG z h1 h2.le)
      show 2 ≤ #((Ico R (H + 1)).filter (fun r => r ≠ y ∧ c + r ∉ G ∧ c + r ∉ S ∧ c + r < W + y))
      omega
    obtain ⟨m0, m1, hm0, hm1, hmm, hms⟩ := two c0 c1 Λ (hcnt c0 le_rfl d2) (hcnt c1 h01.le e2)
    simp only [Λ, mem_filter, mem_Ico] at hm0 hm1
    have nS : ∀ z, z ∉ S → z ≠ xb + v ∧ z ≠ c0 + v ∧ z ≠ c1 + v := fun z hz => by
      simp only [hSdef, mem_insert, mem_singleton, not_or] at hz; exact hz
    have f0 := nS _ hm0.2.2.2.1
    have f1 := nS _ hm1.2.2.2.1
    exact layC (M := q + (3 + K) + y) hpp hlc hlci (by omega) (by omega) (by omega)
      ⟨by omega, by omega, hmm⟩ ⟨b1, by omega, d1, by omega, e1, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨ys_G 0, b3, d3, e3, by rw [Nat.add_comm]; exact hm0.2.2.1, by rw [Nat.add_comm]; exact hm1.2.2.1⟩
      ⟨by omega, by omega, hms, by omega, by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, hm0.2.1, hm1.2.1⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  -- the exceptional placements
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
  have hHlo : H ∉ lowF := fun h => by have := card_pos.2 ⟨H, h⟩; omega
  have hHhi : H ∉ highF := fun h => by have := card_pos.2 ⟨H, h⟩; omega
  have hHW : H < W' := by
    simp only [hlowF, hhighF, mem_filter, not_and, not_lt, not_le] at hHlo hHhi
    have := hHhi hHG'; omega
  have hq2 : 2 ≤ q := by rw [hH] at hHW; omega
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
  have haP : a ≤ q + 3 := by
    by_contra hlt
    have hsub : G ⊆ Ico (q + 4) W := fun z hz => by
      have := hamin z hz; have := hGrng z hz
      simp only [mem_Ico]; omega
    have := card_le_card hsub
    rw [Nat.card_Ico] at this; omega
  have haq := (hGrng a haG).1
  have hya : a ≤ y := hamin y (hyG y le_rfl hyH)
  have haH : a ≤ H := hamin H hHG
  have hlow : ∀ z, z < a → z ∉ G := fun z hz h => by have := hamin z h; omega
  have hhigh : ∀ z, W ≤ z → z ∉ G := fun z hz h => by have := (hGrng z h).2; omega
  have hy5 : H + 1 ≤ y + K := by have := hGy 0 (Nat.zero_le _); omega
  by_cases hgen : a = q + 1 ∨ (a = q + 2 ∧ 2 ≤ K)
  · -- generic: parent at `a - q`, the three largest first positions, bare the smallest
    set v' := a - q with hv'
    set S2 : Finset ℕ := (Ico (q + 1) W).filter (fun x => x + v' ∉ G) with hS2
    have hcnt2 : 3 ≤ #S2 := by
      have hcl2 : W - (q + 1) ≤ #S2 + #(G.filter (a < ·)) := Stage.card_list (q + 1) W v' G
        (G.filter (a < ·)) (fun x h1 h2 h3 => mem_filter.2 ⟨h3, by omega⟩)
      have : #(G.filter (a < ·)) + 1 ≤ #G := by
        have hd : Disjoint (G.filter (a < ·)) {a} := disjoint_singleton_right.2 fun h => by
          simp at h
        have := card_union_of_disjoint hd
        have := card_le_card (union_subset (filter_subset (a < ·) G) (singleton_subset_iff.2 haG))
        simp only [card_singleton] at *; omega
      omega
    obtain ⟨xb, c0, c1, hb, h0, h1, hb0, h01, hmax2, hmax1⟩ := threeC_of hcnt2
    have hS : ∀ x ∈ S2, q + 1 ≤ x ∧ x < W ∧ x + v' ∉ G := fun x hx => by
      simp only [hS2, mem_filter, mem_Ico] at hx; exact ⟨hx.1.1, hx.1.2, hx.2⟩
    obtain ⟨b1, b2, b3⟩ := hS xb hb
    obtain ⟨d1, d2, d3⟩ := hS c0 h0
    obtain ⟨e1, e2, e3⟩ := hS c1 h1
    have hac0 : a < c0 := by
      rcases hgen with h | ⟨h, hK2⟩
      · omega
      · have hW2 : W - 2 ∈ S2 := mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, hhigh _ (by omega)⟩
        have hW1 : W - 1 ∈ S2 := mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, hhigh _ (by omega)⟩
        have := hmax2 _ hW1
        have := hmax1 _ hW2 (by omega)
        omega
    set S : Finset ℕ := {xb + v', c0 + v', c1 + v'} with hSdef
    let Λ : ℕ → Finset ℕ := fun c => (Ico 0 (H + 1)).filter
      (fun r => r ≠ y ∧ c + r ∉ G ∧ c + r ∉ S ∧ c + r < W + y)
    have hcnt : ∀ c, a < c → c < W → 2 ≤ #(Λ c) := by
      intro c hc hcW
      have fc := filt_countM 0 (H + 1) y c (W + y) G S
      have hyc : #((Ico 0 (H + 1)).filter (· = y)) ≤ 1 :=
        (card_le_card (show (Ico 0 (H + 1)).filter (· = y) ⊆ {y} from fun r hr => by
          simp only [mem_filter] at hr; simp [hr.2])).trans (by simp)
      have hSP : #(S.filter (c + 0 ≤ ·)) ≤ 3 :=
        (card_le_card (filter_subset _ _)).trans (card_le_three)
      have hsplit := card_filter_add_card_filter_not (s := G) (c + 0 ≤ ·)
      have hlo : H + 1 - (W + y - c) + 1 ≤ #(G.filter (fun z => ¬ c + 0 ≤ z)) := by
        by_cases hay : a < y
        · have hsub : insert a (Ico y (min (H + 1) c)) ⊆ G.filter (fun z => ¬ c + 0 ≤ z) := by
            intro z hz
            rcases mem_insert.1 hz with rfl | hz
            · exact mem_filter.2 ⟨haG, by omega⟩
            · simp only [mem_Ico, lt_min_iff] at hz
              exact mem_filter.2 ⟨hyG z hz.1 (by omega), by omega⟩
          have := card_le_card hsub
          rw [card_insert_of_notMem (by simp only [mem_Ico]; omega), Nat.card_Ico] at this
          omega
        · have hsub : Ico y (min (H + 1) c) ⊆ G.filter (fun z => ¬ c + 0 ≤ z) := fun z hz => by
            simp only [mem_Ico, lt_min_iff] at hz
            exact mem_filter.2 ⟨hyG z hz.1 (by omega), by omega⟩
          have := card_le_card hsub
          rw [Nat.card_Ico] at this
          omega
      show 2 ≤ #((Ico 0 (H + 1)).filter (fun r => r ≠ y ∧ c + r ∉ G ∧ c + r ∉ S ∧ c + r < W + y))
      omega
    obtain ⟨m0, m1, hm0, hm1, hmm, hms⟩ := two c0 c1 Λ (hcnt c0 hac0 d2) (hcnt c1 (by omega) e2)
    simp only [Λ, mem_filter, mem_Ico] at hm0 hm1
    have nS : ∀ z, z ∉ S → z ≠ xb + v' ∧ z ≠ c0 + v' ∧ z ≠ c1 + v' := fun z hz => by
      simp only [hSdef, mem_insert, mem_singleton, not_or] at hz; exact hz
    have f0 := nS _ hm0.2.2.2.1
    have f1 := nS _ hm1.2.2.2.1
    exact layC (M := q + (3 + K) + y) hpp hlc hlci (by omega) (by omega) (by omega)
      ⟨by omega, by omega, hmm⟩ ⟨b1, by omega, d1, by omega, e1, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨hlow _ (by omega), b3, d3, e3, by rw [Nat.add_comm]; exact hm0.2.2.1,
        by rw [Nat.add_comm]; exact hm1.2.2.1⟩
      ⟨by omega, by omega, hms, by omega, by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, hm0.2.1, hm1.2.1⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  -- the explicit placements of l.283–305
  have hG1 : K = 1 → ∀ z, z ≠ a → z ∉ G := fun hK1 z hz h => by
    obtain ⟨b, hb⟩ := card_eq_one.1 (hGK.trans hK1)
    rw [hb, mem_singleton] at h haG; exact hz (h.trans haG.symm)
  by_cases h3 : a = q + 3
  · rcases Nat.lt_or_ge K 3 with hK3 | hK3
    · have hK12 : K = 1 ∨ K = 2 := by
        rcases Nat.lt_or_ge K 1 with h | h
        · exfalso; have := hGrng a haG; omega
        · omega
      rcases hK12 with hK1 | hK2
      · -- q = 2, W = 6, y = 5
        have hy : y = a := by by_contra hne; exact hG1 hK1 y hne (hyG y le_rfl hyH)
        have hHa : H = a := by by_contra hne; exact hG1 hK1 H hne hHG
        exact layC (M := q + (3 + K) + y) (v := 3) (xb := 3) (c0 := 4) (c1 := 5) (m0 := 0) (m1 := 4)
          hpp hlc hlci (by omega) (by omega) (by omega) ⟨by omega, by omega, by omega⟩
          ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
          ⟨hlow _ (by omega), hhigh _ (by omega), hhigh _ (by omega), hhigh _ (by omega),
            hlow _ (by omega), hhigh _ (by omega)⟩
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact layC (M := q + (3 + K) + y) (v := 3) (xb := q + 3) (c0 := q + 2) (c1 := q + 4) (m0 := 0)
          (m1 := 4) hpp hlc hlci (by omega) (by omega) (by omega) ⟨by omega, by omega, by omega⟩
          ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
          ⟨hlow _ (by omega), hhigh _ (by omega), hhigh _ (by omega), hhigh _ (by omega),
            hlow _ (by omega), hhigh _ (by omega)⟩
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hy6 : y = 6
      · exact layC (M := q + (3 + K) + y) (v := 3) (xb := W - 3) (c0 := W - 2) (c1 := W - 1)
          (m0 := 7) (m1 := 4) hpp hlc hlci (by omega) (by omega) (by omega)
          ⟨by omega, by omega, by omega⟩
          ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
          ⟨hlow _ (by omega), hhigh _ (by omega), hhigh _ (by omega), hhigh _ (by omega),
            hhigh _ (by omega), hhigh _ (by omega)⟩
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact layC (M := q + (3 + K) + y) (v := 3) (xb := W - 3) (c0 := W - 2) (c1 := W - 1)
          (m0 := 6) (m1 := 4) hpp hlc hlci (by omega) (by omega) (by omega)
          ⟨by omega, by omega, by omega⟩
          ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
          ⟨hlow _ (by omega), hhigh _ (by omega), hhigh _ (by omega), hhigh _ (by omega),
            hhigh _ (by omega), hhigh _ (by omega)⟩
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · -- `a = q + 2`, `K = 1`: `q = 3`, `W = 7`, `y = 5`
    have ha2 : a = q + 2 := by omega
    have hK1 : K = 1 := by omega
    have hy : y = a := by by_contra hne; exact hG1 hK1 y hne (hyG y le_rfl hyH)
    have hHa : H = a := by by_contra hne; exact hG1 hK1 H hne hHG
    exact layC (M := q + (3 + K) + y) (v := 3) (xb := 4) (c0 := 5) (c1 := 6) (m0 := 1) (m1 := 4)
      hpp hlc hlci (by omega) (by omega) (by omega) ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨hlow _ (by omega), hhigh _ (by omega), hhigh _ (by omega), hhigh _ (by omega),
        hG1 hK1 _ (by omega), hhigh _ (by omega)⟩
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩


section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- **[F] Lemma `mixed`** at the tree, widths `(3, t + 4)`. -/
theorem mixC_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (0, 1, 2, 0, 1, 0)) :
    Sav T col u .ord 3 ((tupOf T u).t + 4) ∧
      sc T u (3 + 1) ((tupOf T u).t + 4 + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * 1 := by
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h0, s1, P2, e0, l1, ρ0⟩ := hτ
  have eD : #(fLv T u) = (tupOf T u).P + (tupOf T u).e := card_fLv T u
  have eT : #(bareG T u) = (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ := card_bareG T u
  have eh : #(hch T u) = (tupOf T u).h := rfl
  have eP : #(cents T u) = (tupOf T u).P := rfl
  have es : s2 T u = (tupOf T u).s := rfl
  have el : #(mixd T u) = (tupOf T u).l := rfl
  have et : tLv T u = (tupOf T u).t := rfl
  have hb : #(bareG T u) = 1 := by omega
  have hh : #(hch T u) = 0 := by omega
  have hc : #(cents T u) = 2 := by omega
  have hf : #(fLv T u) = 2 := by omega
  have hs : s2 T u = 1 := by omega
  have he := enum_max T u
  rw [hb, hh, hc, hf, hs] at he
  have hpp : ∀ r < 3, (fun r => if r < 1 then mpb T u r else mpc T u (r - 1)) r = 0 := by
    intro r hr
    by_cases h1 : r < 1
    · simp only [if_pos h1]
      have := mpb_rng T u (show r < #(bareG T u) by omega); omega
    · simp only [if_neg h1]
      have := mpc_lt T u (show r - 1 < #(cents T u) by omega); omega
  have hlc : ∀ i < 2, mlc T u i < 2 := fun i hi => by
    have := mlc_lt T u (show i < #(fLv T u) by omega); omega
  have hlci : mlc T u 0 ≠ mlc T u 1 := by
    intro e
    obtain ⟨i0, hi0, e0⟩ := mlc_surj T u (show 0 < #(cents T u) by omega)
    obtain ⟨i1, hi1, e1⟩ := mlc_surj T u (show 1 < #(cents T u) by omega)
    have h0' : i0 = 0 ∨ i0 = 1 := by have := hi0; rw [hf] at this; omega
    have h1' : i1 = 0 ∨ i1 = 1 := by have := hi1; rw [hf] at this; omega
    rcases h0' with rfl | rfl <;> rcases h1' with rfl | rfl <;> omega
  have hC := coreC (pp := fun r => if r < 1 then mpb T u r else mpc T u (r - 1)) hpp hlc hlci
  refine ⟨by rw [← et]; exact ord_of_core T col hcol u hC (by omega) he, ?_⟩
  have hn := tup_n0' T u
  have hz : (tupOf T u).eta = 1 := by unfold Tup.eta Tup.T; rw [if_pos (by omega)]
  unfold sc Scr.formula
  simp only
  rw [hn, hz]
  unfold Tup.n0 Tup.M Tup.E
  have zs : ((s2 T u : ℕ) : ℤ) = (tupOf T u).s := rfl
  rw [zs, if_pos (by omega)]
  simp only [h0, s1, P2, e0, l1, ρ0]
  push_cast
  ring

/-- **`hC` of `ratesG_glue`**. -/
theorem hC_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (0, 1, 2, 0, 1, 0)) : OSav T col u 1 :=
  ⟨_, _, (mixC_sav T col hcol u hτ).1, (mixC_sav T col hcol u hτ).2⟩

end Tree

end SevenFifths
