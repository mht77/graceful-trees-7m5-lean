import SFDsD1

/-!
# [R] Theorem 1: counting tools (`source-18b/shiftswork/proof.tex` l.149–240)

`lossD` (the leaf list loses at most the guards and sums from `x + R` on and the cutoff),
`grd_cover` (the consecutive search), `creditsD` (maximality in the second part, l.191–207),
`avgD` (the averaged cutoff of the second part, l.178–189).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace DsD

theorem lossD {X R H e y W K : ℕ} {G S : Finset ℕ} (hK : #G ≤ K)
    (he : (e = 0 ∧ y = H) ∨ (e = 1 ∧ R ≤ y ∧ y < H)) :
    H + #(G.filter (· < X + R)) ≤
      #((Ico R (H + e)).filter (fun Y => Y ≠ y ∧ X + Y ∉ G ∧ X + Y ∉ S ∧ X + Y < W + y)) +
        K + R + #(S.filter (X + R ≤ ·)) + (X + H + e - (W + y)) := by
  classical
  set I := Ico R (H + e) with hI
  set Λ := I.filter (fun Y => Y ≠ y ∧ X + Y ∉ G ∧ X + Y ∉ S ∧ X + Y < W + y)
  set By := I.filter (· = y)
  set Bg := I.filter (fun Y => X + Y ∈ G)
  set Bs := I.filter (fun Y => X + Y ∈ S)
  set Bc := I.filter (fun Y => W + y ≤ X + Y)
  have hcov : I ⊆ Λ ∪ By ∪ Bg ∪ Bs ∪ Bc := fun Y hY => by
    simp only [Λ, By, Bg, Bs, Bc, mem_union, mem_filter]
    by_cases a1 : Y = y
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hY, a1⟩)))
    by_cases a2 : X + Y ∈ G
    · exact Or.inl (Or.inl (Or.inr ⟨hY, a2⟩))
    by_cases a3 : X + Y ∈ S
    · exact Or.inl (Or.inr ⟨hY, a3⟩)
    by_cases a4 : W + y ≤ X + Y
    · exact Or.inr ⟨hY, a4⟩
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hY, a1, a2, a3, by omega⟩)))
  have c0 := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _)) _))
  have cI : #I = H + e - R := Nat.card_Ico _ _
  have cBy : #By ≤ e := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, -⟩
    · have : By = ∅ := filter_eq_empty_iff.2 fun Y hY => by
        simp only [hI, mem_Ico] at hY; omega
      rw [this, h1]; simp
    · rw [h1]
      exact (card_le_card (show By ⊆ {y} from fun Y hY => by
        simp only [By, mem_filter] at hY; simp [hY.2])).trans (by simp)
  have cBg : #Bg ≤ #(G.filter (X + R ≤ ·)) :=
    card_le_card_of_injOn (X + ·) (fun Y hY => by
      simp only [Bg, hI, coe_filter, Set.mem_ofPred_eq, mem_Ico] at hY ⊢
      exact ⟨hY.2, by omega⟩) (fun a _ b _ h => by simpa using h)
  have cBs : #Bs ≤ #(S.filter (X + R ≤ ·)) :=
    card_le_card_of_injOn (X + ·) (fun Y hY => by
      simp only [Bs, hI, coe_filter, Set.mem_ofPred_eq, mem_Ico] at hY ⊢
      exact ⟨hY.2, by omega⟩) (fun a _ b _ h => by simpa using h)
  have cBc : #Bc ≤ X + H + e - (W + y) := by
    have : Bc ⊆ Ico (W + y - X) (H + e) := fun Y hY => by
      simp only [Bc, hI, mem_filter, mem_Ico] at hY ⊢; omega
    have := card_le_card this; rw [Nat.card_Ico] at this; omega
  have cG := card_filter_add_card_filter_not (s := G) (· < X + R)
  have cG' : G.filter (fun v => ¬ v < X + R) = G.filter (X + R ≤ ·) :=
    filter_congr fun v _ => by omega
  rw [cG'] at cG
  rcases he with ⟨h1, -⟩ | ⟨h1, h2, h3⟩ <;> omega

/-- The consecutive search covers every permitted integer between its values. -/
theorem grd_cover (Z : Finset ℕ) (U : ℕ) {v : ℕ} (hv : v ∉ Z) :
    ∀ j, U ≤ v → v ≤ Stage.grd Z U (fun _ => 0) j → ∃ k ≤ j, Stage.grd Z U (fun _ => 0) k = v := by
  intro j
  induction j with
  | zero =>
    intro h0 h
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact absurd (by simpa using Stage.nxt_min Z (c := 0) h0 h) hv
    · exact ⟨0, le_rfl, h.symm⟩
  | succ j ih =>
    intro h0 h
    rcases Nat.lt_or_eq_of_le h with h | h
    · rcases le_or_gt v (Stage.grd Z U (fun _ => 0) j) with h1 | h1
      · obtain ⟨k, hk, e⟩ := ih h0 h1; exact ⟨k, by omega, e⟩
      · have h2 : Stage.grd Z U (fun _ => 0) j + 1 ≤ v := by omega
        exact absurd (by simpa using Stage.nxt_min Z (c := 0) h2 h) hv
    · exact ⟨j + 1, le_rfl, h.symm⟩

theorem sum_lo (a : ℕ) : ∀ B : Finset ℕ, (∀ v ∈ B, a ≤ v) → #B * (2 * a + #B) ≤ 2 * ∑ v ∈ B, v + #B := by
  intro B
  induction B using Finset.induction_on_max with
  | empty => simp
  | insert x B hlt ih =>
    intro hB
    have hx : x ∉ B := fun h => lt_irrefl _ (hlt x h)
    rw [card_insert_of_notMem hx, sum_insert hx]
    have h1 := ih fun v hv => hB v (mem_insert_of_mem hv)
    have h2 : #B ≤ x - a := by
      have : B ⊆ Ico a x := fun v hv => mem_Ico.2 ⟨hB v (mem_insert_of_mem hv), hlt v hv⟩
      simpa using card_le_card this
    have h3 := hB x (mem_insert_self x B)
    have key : (#B + 1) * (2 * a + (#B + 1)) = #B * (2 * a + #B) + 2 * a + 2 * #B + 1 := by ring
    rw [key]
    have h4 : #B + a ≤ x := by omega
    linarith

theorem sum_hi (b : ℕ) : ∀ B : Finset ℕ, (∀ v ∈ B, v ≤ b) →
    2 * ∑ v ∈ B, v + #B * #B ≤ #B * (2 * b + 1) := by
  intro B
  induction B using Finset.induction_on_min with
  | empty => simp
  | insert x B hlt ih =>
    intro hB
    have hx : x ∉ B := fun h => lt_irrefl _ (hlt x h)
    rw [card_insert_of_notMem hx, sum_insert hx]
    have h1 := ih fun v hv => hB v (mem_insert_of_mem hv)
    have h2 : #B ≤ b - x := by
      have : B ⊆ Ioc x b := fun v hv => mem_Ioc.2 ⟨hlt v hv, hB v (mem_insert_of_mem hv)⟩
      simpa using card_le_card this
    have h3 := hB x (mem_insert_self x B)
    have key : (#B + 1) * (2 * b + 1) = #B * (2 * b + 1) + 2 * b + 1 := by ring
    have key2 : (#B + 1) * (#B + 1) = #B * #B + 2 * #B + 1 := by ring
    rw [key, key2]
    have h4 : #B + x ≤ b := by omega
    linarith

/-- **The averaged cutoff** (l.178–189): the first `k+1` positions of the second part, all at most
`X`, with distinct sums at least `S0` and parent positions at most `R-1-g-off`. -/
theorem avgD {k S0 X R g m : ℕ} {A : Finset ℕ} {x w off : ℕ → ℕ} (hA : #A = k + 1)
    (hxi : ∀ a ∈ A, ∀ b ∈ A, x a = x b → a = b) (hsi : ∀ a ∈ A, ∀ b ∈ A, x a + w a = x b + w b → a = b)
    (hx : ∀ a ∈ A, x a ≤ X) (hs : ∀ a ∈ A, S0 ≤ x a + w a) (hw : ∀ a ∈ A, w a + g + off a + 1 ≤ R)
    (hm : (k + 1) * m ≤ ∑ a ∈ A, off a + k) : S0 + g + k + m + 1 ≤ X + R := by
  have e1 : ∑ a ∈ A, x a = ∑ v ∈ A.image x, v := (sum_image (f := fun v => v) hxi).symm
  have e2 : ∑ a ∈ A, (x a + w a) = ∑ v ∈ A.image (fun a => x a + w a), v := (sum_image (f := fun v => v) hsi).symm
  have c1 : #(A.image x) = k + 1 := by rw [card_image_of_injOn (fun a ha b hb h => hxi a ha b hb h), hA]
  have c2 : #(A.image (fun a => x a + w a)) = k + 1 := by
    rw [card_image_of_injOn (fun a ha b hb h => hsi a ha b hb h), hA]
  have h1 := sum_hi X (A.image x) (fun v hv => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hv; exact hx a ha)
  have h2 := sum_lo S0 (A.image (fun a => x a + w a)) (fun v hv => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hv; exact hs a ha)
  rw [c1, ← e1] at h1
  rw [c2, ← e2] at h2
  have h3 : ∑ a ∈ A, (w a + g + off a + 1) ≤ ∑ _a ∈ A, R := sum_le_sum hw
  simp only [sum_add_distrib, sum_const, hA, smul_eq_mul] at h3 h2
  by_contra hne
  push Not at hne
  have h4 : (k + 1) * (X + R + 1) ≤ (k + 1) * (S0 + g + k + m + 1) := Nat.mul_le_mul_left _ hne
  nlinarith

/-- **Maximality in the second part** (l.191–207): at the centre `c`, at least `⌈g/2⌉` (or all
later centres) of the guards in `[R, x + R)` and the later centre sums below `x + R`. -/
theorem creditsD {n g R W U lo c : ℕ} {G : Finset ℕ} {y p : ℕ → ℕ} (hc : c < n)
    (hW : ∀ j < n, y j < W) (hp : ∀ j < n, p j + g + 1 ≤ R) (hlo : R ≤ lo)
    (hlo' : ∀ j < n, lo ≤ y j + p j) (hU : ∀ j < n, y j + p j < U)
    (hvac : ∀ e < n, y e ≤ y c → (∀ e' < n, y e' ≤ y c → p e' ≤ p e) → ∀ X, y c < X → X < W →
      (∀ j < n, y j ≠ X) → X + p e < U →
        X + p e ∈ G ∨ ∃ e' < n, y c < y e' ∧ y e' + p e' = X + p e) :
    min ((g + 1) / 2) #((range n).filter (fun j => y c < y j)) ≤
      #(G.filter (fun v => R ≤ v ∧ v < y c + R)) +
        #((range n).filter (fun j => y c < y j ∧ y j + p j < y c + R)) := by
  classical
  set X0 := y c with hX0
  set lat := (range n).filter (fun j => X0 < y j) with hlat
  set lat' := (range n).filter (fun j => X0 < y j ∧ y j + p j < X0 + R) with hlat'
  set Gf := G.filter (fun v => R ≤ v ∧ v < X0 + R) with hGf
  have all_low : (∀ j < n, X0 < y j → y j + p j < X0 + R) → #lat ≤ #lat' := fun h =>
    card_le_card fun j hj => by
      simp only [hlat, hlat', mem_filter, mem_range] at hj ⊢
      exact ⟨hj.1, hj.2, h j hj.1 hj.2⟩
  by_cases hA : W ≤ X0 + g
  · have := all_low fun j hj _ => by have := hW j hj; have := hp j hj; omega
    have := min_le_right ((g + 1) / 2) #lat
    omega
  push Not at hA
  obtain ⟨e, he, hemax⟩ := exists_max_image ((range n).filter (fun j => y j ≤ X0)) p
    ⟨c, mem_filter.2 ⟨mem_range.2 hc, le_rfl⟩⟩
  simp only [mem_filter, mem_range] at he hemax
  by_cases hB : ∃ X, X0 < X ∧ X ≤ X0 + g ∧ (∀ j < n, y j ≠ X) ∧ U ≤ X + p e
  · obtain ⟨X, h1, h2, -, h4⟩ := hB
    have := all_low fun j hj _ => by have := hU j hj; have := hp e he.1; omega
    have := min_le_right ((g + 1) / 2) #lat
    omega
  push Not at hB
  set I := Ioc X0 (X0 + g) with hI
  set occ := I.filter (fun X => ∃ j < n, y j = X)
  set vac := I.filter (fun X => ¬ ∃ j < n, y j = X)
  set vG := vac.filter (fun X => X + p e ∈ G)
  set vR := vac.filter (fun X => X + p e ∉ G)
  have cI : #I = g := by simp [hI]
  have e1 : #occ + #vac = #I := card_filter_add_card_filter_not (s := I) (fun X => ∃ j < n, y j = X)
  have e2 : #vG + #vR = #vac := card_filter_add_card_filter_not (s := vac) (fun X => X + p e ∈ G)
  have c1 : #occ ≤ #lat' := by
    have : occ ⊆ lat'.image y := fun X hX => by
      simp only [occ, hI, mem_filter, mem_Ioc] at hX
      obtain ⟨⟨h1, h2⟩, j, hj, rfl⟩ := hX
      have := hp j hj
      exact mem_image.2 ⟨j, by simp only [hlat', mem_filter, mem_range]; exact ⟨hj, h1, by omega⟩, rfl⟩
    exact (card_le_card this).trans card_image_le
  have c2 : #vG ≤ #Gf :=
    card_le_card_of_injOn (· + p e) (fun X hX => by
      have hX' : X ∈ vG := hX
      simp only [vG, vac, hI, mem_filter, mem_Ioc] at hX'
      obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := hX'
      have := hlo' e he.1; have := hp e he.1; have := he.2
      simp only [hGf, coe_filter, Set.mem_ofPred_eq]
      exact ⟨h4, by omega, by omega⟩) (fun a _ b _ h => by simpa using h)
  have c3 : #vR ≤ #lat' := by
    have : vR ⊆ lat'.image (fun j => y j + p j - p e) := fun X hX => by
      simp only [vR, vac, hI, mem_filter, mem_Ioc] at hX
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hX
      push Not at h3
      have hXU := hB X h1 h2 h3
      rcases hvac e he.1 he.2 (fun e' he' h => hemax e' ⟨he', h⟩) X h1 (by omega) h3 hXU with h | h
      · exact absurd h h4
      · obtain ⟨e', he', h5, h6⟩ := h
        have := hp e he.1
        exact mem_image.2 ⟨e', by simp only [hlat', mem_filter, mem_range]; exact ⟨he', h5, by omega⟩,
          by omega⟩
    exact (card_le_card this).trans card_image_le
  have := min_le_left ((g + 1) / 2) #lat
  omega

/-- The leaf-list count at a centre at `X`, in the two forms used: with the credits (guards in
`[R, X+R)` and later sums below `X + R`), and with the cutoff `U` of all centre sums. -/
theorem rowGen {X R H e y W K U l N : ℕ} {G : Finset ℕ} {sm : ℕ → ℕ} (lat : Finset ℕ)
    (hK : #G ≤ K) (he : (e = 0 ∧ y = H) ∨ (e = 1 ∧ R ≤ y ∧ y < H))
    (hlat : ∀ a < N, X + R ≤ sm a → a ∈ lat)
    (hSG : ∀ a < N, sm a ∉ G) (hSU : ∀ a < N, sm a < U) (hl : l ≤ #(G.filter (· < U))) :
    H + #(G.filter (· < R)) + #(G.filter (fun v => R ≤ v ∧ v < X + R)) +
        #(lat.filter (fun a => sm a < X + R)) ≤
      #((Ico R (H + e)).filter (fun Y => Y ≠ y ∧ X + Y ∉ G ∧ X + Y ∉ (range N).image sm ∧
        X + Y < W + y)) + K + R + #lat + (X + H + e - (W + y)) ∧
    H + l ≤ #((Ico R (H + e)).filter (fun Y => Y ≠ y ∧ X + Y ∉ G ∧ X + Y ∉ (range N).image sm ∧
        X + Y < W + y)) + K + R + (U - (X + R)) + (X + H + e - (W + y)) := by
  classical
  have h0 := lossD (X := X) (W := W) (S := (range N).image sm) hK he
  set S := (range N).image sm
  have hGs : #(G.filter (· < X + R)) = #(G.filter (· < R)) + #(G.filter (fun v => R ≤ v ∧ v < X + R)) := by
    rw [← card_union_of_disjoint (disjoint_left.2 fun v h1 h2 => by
      simp only [mem_filter] at h1 h2; omega)]
    congr 1; ext v; simp only [mem_filter, mem_union]
    constructor
    · intro h; by_cases hv : v < R
      · exact Or.inl ⟨h.1, hv⟩
      · exact Or.inr ⟨h.1, by omega, h.2⟩
    · rintro (h | h)
      · exact ⟨h.1, by omega⟩
      · exact ⟨h.1, h.2.2⟩
  have hSo : #(S.filter (X + R ≤ ·)) + #(lat.filter (fun a => sm a < X + R)) ≤ #lat := by
    have h1 : S.filter (X + R ≤ ·) ⊆ (lat.filter (fun a => ¬ sm a < X + R)).image sm := fun v hv => by
      simp only [S, mem_filter, mem_image, mem_range] at hv
      obtain ⟨⟨a, ha, rfl⟩, h2⟩ := hv
      exact mem_image.2 ⟨a, mem_filter.2 ⟨hlat a ha h2, by omega⟩, rfl⟩
    have h2 := (card_le_card h1).trans card_image_le
    have h3 := card_filter_add_card_filter_not (s := lat) (fun a => sm a < X + R)
    omega
  have hE1 : l + #(S.filter (X + R ≤ ·)) ≤ #(G.filter (· < X + R)) + (U - (X + R)) := by
    have h1 : G.filter (· < U) ⊆ G.filter (· < X + R) ∪ G.filter (fun v => X + R ≤ v ∧ v < U) :=
      fun v hv => by
        simp only [mem_filter, mem_union] at hv ⊢
        by_cases h : v < X + R
        · exact Or.inl ⟨hv.1, h⟩
        · exact Or.inr ⟨hv.1, by omega, hv.2⟩
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have hd : Disjoint (G.filter (fun v => X + R ≤ v ∧ v < U)) (S.filter (X + R ≤ ·)) :=
      disjoint_left.2 fun v h1 h2 => by
        simp only [S, mem_filter, mem_image, mem_range] at h1 h2
        obtain ⟨⟨a, ha, rfl⟩, -⟩ := h2
        exact hSG a ha h1.1
    have h3 := card_le_card (show G.filter (fun v => X + R ≤ v ∧ v < U) ∪ S.filter (X + R ≤ ·) ⊆
        Ico (X + R) U from union_subset (fun v hv => by
          simp only [mem_filter, mem_Ico] at hv ⊢; exact hv.2)
        (fun v hv => by
          simp only [S, mem_filter, mem_image, mem_range, mem_Ico] at hv ⊢
          obtain ⟨⟨a, ha, rfl⟩, h⟩ := hv
          exact ⟨h, hSU a ha⟩))
    rw [card_union_of_disjoint hd, Nat.card_Ico] at h3
    omega
  exact ⟨by omega, by omega⟩

/-- Assembly of a core layout from positions and leaf lists passing the last test. -/
theorem finishD {q : ℕ} {G : Finset ℕ} {K H y : ℕ} {cont : Bool} {X0 L N D R : ℕ}
    {pp lc yp x : ℕ → ℕ} {d : List ℤ}
    (hRy : R ≤ y) (hyH : y ≤ H)
    (hpp : ∀ r < N, pp r < L) (hlc : ∀ l < D, lc l < N)
    (ypR : ∀ p < L, yp p < R) (yp_inj : ∀ p < L, ∀ p' < L, yp p = yp p' → p = p')
    (yp_G : ∀ p < L, yp p ∉ G)
    (x_rng : ∀ r < N, q + 1 ≤ x r ∧ x r < q + (X0 + K))
    (x_inj : ∀ r < N, ∀ r' < N, x r = x r' → r = r')
    (sm_inj : ∀ r < N, ∀ r' < N, x r + yp (pp r) = x r' + yp (pp r') → r = r')
    (sm_G : ∀ r < N, x r + yp (pp r) ∉ G) (sm_ge : ∀ r < N, R ≤ x r + yp (pp r))
    (sm_lt : ∀ r < N, x r + yp (pp r) < q + (X0 + K) + y)
    (hd : Scr.ListOK d) (hdl : d.length = D)
    (hcnt : ∀ l < D, (D : ℤ) + d.getD l 0 ≤ #((Ico R (H + if cont then 1 else 0)).filter
      (fun Y => Y ≠ y ∧ x (lc l) + Y ∉ G ∧ x (lc l) + Y ∉ (range N).image (fun r => x r + yp (pp r)) ∧
        x (lc l) + Y < q + (X0 + K) + y))) :
    ∃ yp' xp lp, Lay q G (X0 + K) (H + if cont then 1 else 0) 0 L N D pp lc (fun _ => 0) yp' xp lp ∧
      LayNe 0 L D (fun _ => 0) yp' lp y ∧
      LayLt 0 L N D pp lc (fun _ => 0) yp' xp lp (q + (X0 + K) + y) := by
  classical
  set e : ℕ := if cont then 1 else 0 with he
  obtain ⟨lp, hlp, hlpi⟩ := Stage.list_pick hd hdl (fun l => (Ico R (H + e)).filter
    (fun Y => Y ≠ y ∧ x (lc l) + Y ∉ G ∧ x (lc l) + Y ∉ (range N).image (fun r => x r + yp (pp r)) ∧
      x (lc l) + Y < q + (X0 + K) + y)) (fun l => x (lc l)) hcnt
  have hΛm : ∀ l < D, R ≤ lp l ∧ lp l < H + e ∧ lp l ≠ y ∧ x (lc l) + lp l ∉ G ∧
      (∀ r' < N, x (lc l) + lp l ≠ x r' + yp (pp r')) ∧ x (lc l) + lp l < q + (X0 + K) + y :=
    fun l hl => by
      have := hlp l hl
      simp only [mem_filter, mem_Ico, mem_image, mem_range, not_exists, not_and] at this
      exact ⟨this.1.1, this.1.2, this.2.1, this.2.2.1, fun r' hr' h => this.2.2.2.1 r' hr' h.symm,
        this.2.2.2.2⟩
  have hRH : R ≤ H := hRy.trans hyH
  refine ⟨yp, x, lp, ?_, ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_,
    fun l hl => (hΛm l hl).2.2.1⟩, ⟨fun j hj => absurd hj (Nat.not_lt_zero _),
    fun i hi => ?_, fun r hr => sm_lt r hr, fun l hl => by
      have := (hΛm l hl).2.2.2.2.2; omega⟩⟩
  · refine ⟨hpp, hlc, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_,
      yp_inj, yp_G,
      fun i hi l hl => (ypR i hi).trans_le (hΛm l hl).1, fun i hi r hr => ?_,
      fun r hr => ?_, x_inj, sm_inj, sm_G,
      fun r hr l hl => ?_, fun l hl => (hΛm l hl).2.1, fun l hl l' hl' e' => ?_,
      fun l hl l' hl' e' => ?_, fun l hl => by rw [Nat.add_comm]; exact (hΛm l hl).2.2.2.1⟩
    · have := ypR i hi; omega
    · have := ypR i hi; have := sm_ge r hr; omega
    · have := x_rng r hr; omega
    · have := (hΛm l hl).2.2.2.2.1 r hr; omega
    · by_contra hne; exact (hlpi l hl l' hl' hne).1 e'
    · by_contra hne; exact (hlpi l hl l' hl' hne).2 (by omega)
  · have := ypR i hi; omega
  · have := ypR i hi; omega

/-- Arithmetic of a first-part row (l.155–177): cutoff, consecutive search, upper cutoff. -/
theorem rowFirstA {H K R L D P u z cG cS lat Λ l U X q N c r T M pp g b W y e : ℕ}
    (A1 : H + z + cG + cS ≤ Λ + K + R + lat + (X + H + e - (W + y)))
    (A2 : H + l ≤ Λ + K + R + (U - (X + R)) + (X + H + e - (W + y)))
    (hH : H = L + D + P - 1 - u + K) (hP : 1 ≤ P) (hu : u < P) (hR : R = L + z) (hzl : z ≤ l)
    (hU : U = q + N + L + c + l)
    (hlat : lat + r + 1 ≤ N) (hX : q + r + pp + 1 ≤ X) (hN : N = T + P) (hr : r < T + M)
    (hE2 : min pp (T + M - 1 - r) ≤ cG + cS)
    (he : (e = 0 ∧ y = H ∧ X < W) ∨ (e = 1 ∧ R ≤ y ∧ y < H))
    (hδ : 0 < X + H + e - (W + y) → H + 1 ≤ W + b + c ∧ lat + X + 1 ≤ W ∧ pp ≤ g ∧ b + c + g ≤ L ∧
      min H (X + R) - y ≤ cG) :
    (D : ℤ) + min ((P : ℤ) - 1) (max (min ((M : ℤ) - 1) ((r : ℤ) - T + pp)) ((r : ℤ) - T + pp - c))
      - u ≤ Λ := by
  have hv1 := min_le_left ((P : ℤ) - 1) (max (min ((M : ℤ) - 1) ((r : ℤ) - T + pp)) ((r : ℤ) - T + pp - c))
  have hv2 := min_le_right ((P : ℤ) - 1) (max (min ((M : ℤ) - 1) ((r : ℤ) - T + pp)) ((r : ℤ) - T + pp - c))
  generalize min ((P : ℤ) - 1) (max (min ((M : ℤ) - 1) ((r : ℤ) - T + pp)) ((r : ℤ) - T + pp - c)) = v
    at hv1 hv2 ⊢
  have hm1 := min_le_left ((M : ℤ) - 1) ((r : ℤ) - T + pp)
  have hm2 := min_le_right ((M : ℤ) - 1) ((r : ℤ) - T + pp)
  have hE2' := hE2
  rw [min_def] at hE2'
  by_cases hcut : 0 < X + H + e - (W + y)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hδ hcut
    rw [min_def] at h5
    have hv3 : v ≤ (r : ℤ) - T + pp := le_trans hv2 (max_le hm2 (by omega))
    split_ifs at h5 <;> omega
  · rcases le_max_iff.1 hv2 with h | h
    · have h' : v ≤ min ((M : ℤ) - 1) ((r : ℤ) - T + pp) := h
      rw [min_def] at h'
      split_ifs at hE2' h' <;> omega
    · omega

/-- Arithmetic of a second-part row (l.178–207): cutoff, averaged upper cutoff, maximality. -/
theorem rowSecA {H K R L D P u z cG cS lat Λ l U X q N c k T M g b W y e S0 m : ℕ}
    (A1 : H + z + cG + cS ≤ Λ + K + R + lat + (X + H + e - (W + y)))
    (A2 : H + l ≤ Λ + K + R + (U - (X + R)) + (X + H + e - (W + y)))
    (hH : H = L + D + P - 1 - u + K) (hP : 1 ≤ P) (hu : u < P) (hR : R = L + z) (hzl : z ≤ l)
    (hU : U = q + N + L + c + l)
    (hlat : lat + k + 1 + M ≤ P) (hN : N = T + P)
    (hS0 : q + R + T + M ≤ S0) (hav : S0 + g + k + m + 1 ≤ X + R)
    (hE3 : min ((g + 1) / 2) lat ≤ cG + cS)
    (he : (e = 0 ∧ y = H ∧ X < W) ∨ (e = 1 ∧ R ≤ y ∧ y < H))
    (hδ : 0 < X + H + e - (W + y) → H + 1 ≤ W + b + c ∧ lat + X + 1 ≤ W ∧ b + c + g ≤ L ∧
      min H (X + R) - y ≤ cG) :
    (D : ℤ) + min ((P : ℤ) - 1) ((M : ℤ) + k +
      max (((g + 1) / 2 : ℕ) : ℤ) (min ((L : ℤ) - b - c) ((g : ℤ) + m - c))) - u ≤ Λ := by
  have hv1 := min_le_left ((P : ℤ) - 1) ((M : ℤ) + k +
      max (((g + 1) / 2 : ℕ) : ℤ) (min ((L : ℤ) - b - c) ((g : ℤ) + m - c)))
  have hv2 := min_le_right ((P : ℤ) - 1) ((M : ℤ) + k +
      max (((g + 1) / 2 : ℕ) : ℤ) (min ((L : ℤ) - b - c) ((g : ℤ) + m - c)))
  generalize min ((P : ℤ) - 1) ((M : ℤ) + k +
      max (((g + 1) / 2 : ℕ) : ℤ) (min ((L : ℤ) - b - c) ((g : ℤ) + m - c))) = v at hv1 hv2 ⊢
  have hm1 := min_le_left ((L : ℤ) - b - c) ((g : ℤ) + m - c)
  have hm2 := min_le_right ((L : ℤ) - b - c) ((g : ℤ) + m - c)
  have hE3' := hE3
  rw [min_def] at hE3'
  by_cases hcut : 0 < X + H + e - (W + y)
  · obtain ⟨h1, h2, h4, h5⟩ := hδ hcut
    rw [min_def] at h5
    have hv3 : v ≤ (M : ℤ) + k + ((L : ℤ) - b - c) := by
      have : (((g + 1) / 2 : ℕ) : ℤ) ≤ (L : ℤ) - b - c := by omega
      have := max_le this hm1
      omega
    split_ifs at h5 <;> omega
  · rcases le_max_iff.1 (show v - M - k ≤ max (((g + 1) / 2 : ℕ) : ℤ)
      (min ((L : ℤ) - b - c) ((g : ℤ) + m - c)) by omega) with h | h
    · split_ifs at hE3' <;> omega
    · omega

end DsD

end SevenFifths
