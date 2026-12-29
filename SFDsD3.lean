import SFDsD2

/-!
# [R] Theorem 1 as a core (`source-18b/shiftswork/proof.tex` l.21–251, at `t = 0`)

Rows `r < N` in slot order: the first part `r < T + M` (bare grandchildren and the first `M`
centres, in nonincreasing parent position) takes consecutive permitted sums from `q + R`; the
second part (rows `T + M ≤ r < N`) uses `stageD`. Parent index `p` sits at `ys (L - 1 - p)`
(height-one parents `p < h`, height-two parent `i` at `h + i`); `g = h + a`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace DsD

/-- The leaf-list bound `v_j` of the centre in row `r`; `rk` ranks the second part. -/
def vD (P M T L b c g : ℕ) (pp m rk : ℕ → ℕ) (r : ℕ) : ℤ :=
  if r < T + M then
    min ((P : ℤ) - 1) (max (min ((M : ℤ) - 1) ((r : ℤ) - T + pp r)) ((r : ℤ) - T + pp r - c))
  else
    min ((P : ℤ) - 1) ((M : ℤ) + rk r +
      max (((g + 1) / 2 : ℕ) : ℤ) (min ((L : ℤ) - b - c) ((g : ℤ) + m (rk r) - c)))

/-- The leaf bound of a first-part row. -/
theorem rowFirstD {N F T M P L D u c q K H y W R z l U e g b r : ℕ} {G : Finset ℕ}
    {x sm f : ℕ → ℕ} {ppr : ℕ}
    (hr : r < F) (hFN : F ≤ N) (hF : F = T + M) (hN : N = T + P) (hP1 : 1 ≤ P) (huP : u < P)
    (hK : #G ≤ K) (he : (e = 0 ∧ y = H ∧ x r < W) ∨ (e = 1 ∧ R ≤ y ∧ y < H))
    (hSG : ∀ a < N, sm a ∉ G) (hSU : ∀ a < N, sm a < U) (hlG : l ≤ #(G.filter (· < U)))
    (hlate : ∀ a < N, x r < x a → r < a) (hlow : ∀ a < N, x a ≤ x r → sm a < x r + R)
    (hxinj : ∀ a < N, ∀ a' < N, x a = x a' → a = a') (hxW : ∀ a < N, r < a → x r < x a ∧ x a < W)
    (hXW : x r < W)
    (hH : H = L + D + P - 1 - u + K) (hRz : R = L + z) (hz : #(G.filter (· < R)) = z) (hzl : z ≤ l)
    (hU : U = q + N + L + c + l)
    (hX : q + r + ppr + 1 ≤ x r) (hsmr : sm r = f r) (hRf : R ≤ f r) (hfx : f r + ppr < x r + R)
    (hfF : f r + (F - 1 - r) ≤ f (F - 1))
    (hcov : ∀ v, f r < v → v ≤ f (F - 1) → v ∈ G ∨ ∃ k, r < k ∧ k < F ∧ sm k = v)
    (hcut : 0 < x r + H + e - (W + y) →
      H + 1 ≤ W + b + c ∧ min H (x r + R) - y ≤ #(G.filter fun v => R ≤ v ∧ v < x r + R))
    (hppg : ppr ≤ g) (hbc : b + c + g ≤ L) :
    (D : ℤ) + min ((P : ℤ) - 1) (max (min ((M : ℤ) - 1) ((r : ℤ) - T + ppr)) ((r : ℤ) - T + ppr - c))
      - u ≤ #((Ico R (H + e)).filter (fun Y => Y ≠ y ∧ x r + Y ∉ G ∧ x r + Y ∉ (range N).image sm ∧
        x r + Y < W + y)) := by
  classical
  set X := x r with hXdef
  set lat := Ioo r N with hlatdef
  have hlat : ∀ a < N, X + R ≤ sm a → a ∈ lat := fun a ha h => by
    have : X < x a := by by_contra h'; have := hlow a ha (by omega); omega
    exact mem_Ioo.2 ⟨hlate a ha this, ha⟩
  have he' : (e = 0 ∧ y = H) ∨ (e = 1 ∧ R ≤ y ∧ y < H) := by
    rcases he with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr h
  obtain ⟨A1, A2⟩ := rowGen (X := X) (W := W) lat hK he' hlat hSG hSU hlG
  set cG := #(G.filter fun v => R ≤ v ∧ v < X + R) with hcG
  set cS := #(lat.filter fun a => sm a < X + R) with hcS
  have hcl : #lat = N - 1 - r := by simp [hlatdef]; omega
  have hE2 : min ppr (T + M - 1 - r) ≤ cG + cS := by
    set m' := min ppr (T + M - 1 - r) with hm'
    have h1 : Ioc (f r) (f r + m') ⊆ G.filter (fun v => R ≤ v ∧ v < X + R) ∪
        (lat.filter fun a => sm a < X + R).image sm := fun v hv => by
      simp only [mem_Ioc] at hv
      have := min_le_left ppr (T + M - 1 - r); have := min_le_right ppr (T + M - 1 - r)
      rcases hcov v hv.1 (by omega) with h | ⟨k, hk1, hk2, hk3⟩
      · exact mem_union_left _ (mem_filter.2 ⟨h, by omega, by omega⟩)
      · refine mem_union_right _ (mem_image.2 ⟨k, mem_filter.2 ⟨mem_Ioo.2 ⟨hk1, by omega⟩, ?_⟩, hk3⟩)
        omega
    have := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    simpa using this
  rw [hz] at A1
  have hlW : 0 < X + H + e - (W + y) → #lat + X + 1 ≤ W := fun _ => by
    have := card_le_card_of_injOn x (s := lat) (t := Ioo X W) (fun a ha => by
      simp only [hlatdef, coe_Ioo, Set.mem_Ioo] at ha ⊢
      exact hxW a ha.2 ha.1) (fun a ha a' ha' h => hxinj a (by simp [hlatdef] at ha; omega) a'
        (by simp [hlatdef] at ha'; omega) h)
    simp only [Nat.card_Ioo] at this; have := hXW; omega
  exact rowFirstA A1 A2 hH hP1 huP hRz hzl hU (by omega) hX hN (by omega) hE2 he
    (fun h => ⟨(hcut h).1, hlW h, hppg, hbc, (hcut h).2⟩)

/-- The leaf bound of a second-part row. -/
theorem rowSecD {N F T M P L D u c q K H y W W' R z l U e g b S0 n2 i : ℕ} {G : Finset ℕ}
    {sm y2 p2 m pp : ℕ → ℕ}
    (hi : i < n2) (hNF : N = F + n2) (hF : F = T + M) (hN : N = T + P) (hP1 : 1 ≤ P) (huP : u < P)
    (hK : #G ≤ K) (he : (e = 0 ∧ y = H ∧ y2 i < W) ∨ (e = 1 ∧ R ≤ y ∧ y < H))
    (hSG : ∀ a < N, sm a ∉ G) (hSU : ∀ a < N, sm a < U) (hlG : l ≤ #(G.filter (· < U)))
    (hlow : ∀ a < N, y2 i + R ≤ sm a → ∃ j < n2, a = F + j ∧ y2 i < y2 j)
    (hsms : ∀ j < n2, sm (F + j) = y2 j + p2 j)
    (hy2 : ∀ j < n2, y2 j < W' ∧ S0 ≤ y2 j + p2 j ∧ y2 j + p2 j < U)
    (hy2i : ∀ j < n2, ∀ j' < n2, j ≠ j' → y2 j ≠ y2 j' ∧ y2 j + p2 j ≠ y2 j' + p2 j')
    (hvac : ∀ e < n2, y2 e ≤ y2 i → (∀ e' < n2, y2 e' ≤ y2 i → p2 e' ≤ p2 e) →
      ∀ X, y2 i < X → X < W' → (∀ j < n2, y2 j ≠ X) → X + p2 e < U →
        X + p2 e ∈ G ∨ ∃ e' < n2, y2 i < y2 e' ∧ y2 e' + p2 e' = X + p2 e)
    (hW'W : W' ≤ W)
    (hp : ∀ j < n2, p2 j + pp (F + j) + 1 ≤ R) (hg : ∀ j < n2, g ≤ pp (F + j))
    (hm : ∀ A ⊆ Ico F N, ∀ k, #A = k + 1 → (k + 1) * m k ≤ ∑ r ∈ A, (pp r - g) + k)
    (hS0 : q + R + T + M ≤ S0)
    (hH : H = L + D + P - 1 - u + K) (hRz : R = L + z) (hz : #(G.filter (· < R)) = z) (hzl : z ≤ l)
    (hU : U = q + N + L + c + l)
    (hcut : 0 < y2 i + H + e - (W + y) →
      H + 1 ≤ W + b + c ∧ min H (y2 i + R) - y ≤ #(G.filter fun v => R ≤ v ∧ v < y2 i + R))
    (hbc : b + c + g ≤ L) :
    (D : ℤ) + min ((P : ℤ) - 1) ((M : ℤ) + (#((range n2).filter fun j => y2 j < y2 i) : ℕ) +
      max (((g + 1) / 2 : ℕ) : ℤ) (min ((L : ℤ) - b - c)
        ((g : ℤ) + m #((range n2).filter fun j => y2 j < y2 i) - c))) - u ≤
      #((Ico R (H + e)).filter (fun Y => Y ≠ y ∧ y2 i + Y ∉ G ∧ y2 i + Y ∉ (range N).image sm ∧
        y2 i + Y < W + y)) := by
  classical
  set X := y2 i with hXdef
  set rk := #((range n2).filter fun j => y2 j < X) with hrk
  set latI := (range n2).filter (fun j => X < y2 j) with hlatI
  set latR := latI.image (F + ·) with hlatR
  have hcR : #latR = #latI := card_image_of_injective _ (add_right_injective F)
  have hlat : ∀ a < N, X + R ≤ sm a → a ∈ latR := fun a ha h => by
    obtain ⟨j, hj, rfl, h2⟩ := hlow a ha h
    exact mem_image.2 ⟨j, mem_filter.2 ⟨mem_range.2 hj, h2⟩, rfl⟩
  have he' : (e = 0 ∧ y = H) ∨ (e = 1 ∧ R ≤ y ∧ y < H) := by
    rcases he with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr h
  obtain ⟨A1, A2⟩ := rowGen (X := X) (W := W) latR hK he' hlat hSG hSU hlG
  rw [hz, hcR] at A1
  have hy2inj : ∀ j < n2, ∀ j' < n2, y2 j = y2 j' → j = j' := fun j hj j' hj' h => by
    by_contra hne; exact (hy2i j hj j' hj' hne).1 h
  have hRS0 : R ≤ S0 := by omega
  have hE3 := creditsD (c := i) (W := W') (U := U) (lo := S0) (G := G) (y := y2) (p := p2) (g := g)
    hi (fun j hj => (hy2 j hj).1) (fun j hj => by have := hp j hj; have := hg j hj; omega) hRS0
    (fun j hj => (hy2 j hj).2.1) (fun j hj => (hy2 j hj).2.2) hvac
  have hcS : #((range n2).filter (fun j => X < y2 j ∧ y2 j + p2 j < X + R)) ≤
      #(latR.filter fun a => sm a < X + R) :=
    card_le_card_of_injOn (F + ·) (fun j hj => by
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
      simp only [hlatR, hlatI, coe_filter, mem_image, mem_filter, mem_range, Set.mem_ofPred_eq]
      exact ⟨⟨j, ⟨hj.1, hj.2.1⟩, rfl⟩, by rw [hsms j hj.1]; exact hj.2.2⟩)
      (fun a _ b _ h => by simpa using h)
  have hcount : #latI + rk + 1 ≤ n2 := by
    have hd1 : Disjoint latI ((range n2).filter fun j => y2 j < X) := disjoint_left.2 fun j h1 h2 => by
      simp only [hlatI, mem_filter] at h1 h2; omega
    have hd2 : Disjoint (latI ∪ (range n2).filter fun j => y2 j < X) {i} := disjoint_left.2 fun j h1 h2 => by
      simp only [hlatI, mem_union, mem_filter, mem_singleton] at h1 h2; subst h2; omega
    have := card_le_card (show (latI ∪ (range n2).filter fun j => y2 j < X) ∪ {i} ⊆ range n2 from
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
        (singleton_subset_iff.2 (mem_range.2 hi)))
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton, card_range] at this
    exact this
  set A := (range n2).filter (fun j => y2 j ≤ X) with hA
  have hAc : #A = rk + 1 := by
    have : A = (range n2).filter (fun j => y2 j < X) ∪ {i} := by
      ext j; simp only [hA, mem_filter, mem_union, mem_singleton, mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_eq_of_le h2 with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr (hy2inj j h1 i hi h)
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨h1, h2.le⟩
        · exact ⟨hi, le_rfl⟩
    rw [this, card_union_of_disjoint (disjoint_left.2 fun j h1 h2 => by
      simp only [mem_filter, mem_singleton] at h1 h2; subst h2; omega), card_singleton]
  have hmA := hm (A.image (F + ·)) (fun r hr => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
      simp only [hA, mem_filter, mem_range] at hj; exact mem_Ico.2 ⟨by omega, by omega⟩) rk
    (by rw [card_image_of_injective _ (add_right_injective F), hAc])
  rw [sum_image (fun a _ b _ h => by simpa using h)] at hmA
  have hav := avgD (k := rk) (S0 := S0) (X := X) (R := R) (g := g) (m := m rk) (A := A) (x := y2)
    (w := p2) (off := fun j => pp (F + j) - g) hAc
    (fun a ha b hb h => hy2inj a (by simp [hA] at ha; omega) b (by simp [hA] at hb; omega) h)
    (fun a ha b hb h => by
      by_contra hne
      exact (hy2i a (by simp [hA] at ha; omega) b (by simp [hA] at hb; omega) hne).2 h)
    (fun a ha => (mem_filter.1 ha).2) (fun a ha => (hy2 a (by simp [hA] at ha; omega)).2.1)
    (fun a ha => by
      have h1 := mem_range.1 (mem_filter.1 ha).1
      have := hp a h1; have := hg a h1; omega) hmA
  have hlW : 0 < X + H + e - (W + y) → #latI + X + 1 ≤ W := fun _ => by
    have := card_le_card_of_injOn y2 (s := latI) (t := Ioo X W) (fun a ha => by
      simp only [hlatI, coe_filter, mem_range, Set.mem_ofPred_eq, coe_Ioo, Set.mem_Ioo] at ha ⊢
      have := (hy2 a ha.1).1; exact ⟨ha.2, by omega⟩) (fun a ha a' ha' h => hy2inj a
        (by simp [hlatI] at ha; omega) a' (by simp [hlatI] at ha'; omega) h)
    simp only [Nat.card_Ioo] at this; have := (hy2 i hi).1; omega
  have A1' : H + z + #(G.filter fun v => R ≤ v ∧ v < X + R) +
      #((range n2).filter (fun j => X < y2 j ∧ y2 j + p2 j < X + R)) ≤
      #((Ico R (H + e)).filter (fun Y => Y ≠ y ∧ X + Y ∉ G ∧ X + Y ∉ (range N).image sm ∧
        X + Y < W + y)) + K + R + #latI + (X + H + e - (W + y)) := by omega
  exact rowSecA A1' A2 hH hP1 huP hRz hzl hU (by omega) hN hS0 hav hE3 (by
      rcases he with h | h
      · exact Or.inl h
      · exact Or.inr h)
    (fun h => ⟨(hcut h).1, hlW h, hbc, (hcut h).2⟩)

end DsD

end SevenFifths
