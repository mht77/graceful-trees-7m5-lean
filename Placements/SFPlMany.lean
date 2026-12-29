import SFJoin

/-!
# Lemma `many` (`source-18b/zero/placements.tex` l.114–143)

An old piece with lengths `(a + 1, b + 1)` at one guard, `a ≥ 2`, `b ≥ 3`, together with
`r ≥ b + 5` four-edge arms at its root admits `(a + 3r - 2, b + 3r - 1)` at one guard. Arm `i`
is `av (4i), …, av (4i + 3)` from the root; its positions follow the source's formula.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Many

/-- Second position of the arm root `i`. -/
def w (r z i : ℕ) : ℕ := if z < r then (if i < r - z then r - i else r - 1 - i) else r - 1 - i

/-- The switch `ε_i`. -/
def ep (r z cc i : ℕ) : ℕ :=
  if z < r then (if i < r - z then 0 else 1) else (if z ≤ cc + r - 1 + i then 1 else 0)

/-- `1 - ε_i`. -/
def ec (r z cc i : ℕ) : ℕ :=
  if z < r then (if i < r - z then 1 else 0) else (if z ≤ cc + r - 1 + i then 0 else 1)

/-- The residue choice `g`. -/
def gg (cc b r z : ℕ) : ℕ := (cc + b + 2 * r + 1 + 2 * z) % 3

/-- Position of arm vertex `j` of arm `i`. -/
def apos (r z cc d i j : ℕ) : ℕ :=
  if j = 0 then w r z i else if j = 1 then cc + 2 * i + ep r z cc i else if j = 2 then d + i
  else cc + 2 * i + ec r z cc i

/-- Sum on the edge into arm vertex `j` of arm `i`. -/
def asum (r z cc d i j : ℕ) : ℕ :=
  if j = 0 then w r z i else apos r z cc d i j + apos r z cc d i (j - 1)

theorem ep_le (r z cc i : ℕ) : ep r z cc i ≤ 1 := by unfold ep; split_ifs <;> omega

theorem ep_ec (r z cc i : ℕ) : ep r z cc i + ec r z cc i = 1 := by unfold ep ec; split_ifs <;> omega

theorem w_le {r z i : ℕ} (hi : i < r) : w r z i ≤ r := by unfold w; split_ifs <;> omega

theorem w_ne {r z i : ℕ} (hi : i < r) : w r z i ≠ z := by unfold w; split_ifs <;> omega

theorem w_inj {r z i i' : ℕ} (hi : i < r) (hi' : i' < r) (h : w r z i = w r z i') : i = i' := by
  unfold w at h; split_ifs at h <;> omega

theorem s1_eq {r z cc i : ℕ} (hi : i < r) (hc : r ≤ cc) :
    (z < r → cc + 2 * i + ep r z cc i + w r z i = cc + r + i) ∧
    (r ≤ z → cc + 2 * i + ep r z cc i + w r z i = cc + r - 1 + i + ep r z cc i) := by
  unfold ep w; constructor <;> intro h <;> split_ifs <;> omega

theorem s1_rng {r z cc i : ℕ} (hi : i < r) (hc : r ≤ cc) :
    cc + r ≤ cc + 2 * i + ep r z cc i + w r z i + 1 ∧
      cc + 2 * i + ep r z cc i + w r z i < cc + 2 * r := by
  have := s1_eq (z := z) hi hc; have := ep_le r z cc i
  rcases Nat.lt_or_ge z r with h | h <;> omega

theorem s1_ne {r z cc i : ℕ} (hi : i < r) (hc : r ≤ cc) :
    cc + 2 * i + ep r z cc i + w r z i ≠ z := by
  have h1 := s1_eq (z := z) hi hc
  rcases Nat.lt_or_ge z r with h | h
  · omega
  · rw [h1.2 h]; unfold ep; split_ifs <;> omega

theorem s1_inj {r z cc i i' : ℕ} (hi : i < r) (hi' : i' < r) (hc : r ≤ cc)
    (h : cc + 2 * i + ep r z cc i + w r z i = cc + 2 * i' + ep r z cc i' + w r z i') : i = i' := by
  have h1 := s1_eq (z := z) hi hc
  have h2 := s1_eq (z := z) hi' hc
  rcases Nat.lt_or_ge z r with hz | hz
  · omega
  · rw [h1.2 hz, h2.2 hz] at h
    unfold ep at h; split_ifs at h <;> omega

theorem gg_ok (cc b r z i : ℕ) (hb : 3 ≤ b) :
    z ≠ cc + (b + 2 * r - 1 - gg cc b r z) + 3 * i ∧
      z ≠ cc + (b + 2 * r - 1 - gg cc b r z) + 3 * i + 1 := by
  unfold gg; omega

theorem asum_eq {r z cc d i j : ℕ} (hj : j < 4) :
    asum r z cc d i j = if j = 0 then w r z i else if j = 1 then cc + 2 * i + ep r z cc i + w r z i
      else if j = 2 then cc + d + 3 * i + ep r z cc i else cc + d + 3 * i + ec r z cc i := by
  have := ep_ec r z cc i
  unfold asum apos
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals simp <;> omega

/-- Arm sums are injective and avoid `z`. -/
theorem asum_inj {r z cc d i j i' j' : ℕ} (hi : i < r) (hi' : i' < r) (hj : j < 4) (hj' : j' < 4)
    (hc : r ≤ cc) (hd : 2 * r ≤ d) (h2 : 2 ≤ r) (h : asum r z cc d i j = asum r z cc d i' j') :
    i = i' ∧ j = j' := by
  rw [asum_eq hj, asum_eq hj'] at h
  have e1 := ep_le r z cc i; have e2 := ep_le r z cc i'
  have f1 := ep_ec r z cc i; have f2 := ep_ec r z cc i'
  have w1 := w_le (z := z) hi; have w2 := w_le (z := z) hi'
  have r1 := s1_rng (z := z) hi hc; have r2 := s1_rng (z := z) hi' hc
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals obtain rfl | rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 := by omega
  all_goals simp at h
  all_goals first
    | exact ⟨w_inj hi hi' h, rfl⟩
    | exact ⟨s1_inj hi hi' hc (by omega), rfl⟩
    | (rcases Nat.lt_trichotomy i i' with h' | rfl | h' <;> omega)

theorem asum_ne {r z cc b i j : ℕ} (hi : i < r) (hj : j < 4) (hc : r ≤ cc) (hb : 3 ≤ b) :
    asum r z cc (b + 2 * r - 1 - gg cc b r z) i j ≠ z := by
  rw [asum_eq hj]
  have e1 := ep_le r z cc i
  have f1 := ep_ec r z cc i
  have hg := gg_ok cc b r z i hb
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals simp
  · exact w_ne hi
  · exact s1_ne hi hc
  all_goals omega

theorem asum_lo {r z cc d i j : ℕ} (hi : i < r) (hj : j < 4) (hc : r ≤ cc) (hd : 2 * r ≤ d) :
    (j = 0 → asum r z cc d i j ≤ r) ∧ (j ≠ 0 → cc + r ≤ asum r z cc d i j + 1) := by
  rw [asum_eq hj]
  have e1 := ep_le r z cc i
  have f1 := ep_ec r z cc i
  have w1 := w_le (z := z) hi
  have r1 := s1_rng (z := z) hi hc
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals simp <;> omega

/-- Arm positions: injective on each side, in their ranges. -/
theorem apos_inj {r z cc d i j i' j' : ℕ} (hi : i < r) (hi' : i' < r) (hj : j < 4) (hj' : j' < 4)
    (hd : 2 * r ≤ d) (hp : j % 2 = j' % 2) (h : apos r z cc d i j = apos r z cc d i' j') :
    i = i' ∧ j = j' := by
  have e1 := ep_le r z cc i; have e2 := ep_le r z cc i'
  have f1 := ep_ec r z cc i; have f2 := ep_ec r z cc i'
  have w1 := w_le (z := z) hi; have w2 := w_le (z := z) hi'
  unfold apos at h
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals obtain rfl | rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 := by omega
  all_goals simp at h hp
  all_goals first
    | exact ⟨w_inj hi hi' h, rfl⟩
    | (rcases Nat.lt_trichotomy i i' with h' | rfl | h' <;> omega)

theorem apos_rng {r z cc d i j : ℕ} (hi : i < r) (hj : j < 4) (hd : 2 * r ≤ d) :
    (j % 2 = 1 → cc ≤ apos r z cc d i j ∧ apos r z cc d i j < cc + 2 * r) ∧
    (j = 0 → apos r z cc d i j ≤ r) ∧ (j = 2 → d ≤ apos r z cc d i j ∧ apos r z cc d i j < d + r) := by
  have e1 := ep_le r z cc i
  have f1 := ep_ec r z cc i
  have w1 := w_le (z := z) hi
  unfold apos
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals simp <;> omega

end Many

section Core

open Many

variable {V : Type*} [DecidableEq V] (par : V → V) (col : V → Bool)

/-- The arms: arm `i` is the path `ρ – av (4i) – av (4i+1) – av (4i+2) – av (4i+3)`. -/
structure ArmsOK (S : Finset V) (ρ : V) (r : ℕ) (av : ℕ → V) : Prop where
  inj : Set.InjOn av (range (4 * r) : Set ℕ)
  out : ∀ m < 4 * r, av m ∉ S
  par0 : ∀ i < r, par (av (4 * i)) = ρ
  parS : ∀ i < r, ∀ j, j < 3 → par (av (4 * i + j + 1)) = av (4 * i + j)
  col : ∀ i < r, ∀ j < 4, (col (av (4 * i + j)) = col ρ ↔ j % 2 = 1)

/-- **Lemma `many`, one placement**: from the old placement at `(a + 1, b + 1)` whose sums,
raised by `r + 1`, avoid `z`. -/
theorem many_fit {S : Finset V} {ρ : V} (hS : IsPiece par col S ρ) {r : ℕ} {av : ℕ → V}
    (hA : ArmsOK par col S ρ r av) {q a b z : ℕ} (ha : 2 ≤ a) (hb : 3 ≤ b) (hr : b + 5 ≤ r)
    {Z0 : Finset ℕ} {p0 : V → ℕ} (hp : FitQ par col S ρ q Z0 (a + 1) (b + 1) p0)
    (hz : ∀ v ∈ S, v ≠ ρ → p0 v + p0 (par v) + (r + 1) ≠ z) :
    ∃ pos, FitQ par col (S ∪ (range (4 * r)).image av) ρ q {z} (a + 3 * r - 2) (b + 3 * r - 1)
      pos := by
  classical
  set cc := q + a + r - 2 with hcc
  set d := b + 2 * r - 1 - gg cc b r z with hd
  have hd2 : 2 * r ≤ d := by have : gg cc b r z < 3 := Nat.mod_lt _ (by norm_num); omega
  have hd3 : b + r + 2 ≤ d := by have : gg cc b r z < 3 := Nat.mod_lt _ (by norm_num); omega
  have hdr : d + r ≤ b + 3 * r - 1 := by omega
  have hcr : r ≤ cc := by omega
  let ix : V → ℕ := Function.invFunOn av (range (4 * r) : Set ℕ)
  have hix : ∀ m < 4 * r, ix (av m) = m := fun m hm =>
    hA.inj.leftInvOn_invFunOn (by simpa using hm)
  let pos : V → ℕ := fun v => if v ∈ S then (if col v = col ρ then p0 v else p0 v + (r + 1))
    else apos r z cc d (ix v / 4) (ix v % 4)
  have hposA : ∀ m < 4 * r, pos (av m) = apos r z cc d (m / 4) (m % 4) := fun m hm => by
    simp only [pos, if_neg (hA.out m hm), hix m hm]
  have hposS : ∀ v ∈ S, pos v = if col v = col ρ then p0 v else p0 v + (r + 1) := fun v hv => by
    simp only [pos, if_pos hv]
  have hρ : pos ρ = 0 := by rw [hposS ρ hS.mem, if_pos rfl]; exact hp.root
  have hdiv : ∀ m, m = 4 * (m / 4) + m % 4 := fun m => by omega
  have parA : ∀ m < 4 * r, par (av m) = if m % 4 = 0 then ρ else av (m - 1) := fun m hm => by
    split_ifs with h0
    · rw [hdiv m, h0, Nat.add_zero]; exact hA.par0 _ (by omega)
    · have := hA.parS (m / 4) (by omega) (m % 4 - 1) (by omega)
      rwa [show 4 * (m / 4) + (m % 4 - 1) + 1 = m by omega,
        show 4 * (m / 4) + (m % 4 - 1) = m - 1 by omega] at this
  have colA : ∀ m < 4 * r, (col (av m) = col ρ ↔ m % 4 % 2 = 1) := fun m hm => by
    have := hA.col (m / 4) (by omega) (m % 4) (by omega)
    rwa [← hdiv m] at this
  have sumA : ∀ m < 4 * r, pos (av m) + pos (par (av m)) = asum r z cc d (m / 4) (m % 4) :=
    fun m hm => by
      rw [parA m hm, hposA m hm]
      split_ifs with h0
      · rw [hρ, asum, if_pos h0, Nat.add_zero, h0]; simp [apos]
      · rw [hposA (m - 1) (by omega), asum, if_neg h0,
          show (m - 1) / 4 = m / 4 by omega, show (m - 1) % 4 = m % 4 - 1 by omega]
  have colS : ∀ v ∈ S, v ≠ ρ → (col v = col ρ ↔ col (par v) ≠ col ρ) := fun v hv hvρ => by
    have := hS.par_col v hv hvρ
    revert this
    generalize col v = x; generalize col ρ = y; generalize col (par v) = t
    revert x y t; decide
  have sumS : ∀ v ∈ S, v ≠ ρ → pos v + pos (par v) = p0 v + p0 (par v) + (r + 1) :=
    fun v hv hvρ => by
      rw [hposS v hv, hposS _ (hS.par_mem v hv hvρ)]
      have := colS v hv hvρ
      by_cases h : col v = col ρ
      · rw [if_pos h, if_neg (this.1 h)]; omega
      · rw [if_neg h, if_pos (by by_contra h'; exact h (this.2 h'))]; omega
  have oldlt : ∀ v ∈ S, v ≠ ρ → p0 v + p0 (par v) ≤ q + a + b := fun v hv hvρ => by
    have hpv := hS.par_mem v hv hvρ
    by_cases h : col v = col ρ
    · have h1 := (hp.mid v hv h hvρ).2
      have h2 := hp.lt2 _ hpv ((colS v hv hvρ).1 h)
      omega
    · have h1 := hp.lt2 v hv h
      by_cases hpρ : par v = ρ
      · rw [hpρ, hp.root]; omega
      · have h2 := (hp.mid _ hpv (by by_contra h'; exact h ((colS v hv hvρ).2 h')) hpρ).2
        omega
  have memS' : ∀ v ∈ S ∪ (range (4 * r)).image av, v ∈ S ∨ ∃ m < 4 * r, v = av m := by
    intro v hv
    rcases mem_union.1 hv with h | h
    · exact Or.inl h
    · obtain ⟨m, hm, rfl⟩ := mem_image.1 h
      exact Or.inr ⟨m, mem_range.1 hm, rfl⟩
  have avne : ∀ m < 4 * r, av m ≠ ρ := fun m hm h => hA.out m hm (h ▸ hS.mem)
  refine ⟨pos, ⟨hρ, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- injectivity on each side
    have mixed : ∀ v ∈ S, ∀ m < 4 * r, col v = col (av m) → pos v ≠ pos (av m) := by
      intro v hv m hm hc he
      rw [hposS v hv, hposA m hm] at he
      have hR := apos_rng (z := z) (cc := cc) (Nat.div_lt_iff_lt_mul (by norm_num) |>.2
        (by omega : m < r * 4)) (Nat.mod_lt m (by norm_num)) hd2
      by_cases h : col v = col ρ
      · rw [if_pos h] at he
        have hj := (colA m hm).1 (hc ▸ h)
        by_cases hvρ : v = ρ
        · rw [hvρ, hp.root] at he; have := (hR.1 hj).1; omega
        · have := (hp.mid v hv h hvρ).2; have := (hR.1 hj).1; omega
      · rw [if_neg h] at he
        have hj : m % 4 % 2 = 0 := by
          have := (colA m hm).not.1 (by rwa [← hc]); omega
        have := hp.lt2 v hv h
        rcases (show m % 4 = 0 ∨ m % 4 = 2 by omega) with h0 | h2
        · have := hR.2.1 h0; omega
        · have := (hR.2.2 h2).1; omega
    intro v hv w' hw hc he
    rcases memS' v hv with hv | ⟨m, hm, rfl⟩ <;> rcases memS' w' hw with hw | ⟨m', hm', rfl⟩
    · rw [hposS v hv, hposS w' hw] at he
      refine hp.inj v hv w' hw hc ?_
      by_cases h : col v = col ρ
      · rwa [if_pos h, if_pos (hc ▸ h)] at he
      · rw [if_neg h, if_neg (hc ▸ h)] at he; omega
    · exact absurd he (mixed v hv m' hm' hc)
    · exact absurd he.symm (mixed w' hw m hm hc.symm)
    · rw [hposA m hm, hposA m' hm'] at he
      have hpar : m % 4 % 2 = m' % 4 % 2 := by
        have key : m % 4 % 2 = 1 ↔ m' % 4 % 2 = 1 := by rw [← colA m hm, ← colA m' hm', hc]
        by_cases h : m % 4 % 2 = 1
        · have := key.1 h; omega
        · have := key.not.1 h; omega
      have := apos_inj (by omega) (by omega) (Nat.mod_lt m (by norm_num)) (Nat.mod_lt m' (by norm_num))
        hd2 hpar he
      rw [hdiv m, hdiv m', this.1, this.2]
  · -- first side
    intro v hv hc hvρ
    rcases memS' v hv with hv | ⟨m, hm, rfl⟩
    · rw [hposS v hv, if_pos hc]; have := hp.mid v hv hc hvρ; omega
    · rw [hposA m hm]
      have hR := apos_rng (z := z) (cc := cc) (by omega : m / 4 < r) (Nat.mod_lt m (by norm_num)) hd2
      have := hR.1 ((colA m hm).1 hc); omega
  · -- second side
    intro v hv hc
    rcases memS' v hv with hv | ⟨m, hm, rfl⟩
    · rw [hposS v hv, if_neg hc]; have := hp.lt2 v hv hc; omega
    · rw [hposA m hm]
      have hR := apos_rng (z := z) (cc := cc) (by omega : m / 4 < r) (Nat.mod_lt m (by norm_num)) hd2
      have hj : m % 4 % 2 = 0 := by have := (colA m hm).not.1 hc; omega
      rcases (show m % 4 = 0 ∨ m % 4 = 2 by omega) with h0 | h2
      · have := hR.2.1 h0; omega
      · have := (hR.2.2 h2).2; omega
  · -- sums
    have mixed : ∀ v ∈ S, v ≠ ρ → ∀ m < 4 * r,
        pos v + pos (par v) ≠ pos (av m) + pos (par (av m)) := by
      intro v hv hvρ m hm he
      rw [sumS v hv hvρ, sumA m hm] at he
      have hL := asum_lo (z := z) (d := d) (by omega : m / 4 < r) (Nat.mod_lt m (by norm_num)) hcr hd2
      have h1 := oldlt v hv hvρ
      by_cases h0 : m % 4 = 0
      · have := hL.1 h0; omega
      · have := hL.2 h0; omega
    intro v hv w' hw hvρ hwρ he
    rcases memS' v hv with hv | ⟨m, hm, rfl⟩ <;> rcases memS' w' hw with hw | ⟨m', hm', rfl⟩
    · rw [sumS v hv hvρ, sumS w' hw hwρ] at he
      exact hp.sums v hv w' hw hvρ hwρ (by omega)
    · exact absurd he (mixed v hv hvρ m' hm')
    · exact absurd he.symm (mixed w' hw hwρ m hm)
    · rw [sumA m hm, sumA m' hm'] at he
      have := asum_inj (by omega) (by omega) (Nat.mod_lt m (by norm_num)) (Nat.mod_lt m' (by norm_num))
        hcr hd2 (by omega) he
      rw [hdiv m, hdiv m', this.1, this.2]
  · -- the guard
    intro v hv hvρ
    rw [mem_singleton]
    rcases memS' v hv with hv | ⟨m, hm, rfl⟩
    · rw [sumS v hv hvρ]; exact hz v hv hvρ
    · rw [sumA m hm]
      exact asum_ne (by omega) (Nat.mod_lt m (by norm_num)) hcr hb

/-- **Lemma `many`** at one guard. -/
theorem many_oneG {S : Finset V} {ρ : V} (hS : IsPiece par col S ρ) {r : ℕ} {av : ℕ → V}
    (hA : ArmsOK par col S ρ r av) {a b : ℕ} (ha : 2 ≤ a) (hb : 3 ≤ b) (hr : b + 5 ≤ r)
    (hold : OneG par col S ρ (a + 1) (b + 1)) :
    OneG par col (S ∪ (range (4 * r)).image av) ρ (a + 3 * r - 2) (b + 3 * r - 1) := by
  intro q Z hZ
  obtain ⟨z, rfl⟩ := card_eq_one.1 hZ
  by_cases hz : r + 1 ≤ z
  · obtain ⟨p0, hp⟩ := hold q {z - (r + 1)} (card_singleton _)
    exact many_fit par col hS hA ha hb hr hp fun v hv hvρ h =>
      hp.avoid v hv hvρ (by rw [mem_singleton]; omega)
  · obtain ⟨p0, hp⟩ := hold q {0} (card_singleton _)
    exact many_fit par col hS hA ha hb hr hp fun v hv hvρ h => by omega

/-- **Lemma `many`** at zero guards. -/
theorem many_zero {S : Finset V} {ρ : V} (hS : IsPiece par col S ρ) {r : ℕ} {av : ℕ → V}
    (hA : ArmsOK par col S ρ r av) {a b : ℕ} (ha : 2 ≤ a) (hb : 3 ≤ b) (hr : b + 5 ≤ r)
    (hold : OneG par col S ρ (a + 1) (b + 1)) :
    Zero par col (S ∪ (range (4 * r)).image av) ρ (a + 3 * r - 2) (b + 3 * r - 1) := by
  intro q Z hZ
  subst hZ
  obtain ⟨pos, hp⟩ := many_oneG par col hS hA ha hb hr hold q {0} (card_singleton 0)
  exact ⟨pos, hp.anti (empty_subset _)⟩

end Core

section TreeArms

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical in
/-- The four vertices of a `P` member. -/
noncomputable def pv (x : V) : ℕ → V := if h : isP T x then Classical.choose h else fun _ => x

theorem pv_spec {x : V} (h : isP T x) : pv T x 0 = x ∧ Set.InjOn (pv T x) (range 4 : Set ℕ) ∧
    T.desc x = (range 4).image (pv T x) ∧ ∀ i < 3, T.par (pv T x (i + 1)) = pv T x i := by
  have hs := Classical.choose_spec h
  simp only [pv, dif_pos h]
  refine ⟨hs.1, hs.2.1, hs.2.2.1, fun i hi => ?_⟩
  have := hs.2.2.2 i hi
  rw [this]
  congr 1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl

open Classical in
/-- The `i`-th member of `W`. -/
noncomputable def xs (u : V) (W : Finset V) (i : ℕ) : V :=
  if h : i < #W then (W.equivFin.symm ⟨i, h⟩ : V) else u

open Classical in
/-- Arm vertices of the members `W`. -/
noncomputable def avW (u : V) (W : Finset V) (m : ℕ) : V := pv T (xs u W (m / 4)) (m % 4)

theorem xs_mem {u : V} {W : Finset V} {i : ℕ} (hi : i < #W) : xs u W i ∈ W := by
  simp only [xs, dif_pos hi]; exact Finset.coe_mem _

theorem xs_inj {u : V} {W : Finset V} {i i' : ℕ} (hi : i < #W) (hi' : i' < #W)
    (h : xs u W i = xs u W i') : i = i' := by
  simp only [xs, dif_pos hi, dif_pos hi'] at h
  have := W.equivFin.symm.injective (Subtype.ext h)
  simpa using congrArg Fin.val this

theorem xs_surj {u : V} {W : Finset V} {x : V} (hx : x ∈ W) : ∃ i < #W, xs u W i = x := by
  refine ⟨(W.equivFin ⟨x, hx⟩ : ℕ), (W.equivFin ⟨x, hx⟩).2, ?_⟩
  simp only [xs, dif_pos (W.equivFin ⟨x, hx⟩).2]
  simp

/-- `P` members as arms of the piece of the other members. -/
theorem arms_P (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W0 W : Finset V}
    (hW0 : W0 ⊆ memb T u) (hW : W ⊆ memb T u) (hd : Disjoint W0 W) (hP : ∀ x ∈ W, isP T x) :
    ArmsOK T.par col (piece T u W0) u #W (avW T u W) ∧
      piece T u W0 ∪ (range (4 * #W)).image (avW T u W) = piece T u (W0 ∪ W) := by
  have hxm : ∀ i < #W, xs u W i ∈ memb T u := fun i hi => hW (xs_mem hi)
  have hxc : ∀ i < #W, xs u W i ∈ T.ch u := fun i hi => ((mem_memb T).1 (hxm i hi)).1
  have hsp : ∀ i < #W, _ := fun i hi => pv_spec T (hP _ (xs_mem (u := u) hi))
  have hmem : ∀ m < 4 * #W, avW T u W m ∈ T.desc (xs u W (m / 4)) := fun m hm => by
    obtain ⟨-, -, hd', -⟩ := hsp (m / 4) (by omega)
    rw [hd']; exact mem_image_of_mem _ (mem_range.2 (Nat.mod_lt _ (by norm_num)))
  have hdiv : ∀ m, m = 4 * (m / 4) + m % 4 := fun m => by omega
  have notroot : ∀ m < 4 * #W, avW T u W m ≠ T.root := fun m hm h => by
    have := RTree.root_of_mem_desc (h ▸ hmem m hm)
    exact ((RTree.mem_ch).1 (hxc _ (by omega))).1 this
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m hm m' hm' h
    simp only [coe_range, Set.mem_Iio] at hm hm'
    by_cases hi : m / 4 = m' / 4
    · obtain ⟨-, hinj, -, -⟩ := hsp (m / 4) (by omega)
      have h' : pv T (xs u W (m / 4)) (m % 4) = pv T (xs u W (m / 4)) (m' % 4) := by
        have : avW T u W m' = pv T (xs u W (m / 4)) (m' % 4) := by rw [avW, hi]
        rw [← this]; exact h
      have := hinj (by simpa using Nat.mod_lt m (by norm_num : 4 > 0))
        (by simpa using Nat.mod_lt m' (by norm_num : 4 > 0)) h'
      rw [hdiv m, hdiv m', hi, this]
    · exfalso
      have hne : xs u W (m / 4) ≠ xs u W (m' / 4) := fun e => hi (xs_inj (by omega) (by omega) e)
      exact disjoint_left.1 (RTree.disj_desc (hxc _ (by omega)) (hxc _ (by omega)) hne)
        (hmem m hm) (h ▸ hmem m' hm')
  · intro m hm hin
    rcases (mem_piece T).1 hin with h | ⟨y, hy, hvy⟩
    · exact disjoint_left.1 (disj_short T (hxm _ (by omega))) h (hmem m hm)
    · have hne : y ≠ xs u W (m / 4) := fun e =>
        disjoint_left.1 hd hy (e ▸ xs_mem (by omega))
      exact disjoint_left.1 (RTree.disj_desc ((mem_memb T).1 (hW0 hy)).1 (hxc _ (by omega)) hne)
        hvy (hmem m hm)
  · intro i hi
    obtain ⟨h0, -, -, -⟩ := hsp i hi
    simp only [avW, show 4 * i / 4 = i by omega, show 4 * i % 4 = 0 by omega, h0]
    exact ((RTree.mem_ch).1 (hxc i hi)).2
  · intro i hi j hj
    obtain ⟨-, -, -, hp⟩ := hsp i hi
    simp only [avW, show (4 * i + j + 1) / 4 = i by omega, show (4 * i + j + 1) % 4 = j + 1 by omega,
      show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega]
    exact hp j hj
  · intro i hi j hj
    obtain ⟨h0, -, -, hp⟩ := hsp i hi
    have e : ∀ j' < 4, avW T u W (4 * i + j') = pv T (xs u W i) j' := fun j' hj' => by
      simp only [avW, show (4 * i + j') / 4 = i by omega, show (4 * i + j') % 4 = j' by omega]
    have nr : ∀ j' < 4, pv T (xs u W i) j' ≠ T.root := fun j' hj' => by
      rw [← e j' hj']; exact notroot _ (by omega)
    have c0 : col (pv T (xs u W i) 0) ≠ col u := by
      have := hcol _ ((RTree.mem_ch).1 (hxc i hi)).1
      rw [((RTree.mem_ch).1 (hxc i hi)).2] at this
      rw [h0]; exact this.symm
    have cs : ∀ j' < 3, col (pv T (xs u W i) (j' + 1)) ≠ col (pv T (xs u W i) j') := fun j' hj' => by
      have := hcol _ (nr (j' + 1) (by omega)); rwa [hp j' hj', ne_comm] at this
    rw [e j hj]
    have c1 := cs 0 (by omega); have c2 := cs 1 (by omega); have c3 := cs 2 (by omega)
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    all_goals
      revert c0 c1 c2 c3
      generalize col u = y0
      generalize col (pv T (xs u W i) 0) = y1
      generalize col (pv T (xs u W i) 1) = y2
      generalize col (pv T (xs u W i) 2) = y3
      generalize col (pv T (xs u W i) 3) = y4
      revert y0 y1 y2 y3 y4; decide
  · ext v
    simp only [piece, mem_union, mem_image, mem_range, mem_biUnion]
    constructor
    · rintro ((h | ⟨a, ha, hv⟩) | ⟨m, hm, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl ha, hv⟩
      · exact Or.inr ⟨_, Or.inr (xs_mem (by omega)), hmem m hm⟩
    · rintro (h | ⟨x, hx | hx, hv⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨x, hx, hv⟩)
      · right
        obtain ⟨i, hi, rfl⟩ := xs_surj (u := u) hx
        obtain ⟨-, -, hd', -⟩ := hsp i hi
        rw [hd'] at hv
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
        simp only [mem_range] at hj
        refine ⟨4 * i + j, by omega, ?_⟩
        simp only [avW, show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega]

end TreeArms

end SevenFifths
