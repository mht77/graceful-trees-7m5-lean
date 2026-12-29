import SFScTT

/-!
# The three-row argument (`source-18b/fifth/proof.tex` l.420–448) as a list lemma

Three centres `x₀ < x₁ < x₂` with one leaf each take leaf positions from one interval, avoiding a
common set of forbidden sums. Lists of sizes at least `2, 3, 3` admit distinct positions with
distinct sums (`three_pick`). `pat_pick` is the exact case on the twelve merge patterns of the
three sum blocks (candidates from `work/sav/pat.py`).
-/

open Finset

namespace SevenFifths

def V3 (a b c g1 g2 : ℕ) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ b ≠ a + g1 ∧ c ≠ b + g2 ∧ c ≠ a + g1 + g2

set_option maxHeartbeats 1000000 in
theorem pat_pick {u0 u1 v0 v1 v2 w0 w1 w2 g1 g2 : ℕ} (hu : u0 < u1) (hv1 : v0 < v1)
    (hv2 : v1 < v2) (hw1 : w0 < w1) (hw2 : w1 < w2) (hg1 : 1 ≤ g1) (hg2 : 1 ≤ g2)
    (h01 : u0 = v0 ∧ u1 = v1 ∨ u1 = v0 ∨ u1 < v0)
    (h12 : v0 = w0 ∧ v1 = w1 ∧ v2 = w2 ∨ v1 = w0 ∧ v2 = w1 ∨ v2 = w0 ∨ v2 < w0) :
    ∃ a ∈ ({u0, u1} : Finset ℕ), ∃ b ∈ ({v0, v1, v2} : Finset ℕ),
      ∃ c ∈ ({w0, w1, w2} : Finset ℕ), V3 a b c g1 g2 := by
  rcases h01 with ⟨e1, e2⟩ | e1 | e1 <;> rcases h12 with ⟨f1, f2, f3⟩ | ⟨f1, f2⟩ | f1 | f1
  · have : V3 u1 v2 w0 g1 g2 ∨ V3 u0 v2 w1 g1 g2 ∨ V3 u1 v0 w2 g1 g2 := by unfold V3; omega
    rcases this with h | h | h <;> exact ⟨_, by simp, _, by simp, _, by simp, h⟩
  · have : V3 u0 v2 w0 g1 g2 ∨ V3 u0 v1 w1 g1 g2 ∨ V3 u1 v0 w1 g1 g2 := by unfold V3; omega
    rcases this with h | h | h <;> exact ⟨_, by simp, _, by simp, _, by simp, h⟩
  · have : V3 u1 v0 w0 g1 g2 ∨ V3 u1 v0 w1 g1 g2 ∨ V3 u1 v0 w2 g1 g2 := by unfold V3; omega
    rcases this with h | h | h <;> exact ⟨_, by simp, _, by simp, _, by simp, h⟩
  · have : V3 u1 v0 w2 g1 g2 ∨ V3 u1 v0 w1 g1 g2 ∨ V3 u1 v0 w0 g1 g2 := by unfold V3; omega
    rcases this with h | h | h <;> exact ⟨_, by simp, _, by simp, _, by simp, h⟩
  · have : V3 u0 v2 w0 g1 g2 ∨ V3 u1 v2 w1 g1 g2 ∨ V3 u0 v2 w1 g1 g2 := by unfold V3; omega
    rcases this with h | h | h <;> exact ⟨_, by simp, _, by simp, _, by simp, h⟩
  · have : V3 u1 v2 w0 g1 g2 ∨ V3 u0 v2 w0 g1 g2 ∨ V3 u0 v1 w2 g1 g2 ∨ V3 u0 v1 w1 g1 g2 := by unfold V3; omega
    rcases this with h | h | h | h <;> exact ⟨_, by simp, _, by simp, _, by simp, h⟩
  · have : V3 u0 v0 w2 g1 g2 ∨ V3 u0 v1 w0 g1 g2 ∨ V3 u0 v2 w1 g1 g2 ∨ V3 u0 v1 w1 g1 g2 := by unfold V3; omega
    rcases this with h | h | h | h <;> exact ⟨_, by simp, _, by simp, _, by simp, h⟩
  · have : V3 u0 v0 w2 g1 g2 ∨ V3 u0 v1 w1 g1 g2 ∨ V3 u0 v2 w0 g1 g2 ∨ V3 u1 v2 w0 g1 g2 ∨ V3 u0 v1 w2 g1 g2 := by unfold V3; omega
    rcases this with h | h | h | h | h <;> exact ⟨_, by simp, _, by simp, _, by simp, h⟩
  · have : V3 u0 v2 w0 g1 g2 ∨ V3 u1 v2 w0 g1 g2 ∨ V3 u0 v2 w1 g1 g2 := by unfold V3; omega
    rcases this with h | h | h <;> exact ⟨_, by simp, _, by simp, _, by simp, h⟩
  · have : V3 u0 v2 w0 g1 g2 ∨ V3 u1 v2 w0 g1 g2 ∨ V3 u0 v1 w2 g1 g2 ∨ V3 u0 v1 w1 g1 g2 := by unfold V3; omega
    rcases this with h | h | h | h <;> exact ⟨_, by simp, _, by simp, _, by simp, h⟩
  · have : V3 u0 v0 w2 g1 g2 ∨ V3 u1 v0 w0 g1 g2 ∨ V3 u0 v2 w1 g1 g2 ∨ V3 u1 v1 w1 g1 g2 ∨ V3 u1 v0 w2 g1 g2 := by unfold V3; omega
    rcases this with h | h | h | h | h <;> exact ⟨_, by simp, _, by simp, _, by simp, h⟩
  · have : V3 u0 v0 w2 g1 g2 ∨ V3 u1 v0 w1 g1 g2 ∨ V3 u1 v2 w0 g1 g2 ∨ V3 u1 v0 w2 g1 g2 ∨ V3 u0 v1 w0 g1 g2 := by unfold V3; omega
    rcases this with h | h | h | h | h <;> exact ⟨_, by simp, _, by simp, _, by simp, h⟩

theorem two_elems {s : Finset ℕ} (h : #s = 2) :
    ∃ a b, a < b ∧ a ∈ s ∧ b ∈ s ∧ ∀ x ∈ s, x = a ∨ x = b := by
  refine ⟨s.orderEmbOfFin h 0, s.orderEmbOfFin h 1, (s.orderEmbOfFin h).strictMono (by decide),
    s.orderEmbOfFin_mem h 0, s.orderEmbOfFin_mem h 1, fun x hx => ?_⟩
  have : x ∈ Set.range (s.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨i, rfl⟩ := this
  fin_cases i <;> simp

theorem three_elems {s : Finset ℕ} (h : #s = 3) :
    ∃ a b c, a < b ∧ b < c ∧ a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ ∀ x ∈ s, x = a ∨ x = b ∨ x = c := by
  refine ⟨s.orderEmbOfFin h 0, s.orderEmbOfFin h 1, s.orderEmbOfFin h 2,
    (s.orderEmbOfFin h).strictMono (by decide), (s.orderEmbOfFin h).strictMono (by decide),
    s.orderEmbOfFin_mem h 0, s.orderEmbOfFin_mem h 1, s.orderEmbOfFin_mem h 2, fun x hx => ?_⟩
  have : x ∈ Set.range (s.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨i, rfl⟩ := this
  fin_cases i <;> simp

/-- Three rows from lists of sizes at least `n + d` (`d` sorted and passing `okL`), rows given in
any order `σ`. -/
theorem pick3 {d : List ℤ} (hd : d.Pairwise (· ≤ ·)) (hok : Scr.okL d = true) (hl : d.length = 3)
    (S : ℕ → Finset ℕ) (w : ℕ → ℕ) (hS : ∀ r < 3, (3 : ℤ) + d.getD r 0 ≤ #(S r)) :
    ∃ x : ℕ → ℕ, (∀ r < 3, x r ∈ S r) ∧
      ∀ r < 3, ∀ r' < 3, r ≠ r' → x r ≠ x r' ∧ x r + w r ≠ x r' + w r' := by
  have := Stage.list_pick (Scr.okL_sound hd hok) hl S w (by exact_mod_cast hS)
  simpa using this

theorem pick_rows {d : List ℤ} (hd : d.Pairwise (· ≤ ·)) (hok : Scr.okL d = true)
    (hl : d.length = 3) {A B C : Finset ℕ} {a b c : ℕ} (hA : (3 : ℤ) + d.getD 0 0 ≤ #A)
    (hB : (3 : ℤ) + d.getD 1 0 ≤ #B) (hC : (3 : ℤ) + d.getD 2 0 ≤ #C) :
    ∃ ra rb rc, ra ∈ A ∧ rb ∈ B ∧ rc ∈ C ∧ ra ≠ rb ∧ rb ≠ rc ∧ ra ≠ rc ∧
      ra + a ≠ rb + b ∧ rb + b ≠ rc + c ∧ ra + a ≠ rc + c := by
  obtain ⟨x, hx, hne⟩ := pick3 hd hok hl (fun r => if r = 0 then A else if r = 1 then B else C)
    (fun r => if r = 0 then a else if r = 1 then b else c) (fun r hr => by
      interval_cases r <;> simpa)
  have h0 := hx 0 (by omega); have h1 := hx 1 (by omega); have h2 := hx 2 (by omega)
  have n01 := hne 0 (by omega) 1 (by omega) (by omega)
  have n12 := hne 1 (by omega) 2 (by omega) (by omega)
  have n02 := hne 0 (by omega) 2 (by omega) (by omega)
  simp only [OfNat.ofNat_ne_zero, one_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at h0 h1 h2 n01 n12 n02
  exact ⟨x 0, x 1, x 2, h0, h1, h2, n01.1, n12.1, n02.1, n01.2, n12.2, n02.2⟩

/-- **The three-row argument**: lists of sizes at least `2, 3, 3` cut from one interval by one
predicate on sums, at shifts `x₀ < x₁ < x₂`, admit distinct entries with distinct sums. -/
theorem three_pick {R H x0 x1 x2 : ℕ} (okS : ℕ → Prop) [DecidablePred okS]
    (h01 : x0 < x1) (h12 : x1 < x2)
    (c0 : 2 ≤ #((Ico R H).filter (fun r => okS (x0 + r))))
    (c1 : 3 ≤ #((Ico R H).filter (fun r => okS (x1 + r))))
    (c2 : 3 ≤ #((Ico R H).filter (fun r => okS (x2 + r)))) :
    ∃ r0 r1 r2, r0 ∈ (Ico R H).filter (fun r => okS (x0 + r)) ∧
      r1 ∈ (Ico R H).filter (fun r => okS (x1 + r)) ∧
      r2 ∈ (Ico R H).filter (fun r => okS (x2 + r)) ∧
      r0 ≠ r1 ∧ r1 ≠ r2 ∧ r0 ≠ r2 ∧ r0 + x0 ≠ r1 + x1 ∧ r1 + x1 ≠ r2 + x2 ∧ r0 + x0 ≠ r2 + x2 := by
  set L0 := (Ico R H).filter (fun r => okS (x0 + r)) with hL0
  set L1 := (Ico R H).filter (fun r => okS (x1 + r)) with hL1
  set L2 := (Ico R H).filter (fun r => okS (x2 + r)) with hL2
  by_cases b0 : 3 ≤ #L0
  · exact pick_rows (d := [0, 0, 0]) (by decide) (by decide) rfl (by simp; omega)
      (by simp; omega) (by simp; omega)
  by_cases b1 : 4 ≤ #L1
  · obtain ⟨ra, rb, rc, ha, hb, hc, n1, n2, n3, s1, s2, s3⟩ := pick_rows (d := [-1, 0, 1])
      (A := L0) (B := L2) (C := L1) (a := x0) (b := x2) (c := x1) (by decide) (by decide) rfl
      (by simp; omega) (by simp; omega) (by simp; omega)
    exact ⟨ra, rc, rb, ha, hc, hb, n3, fun h => n2 h.symm, n1, s3, fun h => s2 h.symm, s1⟩
  by_cases b2 : 4 ≤ #L2
  · exact pick_rows (d := [-1, 0, 1]) (by decide) (by decide) rfl (by simp; omega)
      (by simp; omega) (by simp; omega)
  obtain ⟨p0, p1, hp, hp0, hp1, hpL⟩ := two_elems (s := L0) (by omega)
  obtain ⟨q0, q1, q2, hq1, hq2, hq0m, hq1m, hq2m, hqL⟩ := three_elems (s := L1) (by omega)
  obtain ⟨s0, s1, s2, hs1, hs2, hs0m, hs1m, hs2m, hsL⟩ := three_elems (s := L2) (by omega)
  have mem : ∀ {L : Finset ℕ} {x r : ℕ}, L = (Ico R H).filter (fun r => okS (x + r)) → r ∈ L →
      R ≤ r ∧ r < H ∧ okS (x + r) := by
    intro L x r e h; rw [e] at h; simp only [mem_filter, mem_Ico] at h; exact ⟨h.1.1, h.1.2, h.2⟩
  have tr : ∀ {L L' : Finset ℕ} {x x' r : ℕ}, L = (Ico R H).filter (fun r => okS (x + r)) →
      L' = (Ico R H).filter (fun r => okS (x' + r)) → r ∈ L → R + x' ≤ x + r → x + r < H + x' →
      x + r - x' ∈ L' := by
    intro L L' x x' r e e' h ha hb
    obtain ⟨-, -, hok⟩ := mem e h
    rw [e']; simp only [mem_filter, mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rwa [show x' + (x + r - x') = x + r by omega]
  have P0 := mem hL0 hp0; have P1 := mem hL0 hp1
  have Q0 := mem hL1 hq0m; have Q1 := mem hL1 hq1m; have Q2 := mem hL1 hq2m
  have S0 := mem hL2 hs0m; have S1 := mem hL2 hs1m; have S2 := mem hL2 hs2m
  have t10 : ∀ r ∈ L0, R + x1 ≤ x0 + r → x0 + r - x1 = q0 ∨ x0 + r - x1 = q1 ∨ x0 + r - x1 = q2 :=
    fun r h ha => hqL _ (tr hL0 hL1 h ha (by have := (mem hL0 h).2.1; omega))
  have t01 : ∀ r ∈ L1, x1 + r < H + x0 → x1 + r - x0 = p0 ∨ x1 + r - x0 = p1 :=
    fun r h hb => hpL _ (tr hL1 hL0 h (by have := (mem hL1 h).1; omega) hb)
  have t21 : ∀ r ∈ L1, R + x2 ≤ x1 + r → x1 + r - x2 = s0 ∨ x1 + r - x2 = s1 ∨ x1 + r - x2 = s2 :=
    fun r h ha => hsL _ (tr hL1 hL2 h ha (by have := (mem hL1 h).2.1; omega))
  have t12 : ∀ r ∈ L2, x2 + r < H + x1 → x2 + r - x1 = q0 ∨ x2 + r - x1 = q1 ∨ x2 + r - x1 = q2 :=
    fun r h hb => hqL _ (tr hL2 hL1 h (by have := (mem hL2 h).1; omega) hb)
  have a0 := t10 p0 hp0; have a1 := t10 p1 hp1
  have b0 := t01 q0 hq0m; have b1 := t01 q1 hq1m; have b2 := t01 q2 hq2m
  have e01 : x0 + p0 = x1 + q0 ∧ x0 + p1 = x1 + q1 ∨ x0 + p1 = x1 + q0 ∨ x0 + p1 < x1 + q0 := by
    omega
  have c0' := t21 q0 hq0m; have c1' := t21 q1 hq1m; have c2' := t21 q2 hq2m
  have d0 := t12 s0 hs0m; have d1 := t12 s1 hs1m; have d2 := t12 s2 hs2m
  have e12 : x1 + q0 = x2 + s0 ∧ x1 + q1 = x2 + s1 ∧ x1 + q2 = x2 + s2 ∨
      x1 + q1 = x2 + s0 ∧ x1 + q2 = x2 + s1 ∨ x1 + q2 = x2 + s0 ∨ x1 + q2 < x2 + s0 := by
    omega
  obtain ⟨a, ha, b, hb, c, hc, hv⟩ := pat_pick (g1 := x1 - x0) (g2 := x2 - x1)
    (show x0 + p0 < x0 + p1 by omega) (show x1 + q0 < x1 + q1 by omega)
    (show x1 + q1 < x1 + q2 by omega) (show x2 + s0 < x2 + s1 by omega)
    (show x2 + s1 < x2 + s2 by omega) (by omega) (by omega) e01 e12
  simp only [mem_insert, mem_singleton] at ha hb hc
  unfold V3 at hv
  obtain ⟨r0, hr0, rfl⟩ : ∃ r0 ∈ L0, a = x0 + r0 := by
    rcases ha with rfl | rfl
    · exact ⟨p0, hp0, rfl⟩
    · exact ⟨p1, hp1, rfl⟩
  obtain ⟨r1, hr1, rfl⟩ : ∃ r1 ∈ L1, b = x1 + r1 := by
    rcases hb with rfl | rfl | rfl
    · exact ⟨q0, hq0m, rfl⟩
    · exact ⟨q1, hq1m, rfl⟩
    · exact ⟨q2, hq2m, rfl⟩
  obtain ⟨r2, hr2, rfl⟩ : ∃ r2 ∈ L2, c = x2 + r2 := by
    rcases hc with rfl | rfl | rfl
    · exact ⟨s0, hs0m, rfl⟩
    · exact ⟨s1, hs1m, rfl⟩
    · exact ⟨s2, hs2m, rfl⟩
  exact ⟨r0, r1, r2, hr0, hr1, hr2, by omega, by omega, by omega, by omega, by omega, by omega⟩

end SevenFifths
