import SFDsFT
import SFDsWF0

/-!
# `wd_F`

`dsWd` is a copy of `wd` (SFScreen). Every `F` width with `s > 0` is one of the `fwd` cases
(`fsok`, chunked); the two partition-dependent tuples get all their table widths.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

def dsWd (τ : Tup) (mc : ℕ) (p2 : Bool) : List (ℕ × ℕ) :=
  if τ = ⟨1, 3, 5, 0, 1, 0, 0⟩ then
    (if mc = 3 then [] else [(12, 11)]) ++ (if mc = 1 ∧ p2 = true then [] else [(11, 12)])
  else if τ = ⟨0, 3, 6, 0, 1, 0, 0⟩ then
    (if mc ≤ 2 then [(11, 12)] else []) ++ (if mc = 1 ∧ p2 = true then [] else [(10, 13)])
  else ((tab.find? fun e => e.τ == τ).map Ent.w).getD []

def fsL : List (List ℕ) := [[4, 4, 4, 0, 0, 0, 1, 3], [4, 3, 4, 0, 0, 0, 1, 3], [0, 4, 4, 0, 0, 0, 1, 2], [0, 4, 4, 3, 0, 0, 1, 1], [0, 4, 4, 4, 0, 0, 1, 1], [2, 4, 4, 2, 0, 0, 1, 2], [4, 4, 4, 0, 0, 1, 1, 3], [4, 4, 4, 0, 1, 0, 1, 3], [4, 4, 4, 1, 0, 0, 1, 3], [1, 2, 5, 0, 0, 0, 0, 3], [1, 3, 5, 0, 1, 0, 1, 2], [1, 3, 5, 0, 1, 0, 0, 3], [0, 4, 5, 1, 0, 0, 1, 2], [2, 4, 5, 0, 0, 0, 1, 3], [5, 4, 5, 0, 0, 0, 1, 4], [0, 3, 6, 0, 1, 0, 1, 2], [0, 3, 6, 0, 1, 0, 0, 3], [0, 4, 6, 2, 0, 0, 1, 2]]

def fsM (τ : Tup) (w : ℕ × ℕ) : List ℕ → Bool
  | [h, s, P, e, l, ρ, b, u] => decide (τ.h = h ∧ τ.s = s ∧ τ.P = P ∧ τ.e = e ∧ τ.l = l ∧ τ.ρ = ρ ∧
      w = (h + l + ρ + P + (h + s) - b + 1, τ.t + ((h + s) + (P + e) + P - 1 - u) + 1))
  | _ => false

def fsok (e : Ent) : Bool :=
  e.c.g != .F || (e.τ.s == 0 || e.w.all fun w => fsL.any (fsM e.τ w)) &&
    (e.τ != ⟨1, 3, 5, 0, 1, 0, 0⟩ || decide ((12, 11) ∈ e.w ∧ (11, 12) ∈ e.w)) &&
    (e.τ != ⟨0, 3, 6, 0, 1, 0, 0⟩ || decide ((11, 12) ∈ e.w ∧ (10, 13) ∈ e.w))

theorem fs_0 : tab0.all fsok = true := by decide +kernel
theorem fs_1 : tab1.all fsok = true := by decide +kernel
theorem fs_2 : tab2.all fsok = true := by decide +kernel
theorem fs_3 : tab3.all fsok = true := by decide +kernel
theorem fs_4 : tab4.all fsok = true := by decide +kernel
theorem fs_5 : tab5.all fsok = true := by decide +kernel
theorem fs_6 : tab6.all fsok = true := by decide +kernel
theorem fs_7 : tab7.all fsok = true := by decide +kernel
theorem fs_8 : tab8.all fsok = true := by decide +kernel
theorem fs_9 : tab9.all fsok = true := by decide +kernel
theorem fs_10 : tab10.all fsok = true := by decide +kernel
theorem fs_11 : tab11.all fsok = true := by decide +kernel

theorem fs_tab {e : Ent} (he : e ∈ tab) : fsok e = true := by
  simp only [tab, List.mem_append] at he
  rcases he with ((((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he
  · exact List.all_eq_true.1 fs_0 e he
  · exact List.all_eq_true.1 fs_1 e he
  · exact List.all_eq_true.1 fs_2 e he
  · exact List.all_eq_true.1 fs_3 e he
  · exact List.all_eq_true.1 fs_4 e he
  · exact List.all_eq_true.1 fs_5 e he
  · exact List.all_eq_true.1 fs_6 e he
  · exact List.all_eq_true.1 fs_7 e he
  · exact List.all_eq_true.1 fs_8 e he
  · exact List.all_eq_true.1 fs_9 e he
  · exact List.all_eq_true.1 fs_10 e he
  · exact List.all_eq_true.1 fs_11 e he

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem fs_cont (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {q : List ℕ}
    (hq : q ∈ fsL) {a b : ℕ} (hm : fsM (tupOf T u) (a, b) q = true) :
    Cont T col u (fun _ => True) true a b := by
  simp only [fsL, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd0 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd1 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd2 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd3 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd4 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd5 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd6 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd7 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd8 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd9 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd10 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd11 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd12 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd13 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd14 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd15 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd16 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega
  · simp only [fsM, decide_eq_true_eq, Prod.mk.injEq] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := hm
    have h := fwd17 T col hcol u h1 h2 h3 h4 h5 h6
    convert h using 2 <;> omega

/-- **wd_F** (SFScreen statement, with `clsOf`/`wdT` unfolded and `Chg` at `F`). -/
theorem ds_wdF (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {c : GD} (hc : (tab.find? fun e => e.τ == tupOf T u).map Ent.c = some c) (hg : c.g = .F)
    {a b : ℕ} (hab : (a, b) ∈ dsWd (tupOf T u) (mixC T u) (pure2 T u)) :
    Cont T col u (fun _ => True) true a b ∧ sc T u a b (tupOf T u).eta = c.d := by
  cases hf : tab.find? (fun e => e.τ == tupOf T u) with
  | none => simp [hf] at hc
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hτ : e.τ = tupOf T u := by simpa using List.find?_some hf
    have hc' := hc
    simp only [hf, Option.map_some, Option.some.injEq] at hc'
    subst hc'
    have hok := fs_tab he
    unfold fsok at hok
    simp only [hg, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hok
    obtain ⟨⟨hs, hx1⟩, hx2⟩ := hok
    have hab' : (a, b) ∈ e.w := by
      unfold dsWd at hab
      by_cases k1 : tupOf T u = ⟨1, 3, 5, 0, 1, 0, 0⟩
      · rw [if_pos k1] at hab
        have hw : (a, b) = (12, 11) ∨ (a, b) = (11, 12) := by
          split_ifs at hab <;> simp_all
        rcases hx1 with h | ⟨h1, h2⟩
        · exact absurd (hτ.trans k1) h
        · rcases hw with hw | hw <;> rw [hw] <;> assumption
      rw [if_neg k1] at hab
      by_cases k2 : tupOf T u = ⟨0, 3, 6, 0, 1, 0, 0⟩
      · rw [if_pos k2] at hab
        have hw : (a, b) = (11, 12) ∨ (a, b) = (10, 13) := by
          split_ifs at hab <;> simp_all
        rcases hx2 with h | ⟨h1, h2⟩
        · exact absurd (hτ.trans k2) h
        · rcases hw with hw | hw <;> rw [hw] <;> assumption
      rw [if_neg k2, hf] at hab
      exact hab
    have hab0 : (a, b) ∈ ((tab.find? fun e => e.τ == tupOf T u).map Ent.w).getD [] := by
      rw [hf]; exact hab'
    obtain ⟨hsc, h0⟩ := ds_wdF0 T col hcol u hc hg hab0
    refine ⟨?_, hsc⟩
    rcases hs with hs | hs
    · exact h0 (hτ ▸ hs)
    · obtain ⟨q, hq, hm⟩ := hs _ hab'
      rw [hτ] at hm
      exact fs_cont T col hcol u hq hm

end Tree

end SevenFifths
