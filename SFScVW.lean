import SFScTrail
import SFScT9
import SFScDouble

/-!
# `wd_V` and the trailing branch of `real_ratesV`

`scT_eq`: the score at the widths `(T + L + P − b + 1, t + L + D + P + b − S)` is
`formula + 6 S`. `trail_sav`: the terminal saving `⌊h/3⌋ + 2` of `rates` (V2). `wdV_all`: the 44
virtual widths of `tab`, by kind (`vKind`: 0 trailing, 1 double parent, 3 case O with `vecL`
(`P = l = 1`, `h ≥ 2`), 4 early (`P = 4`, `e = 0`), 5 arms (`P = s = 1`, `T = h` even ≥ 2), 6 two arms (`h = T = 1`), 7 [A] Thm `p2` (`h = T = 0`, `s = P = 2`), 2 not yet built = the hypothesis rows `vEx`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

theorem scT_eq (τ : Tup) {b S : ℕ} (hb : b ≤ τ.h + τ.l + τ.ρ + (τ.h + τ.s) + τ.P)
    (hS : S + 1 ≤ τ.t + (τ.h + τ.s) + (τ.P + τ.e) + τ.P + b) :
    scT τ (τ.h + τ.l + τ.ρ + (τ.h + τ.s) + τ.P - b + 1)
      (τ.t + (τ.h + τ.s) + (τ.P + τ.e) + τ.P + b - 1 - S + 1) = Scr.formula τ + 6 * (S : ℤ) := by
  unfold scT Scr.formula Tup.n0 Tup.M Tup.E Tup.eta Tup.T
  simp only
  split_ifs <;> push_cast <;> omega

/-- The virtual entries of `tab`. -/
def vTabList : List (Tup × GD × List (ℕ × ℕ)) :=
  [(⟨1, 1, 1, 0, 0, 0, 0⟩, .V4, [(4, 4)]),
   (⟨2, 1, 1, 0, 0, 0, 1⟩, .V4, [(6, 6)]),
   (⟨2, 1, 1, 0, 0, 1, 0⟩, .V4, [(7, 5)]),
   (⟨2, 1, 1, 0, 1, 0, 0⟩, .V4, [(7, 5)]),
   (⟨2, 1, 1, 1, 0, 0, 0⟩, .V4, [(6, 6)]),
   (⟨4, 1, 1, 0, 0, 0, 0⟩, .V4, [(9, 7)]),
   (⟨2, 2, 2, 0, 0, 0, 0⟩, .V4, [(8, 7)]),
   (⟨1, 2, 3, 0, 0, 0, 0⟩, .V4, [(8, 7)]),
   (⟨0, 2, 2, 2, 0, 0, 0⟩, .V4, [(4, 8)]),
   (⟨0, 2, 4, 0, 0, 0, 0⟩, .V4, [(8, 7)]),
   (⟨1, 1, 1, 0, 0, 0, 1⟩, .V6, [(4, 5)]),
   (⟨1, 1, 1, 0, 0, 1, 0⟩, .V6, [(5, 4)]),
   (⟨1, 1, 1, 0, 1, 0, 0⟩, .V6, [(5, 4)]),
   (⟨1, 1, 1, 1, 0, 0, 0⟩, .V6, [(4, 5)]),
   (⟨2, 1, 1, 0, 0, 0, 2⟩, .V6, [(6, 7)]),
   (⟨2, 1, 1, 0, 0, 1, 1⟩, .V6, [(7, 6)]),
   (⟨2, 1, 1, 0, 0, 2, 0⟩, .V6, [(8, 5)]),
   (⟨2, 1, 1, 0, 1, 0, 1⟩, .V6, [(7, 6)]),
   (⟨2, 1, 1, 0, 1, 1, 0⟩, .V6, [(8, 5)]),
   (⟨2, 1, 1, 1, 0, 0, 1⟩, .V6, [(6, 7)]),
   (⟨2, 1, 1, 1, 0, 1, 0⟩, .V6, [(7, 6)]),
   (⟨2, 1, 1, 1, 1, 0, 0⟩, .V6, [(7, 6)]),
   (⟨2, 1, 1, 2, 0, 0, 0⟩, .V6, [(6, 7)]),
   (⟨3, 1, 1, 0, 0, 0, 0⟩, .V6, [(7, 6)]),
   (⟨4, 1, 1, 0, 0, 0, 1⟩, .V6, [(9, 8)]),
   (⟨4, 1, 1, 0, 0, 1, 0⟩, .V6, [(10, 7)]),
   (⟨4, 1, 1, 0, 1, 0, 0⟩, .V6, [(10, 7)]),
   (⟨4, 1, 1, 1, 0, 0, 0⟩, .V6, [(9, 8)]),
   (⟨6, 1, 1, 0, 0, 0, 0⟩, .V6, [(12, 9)]),
   (⟨2, 1, 2, 0, 0, 0, 0⟩, .V6, [(7, 6)]),
   (⟨2, 2, 2, 0, 0, 0, 1⟩, .V6, [(8, 8)]),
   (⟨1, 1, 3, 0, 0, 0, 0⟩, .V6, [(7, 6)]),
   (⟨1, 2, 3, 0, 0, 0, 1⟩, .V6, [(8, 8)]),
   (⟨1, 2, 3, 0, 0, 1, 0⟩, .V6, [(9, 7)]),
   (⟨1, 2, 3, 0, 1, 0, 0⟩, .V6, [(9, 7)]),
   (⟨3, 2, 3, 0, 0, 0, 0⟩, .V6, [(11, 9)]),
   (⟨1, 3, 3, 0, 2, 0, 0⟩, .V6, [(11, 8)]),
   (⟨0, 1, 4, 0, 0, 0, 0⟩, .V6, [(7, 6)]),
   (⟨0, 2, 4, 0, 1, 0, 0⟩, .V6, [(9, 7)]),
   (⟨0, 3, 4, 0, 2, 0, 0⟩, .V6, [(11, 8)]),
   (⟨0, 4, 4, 0, 3, 0, 0⟩, .V6, [(13, 9)]),
   (⟨0, 2, 2, 2, 0, 0, 1⟩, .V6, [(4, 9)]),
   (⟨0, 2, 2, 3, 0, 0, 0⟩, .V6, [(4, 9)]),
   (⟨0, 2, 4, 0, 0, 0, 1⟩, .V6, [(8, 8)])]

def vTabOK (e : Ent) : Bool := e.c.g != .V || decide ((e.τ, e.c, e.w) ∈ vTabList)

theorem tab_v0 : tab0.all vTabOK = true := by decide +kernel
theorem tab_v1 : tab1.all vTabOK = true := by decide +kernel
theorem tab_v2 : tab2.all vTabOK = true := by decide +kernel
theorem tab_v3 : tab3.all vTabOK = true := by decide +kernel
theorem tab_v4 : tab4.all vTabOK = true := by decide +kernel
theorem tab_v5 : tab5.all vTabOK = true := by decide +kernel
theorem tab_v6 : tab6.all vTabOK = true := by decide +kernel
theorem tab_v7 : tab7.all vTabOK = true := by decide +kernel
theorem tab_v8 : tab8.all vTabOK = true := by decide +kernel
theorem tab_v9 : tab9.all vTabOK = true := by decide +kernel
theorem tab_v10 : tab10.all vTabOK = true := by decide +kernel
theorem tab_v11 : tab11.all vTabOK = true := by decide +kernel
theorem tab_v : tab.all vTabOK = true := by
  simp only [tab, List.all_append, tab_v0, tab_v1, tab_v2, tab_v3, tab_v4, tab_v5, tab_v6, tab_v7,
    tab_v8, tab_v9, tab_v10, tab_v11, Bool.and_self]

theorem tab_vmem {e : Ent} (he : e ∈ tab) (hg : e.c.g = .V) : (e.τ, e.c, e.w) ∈ vTabList := by
  have := List.all_eq_true.1 tab_v e he
  simp only [vTabOK, Bool.or_eq_true, bne_iff_ne, ne_eq, hg, not_true_eq_false, false_or,
    decide_eq_true_eq] at this
  exact this

/-- Construction kind of a virtual row: `0` trailing, `1` double parent, `3` case O with `vecL`,
`2` not yet built. -/
def vKind (τ : Tup) : ℕ :=
  if τ.P = 3 ∧ τ.e = 0 ∧ 1 ≤ τ.h then 0
  else if (τ.h, τ.s, τ.P, τ.e, τ.l, τ.ρ) = (1, 1, 1, 0, 0, 1) then 1
  else if τ.P = 1 ∧ τ.l = 1 ∧ 2 ≤ τ.h then 3
  else if τ.P = 4 ∧ τ.e = 0 then 4
  else if τ.P = 1 ∧ τ.s = 1 ∧ τ.l = 0 ∧ τ.ρ = 0 ∧ 2 ≤ τ.h ∧ τ.h % 2 = 0 then 5
  else if (τ.h, τ.s, τ.P, τ.l, τ.ρ) = (1, 1, 1, 0, 0) then 6
  else if (τ.h, τ.s, τ.P, τ.l, τ.ρ) = (0, 2, 2, 0, 0) then 7 else 2

def nW (τ : Tup) : ℕ × ℕ := (3 + 1, τ.t + (2 + (τ.P + τ.e)) + 1)

def tW (τ : Tup) : ℕ × ℕ := (3 + 1, τ.t + (3 + (τ.P + τ.e)) + 1)

def aW (τ : Tup) : ℕ × ℕ :=
  (τ.h + 1 + (τ.h + 1) - τ.h / 2 + 1, τ.t + (τ.h + 1 + (τ.P + τ.e)) + 1)

theorem vKind_cases (τ : Tup) : vKind τ = 0 ∨ vKind τ = 1 ∨ vKind τ = 2 ∨ vKind τ = 3 ∨
    vKind τ = 4 ∨ vKind τ = 5 ∨ vKind τ = 6 ∨ vKind τ = 7 := by
  unfold vKind; split_ifs <;> simp

def eW (τ : Tup) : ℕ × ℕ :=
  (τ.h + τ.s + (τ.h + τ.l + τ.ρ) + 5 + 1, τ.t + (τ.h + τ.s + 4) + 1)

def lW (τ : Tup) : ℕ × ℕ :=
  (τ.h + τ.s + (τ.h + τ.l + τ.ρ + τ.P) - τ.h / 2 + 1,
    τ.t + (τ.h + τ.s + (τ.P + τ.e) + τ.P - 1 - (0 + 0)) + 1)

def trailW (τ : Tup) : ℕ × ℕ :=
  (τ.h + τ.s + (τ.h + τ.l + τ.ρ + 3) - τ.h / 3 + 1, τ.t + (τ.h + τ.s + 3) + 1)

def vOK (x : Tup × GD × List (ℕ × ℕ)) : Bool :=
  x.2.2.all fun w => decide (scT x.1 w.1 w.2 = x.2.1.d) &&
    (if vKind x.1 = 0 then decide (w = trailW x.1)
     else if vKind x.1 = 1 then decide (w = (5, 4 + x.1.t))
     else if vKind x.1 = 3 then decide (w = lW x.1) &&
       okB (vecL (x.1.h + x.1.ρ) x.1.h x.1.l (x.1.h - 0) (x.1.h / 2)) &&
       okB ((Scr.cutV (x.1.P + x.1.e) x.1.P (x.1.P - 1 - 0) true).map (· - ((0 : ℕ) : ℤ)))
     else if vKind x.1 = 4 then decide (w = eW x.1)
     else if vKind x.1 = 5 then decide (w = aW x.1) &&
       okB ((List.range (x.1.h + 1)).map (fun j : ℕ => (j : ℤ) - ((x.1.h / 2 : ℕ) : ℤ))) &&
       decide (x.1.P + x.1.e + x.1.h / 2 + 1 ≤ x.1.h + 1 + (x.1.h + 1))
     else if vKind x.1 = 6 then decide (w = nW x.1)
     else if vKind x.1 = 7 then decide (w = tW x.1)
     else true)

theorem vList_ok : vTabList.all vOK = true := by decide +kernel

/-- The virtual widths without a construction here. -/
def vEx : List (Tup × ℕ × ℕ) :=
  vTabList.flatMap fun x => if vKind x.1 = 2 then x.2.2.map (fun w => (x.1, w.1, w.2)) else []

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- **[F] Lemma `trailing`** as a terminal saving `⌊h/3⌋ + 2` (`rates`, V2). -/
theorem trail_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hP : (tupOf T u).P = 3) (he : (tupOf T u).e = 0) (hh : 1 ≤ (tupOf T u).h) :
    ∃ A B, Sav T col u .term A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta =
      Scr.formula (tupOf T u) + 6 * (((tupOf T u).h / 3 + 2 : ℕ) : ℤ) := by
  refine ⟨_, _, trailT T col hcol u (b := (tupOf T u).h / 3) hP he hh (by omega)
    (Scr.ord_ok (by omega) (by omega) (by omega)), ?_⟩
  rw [sc_eq]
  have := scT_eq (tupOf T u) (b := (tupOf T u).h / 3) (S := (tupOf T u).h / 3 + 2) (by omega)
    (by omega)
  convert this using 2 <;> omega

theorem trail_virt (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) (hP : (tupOf T u).P = 3) (he : (tupOf T u).e = 0)
    (hh : 1 ≤ (tupOf T u).h) : Virt T col u (trailW (tupOf T u)).1 (trailW (tupOf T u)).2 :=
  (virt_of_uprof T col hcol hs (trailT T col hcol u (b := (tupOf T u).h / 3) hP he hh (by omega)
    (Scr.ord_ok (by omega) (by omega) (by omega)))).1

/-- **`wd_V`** of SFScreen (`clsOf`, `wdTab` unfolded), given the rows `vEx`. -/
theorem wdV_all (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hV : ∀ x ∈ vEx, tupOf T u = x.1 → Virt T col u x.2.1 x.2.2)
    {c : GD} (hc : (tab.find? fun e => e.τ == tupOf T u).map Ent.c = some c) (hg : c.g = .V)
    {a b : ℕ} (hab : (a, b) ∈ ((tab.find? fun e => e.τ == tupOf T u).map Ent.w).getD []) :
    Virt T col u a b ∧ sc T u a b (tupOf T u).eta = c.d := by
  cases hf : tab.find? (fun e => e.τ == tupOf T u) with
  | none => simp [hf] at hc
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hτ : e.τ = tupOf T u := by simpa using List.find?_some hf
    simp only [hf, Option.map_some, Option.some.injEq, Option.getD_some] at hc hab
    subst hc
    have hm := tab_vmem he hg
    have hok := List.all_eq_true.1 vList_ok _ hm
    simp only [vOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hsc, hk⟩ := hok _ hab
    simp only at hsc hk
    refine ⟨?_, by rw [sc_eq, ← hτ]; exact hsc⟩
    have hs : 0 < e.τ.s := by
      simp only [vTabList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h <;> rw [h.1] <;> decide
    rw [hτ] at hs hk
    by_cases k0 : vKind (tupOf T u) = 0
    · rw [if_pos k0] at hk
      have hw := of_decide_eq_true hk
      have c0 : (tupOf T u).P = 3 ∧ (tupOf T u).e = 0 ∧ 1 ≤ (tupOf T u).h := by
        by_contra hc; unfold vKind at k0; rw [if_neg hc] at k0; split_ifs at k0
      obtain ⟨hP, he0, hh⟩ := c0
      rw [Prod.mk.injEq] at hw
      rw [hw.1, hw.2]
      exact trail_virt T col hcol u hs hP he0 hh
    by_cases k1 : vKind (tupOf T u) = 1
    · rw [if_neg k0, if_pos k1] at hk
      have hw := of_decide_eq_true hk
      rw [Prod.mk.injEq] at hw
      have c1 : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
          (tupOf T u).ρ) = (1, 1, 1, 0, 0, 1) := by
        by_contra hc; unfold vKind at k1; split_ifs at k1 <;> omega
      have h := (double_sav T col hcol u c1).1
      unfold Sav at h
      rw [hw.1, hw.2, show 4 + (tupOf T u).t = 3 + (tupOf T u).t + 1 by omega]
      exact h
    by_cases k3 : vKind (tupOf T u) = 3
    · rw [if_neg k0, if_neg k1, if_pos k3] at hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨⟨hw, o1⟩, o2⟩ := hk
      have c3 : (tupOf T u).P = 1 ∧ (tupOf T u).l = 1 ∧ 2 ≤ (tupOf T u).h := by
        unfold vKind at k3
        split_ifs at k3 with a b c <;> first | exact c | omega
      have hU := lsav_uprof T col hcol u (g := 0) (b := (tupOf T u).h / 2) (c := 0) (by omega)
        (by omega) (by omega) (okB_sound o1) (okB_sound o2)
      simp only [lW, Prod.mk.injEq] at hw
      rw [hw.1, hw.2]
      exact (virt_of_uprof T col hcol hs hU).1
    by_cases k4 : vKind (tupOf T u) = 4
    · rw [if_neg k0, if_neg k1, if_neg k3, if_pos k4] at hk
      have hw := of_decide_eq_true hk
      have c4 : (tupOf T u).P = 4 ∧ (tupOf T u).e = 0 := by
        unfold vKind at k4
        split_ifs at k4 with a b c d <;> first | exact d | omega
      simp only [eW, Prod.mk.injEq] at hw
      rw [hw.1, hw.2]
      exact (virt_of_uprof T col hcol hs (earlyT T col hcol u c4.1 c4.2)).1
    by_cases k5 : vKind (tupOf T u) = 5
    · rw [if_neg k0, if_neg k1, if_neg k3, if_neg k4, if_pos k5] at hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨⟨hw, o1⟩, o2⟩ := hk
      have c5 : (tupOf T u).P = 1 ∧ (tupOf T u).s = 1 ∧ (tupOf T u).l = 0 ∧ (tupOf T u).ρ = 0 ∧
          2 ≤ (tupOf T u).h ∧ (tupOf T u).h % 2 = 0 := by
        unfold vKind at k5
        split_ifs at k5 with a b c d f <;> first | exact f | omega
      have hU := armsT T col hcol u (b := (tupOf T u).h / 2) c5.1 c5.2.1 (by omega) (by omega)
        o2 (okB_sound o1)
      simp only [aW, Prod.mk.injEq] at hw
      rw [hw.1, hw.2]
      exact (virt_of_uprof T col hcol hs hU).1
    by_cases k6 : vKind (tupOf T u) = 6
    · rw [if_neg k0, if_neg k1, if_neg k3, if_neg k4, if_neg k5, if_pos k6] at hk
      have hw := of_decide_eq_true hk
      have c6 : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).l, (tupOf T u).ρ) =
          (1, 1, 1, 0, 0) := by
        unfold vKind at k6
        split_ifs at k6 with a b c d f g <;> first | exact g | omega
      simp only [nW, Prod.mk.injEq] at hw
      rw [hw.1, hw.2]
      exact (virt_of_uprof T col hcol hs (n2T T col hcol u c6)).1
    by_cases k7 : vKind (tupOf T u) = 7
    · rw [if_neg k0, if_neg k1, if_neg k3, if_neg k4, if_neg k5, if_neg k6, if_pos k7] at hk
      have hw := of_decide_eq_true hk
      have c7 : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).l, (tupOf T u).ρ) =
          (0, 2, 2, 0, 0) := by
        unfold vKind at k7
        split_ifs at k7 with a b c d f g i <;> first | exact i | omega
      simp only [tW, Prod.mk.injEq] at hw
      rw [hw.1, hw.2]
      exact (virt_of_uprof T col hcol hs (t9T T col hcol u c7)).1
    · have k2 : vKind e.τ = 2 := by
        rw [hτ]; have := vKind_cases (tupOf T u); omega
      exact hV _ (List.mem_flatMap.2 ⟨_, hm, by rw [if_pos k2]; exact List.mem_map.2 ⟨_, hab, rfl⟩⟩)
        hτ.symm

end Tree

end SevenFifths
