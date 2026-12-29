import SFScWdR
import SFScZero

/-!
# `wd_F`: scores of all `F` widths, and the `s = 0` widths by `s0_sav` at `b = ⌊h/3⌋`

Chunked table checks (`f0ok`): every `F` width has score `d`; for `s = 0` the width is
`(h + T - ⌊h/3⌋ + 1, t + h)` with `h ≥ 1` (`[F]` l.1627–1637, `[D]` Lemma 7).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

def f0ok (e : Ent) : Bool :=
  e.c.g != .F || (e.w.all fun w => decide (scT e.τ w.1 w.2 = e.c.d)) &&
    (e.τ.s != 0 || (decide (1 ≤ e.τ.h) && e.w.all fun w =>
      decide (w = (e.τ.h + (e.τ.h + e.τ.l + e.τ.ρ) - e.τ.h / 3 + 1, e.τ.t + e.τ.h))))

theorem f0_0 : tab0.all f0ok = true := by decide +kernel
theorem f0_1 : tab1.all f0ok = true := by decide +kernel
theorem f0_2 : tab2.all f0ok = true := by decide +kernel
theorem f0_3 : tab3.all f0ok = true := by decide +kernel
theorem f0_4 : tab4.all f0ok = true := by decide +kernel
theorem f0_5 : tab5.all f0ok = true := by decide +kernel
theorem f0_6 : tab6.all f0ok = true := by decide +kernel
theorem f0_7 : tab7.all f0ok = true := by decide +kernel
theorem f0_8 : tab8.all f0ok = true := by decide +kernel
theorem f0_9 : tab9.all f0ok = true := by decide +kernel
theorem f0_10 : tab10.all f0ok = true := by decide +kernel
theorem f0_11 : tab11.all f0ok = true := by decide +kernel

theorem f0_tab {e : Ent} (he : e ∈ tab) : f0ok e = true := by
  simp only [tab, List.mem_append] at he
  rcases he with ((((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he
  · exact List.all_eq_true.1 f0_0 e he
  · exact List.all_eq_true.1 f0_1 e he
  · exact List.all_eq_true.1 f0_2 e he
  · exact List.all_eq_true.1 f0_3 e he
  · exact List.all_eq_true.1 f0_4 e he
  · exact List.all_eq_true.1 f0_5 e he
  · exact List.all_eq_true.1 f0_6 e he
  · exact List.all_eq_true.1 f0_7 e he
  · exact List.all_eq_true.1 f0_8 e he
  · exact List.all_eq_true.1 f0_9 e he
  · exact List.all_eq_true.1 f0_10 e he
  · exact List.all_eq_true.1 f0_11 e he

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- Scores of the `F` widths, and the `s = 0` widths. -/
theorem ds_wdF0 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {c : GD} (hc : (tab.find? fun e => e.τ == tupOf T u).map Ent.c = some c) (hg : c.g = .F)
    {a b : ℕ} (hab : (a, b) ∈ ((tab.find? fun e => e.τ == tupOf T u).map Ent.w).getD []) :
    sc T u a b (tupOf T u).eta = c.d ∧
      ((tupOf T u).s = 0 → Cont T col u (fun _ => True) true a b) := by
  cases hf : tab.find? (fun e => e.τ == tupOf T u) with
  | none => simp [hf] at hc
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hτ : e.τ = tupOf T u := by simpa using List.find?_some hf
    simp only [hf, Option.map_some, Option.some.injEq, Option.getD_some] at hc hab
    subst hc
    have hok := f0_tab he
    unfold f0ok at hok
    simp only [hg, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hok
    obtain ⟨h1, h2⟩ := hok
    refine ⟨by rw [sc_eq, ← hτ]; exact h1 _ hab, fun hs => ?_⟩
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact absurd (hτ ▸ hs) h2
    have hw := h3 _ hab
    rw [hτ] at h2 hw
    simp only [Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hS := (s0_sav T col hcol u hs (b := (tupOf T u).h / 3) (by omega)
      (Scr.ord_ok (by omega) (by omega) (by omega))).1
    have e2 : (tupOf T u).t + ((tupOf T u).h - 1) + 1 = (tupOf T u).t + (tupOf T u).h := by omega
    have hC : Cont T col u (fun _ => True) true
        ((tupOf T u).h + ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) - (tupOf T u).h / 3 + 1)
        ((tupOf T u).t + ((tupOf T u).h - 1) + 1) := hS
    rwa [e2] at hC

end Tree

end SevenFifths
