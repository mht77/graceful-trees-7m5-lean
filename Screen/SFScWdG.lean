import SFScMix
import SFTable

/-!
# `wd_G` for `s > 0` (the ten ordinary irregular tuples of `tab`)

The `G` entries of `tab` are those of `gTabList` (checked per chunk). Nine have `h = T = 0` ([A]
Lemma 6, `ordA_sav`), one is the mixed tuple ([F] Lemma `mixed`, `mixC_sav`); the four `s = 0`
entries are not covered here.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- The `G` entries of `tab`. -/
def gTabList : List (Tup × GD × List (ℕ × ℕ)) :=
  [(⟨0, 1, 2, 0, 0, 0, 0⟩, .G4, [(3, 5)]), (⟨0, 1, 1, 0, 0, 0, 0⟩, .G6, [(2, 3)]),
   (⟨0, 1, 1, 1, 0, 0, 0⟩, .G6, [(2, 4)]), (⟨0, 1, 2, 0, 0, 0, 1⟩, .G6, [(3, 6)]),
   (⟨0, 1, 2, 0, 1, 0, 0⟩, .G6, [(4, 5)]), (⟨0, 1, 2, 1, 0, 0, 0⟩, .G6, [(3, 6)]),
   (⟨0, 1, 2, 2, 0, 0, 0⟩, .G6, [(3, 7)]), (⟨0, 2, 3, 0, 0, 0, 0⟩, .G6, [(5, 7)]),
   (⟨0, 2, 4, 1, 0, 0, 0⟩, .G6, [(6, 10)]), (⟨0, 2, 6, 0, 0, 0, 0⟩, .G6, [(8, 12)]),
   (⟨2, 0, 0, 0, 0, 0, 0⟩, .G6, [(4, 2)]), (⟨5, 0, 0, 0, 0, 0, 0⟩, .G6, [(9, 5)]),
   (⟨8, 0, 0, 0, 0, 0, 0⟩, .G6, [(14, 8)]), (⟨11, 0, 0, 0, 0, 0, 0⟩, .G6, [(19, 11)])]

def gTabOK (e : Ent) : Bool := e.c.g != .G || decide ((e.τ, e.c, e.w) ∈ gTabList)

theorem tab_g0 : tab0.all gTabOK = true := by decide +kernel
theorem tab_g1 : tab1.all gTabOK = true := by decide +kernel
theorem tab_g2 : tab2.all gTabOK = true := by decide +kernel
theorem tab_g3 : tab3.all gTabOK = true := by decide +kernel
theorem tab_g4 : tab4.all gTabOK = true := by decide +kernel
theorem tab_g5 : tab5.all gTabOK = true := by decide +kernel
theorem tab_g6 : tab6.all gTabOK = true := by decide +kernel
theorem tab_g7 : tab7.all gTabOK = true := by decide +kernel
theorem tab_g8 : tab8.all gTabOK = true := by decide +kernel
theorem tab_g9 : tab9.all gTabOK = true := by decide +kernel
theorem tab_g10 : tab10.all gTabOK = true := by decide +kernel
theorem tab_g11 : tab11.all gTabOK = true := by decide +kernel
theorem tab_g : tab.all gTabOK = true := by
  simp only [tab, List.all_append, tab_g0, tab_g1, tab_g2, tab_g3, tab_g4, tab_g5, tab_g6, tab_g7,
    tab_g8, tab_g9, tab_g10, tab_g11, Bool.and_self]


theorem tab_gmem {e : Ent} (he : e ∈ tab) (hg : e.c.g = .G) : (e.τ, e.c, e.w) ∈ gTabList := by
  have := List.all_eq_true.1 tab_g e he
  simp only [gTabOK, Bool.or_eq_true, bne_iff_ne, ne_eq, hg, not_true_eq_false, false_or,
    decide_eq_true_eq] at this
  exact this

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- `wd_G` of SFScreen for `s > 0` (`clsOf`, `wdTab` unfolded; `wd = wdTab` off group `F`). -/
theorem wdG_pos (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {c : GD}
    (hc : (tab.find? fun e => e.τ == tupOf T u).map Ent.c = some c) (hg : c.g = .G)
    (hs : 0 < (tupOf T u).s) {a b : ℕ}
    (hab : (a, b) ∈ ((tab.find? fun e => e.τ == tupOf T u).map Ent.w).getD []) :
    Cont T col u (fun _ => True) false a b ∧ sc T u a b (tupOf T u).eta = c.d := by
  cases hf : tab.find? (fun e => e.τ == tupOf T u) with
  | none => simp [hf] at hc
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hτ : e.τ = tupOf T u := by simpa using List.find?_some hf
    simp only [hf, Option.map_some, Option.some.injEq, Option.getD_some] at hc hab
    subst hc
    have hm := tab_gmem he hg
    have ordc : ∀ (A B : ℕ), (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = 0 →
        ((tupOf T u).s = 1 ∧ (tupOf T u).P ≤ 2 ∨ (tupOf T u).s ≥ 2 ∧ (tupOf T u).s ≠ 3) →
        A = (tupOf T u).s + (tupOf T u).P - ((tupOf T u).s / 3 + 1) →
        B = (tupOf T u).t + ((tupOf T u).s + ((tupOf T u).P + (tupOf T u).e) + (tupOf T u).P - 1 -
          ((tupOf T u).P - (tupOf T u).e) / 3) →
        Scr.formula (tupOf T u) + 6 * ((1 + (tupOf T u).s / 3 + ((tupOf T u).P - (tupOf T u).e) / 3 : ℕ) : ℤ) = e.c.d →
        Cont T col u (fun _ => True) false (A + 1) (B + 1) ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta = e.c.d := by
      intro A B h1 h2 hA hB hd
      obtain ⟨o1, o2⟩ := ordA_sav T col hcol u h1 h2
      subst hA hB
      exact ⟨o1, o2.trans hd⟩
    simp only [gTabList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rw [h3] at hab <;> simp only [List.mem_singleton, Prod.mk.injEq] at hab <;>
      obtain ⟨rfl, rfl⟩ := hab <;> rw [h1] at hτ
    all_goals first
      | (exfalso; rw [← hτ] at hs; simp at hs; done)
      | exact ordc _ _ (by rw [← hτ]; decide) (by rw [← hτ]; decide) (by rw [← hτ]; decide)
          (by rw [← hτ]; decide) (by rw [← hτ, h2]; decide)
      | (obtain ⟨m1, m2⟩ := mixC_sav T col hcol u (by rw [← hτ])
         rw [← hτ] at m1 m2
         rw [← hτ]
         exact ⟨m1, m2.trans (by rw [h2]; decide)⟩)

end Tree
end SevenFifths
