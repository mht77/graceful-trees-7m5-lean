import SFScRD0
import SFScRD1
import SFScRD2
import SFScRD3
import SFScRD4
import SFScRD5
import SFScRD6
import SFScRD7
import SFScRD8
import SFScRD9
import SFScRD10
import SFScRD11

/-!
# `wd_R` from the certificates

All `R` widths of `tab` except the eleven `special` ones (`rSp`, real_sp's constructions) are
proved here; the exceptional `original` width of `(2, 1, 1, 0, 0, 0, 0)` by `excW` ([F] Lemma
3 case E, as in `exc_sav`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- The `special` widths of `tab` (`sp`; [S] Thm 1, [T] Thm 1). -/
def rSp : List (Tup × ℕ × ℕ) := rEx.tail

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- `exc_sav` with its widths explicit. -/
theorem excW (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) (hP : (tupOf T u).P = 1) (hh : (tupOf T u).h % 3 = 2)
    (hT : (tupOf T u).l + (tupOf T u).ρ = 0) (he : (tupOf T u).e = 0) :
    Cont T col u (fun _ => True) true
      (#(hch T u) + s2 T u + (#(bareG T u) + #(cents T u)) - ((tupOf T u).h / 3 + 1) + 1)
      (tLv T u + (#(hch T u) + s2 T u + #(fLv T u) + #(cents T u) - 1 - (0 + 0)) + 1) := by
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have eT : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = #(bareG T u) := (card_bareG T u).symm
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have eP' : (tupOf T u).P = #(cents T u) := rfl
  have es : s2 T u = (tupOf T u).s := rfl
  have el : #(mixd T u) = (tupOf T u).l := rfl
  have hv := tup_valid' T u
  have hsP := hv.1
  set b := (tupOf T u).h / 3 + 1 with hbdef
  have hb3 : 3 * b = #(hch T u) + 1 := by omega
  have hC := CoreP.congr (X0' := #(hch T u) + s2 T u + (#(bareG T u) + #(cents T u)) - b)
    (B' := #(hch T u) + s2 T u + #(fLv T u) + #(cents T u) - 1 - (0 + 0))
    (L' := #(hch T u) + s2 T u) (N' := #(bareG T u) + #(cents T u)) (D' := #(fLv T u))
    (lc' := fun _ => #(hch T u)) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by funext _; omega) (coreE (b := b) (by omega))
  obtain ⟨hS, -⟩ := lemma1_core T col hcol u hC (by omega)
    (enum_exc T u (by omega) (by omega) (by omega) (by omega) (by omega))
  exact cont_of_slot' T col hcol u hS

theorem exc_row (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : tupOf T u = ⟨2, 1, 1, 0, 0, 0, 0⟩) : Cont T col u (fun _ => True) true 6 5 := by
  have h := excW T col hcol u (by rw [hτ]; decide) (by rw [hτ]) (by rw [hτ]; rfl)
    (by rw [hτ]; rfl) (by rw [hτ])
  have eh : #(hch T u) = 2 := by
    have : #(hch T u) = (tupOf T u).h := rfl
    rw [this, hτ]
  have es : s2 T u = 1 := by
    have : s2 T u = (tupOf T u).s := rfl
    rw [this, hτ]
  have eT : #(bareG T u) = 2 := by rw [card_bareG T u, hτ]; rfl
  have eP : #(cents T u) = 1 := by
    have : #(cents T u) = (tupOf T u).P := rfl
    rw [this, hτ]
  have eF : #(fLv T u) = 1 := by rw [card_fLv T u, hτ]; rfl
  have et : tLv T u = 0 := by
    have : tLv T u = (tupOf T u).t := rfl
    rw [this, hτ]
  have e3 : (tupOf T u).h / 3 = 0 := by rw [hτ]; rfl
  rw [eh, es, eT, eP, eF, et, e3] at h
  exact h

/-- **`wd_R`** of SFScreen (`clsOf`, `wdTab` unfolded), given the `special` widths. -/
theorem wdR_all (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hsp : ∀ x ∈ rSp, tupOf T u = x.1 → Cont T col u (fun _ => True) true x.2.1 x.2.2)
    {c : GD} (hc : (tab.find? fun e => e.τ == tupOf T u).map Ent.c = some c) (hg : c.g = .R)
    {a b : ℕ} (hab : (a, b) ∈ ((tab.find? fun e => e.τ == tupOf T u).map Ent.w).getD []) :
    Cont T col u (fun _ => True) true a b ∧ sc T u a b (tupOf T u).eta = c.d := by
  have hex : ∀ x ∈ rEx, tupOf T u = x.1 → Cont T col u (fun _ => True) true x.2.1 x.2.2 := by
    intro x hx hτ
    rcases List.mem_cons.1 hx with rfl | hx
    · exact exc_row T col hcol u hτ
    · exact hsp x hx hτ
  cases hf : tab.find? (fun e => e.τ == tupOf T u) with
  | none => simp [hf] at hc
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hτ : e.τ = tupOf T u := by simpa using List.find?_some hf
    simp only [hf, Option.map_some, Option.some.injEq, Option.getD_some] at hc hab
    subst hc
    have fin : ∀ {es : List Ent} {rc : List RC},
        (decide (rws es = rc.map RC.key) && rc.all (rcOK rEx)) = true → e ∈ es →
        Cont T col u (fun _ => True) true a b ∧ sc T u a b (tupOf T u).eta = e.c.d := by
      intro es rc hchk hes
      obtain ⟨r, -, h1, h2, h3, h4, hok⟩ := rws_cover hchk hes hg hab
      obtain ⟨x1, x2⟩ := rc_sound T col hcol u hex hok (by rw [h1, hτ])
      rw [h2, h3] at x1 x2
      exact ⟨x1, x2.trans h4⟩
    simp only [tab, List.mem_append] at he
    rcases he with ((((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he
    · exact fin rc0_ok he
    · exact fin rc1_ok he
    · exact fin rc2_ok he
    · exact fin rc3_ok he
    · exact fin rc4_ok he
    · exact fin rc5_ok he
    · exact fin rc6_ok he
    · exact fin rc7_ok he
    · exact fin rc8_ok he
    · exact fin rc9_ok he
    · exact fin rc10_ok he
    · exact fin rc11_ok he

end Tree

end SevenFifths
