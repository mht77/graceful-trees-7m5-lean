import SFDsH2
import SFDsHW

/-!
# Assembly of the reduced `real_high` (`work/desc/WireH.lean`, `RealHighH`)

`RealD` is `SFScreen.Real` verbatim (this file must not import `SFScreen`). The shapes with no
mixed parent are proved here (`h1_sav`, `h2_sav`, `t9_sav`), the terminal member of
`(0, 2, 2, 0, 1, 0, t)` by `v4T`; the rest are the hypotheses `TermRest`, `VirtRest`.
-/

open Finset PairedSurplus

namespace SevenFifths

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- `SFScreen.Real`. -/
def RealD (u : V) (k : Kind) (d : ℤ) : Prop :=
  ∃ A B, Sav T col u k A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta = d ∧ (k = .virt → 1 ≤ A)

/-- Terminal `formula + 6` for the shapes with a mixed parent other than `(0, 2, 2, 0, 1, 0)`. -/
def TermRest : Prop := ∀ u, T.HtGe 3 u → Scr.HighT (tupOf T u) → 1 ≤ (tupOf T u).l →
  ¬ ((tupOf T u).e = 0 ∧ (tupOf T u).l = 1 ∧ (tupOf T u).ρ = 0) →
  RealD T col u .term (Scr.formula (tupOf T u) + 6)

/-- Virtual `formula + 12` for the shapes with a mixed parent. -/
def VirtRest : Prop := ∀ u, T.HtGe 3 u → Scr.HighT (tupOf T u) → 1 ≤ (tupOf T u).l →
  Scr.formula (tupOf T u) ≤ 0 → RealD T col u .virt (Scr.formula (tupOf T u) + 12)

theorem real_highD (hTR : TermRest T col) (hVR : VirtRest T col)
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hH : Scr.HighT (tupOf T u)) :
    (Scr.formula (tupOf T u) ≤ 0 → RealD T col u .virt (Scr.formula (tupOf T u) + 12)) ∧
      RealD T col u .term (Scr.formula (tupOf T u) + 6) := by
  have hv := tup_valid' T u
  obtain ⟨hs, hP, hh, hT, he⟩ := hH
  rcases Nat.eq_zero_or_pos (tupOf T u).l with hl | hl
  · have hρ : (tupOf T u).ρ = 0 := hv.2.2.2 (by omega)
    have hterm : RealD T col u .term (Scr.formula (tupOf T u) + 6) := by
      obtain ⟨A, B, hS, hd⟩ := t9_sav T col hcol u (by simp only [Prod.mk.injEq]; omega)
      exact ⟨A, B, hS, by rw [hd]; norm_num, fun h => by cases h⟩
    refine ⟨fun _ => ?_, hterm⟩
    rcases (show (tupOf T u).e = 0 ∨ (tupOf T u).e = 1 by omega) with e0 | e1
    · obtain ⟨hS, hd⟩ := h1_sav T col hcol u hh hs hP e0 hl hρ
      exact ⟨_, _, hS, hd, fun _ => by omega⟩
    · obtain ⟨hS, hd⟩ := h2_sav T col hcol u hh hs hP e1 hl hρ
      exact ⟨_, _, hS, hd, fun _ => by omega⟩
  · refine ⟨hVR u hu ⟨hs, hP, hh, hT, he⟩ hl, ?_⟩
    by_cases h3 : (tupOf T u).e = 0 ∧ (tupOf T u).l = 1 ∧ (tupOf T u).ρ = 0
    · obtain ⟨e0, l1, ρ0⟩ := h3
      have hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
          (tupOf T u).ρ) = (0, 2, 2, 0, 1, 0) := by simp only [Prod.mk.injEq]; omega
      refine ⟨_, _, v4T T col hcol u hτ, ?_, fun h => by cases h⟩
      rw [sc_eq]
      have := scT_eq (tupOf T u) (b := 1) (S := 1) (by omega) (by omega)
      convert this using 2 <;> (try simp only [hs, hP, hh, e0, l1, ρ0]) <;> omega
    · exact hTR u hu ⟨hs, hP, hh, hT, he⟩ hl h3

end SevenFifths
