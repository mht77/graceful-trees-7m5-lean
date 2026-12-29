import SFRates

/-!
# `P ≥ 40` (`source-18b/zerolists/proof.tex` Theorem 4), the cases covered by the rates of [F]

`h ≥ P` with `E ≥ 5` (first choice of (old)) and `12 ≤ h < P` (second choice of (old)) are both
terms of `Scr.rates`, hence realised by `ratesF_sav`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Scr

theorem min3_cases (a c d : ℕ) : min a (min c d) = a ∨ min a (min c d) = c ∨ min a (min c d) = d := by
  omega

theorem cutP_arith (τ : Tup) (hP : 40 ≤ τ.P) (hs : 1 ≤ τ.s) (hsP : τ.s ≤ τ.P) (hl : τ.l ≤ τ.s)
    (hc : (τ.P ≤ τ.h ∧ 5 ≤ τ.t + τ.l + τ.ρ + τ.e) ∨ (12 ≤ τ.h ∧ τ.h < τ.P)) :
    8 ≤ formula τ + 6 * (rates τ).1 := by
  have hF0 := rates_F0_le τ
  have h2 := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hF0)
  have h3 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hF0)
  generalize hS2 : τ.h / 3 + min (τ.P - 1) (min ((τ.P - 1 + (τ.h - 2 * (τ.h / 3))) / 2)
    (τ.P / 3 + (τ.h - 2 * (τ.h / 3)))) = S2 at h2
  generalize hS3 : (τ.s - τ.l) / 3 + min (τ.P - 1) (min ((τ.P - 1 + (τ.h + 1) / 2) / 2)
    ((τ.P - τ.e) / 3 + (τ.h + 1) / 2)) = S3 at h3
  generalize hF : (rates τ).1 = F at h2 h3
  have hf : formula τ = 4 - 2 * (τ.s : ℤ) + 2 * (((τ.e + τ.l + τ.ρ + τ.t : ℕ) : ℤ) -
      ((τ.h + τ.P : ℕ) : ℤ)) := by
    unfold formula; simp only; rw [if_pos (Or.inl (by omega))]; ring
  rw [hf]
  rcases hc with ⟨hhP, hE⟩ | ⟨hh, hhP⟩
  · have k : τ.h + 2 * τ.P ≤ 3 * S2 + 3 := by
      rw [← hS2]
      rcases min3_cases (τ.P - 1) ((τ.P - 1 + (τ.h - 2 * (τ.h / 3))) / 2)
        (τ.P / 3 + (τ.h - 2 * (τ.h / 3))) with e | e | e <;> rw [e] <;> omega
    push_cast
    omega
  · have k : τ.h + τ.P + 4 ≤ 3 * (S3 - (τ.s - τ.l) / 3) + τ.e ∧ (τ.s - τ.l) / 3 ≤ S3 := by
      rw [← hS3]
      rcases min3_cases (τ.P - 1) ((τ.P - 1 + (τ.h + 1) / 2) / 2)
        ((τ.P - τ.e) / 3 + (τ.h + 1) / 2) with e | e | e <;> rw [e] <;> omega
    push_cast
    omega

end Scr

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- `cut_P` (SFScreen, `Real` unfolded) in the cases `h ≥ P, E ≥ 5` and `12 ≤ h < P`. -/
theorem cut_P_rates (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) (hP : 40 ≤ (tupOf T u).P)
    (hc : ((tupOf T u).P ≤ (tupOf T u).h ∧
        5 ≤ (tupOf T u).t + (tupOf T u).l + (tupOf T u).ρ + (tupOf T u).e) ∨
      (12 ≤ (tupOf T u).h ∧ (tupOf T u).h < (tupOf T u).P)) :
    ∃ d, 8 ≤ d ∧
      (∃ A B, Sav T col u .forced A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta = d ∧
        (Kind.forced = .virt → 1 ≤ A)) ∧
      (∃ A B, Sav T col u .term A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta = d ∧
        (Kind.term = .virt → 1 ≤ A)) := by
  have hv := tup_valid' T u
  obtain ⟨A, B, hf, ht, hsc⟩ := ratesF_sav T col hcol u hs (le_refl (tupOf T u).t)
  rw [Scr.wt_self] at hsc
  exact ⟨_, Scr.cutP_arith _ hP hs hv.1 hv.2.1 hc, ⟨A, B, hf, hsc, by simp⟩,
    ⟨A, B, ht, hsc, by simp⟩⟩

end Tree

end SevenFifths
