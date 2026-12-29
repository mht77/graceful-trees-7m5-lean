import SFRates

/-!
# `real_ratesG`: glue (`Scr.rates` second component)

`rates.G = max(F, 1 + ⌊s/3⌋ + w)` when `h = T = 0` and (`s = 1, P ≤ 2` or `s ≥ 2, s ≠ 3`)
([A] Lemma 6, `source-18b/arc/proof.tex` l.575–655), and `max(·, 1)` at `(0,1,2,0,1,0)` ([F]
Lemma `mixed`, `source-18b/fifth/proof.tex` l.234–311). The `F` part is `ratesF_sav`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Scr

theorem ratesG_eq (τ : Tup) : (rates τ).2.1 =
    let G1 := if τ.h = 0 ∧ τ.h + τ.l + τ.ρ = 0 ∧ (τ.s = 1 ∧ τ.P ≤ 2 ∨ τ.s ≥ 2 ∧ τ.s ≠ 3) then
      max (rates τ).1 ((1 + τ.s / 3 + (τ.P - τ.e) / 3 : ℕ) : ℤ) else (rates τ).1
    if (τ.h, τ.s, τ.P, τ.e, τ.l, τ.ρ) = (0, 1, 2, 0, 1, 0) then max G1 1 else G1 := rfl

theorem ratesG_cases (τ : Tup) : (rates τ).2.1 = (rates τ).1 ∨
    ((τ.h = 0 ∧ τ.h + τ.l + τ.ρ = 0 ∧ (τ.s = 1 ∧ τ.P ≤ 2 ∨ τ.s ≥ 2 ∧ τ.s ≠ 3)) ∧
      (rates τ).2.1 = ((1 + τ.s / 3 + (τ.P - τ.e) / 3 : ℕ) : ℤ)) ∨
    ((τ.h, τ.s, τ.P, τ.e, τ.l, τ.ρ) = (0, 1, 2, 0, 1, 0) ∧ (rates τ).2.1 = 1) := by
  rw [ratesG_eq]
  dsimp only
  split_ifs with h1 h2 h2
  · rcases max_choice (max (rates τ).1 ((1 + τ.s / 3 + (τ.P - τ.e) / 3 : ℕ) : ℤ)) 1 with e | e <;>
      rw [e]
    · rcases max_choice (rates τ).1 ((1 + τ.s / 3 + (τ.P - τ.e) / 3 : ℕ) : ℤ) with e' | e' <;>
        rw [e']
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h2, rfl⟩)
    · exact Or.inr (Or.inr ⟨h1, rfl⟩)
  · rcases max_choice (rates τ).1 1 with e | e <;> rw [e]
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨h1, rfl⟩)
  · rcases max_choice (rates τ).1 ((1 + τ.s / 3 + (τ.P - τ.e) / 3 : ℕ) : ℤ) with e' | e' <;>
      rw [e']
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h2, rfl⟩)
  · exact Or.inl rfl

end Scr

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- An ordinary saving `v`. -/
def OSav (u : V) (v : ℤ) : Prop :=
  ∃ A B, Sav T col u .ord A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * v

/-- **`real_ratesG` from its two extra constructions** (SFScreen statement, `Real` unfolded). -/
theorem ratesG_glue (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s)
    (hA : (tupOf T u).h = 0 ∧ (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = 0 ∧
      ((tupOf T u).s = 1 ∧ (tupOf T u).P ≤ 2 ∨ (tupOf T u).s ≥ 2 ∧ (tupOf T u).s ≠ 3) →
      OSav T col u ((1 + (tupOf T u).s / 3 + ((tupOf T u).P - (tupOf T u).e) / 3 : ℕ) : ℤ))
    (hC : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (0, 1, 2, 0, 1, 0) → OSav T col u 1) :
    ∃ A B, Sav T col u .ord A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta =
      Scr.formula (tupOf T u) + 6 * (Scr.rates (tupOf T u)).2.1 ∧ (Kind.ord = .virt → 1 ≤ A) := by
  have fin : ∀ v, OSav T col u v → (Scr.rates (tupOf T u)).2.1 = v → ∃ A B, Sav T col u .ord A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta =
        Scr.formula (tupOf T u) + 6 * (Scr.rates (tupOf T u)).2.1 ∧ (Kind.ord = .virt → 1 ≤ A) := by
    rintro v ⟨A, B, hS, hsc⟩ rfl
    exact ⟨A, B, hS, hsc, by simp⟩
  rcases Scr.ratesG_cases (tupOf T u) with e | ⟨h, e⟩ | ⟨h, e⟩
  · obtain ⟨A, B, hf, -, hsc⟩ := ratesF_sav T col hcol u hs (le_refl (tupOf T u).t)
    rw [Scr.wt_self] at hsc
    have ho : Sav T col u .ord A B := fun x hx ok σ A1 B1 hσ hp => hf x hx ok σ A1 B1 hσ
      (hp.mono (fun _ _ _ h => by simp at h) (fun _ => le_rfl) (fun _ => le_rfl))
    exact fin _ ⟨A, B, ho, hsc⟩ e
  · exact fin _ (hA h) e
  · exact fin _ (hC h) e

end Tree

end SevenFifths
