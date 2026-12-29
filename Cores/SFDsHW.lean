import SFScW

/-!
# The reduced high scores `scrH`

`scrH` is `Scr.scrW` with the `s = P = 2`, `h = 0` branch reduced to what the screen uses
(`work/desc/coord_needh.py`): terminal `formula + 6` always, virtual `formula + 12` only when
`formula ≤ 0`. `scrH_big`, `scrH_term`: the screen bounds for `scrW` imply those for `scrH`.
-/

namespace SevenFifths

namespace Scr

/-- The real_high tuples. -/
def HighT (τ : Tup) : Prop := τ.s = 2 ∧ τ.P = 2 ∧ τ.h = 0 ∧ τ.h + τ.l + τ.ρ ≤ 2 ∧ τ.e ≤ 1

instance (τ : Tup) : Decidable (HighT τ) := by unfold HighT; infer_instance

def scrH (τ : Tup) : ℤ × ℤ × ℤ × ℤ :=
  let g := formula τ
  let f := fsc τ
  let v := max (g + 6 * ratesW τ) f
  let g0 := max (g + 6 * (rates τ).2.1) f
  if τ.s = 2 ∧ τ.P = 2 ∧ τ.h = 0 ∧ τ.h + τ.l + τ.ρ ≤ 2 ∧ τ.e ≤ 1 then (f, g0, max v (g + 6), if g ≤ 0 then g + 12 else max v (g + 6))
  else if (τ.h, τ.s, τ.P, τ.e, τ.l, τ.ρ) = (1, 1, 1, 0, 0, 1) then (f, g0, v, g + 6)
  else (f, g0, v, v)

theorem scrH_fst (τ : Tup) : (scrH τ).1 = (scrW τ).1 := by
  unfold scrH scrW; simp only; split_ifs <;> rfl

theorem scrH_snd (τ : Tup) : (scrH τ).2.1 = (scrW τ).2.1 := by
  unfold scrH scrW; simp only; split_ifs <;> rfl

theorem formula_high {τ : Tup} (h : HighT τ) : formula τ = 2 * ((τ.e + τ.l + τ.ρ + τ.t : ℕ) : ℤ) - 4 := by
  obtain ⟨h1, h2, h3, -, h5⟩ := h
  unfold formula
  simp only [h1, h2, h3]
  rw [if_pos (Or.inr (by omega))]
  push_cast; ring

theorem scrH_big (τ : Tup) (h : 8 ≤ (scrW τ).2.2.2) : 8 ≤ (scrH τ).2.2.2 := by
  unfold scrH
  unfold scrW at h
  simp only at h ⊢
  by_cases hH : HighT τ
  · have hf := formula_high hH
    unfold HighT at hH
    rw [if_pos hH]
    rw [if_pos hH] at h
    simp only at h ⊢
    split_ifs with hg
    · exact h
    · exact le_max_of_le_right (by omega)
  · unfold HighT at hH
    rw [if_neg hH]
    rw [if_neg hH] at h
    exact h

theorem scrH_term (τ : Tup) (c : ℤ) (h : 4 ≤ (scrW τ).2.2.1 + c) (hc : 0 ≤ c) :
    4 ≤ (scrH τ).2.2.1 + c := by
  unfold scrH
  unfold scrW at h
  simp only at h ⊢
  by_cases hH : HighT τ
  · have hf := formula_high hH
    unfold HighT at hH
    rw [if_pos hH]
    rw [if_pos hH] at h
    simp only at h ⊢
    have m1 := le_max_right (max (formula τ + 6 * ratesW τ) (fsc τ)) (formula τ + 6)
    have m2 := le_max_left (max (formula τ + 6 * ratesW τ) (fsc τ)) (formula τ + 6)
    split_ifs at h with hx
    · exact h
    · have m3 := max_cases (max (formula τ + 6 * ratesW τ) (fsc τ)) (formula τ + 12)
      have : 1 ≤ τ.e + τ.l + τ.ρ := by omega
      rcases m3 with e | e <;> rw [e] at h <;> omega
  · unfold HighT at hH
    rw [if_neg hH]
    rw [if_neg hH] at h
    exact h

theorem scrH_trd_cases (σ : Tup) :
    (scrH σ).2.2.1 = formula σ + 6 * ratesW σ ∨ (scrH σ).2.2.1 = fsc σ ∨
    (HighT σ ∧ (scrH σ).2.2.1 = formula σ + 6) := by
  have hv : max (formula σ + 6 * ratesW σ) (fsc σ) = formula σ + 6 * ratesW σ ∨
      max (formula σ + 6 * ratesW σ) (fsc σ) = fsc σ := max_cases _ _
  unfold scrH HighT
  simp only
  split_ifs with h1 hg h2
  · rcases max_cases (max (formula σ + 6 * ratesW σ) (fsc σ)) (formula σ + 6) with e | e
    · rw [e]; rcases hv with e' | e'
      · exact Or.inl e'
      · exact Or.inr (Or.inl e')
    · exact Or.inr (Or.inr ⟨h1, e⟩)
  · rcases max_cases (max (formula σ + 6 * ratesW σ) (fsc σ)) (formula σ + 6) with e | e
    · rw [e]; rcases hv with e' | e'
      · exact Or.inl e'
      · exact Or.inr (Or.inl e')
    · exact Or.inr (Or.inr ⟨h1, e⟩)
  all_goals rcases hv with e' | e'
  all_goals first | exact Or.inl e' | exact Or.inr (Or.inl e')

theorem scrH_fth_cases (σ : Tup) :
    (HighT σ ∧ formula σ ≤ 0 ∧ (scrH σ).2.2.2 = formula σ + 12) ∨
    ((σ.h, σ.s, σ.P, σ.e, σ.l, σ.ρ) = (1, 1, 1, 0, 0, 1) ∧ (scrH σ).2.2.2 = formula σ + 6) ∨
    (scrH σ).2.2.2 = formula σ + 6 * ratesW σ ∨ (scrH σ).2.2.2 = fsc σ ∨
    (HighT σ ∧ (scrH σ).2.2.2 = formula σ + 6) := by
  have hv : max (formula σ + 6 * ratesW σ) (fsc σ) = formula σ + 6 * ratesW σ ∨
      max (formula σ + 6 * ratesW σ) (fsc σ) = fsc σ := max_cases _ _
  unfold scrH HighT
  simp only
  split_ifs with h1 hg h2
  · exact Or.inl ⟨h1, hg, rfl⟩
  · rcases max_cases (max (formula σ + 6 * ratesW σ) (fsc σ)) (formula σ + 6) with e | e
    · rw [e]; rcases hv with e' | e'
      · exact Or.inr (Or.inr (Or.inl e'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl e')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, e⟩)))
  · exact Or.inr (Or.inl ⟨h2, rfl⟩)
  · rcases hv with e' | e'
    · exact Or.inr (Or.inr (Or.inl e'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e')))

end Scr

end SevenFifths
