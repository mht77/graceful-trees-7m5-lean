import SFScW

/-!
# Lower bounds for the screen checkers

One-sided bounds on `fsc`, `generic`, `cutR`, `pureR` from certificates (a single `okL` call per
`downOK` bound), used by the generated screen chunks.
-/

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Scr

theorem downOK_ge {d : List ℤ} {u : ℕ} :
    ∀ {k : ℕ}, u ≤ k → (u = 0 ∨ okL (d.map (· - (u : ℤ))) = true) → u ≤ downOK d k
  | 0, hu, _ => by omega
  | k + 1, hu, h => by
    unfold downOK
    split_ifs with hk
    · exact hu
    · rcases Nat.lt_or_ge u (k + 1) with hl | hl
      · exact downOK_ge (by omega) h
      · have : u = k + 1 := by omega
        subst this
        rcases h with h | h
        · omega
        · exact absurd h hk

theorem fsc_ge_F (τ : Tup) : formula τ + 6 * (rates τ).1 ≤ fsc τ := by
  unfold fsc
  simp only
  split_ifs <;> simp only [le_max_iff, le_refl, true_or, le_max_left] <;> omega

theorem fsc_ge_gen (τ : Tup) : min 8 (formula τ + 6 * (generic τ : ℤ)) ≤ fsc τ := by
  have hF := fsc_ge_F τ
  unfold fsc at hF ⊢
  simp only at hF ⊢
  have hm : (generic τ : ℤ) ≤ ((max (generic τ) (sp τ) : ℕ) : ℤ) := by exact_mod_cast le_max_left _ _
  split_ifs at hF ⊢ <;> simp only [le_max_iff, min_le_iff] at hF ⊢ <;> omega

theorem fsc_ge_sp (τ : Tup) : min 8 (formula τ + 6 * (sp τ : ℤ)) ≤ fsc τ := by
  have hF := fsc_ge_F τ
  unfold fsc at hF ⊢
  simp only at hF ⊢
  have hm : (sp τ : ℤ) ≤ ((max (generic τ) (sp τ) : ℕ) : ℤ) := by exact_mod_cast le_max_right _ _
  split_ifs at hF ⊢ <;> simp only [le_max_iff, min_le_iff] at hF ⊢ <;> omega

theorem fsc_ge_desc (τ : Tup) (h : trydesc τ (Int.fdiv (13 - formula τ) 6) = true) :
    8 ≤ fsc τ := by
  have h6 := Int.fdiv_eq_ediv_of_nonneg (13 - formula τ) (by norm_num : (0 : ℤ) ≤ 6)
  unfold fsc
  simp only [h, if_true]
  rw [h6]
  split_ifs <;> (try simp only [le_max_iff]) <;> omega

theorem fsc_ge_desc1 (τ : Tup) (h : trydesc τ (Int.fdiv (13 - formula τ) 6 - 1) = true) :
    min 6 (formula τ + 6 * Int.fdiv (13 - formula τ) 6 - 6) ≤ fsc τ := by
  unfold fsc
  simp only [h, and_true]
  split_ifs <;> (try simp only [le_max_iff, min_le_iff]) <;> omega

end Scr

end SevenFifths
