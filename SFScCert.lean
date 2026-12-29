import SFScEnum

/-!
# Certified lower-bound tables for `cutR` and `pureR`

A table row holds `(n, cap, u, flag)` (for `pureR`: `(s, l, u, flag)`); the entry is checked by one
`okL` call, or, when `flag` is set, by membership of the vector in a list `Hy` of vectors whose `okL`
is assumed (the coefficient-heavy ones, see NOTES-savings.md).
-/

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Scr

def okH (Hy : List (List ℤ)) (w : List ℤ) (flag : Bool) : Bool := if flag then Hy.contains w else okL w

theorem okH_sound {Hy : List (List ℤ)} (hHy : ∀ w ∈ Hy, okL w = true) {w : List ℤ} {flag : Bool}
    (h : okH Hy w flag = true) : okL w = true := by
  unfold okH at h
  split_ifs at h
  · exact hHy w (List.contains_iff_mem.1 h)
  · exact h

def cutOK (Hy : List (List ℤ)) (n m cap : ℕ) (avg : Bool) (u : ℕ) (flag : Bool) : Bool :=
  u == 0 || (!(n == 0 || m == 0) && decide (u ≤ (sumZ (cutV n m cap avg)).toNat / n) &&
    okH Hy ((cutV n m cap avg).map (· - (u : ℤ))) flag)

def pureOK (Hy : List (List ℤ)) (s l p : ℕ) (u : ℕ) (flag : Bool) : Bool :=
  u == 0 || (!(s == l) && decide (u ≤ (sumZ (pureV s l p)).toNat / p) &&
    okH Hy ((pureV s l p).map (· - (u : ℤ))) flag)

theorem cutOK_sound {Hy : List (List ℤ)} (hHy : ∀ w ∈ Hy, okL w = true) {n m cap : ℕ} {avg : Bool}
    {u : ℕ} {flag : Bool} (h : cutOK Hy n m cap avg u flag = true) : u ≤ cutR n m cap avg := by
  unfold cutOK at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rw [beq_iff_eq] at h; omega
  · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne,
      ne_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hn, hm⟩, hu⟩, hok⟩ := h
    have := okH_sound hHy hok
    unfold cutR
    rw [if_neg (by omega)]
    exact downOK_ge hu (Or.inr this)

theorem pureOK_sound {Hy : List (List ℤ)} (hHy : ∀ w ∈ Hy, okL w = true) {s l p : ℕ}
    {u : ℕ} {flag : Bool} (h : pureOK Hy s l p u flag = true) : u ≤ pureR s l p := by
  unfold pureOK at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rw [beq_iff_eq] at h; omega
  · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨hsl, hu⟩, hok⟩ := h
    have := okH_sound hHy hok
    unfold pureR
    rw [if_neg hsl]
    exact downOK_ge hu (Or.inr this)

/-- Table rows indexed by `m` (resp. `P`). -/
abbrev Row := List (ℕ × ℕ × ℕ × Bool)

def lkRow (row : Row) (a b : ℕ) : ℕ :=
  ((row.find? fun x => x.1 == a && x.2.1 == b).map fun x => x.2.2.1).getD 0

theorem lkRow_mem {row : Row} {a b : ℕ} (h : lkRow row a b ≠ 0) :
    ∃ fl, (a, b, lkRow row a b, fl) ∈ row := by
  unfold lkRow at h ⊢
  cases hf : row.find? (fun x => x.1 == a && x.2.1 == b) with
  | none => simp [hf] at h
  | some x =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨a', b', u, fl⟩ := x
    simp only at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨fl, by simpa using hm⟩

/-- The tables: `tA` rows by `m` for `cutR n m cap true` (entries `(n, cap, u, fl)`), `tB` and `tF`
rows by `m` for `cutR n m cap true / false`, `tP` rows by `p` for `pureR s l p` (entries `(s, l, u, fl)`). -/
def mkLBT (tA tB tF tP : List Row) : LBT where
  cA n m c := lkRow (tA.getD m []) n c
  cB n m c v := lkRow ((if v then tB else tF).getD m []) n c
  pu s l p := lkRow (tP.getD p []) s l

theorem mkLBT_OK {Hy : List (List ℤ)} (hHy : ∀ w ∈ Hy, okL w = true) {tA tB tF tP : List Row}
    (hA : ∀ m, (tA.getD m []).all (fun x => cutOK Hy x.1 m x.2.1 true x.2.2.1 x.2.2.2) = true)
    (hB : ∀ m, (tB.getD m []).all (fun x => cutOK Hy x.1 m x.2.1 true x.2.2.1 x.2.2.2) = true)
    (hF : ∀ m, (tF.getD m []).all (fun x => cutOK Hy x.1 m x.2.1 false x.2.2.1 x.2.2.2) = true)
    (hP : ∀ p, (tP.getD p []).all (fun x => pureOK Hy x.1 x.2.1 p x.2.2.1 x.2.2.2) = true) :
    (mkLBT tA tB tF tP).OK := by
  refine ⟨fun n m c => ?_, fun n m c v => ?_, fun s l p => ?_⟩
  · show lkRow _ n c ≤ _
    by_cases h0 : lkRow (tA.getD m []) n c = 0
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨fl, hm⟩ := lkRow_mem h0
    exact cutOK_sound hHy (List.all_eq_true.1 (hA m) _ hm)
  · show lkRow _ n c ≤ _
    by_cases h0 : lkRow ((if v then tB else tF).getD m []) n c = 0
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨fl, hm⟩ := lkRow_mem h0
    cases v
    · exact cutOK_sound hHy (List.all_eq_true.1 (hF m) _ hm)
    · exact cutOK_sound hHy (List.all_eq_true.1 (hB m) _ hm)
  · show lkRow _ s l ≤ _
    by_cases h0 : lkRow (tP.getD p []) s l = 0
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨fl, hm⟩ := lkRow_mem h0
    exact pureOK_sound hHy (List.all_eq_true.1 (hP p) _ hm)

end Scr

end SevenFifths
