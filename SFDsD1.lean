import SFMax

/-!
# [R] Theorem 1: the second part (`source-18b/shiftswork/proof.tex` l.128–147)

`stageD`: the centres of the second part take first positions from lists
`x < W`, `lo ≤ x + p j < U`, `x + p j ∉ Z` (lo = `S₀`), distinct with distinct sums, chosen by the
first list test and then with maximal total; the vacancy rule of l.191–203.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace DsD

/-- Admissible second-part positions. -/
def SecOK (lo U W n : ℕ) (Z : Finset ℕ) (p y : ℕ → ℕ) : Prop :=
  (∀ j < n, y j < W ∧ lo ≤ y j + p j ∧ y j + p j < U ∧ y j + p j ∉ Z) ∧
  (∀ j < n, ∀ j' < n, j ≠ j' → y j ≠ y j' ∧ y j + p j ≠ y j' + p j')

/-- The candidate list of a second-part centre. -/
def secList (lo U W : ℕ) (Z : Finset ℕ) (pj : ℕ) : Finset ℕ :=
  (range W).filter fun x => lo ≤ x + pj ∧ x + pj < U ∧ x + pj ∉ Z

theorem stageD {lo U W n : ℕ} {Z : Finset ℕ} {p : ℕ → ℕ} {d : List ℤ} (hd : Scr.ListOK d)
    (hdl : d.length = n) (hS : ∀ j < n, (n : ℤ) + d.getD j 0 ≤ #(secList lo U W Z (p j))) :
    ∃ y : ℕ → ℕ, SecOK lo U W n Z p y ∧
      ∀ c < n, ∀ e < n, y e ≤ y c → (∀ e' < n, y e' ≤ y c → p e' ≤ p e) →
        ∀ X, y c < X → X < W → (∀ j < n, y j ≠ X) → X + p e < U →
          X + p e ∈ Z ∨ ∃ e' < n, y c < y e' ∧ y e' + p e' = X + p e := by
  classical
  obtain ⟨y0, hy0, hy0i⟩ := Stage.list_pick hd hdl _ p hS
  have ok0 : SecOK lo U W n Z p y0 := ⟨fun j hj => by
      have h1 := hy0 j hj
      simp only [secList, mem_filter, mem_range] at h1
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2⟩, hy0i⟩
  set Q : ℕ → Prop := fun t => ∃ y, SecOK lo U W n Z p y ∧ ∑ j ∈ range n, y j = t
  have hQ : ∀ y, SecOK lo U W n Z p y → Q (∑ j ∈ range n, y j) ∧
      ∑ j ∈ range n, y j ≤ n * W := fun y hy => ⟨⟨y, hy, rfl⟩, by
    have : ∑ j ∈ range n, y j ≤ ∑ _j ∈ range n, W :=
      sum_le_sum fun j hj => ((hy.1 j (mem_range.1 hj)).1).le
    simpa using this⟩
  obtain ⟨y, hy, hys⟩ : Q (Nat.findGreatest Q (n * W)) :=
    Nat.findGreatest_spec (hQ y0 ok0).2 (hQ y0 ok0).1
  have hymax : ∀ y', SecOK lo U W n Z p y' → ∑ j ∈ range n, y' j ≤ ∑ j ∈ range n, y j :=
    fun y' hy' => hys ▸ Nat.le_findGreatest (hQ y' hy').2 (hQ y' hy').1
  refine ⟨y, hy, fun c hc e he hec hv X hX1 hX2 hvac hXU => ?_⟩
  by_contra hcon
  simp only [not_or, not_exists, not_and] at hcon
  set y' := Function.update y e X with hy'
  have hy'e : y' e = X := by simp [hy']
  have hy'j : ∀ j, j ≠ e → y' j = y j := fun j hj => by simp [hy', hj]
  have ok' : SecOK lo U W n Z p y' := by
    refine ⟨fun j hj => ?_, fun j hj j' hj' hne => ?_⟩
    · by_cases hje : j = e
      · subst hje; rw [hy'e]
        have := (hy.1 j hj).2.1
        exact ⟨hX2, by omega, hXU, hcon.1⟩
      · rw [hy'j j hje]; exact hy.1 j hj
    · have key : ∀ j < n, j ≠ e → y j ≠ X ∧ y j + p j ≠ X + p e := by
        intro j hj hje
        refine ⟨hvac j hj, fun h => ?_⟩
        by_cases hle : y j ≤ y c
        · have := hv j hj hle; omega
        · exact hcon.2 j hj (by omega) h
      by_cases hje : j = e
      · subst hje; rw [hy'e, hy'j j' (Ne.symm hne)]
        have := key j' hj' (Ne.symm hne); exact ⟨fun h => this.1 h.symm, fun h => this.2 h.symm⟩
      · by_cases hje' : j' = e
        · subst hje'; rw [hy'e, hy'j j hje]; exact key j hj hje
        · rw [hy'j j hje, hy'j j' hje']; exact hy.2 j hj j' hj' hne
  have hlt : ∑ j ∈ range n, y j < ∑ j ∈ range n, y' j := by
    refine sum_lt_sum (fun j _ => ?_) ⟨e, mem_range.2 he, by rw [hy'e]; omega⟩
    by_cases hje : j = e
    · subst hje; rw [hy'e]; omega
    · rw [hy'j j hje]
  have := hymax y' ok'
  omega

end DsD

end SevenFifths
