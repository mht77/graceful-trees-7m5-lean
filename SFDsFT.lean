import SFDsFRows
import SFDsDispF

/-!
# The `F` tuples with `s > 0`, `ρ = 0`: forced continuations at the table widths
(`coreW` with the words of `work/desc/frows.json`; shapes by `vs_cand`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

def fsum (A1 A2 A3 : ℕ) (v : List (List ℕ)) : Bool :=
  decide ((v.map List.length).sum = A1 ∧ (v.map fun p => p.countP (· == 0)).sum = A2 ∧
    (v.map List.sum).sum = A3)

theorem fchk0 : (sortedVecs (profU 1 1 1) 4 0).all (fun v => !(fsum 4 0 4 v) ||
    ([[[1], [1], [1], [1]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk1 : (sortedVecs (profU 2 1 1) 3 0).all (fun v => !(fsum 4 0 4 v) ||
    ([[[1], [1], [1, 1]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk2 : (sortedVecs (profU 1 1 1) 4 0).all (fun v => !(fsum 4 0 4 v) ||
    ([[[1], [1], [1], [1]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk3 : (sortedVecs (profU 1 1 4) 4 0).all (fun v => !(fsum 4 0 7 v) ||
    ([[[1], [1], [1], [4]], [[1], [1], [2], [3]], [[1], [2], [2], [2]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk4 : (sortedVecs (profU 1 1 5) 4 0).all (fun v => !(fsum 4 0 8 v) ||
    ([[[1], [1], [1], [5]], [[1], [1], [2], [4]], [[1], [1], [3], [3]], [[1], [2], [2], [3]], [[2], [2], [2], [2]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk5 : (sortedVecs (profU 1 1 3) 4 0).all (fun v => !(fsum 4 0 6 v) ||
    ([[[1], [1], [1], [3]], [[1], [1], [2], [2]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk6 : (sortedVecs (profU 1 1 1) 4 0).all (fun v => !(fsum 4 0 4 v) ||
    ([[[1], [1], [1], [1]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk7 : (sortedVecs (profU 2 0 1) 4 0).all (fun v => !(fsum 5 1 4 v) ||
    ([[[1], [1], [1], [0, 1]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk8 : (sortedVecs (profU 1 1 2) 4 0).all (fun v => !(fsum 4 0 5 v) ||
    ([[[1], [1], [1], [2]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk9 : (sortedVecs (profU 4 1 1) 2 0).all (fun v => !(fsum 5 0 5 v) ||
    ([[[1], [1, 1, 1, 1]], [[1, 1], [1, 1, 1]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk10 : (sortedVecs (profU 4 0 1) 3 0).all (fun v => !(fsum 6 1 5 v) ||
    ([[[1], [0, 1], [1, 1, 1]], [[0, 1], [1, 1], [1, 1]], [[1], [1, 1], [0, 1, 1]], [[1], [1], [0, 1, 1, 1]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk11 : (sortedVecs (profU 4 0 1) 3 0).all (fun v => !(fsum 6 1 5 v) ||
    ([[[1], [0, 1], [1, 1, 1]], [[0, 1], [1, 1], [1, 1]], [[1], [1, 1], [0, 1, 1]], [[1], [1], [0, 1, 1, 1]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk12 : (sortedVecs (profU 2 1 2) 4 0).all (fun v => !(fsum 5 0 6 v) ||
    ([[[1], [1], [1], [1, 2]], [[1], [1], [2], [1, 1]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk13 : (sortedVecs (profU 2 1 1) 4 0).all (fun v => !(fsum 5 0 5 v) ||
    ([[[1], [1], [1], [1, 1]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk14 : (sortedVecs (profU 2 1 1) 4 0).all (fun v => !(fsum 5 0 5 v) ||
    ([[[1], [1], [1], [1, 1]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk15 : (sortedVecs (profU 5 0 1) 3 0).all (fun v => !(fsum 7 1 6 v) ||
    ([[[1], [0, 1], [1, 1, 1, 1]], [[0, 1], [1, 1], [1, 1, 1]], [[1], [0, 1, 1], [1, 1, 1]], [[1, 1], [1, 1], [0, 1, 1]], [[1], [1, 1], [0, 1, 1, 1]], [[1], [1], [0, 1, 1, 1, 1]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk16 : (sortedVecs (profU 5 0 1) 3 0).all (fun v => !(fsum 7 1 6 v) ||
    ([[[1], [0, 1], [1, 1, 1, 1]], [[0, 1], [1, 1], [1, 1, 1]], [[1], [0, 1, 1], [1, 1, 1]], [[1, 1], [1, 1], [0, 1, 1]], [[1], [1, 1], [0, 1, 1, 1]], [[1], [1], [0, 1, 1, 1, 1]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

theorem fchk17 : (sortedVecs (profU 3 1 3) 4 0).all (fun v => !(fsum 6 0 8 v) ||
    ([[[1], [1], [1], [1, 1, 3]], [[1], [1], [1], [1, 2, 2]], [[1], [1], [1, 1], [1, 3]], [[1], [1], [1, 1], [2, 2]], [[1], [1], [3], [1, 1, 1]], [[1], [1], [2], [1, 1, 2]], [[1], [1], [1, 2], [1, 2]], [[1], [3], [1, 1], [1, 1]], [[1], [2], [1, 1], [1, 2]], [[1], [2], [2], [1, 1, 1]], [[2], [2], [1, 1], [1, 1]]] : List (List (List ℕ))).any fun x => decide (x = v)) = true := by decide +kernel

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- `(4, 4, 4, 0, 0, 0)` at `(b, u) = (1, 3)`. -/
theorem fwd0 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 4) (hs : (tupOf T u).s = 4) (hP : (tupOf T u).P = 4)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (8 + 8 - 1 + 1) ((tupOf T u).t + (8 + 4 + 4 - 1 - 3) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 1) (lo := 1) (E := 1) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 4 := hs
  have hH : #(hch T u) = 4 := hh
  have hv := vs_cand T u (profU 1 1 1) hU (fsum 4 0 4) (by
      have := hsum (fun c => (profU 1 1 1).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [1], [1], [1]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk0 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv
  · exact (sp_of_core T col hcol u Fr0.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr0.tσ Fr0.tσi Fr0.tord0 Fr0.tordS Fr0.tP Fr0.tL Fr0.trc Fr0.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(4, 3, 4, 0, 0, 0)` at `(b, u) = (1, 3)`. -/
theorem fwd1 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 4) (hs : (tupOf T u).s = 3) (hP : (tupOf T u).P = 4)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (8 + 7 - 1 + 1) ((tupOf T u).t + (7 + 4 + 4 - 1 - 3) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 2) (lo := 1) (E := 1) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 3 := hs
  have hH : #(hch T u) = 4 := hh
  have hv := vs_cand T u (profU 2 1 1) hU (fsum 4 0 4) (by
      have := hsum (fun c => (profU 2 1 1).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [1], [1, 1]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk1 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv
  · exact (sp_of_core T col hcol u Fr1.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr1.tσ Fr1.tσi Fr1.tord0 Fr1.tordS Fr1.tP Fr1.tL Fr1.trc Fr1.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(0, 4, 4, 0, 0, 0)` at `(b, u) = (1, 2)`. -/
theorem fwd2 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 0) (hs : (tupOf T u).s = 4) (hP : (tupOf T u).P = 4)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (4 + 4 - 1 + 1) ((tupOf T u).t + (4 + 4 + 4 - 1 - 2) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 1) (lo := 1) (E := 1) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 4 := hs
  have hH : #(hch T u) = 0 := hh
  have hv := vs_cand T u (profU 1 1 1) hU (fsum 4 0 4) (by
      have := hsum (fun c => (profU 1 1 1).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [1], [1], [1]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk2 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv
  · exact (sp_of_core T col hcol u Fr2.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr2.tσ Fr2.tσi Fr2.tord0 Fr2.tordS Fr2.tP Fr2.tL Fr2.trc Fr2.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(0, 4, 4, 3, 0, 0)` at `(b, u) = (1, 1)`. -/
theorem fwd3 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 0) (hs : (tupOf T u).s = 4) (hP : (tupOf T u).P = 4)
    (he : (tupOf T u).e = 3) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (4 + 4 - 1 + 1) ((tupOf T u).t + (4 + 7 + 4 - 1 - 1) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 1) (lo := 1) (E := 4) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 4 := hs
  have hH : #(hch T u) = 0 := hh
  have hv := vs_cand T u (profU 1 1 4) hU (fsum 4 0 7) (by
      have := hsum (fun c => (profU 1 1 4).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [1], [1], [4]], [[1], [1], [2], [3]], [[1], [2], [2], [2]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk3 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv | hv | hv
  · exact (sp_of_core T col hcol u Fr3.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr3.tσ Fr3.tσi Fr3.tord0 Fr3.tordS Fr3.tP Fr3.tL Fr3.trc Fr3.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr4.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr4.tσ Fr4.tσi Fr4.tord0 Fr4.tordS Fr4.tP Fr4.tL Fr4.trc Fr4.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr5.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr5.tσ Fr5.tσi Fr5.tord0 Fr5.tordS Fr5.tP Fr5.tL Fr5.trc Fr5.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(0, 4, 4, 4, 0, 0)` at `(b, u) = (1, 1)`. -/
theorem fwd4 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 0) (hs : (tupOf T u).s = 4) (hP : (tupOf T u).P = 4)
    (he : (tupOf T u).e = 4) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (4 + 4 - 1 + 1) ((tupOf T u).t + (4 + 8 + 4 - 1 - 1) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 1) (lo := 1) (E := 5) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 4 := hs
  have hH : #(hch T u) = 0 := hh
  have hv := vs_cand T u (profU 1 1 5) hU (fsum 4 0 8) (by
      have := hsum (fun c => (profU 1 1 5).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [1], [1], [5]], [[1], [1], [2], [4]], [[1], [1], [3], [3]], [[1], [2], [2], [3]], [[2], [2], [2], [2]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk4 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv | hv | hv | hv | hv
  · exact (sp_of_core T col hcol u Fr6.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr6.tσ Fr6.tσi Fr6.tord0 Fr6.tordS Fr6.tP Fr6.tL Fr6.trc Fr6.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr7.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr7.tσ Fr7.tσi Fr7.tord0 Fr7.tordS Fr7.tP Fr7.tL Fr7.trc Fr7.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr8.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr8.tσ Fr8.tσi Fr8.tord0 Fr8.tordS Fr8.tP Fr8.tL Fr8.trc Fr8.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr9.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr9.tσ Fr9.tσi Fr9.tord0 Fr9.tordS Fr9.tP Fr9.tL Fr9.trc Fr9.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr10.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr10.tσ Fr10.tσi Fr10.tord0 Fr10.tordS Fr10.tP Fr10.tL Fr10.trc Fr10.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(2, 4, 4, 2, 0, 0)` at `(b, u) = (1, 2)`. -/
theorem fwd5 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 2) (hs : (tupOf T u).s = 4) (hP : (tupOf T u).P = 4)
    (he : (tupOf T u).e = 2) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (6 + 6 - 1 + 1) ((tupOf T u).t + (6 + 6 + 4 - 1 - 2) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 1) (lo := 1) (E := 3) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 4 := hs
  have hH : #(hch T u) = 2 := hh
  have hv := vs_cand T u (profU 1 1 3) hU (fsum 4 0 6) (by
      have := hsum (fun c => (profU 1 1 3).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [1], [1], [3]], [[1], [1], [2], [2]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk5 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv | hv
  · exact (sp_of_core T col hcol u Fr11.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr11.tσ Fr11.tσi Fr11.tord0 Fr11.tordS Fr11.tP Fr11.tL Fr11.trc Fr11.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr12.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr12.tσ Fr12.tσi Fr12.tord0 Fr12.tordS Fr12.tP Fr12.tL Fr12.trc Fr12.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(4, 4, 4, 0, 0, 1)` at `(b, u) = (1, 3)`. -/
theorem fwd6 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 4) (hs : (tupOf T u).s = 4) (hP : (tupOf T u).P = 4)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 1) :
    Cont T col u (fun _ => True) true (9 + 8 - 1 + 1) ((tupOf T u).t + (8 + 4 + 4 - 1 - 3) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inr ⟨hρ, hl⟩) (m := 1) (lo := 1) (E := 1) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 4 := hs
  have hH : #(hch T u) = 4 := hh
  have hv := vs_cand T u (profU 1 1 1) hU (fsum 4 0 4) (by
      have := hsum (fun c => (profU 1 1 1).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [1], [1], [1]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk6 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv
  · exact (sp_of_core T col hcol u Fr13.core (enum_dispG T u _ hH hs2 (by norm_num) (fun c hc => by
        rw [rho1_prof T u hρ hl c hc, hh, Fr13.tordH _ (by have := oR1_lt T hc; omega)]) hv
      Fr13.tσ Fr13.tσi Fr13.tordS Fr13.tP Fr13.tL Fr13.trc Fr13.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(4, 4, 4, 0, 1, 0)` at `(b, u) = (1, 3)`. -/
theorem fwd7 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 4) (hs : (tupOf T u).s = 4) (hP : (tupOf T u).P = 4)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 1) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (9 + 8 - 1 + 1) ((tupOf T u).t + (8 + 4 + 4 - 1 - 3) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 2) (lo := 0) (E := 1) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 4 := hs
  have hH : #(hch T u) = 4 := hh
  have hv := vs_cand T u (profU 2 0 1) hU (fsum 5 1 4) (by
      have := hsum (fun c => (profU 2 0 1).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [1], [1], [0, 1]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk7 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv
  · exact (sp_of_core T col hcol u Fr14.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr14.tσ Fr14.tσi Fr14.tord0 Fr14.tordS Fr14.tP Fr14.tL Fr14.trc Fr14.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(4, 4, 4, 1, 0, 0)` at `(b, u) = (1, 3)`. -/
theorem fwd8 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 4) (hs : (tupOf T u).s = 4) (hP : (tupOf T u).P = 4)
    (he : (tupOf T u).e = 1) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (8 + 8 - 1 + 1) ((tupOf T u).t + (8 + 5 + 4 - 1 - 3) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 1) (lo := 1) (E := 2) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 4 := hs
  have hH : #(hch T u) = 4 := hh
  have hv := vs_cand T u (profU 1 1 2) hU (fsum 4 0 5) (by
      have := hsum (fun c => (profU 1 1 2).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [1], [1], [2]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk8 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv
  · exact (sp_of_core T col hcol u Fr15.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr15.tσ Fr15.tσi Fr15.tord0 Fr15.tordS Fr15.tP Fr15.tL Fr15.trc Fr15.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(1, 2, 5, 0, 0, 0)` at `(b, u) = (0, 3)`. -/
theorem fwd9 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 1) (hs : (tupOf T u).s = 2) (hP : (tupOf T u).P = 5)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (6 + 3 - 0 + 1) ((tupOf T u).t + (3 + 5 + 5 - 1 - 3) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 4) (lo := 1) (E := 1) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 2 := hs
  have hH : #(hch T u) = 1 := hh
  have hv := vs_cand T u (profU 4 1 1) hU (fsum 5 0 5) (by
      have := hsum (fun c => (profU 4 1 1).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [1, 1, 1, 1]], [[1, 1], [1, 1, 1]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk9 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv | hv
  · exact (sp_of_core T col hcol u Fr16.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr16.tσ Fr16.tσi Fr16.tord0 Fr16.tordS Fr16.tP Fr16.tL Fr16.trc Fr16.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr17.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr17.tσ Fr17.tσi Fr17.tord0 Fr17.tordS Fr17.tP Fr17.tL Fr17.trc Fr17.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(1, 3, 5, 0, 1, 0)` at `(b, u) = (1, 2)`. -/
theorem fwd10 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 1) (hs : (tupOf T u).s = 3) (hP : (tupOf T u).P = 5)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 1) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (7 + 4 - 1 + 1) ((tupOf T u).t + (4 + 5 + 5 - 1 - 2) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 4) (lo := 0) (E := 1) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 3 := hs
  have hH : #(hch T u) = 1 := hh
  have hv := vs_cand T u (profU 4 0 1) hU (fsum 6 1 5) (by
      have := hsum (fun c => (profU 4 0 1).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [0, 1], [1, 1, 1]], [[0, 1], [1, 1], [1, 1]], [[1], [1, 1], [0, 1, 1]], [[1], [1], [0, 1, 1, 1]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk10 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv | hv | hv | hv
  · exact (sp_of_core T col hcol u Fr18.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr18.tσ Fr18.tσi Fr18.tord0 Fr18.tordS Fr18.tP Fr18.tL Fr18.trc Fr18.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr19.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr19.tσ Fr19.tσi Fr19.tord0 Fr19.tordS Fr19.tP Fr19.tL Fr19.trc Fr19.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr20.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr20.tσ Fr20.tσi Fr20.tord0 Fr20.tordS Fr20.tP Fr20.tL Fr20.trc Fr20.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr21.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr21.tσ Fr21.tσi Fr21.tord0 Fr21.tordS Fr21.tP Fr21.tL Fr21.trc Fr21.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(1, 3, 5, 0, 1, 0)` at `(b, u) = (0, 3)`. -/
theorem fwd11 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 1) (hs : (tupOf T u).s = 3) (hP : (tupOf T u).P = 5)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 1) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (7 + 4 - 0 + 1) ((tupOf T u).t + (4 + 5 + 5 - 1 - 3) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 4) (lo := 0) (E := 1) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 3 := hs
  have hH : #(hch T u) = 1 := hh
  have hv := vs_cand T u (profU 4 0 1) hU (fsum 6 1 5) (by
      have := hsum (fun c => (profU 4 0 1).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [0, 1], [1, 1, 1]], [[0, 1], [1, 1], [1, 1]], [[1], [1, 1], [0, 1, 1]], [[1], [1], [0, 1, 1, 1]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk11 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv | hv | hv | hv
  · exact (sp_of_core T col hcol u Fr22.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr22.tσ Fr22.tσi Fr22.tord0 Fr22.tordS Fr22.tP Fr22.tL Fr22.trc Fr22.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr23.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr23.tσ Fr23.tσi Fr23.tord0 Fr23.tordS Fr23.tP Fr23.tL Fr23.trc Fr23.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr24.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr24.tσ Fr24.tσi Fr24.tord0 Fr24.tordS Fr24.tP Fr24.tL Fr24.trc Fr24.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr25.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr25.tσ Fr25.tσi Fr25.tord0 Fr25.tordS Fr25.tP Fr25.tL Fr25.trc Fr25.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(0, 4, 5, 1, 0, 0)` at `(b, u) = (1, 2)`. -/
theorem fwd12 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 0) (hs : (tupOf T u).s = 4) (hP : (tupOf T u).P = 5)
    (he : (tupOf T u).e = 1) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (5 + 4 - 1 + 1) ((tupOf T u).t + (4 + 6 + 5 - 1 - 2) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 2) (lo := 1) (E := 2) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 4 := hs
  have hH : #(hch T u) = 0 := hh
  have hv := vs_cand T u (profU 2 1 2) hU (fsum 5 0 6) (by
      have := hsum (fun c => (profU 2 1 2).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [1], [1], [1, 2]], [[1], [1], [2], [1, 1]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk12 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv | hv
  · exact (sp_of_core T col hcol u Fr26.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr26.tσ Fr26.tσi Fr26.tord0 Fr26.tordS Fr26.tP Fr26.tL Fr26.trc Fr26.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr27.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr27.tσ Fr27.tσi Fr27.tord0 Fr27.tordS Fr27.tP Fr27.tL Fr27.trc Fr27.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(2, 4, 5, 0, 0, 0)` at `(b, u) = (1, 3)`. -/
theorem fwd13 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 2) (hs : (tupOf T u).s = 4) (hP : (tupOf T u).P = 5)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (7 + 6 - 1 + 1) ((tupOf T u).t + (6 + 5 + 5 - 1 - 3) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 2) (lo := 1) (E := 1) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 4 := hs
  have hH : #(hch T u) = 2 := hh
  have hv := vs_cand T u (profU 2 1 1) hU (fsum 5 0 5) (by
      have := hsum (fun c => (profU 2 1 1).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [1], [1], [1, 1]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk13 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv
  · exact (sp_of_core T col hcol u Fr28.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr28.tσ Fr28.tσi Fr28.tord0 Fr28.tordS Fr28.tP Fr28.tL Fr28.trc Fr28.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(5, 4, 5, 0, 0, 0)` at `(b, u) = (1, 4)`. -/
theorem fwd14 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 5) (hs : (tupOf T u).s = 4) (hP : (tupOf T u).P = 5)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (10 + 9 - 1 + 1) ((tupOf T u).t + (9 + 5 + 5 - 1 - 4) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 2) (lo := 1) (E := 1) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 4 := hs
  have hH : #(hch T u) = 5 := hh
  have hv := vs_cand T u (profU 2 1 1) hU (fsum 5 0 5) (by
      have := hsum (fun c => (profU 2 1 1).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [1], [1], [1, 1]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk14 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv
  · exact (sp_of_core T col hcol u Fr29.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr29.tσ Fr29.tσi Fr29.tord0 Fr29.tordS Fr29.tP Fr29.tL Fr29.trc Fr29.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(0, 3, 6, 0, 1, 0)` at `(b, u) = (1, 2)`. -/
theorem fwd15 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 0) (hs : (tupOf T u).s = 3) (hP : (tupOf T u).P = 6)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 1) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (7 + 3 - 1 + 1) ((tupOf T u).t + (3 + 6 + 6 - 1 - 2) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 5) (lo := 0) (E := 1) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 3 := hs
  have hH : #(hch T u) = 0 := hh
  have hv := vs_cand T u (profU 5 0 1) hU (fsum 7 1 6) (by
      have := hsum (fun c => (profU 5 0 1).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [0, 1], [1, 1, 1, 1]], [[0, 1], [1, 1], [1, 1, 1]], [[1], [0, 1, 1], [1, 1, 1]], [[1, 1], [1, 1], [0, 1, 1]], [[1], [1, 1], [0, 1, 1, 1]], [[1], [1], [0, 1, 1, 1, 1]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk15 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv | hv | hv | hv | hv | hv
  · exact (sp_of_core T col hcol u Fr30.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr30.tσ Fr30.tσi Fr30.tord0 Fr30.tordS Fr30.tP Fr30.tL Fr30.trc Fr30.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr31.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr31.tσ Fr31.tσi Fr31.tord0 Fr31.tordS Fr31.tP Fr31.tL Fr31.trc Fr31.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr32.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr32.tσ Fr32.tσi Fr32.tord0 Fr32.tordS Fr32.tP Fr32.tL Fr32.trc Fr32.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr33.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr33.tσ Fr33.tσi Fr33.tord0 Fr33.tordS Fr33.tP Fr33.tL Fr33.trc Fr33.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr34.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr34.tσ Fr34.tσi Fr34.tord0 Fr34.tordS Fr34.tP Fr34.tL Fr34.trc Fr34.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr35.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr35.tσ Fr35.tσi Fr35.tord0 Fr35.tordS Fr35.tP Fr35.tL Fr35.trc Fr35.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(0, 3, 6, 0, 1, 0)` at `(b, u) = (0, 3)`. -/
theorem fwd16 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 0) (hs : (tupOf T u).s = 3) (hP : (tupOf T u).P = 6)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 1) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (7 + 3 - 0 + 1) ((tupOf T u).t + (3 + 6 + 6 - 1 - 3) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 5) (lo := 0) (E := 1) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 3 := hs
  have hH : #(hch T u) = 0 := hh
  have hv := vs_cand T u (profU 5 0 1) hU (fsum 7 1 6) (by
      have := hsum (fun c => (profU 5 0 1).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [0, 1], [1, 1, 1, 1]], [[0, 1], [1, 1], [1, 1, 1]], [[1], [0, 1, 1], [1, 1, 1]], [[1, 1], [1, 1], [0, 1, 1]], [[1], [1, 1], [0, 1, 1, 1]], [[1], [1], [0, 1, 1, 1, 1]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk16 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv | hv | hv | hv | hv | hv
  · exact (sp_of_core T col hcol u Fr36.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr36.tσ Fr36.tσi Fr36.tord0 Fr36.tordS Fr36.tP Fr36.tL Fr36.trc Fr36.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr37.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr37.tσ Fr37.tσi Fr37.tord0 Fr37.tordS Fr37.tP Fr37.tL Fr37.trc Fr37.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr38.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr38.tσ Fr38.tσi Fr38.tord0 Fr38.tordS Fr38.tP Fr38.tL Fr38.trc Fr38.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr39.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr39.tσ Fr39.tσi Fr39.tord0 Fr39.tordS Fr39.tP Fr39.tL Fr39.trc Fr39.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr40.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr40.tσ Fr40.tσi Fr40.tord0 Fr40.tordS Fr40.tP Fr40.tL Fr40.trc Fr40.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr41.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr41.tσ Fr41.tσi Fr41.tord0 Fr41.tordS Fr41.tP Fr41.tL Fr41.trc Fr41.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

/-- `(0, 4, 6, 2, 0, 0)` at `(b, u) = (1, 2)`. -/
theorem fwd17 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 0) (hs : (tupOf T u).s = 4) (hP : (tupOf T u).P = 6)
    (he : (tupOf T u).e = 2) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true (6 + 4 - 1 + 1) ((tupOf T u).t + (4 + 8 + 6 - 1 - 2) + 1) := by
  obtain ⟨hh1, hU, hsum⟩ := disp_facts T u (Or.inl hρ) (m := 3) (lo := 1) (E := 3) (by omega) (by omega)
    (by omega)
  have hs2 : s2 T u = 4 := hs
  have hH : #(hch T u) = 0 := hh
  have hv := vs_cand T u (profU 3 1 3) hU (fsum 6 0 8) (by
      have := hsum (fun c => (profU 3 1 3).idxOf (profOf T c))
      rw [hP, hl, he] at this
      simp only [fsum, decide_eq_true_eq]; exact this)
    (cand := [[[1], [1], [1], [1, 1, 3]], [[1], [1], [1], [1, 2, 2]], [[1], [1], [1, 1], [1, 3]], [[1], [1], [1, 1], [2, 2]], [[1], [1], [3], [1, 1, 1]], [[1], [1], [2], [1, 1, 2]], [[1], [1], [1, 2], [1, 2]], [[1], [3], [1, 1], [1, 1]], [[1], [2], [1, 1], [1, 2]], [[1], [2], [2], [1, 1, 1]], [[2], [2], [1, 1], [1, 1]]]) (fun v hv hF => by
      rw [hs2] at hv
      have := List.all_eq_true.1 fchk17 v hv
      simp only [hF, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv
  · exact (sp_of_core T col hcol u Fr42.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr42.tσ Fr42.tσi Fr42.tord0 Fr42.tordS Fr42.tP Fr42.tL Fr42.trc Fr42.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr43.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr43.tσ Fr43.tσi Fr43.tord0 Fr43.tordS Fr43.tP Fr43.tL Fr43.trc Fr43.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr44.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr44.tσ Fr44.tσi Fr44.tord0 Fr44.tordS Fr44.tP Fr44.tL Fr44.trc Fr44.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr45.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr45.tσ Fr45.tσi Fr45.tord0 Fr45.tordS Fr45.tP Fr45.tL Fr45.trc Fr45.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr46.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr46.tσ Fr46.tσi Fr46.tord0 Fr46.tordS Fr46.tP Fr46.tL Fr46.trc Fr46.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr47.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr47.tσ Fr47.tσi Fr47.tord0 Fr47.tordS Fr47.tP Fr47.tL Fr47.trc Fr47.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr48.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr48.tσ Fr48.tσi Fr48.tord0 Fr48.tordS Fr48.tP Fr48.tL Fr48.trc Fr48.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr49.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr49.tσ Fr49.tσi Fr49.tord0 Fr49.tordS Fr49.tP Fr49.tL Fr49.trc Fr49.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr50.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr50.tσ Fr50.tσi Fr50.tord0 Fr50.tordS Fr50.tP Fr50.tL Fr50.trc Fr50.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr51.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr51.tσ Fr51.tσi Fr51.tord0 Fr51.tordS Fr51.tP Fr51.tL Fr51.trc Fr51.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1
  · exact (sp_of_core T col hcol u Fr52.core (enum_disp T u _ hH hs2 (by norm_num) (hh1 hρ) hv
      Fr52.tσ Fr52.tσi Fr52.tord0 Fr52.tordS Fr52.tP Fr52.tL Fr52.trc Fr52.tlk)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)).1

end Tree

end SevenFifths
