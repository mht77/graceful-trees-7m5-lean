import SFJoin

/-!
# Two units after a prefix (`source/zero/placements.tex` l.169–180)

The prefix at lengths `(X0 + 2, Y0 + 1)` with no sum at `Y0 + 1` or `Y0 + 1 + A1`; the first unit
at offsets `(Y0 + 1, q + X0 + 2)` on its own and the opposite side, the second raised by
`(A1, B1)`. Both joining sums lie below the first unit's internal sums since `A1 < q + X0 + 2`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

section Glue

variable {V : Type*} [Fintype V] [DecidableEq V] {par : V → V} {col : V → Bool}

theorem IsPiece.union_member {S0 S1 : Finset V} {ρ x : V} (hp0 : IsPiece par col S0 ρ)
    (hp1 : IsPiece par col S1 x) (hpx : par x = ρ) (hcx : col x ≠ col ρ) :
    IsPiece par col (S0 ∪ S1) ρ where
  mem := mem_union_left _ hp0.mem
  par_mem v hv hvρ := by
    rcases mem_union.1 hv with h | h
    · exact mem_union_left _ (hp0.par_mem v h hvρ)
    · by_cases hvx : v = x
      · rw [hvx, hpx]; exact mem_union_left _ hp0.mem
      · exact mem_union_right _ (hp1.par_mem v h hvx)
  par_col v hv hvρ := by
    rcases mem_union.1 hv with h | h
    · exact hp0.par_col v h hvρ
    · by_cases hvx : v = x
      · rw [hvx, hpx]; exact Ne.symm hcx
      · exact hp1.par_col v h hvx

theorem FitQ.guard {S : Finset V} {ρ : V} {q : ℕ} {Z Z' : Finset ℕ} {X Y : ℕ} {p : V → ℕ}
    (h : FitQ par col S ρ q Z X Y p) (hZ : ∀ v ∈ S, v ≠ ρ → p v + p (par v) ∉ Z') :
    FitQ par col S ρ q Z' X Y p := ⟨h.root, h.inj, h.mid, h.lt2, h.sums, hZ⟩

theorem glue_two {S0 S1 S2 : Finset V} {ρ x y : V} (hp0 : IsPiece par col S0 ρ)
    (hp1 : IsPiece par col S1 x) (hp2 : IsPiece par col S2 y) (hpx : par x = ρ) (hpy : par y = ρ)
    (hcx : col x ≠ col ρ) (hcy : col y ≠ col ρ) (hd01 : Disjoint S0 S1) (hd02 : Disjoint S0 S2)
    (hd12 : Disjoint S1 S2) {q X0 Y0 A1 B1 A2 B2 : ℕ} {p0 p1 p2 : V → ℕ}
    (h0 : FitQ par col S0 ρ q ∅ (X0 + 2) (Y0 + 1) p0)
    (h0s : ∀ v ∈ S0, v ≠ ρ → p0 v + p0 (par v) ≠ Y0 + 1 ∧ p0 v + p0 (par v) ≠ Y0 + 1 + A1)
    (h1 : FitQ par col S1 x 0 ∅ A1 B1 p1) (h2 : FitQ par col S2 y 0 ∅ A2 B2 p2)
    (hA1 : 1 ≤ A1) (hA2 : 1 ≤ A2) (hA1X : A1 < q + X0 + 2) :
    ∃ pos, FitQ par col (S0 ∪ S1 ∪ S2) ρ q ∅ (X0 + 2 + B1 + B2) (Y0 + 1 + A1 + A2) pos := by
  have h0' : FitQ par col S0 ρ q {Y0 + 1 + A1} (X0 + 2) (Y0 + 1) p0 :=
    h0.guard fun v hv hvρ => by rw [mem_singleton]; exact (h0s v hv hvρ).2
  obtain ⟨pA, hA⟩ := glue_tr hp0 hp1 hpx hcx hd01 (Z := {Y0 + 1 + A1}) (X := X0 + 2 + B1)
    (Y := Y0 + 1 + A1) h0' h1 (Y0 + 1) (q + X0 + 2) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun v hv hc => by have := h0.lt2 v hv hc; omega)
    (fun v hv hc => by
      by_cases hvρ : v = ρ
      · rw [hvρ, h0.root]; omega
      · have := h0.mid v hv hc hvρ; omega)
    (fun v hv hvρ => ⟨by have := h0.sum_le col hp0 (by omega) hv hvρ; omega, (h0s v hv hvρ).1⟩)
    (fun z hz _ => hz) (by rw [mem_singleton]; omega)
    (fun z hz hz' => by rw [mem_singleton] at hz; omega)
  have hpA := IsPiece.union_member hp0 hp1 hpx hcx
  obtain ⟨pos, hpos⟩ := glue_tr hpA hp2 hpy hcy (disjoint_union_left.2 ⟨hd02, hd12⟩) (Z := ∅)
    (X := X0 + 2 + B1 + B2) (Y := Y0 + 1 + A1 + A2) hA h2 (Y0 + 1 + A1) (q + X0 + 2 + B1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun v hv hc => by have := hA.lt2 v hv hc; omega)
    (fun v hv hc => by
      by_cases hvρ : v = ρ
      · rw [hvρ, hA.root]; omega
      · have := hA.mid v hv hc hvρ; omega)
    (fun v hv hvρ => ⟨by have := hA.sum_le col hpA (by omega) hv hvρ; omega,
      fun e => hA.avoid v hv hvρ (by rw [e, mem_singleton])⟩)
    (fun z hz _ => absurd hz (notMem_empty z)) (notMem_empty _)
    (fun z hz _ => absurd hz (notMem_empty z))
  exact ⟨pos, hpos⟩

end Glue

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- `glue_two` at the tree: members `x`, `y` after the piece of `W`. -/
theorem two_last (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    (hW : W ⊆ memb T u) {x y : V} (hx : x ∈ memb T u) (hy : y ∈ memb T u) (hxW : x ∉ W)
    (hyW : y ∉ W) (hxy : x ≠ y) {X0 Y0 A1 B1 A2 B2 : ℕ}
    (h : ∀ q, ∃ p, FitQ T.par col (piece T u W) u q ∅ (X0 + 2) (Y0 + 1) p ∧
      ∀ v ∈ piece T u W, v ≠ u → p v + p (T.par v) ≠ Y0 + 1 ∧ p v + p (T.par v) ≠ Y0 + 1 + A1)
    (h1 : ∃ p, FitQ T.par col (T.desc x) x 0 ∅ A1 B1 p)
    (h2 : ∃ p, FitQ T.par col (T.desc y) y 0 ∅ A2 B2 p)
    (hA1 : 1 ≤ A1) (hA2 : 1 ≤ A2) (hA1X : A1 < X0 + 2) :
    Zero T.par col (piece T u (insert y (insert x W))) u (X0 + 2 + B1 + B2) (Y0 + 1 + A1 + A2) := by
  obtain ⟨hP0, hP1, hpx, hcx, hd01⟩ := memb_data T col hcol hW hx hxW
  have hW' : insert x W ⊆ memb T u := insert_subset hx hW
  have hyW' : y ∉ insert x W := by rw [mem_insert, not_or]; exact ⟨Ne.symm hxy, hyW⟩
  obtain ⟨-, hP2, hpy, hcy, hd⟩ := memb_data T col hcol hW' hy hyW'
  rw [piece_insert, disjoint_union_left] at hd
  intro q Z hZ
  subst hZ
  obtain ⟨p0, h0, h0s⟩ := h q
  obtain ⟨p1, hf1⟩ := h1
  obtain ⟨p2, hf2⟩ := h2
  rw [piece_insert, piece_insert]
  exact glue_two hP0 hP1 hP2 hpx hpy hcx hcy hd01 hd.1 hd.2 h0 h0s hf1 hf2 hA1 hA2 (by omega)

end Tree

end SevenFifths
