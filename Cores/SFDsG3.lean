import SFDsG2

/-!
# [R] Theorem 1 glue: the block layout of a profile list

Parent `p < L` has profile `ord.getD p []` (child leaf counts, bare children first); its children
occupy the rows `rsO ord p + t`; the leaves of row `r` are `lsO ord L r + j`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace DsD

def lenO (ord : List (List ℕ)) (p : ℕ) : ℕ := (ord.getD p []).length
def rsO (ord : List (List ℕ)) (p : ℕ) : ℕ := bs (lenO ord) p
def ppO (ord : List (List ℕ)) (L r : ℕ) : ℕ := bp (lenO ord) L r
def lkO (ord : List (List ℕ)) (L r : ℕ) : ℕ :=
  (ord.getD (ppO ord L r) []).getD (r - rsO ord (ppO ord L r)) 0
def lsO (ord : List (List ℕ)) (L r : ℕ) : ℕ := bs (lkO ord L) r
def lcO (ord : List (List ℕ)) (L N l : ℕ) : ℕ := bp (lkO ord L) N l

theorem ppO_blk {ord : List (List ℕ)} {L p t : ℕ} (hp : p < L) (ht : t < lenO ord p) :
    ppO ord L (rsO ord p + t) = p := bp_blk _ hp ht

theorem lkO_blk {ord : List (List ℕ)} {L p t : ℕ} (hp : p < L) (ht : t < lenO ord p) :
    lkO ord L (rsO ord p + t) = (ord.getD p []).getD t 0 := by
  unfold lkO; rw [ppO_blk hp ht, Nat.add_sub_cancel_left]

theorem rsO_succ (ord : List (List ℕ)) (p : ℕ) : rsO ord (p + 1) = rsO ord p + lenO ord p :=
  bs_succ _ _

theorem rsO_mono (ord : List (List ℕ)) {p p' : ℕ} (h : p ≤ p') : rsO ord p ≤ rsO ord p' :=
  bs_mono _ h

/-- Every row lies in the block of its parent. -/
theorem row_blk {ord : List (List ℕ)} {L r : ℕ} (hr : r < rsO ord L) :
    ppO ord L r < L ∧ ∃ t < lenO ord (ppO ord L r), r = rsO ord (ppO ord L r) + t := by
  have h1 := bp_spec (lenO ord) hr
  have h2 := bp_lt (lenO ord) hr
  refine ⟨h2, r - rsO ord (ppO ord L r), ?_, ?_⟩
  · have := bs_succ (lenO ord) (bp (lenO ord) L r)
    unfold rsO ppO at *; omega
  · unfold rsO ppO at *; omega

theorem tP_O (ord : List (List ℕ)) (L : ℕ) : ∀ p < L, ∀ i < lenO ord p,
    rsO ord p + i < rsO ord L ∧ ppO ord L (rsO ord p + i) = p := fun p hp i hi =>
  ⟨by have := rsO_succ ord p; have := rsO_mono ord (show p + 1 ≤ L by omega); omega, ppO_blk hp hi⟩

theorem tL_O (ord : List (List ℕ)) (L : ℕ) : ∀ r < rsO ord L, ∀ j < lkO ord L r,
    lsO ord L r + j < lsO ord L (rsO ord L) ∧ lcO ord L (rsO ord L) (lsO ord L r + j) = r :=
  fun r hr j hj => ⟨by
    have := bs_succ (lkO ord L) r; have := bs_mono (lkO ord L) (show r + 1 ≤ rsO ord L by omega)
    unfold lsO; omega, bp_blk _ hr hj⟩

/-- Sums over rows are sums over blocks. -/
theorem sum_rows (ord : List (List ℕ)) (f : ℕ → ℕ) : ∀ L : ℕ,
    ∑ r ∈ range (rsO ord L), f r = ∑ p ∈ range L, ∑ t ∈ range (lenO ord p), f (rsO ord p + t)
  | 0 => by simp [rsO, bs]
  | L + 1 => by
    rw [rsO_succ, sum_range_succ, ← sum_rows ord f L, sum_range_add]

end DsD

end SevenFifths
