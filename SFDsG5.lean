import SFDsG4

/-!
# [R] Theorem 1 at the profile level (`core.py` `trydesc` data ⇒ `coreD` hypotheses)
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace DsD

/-- The worst case of the bare children after first-part parent `i` (`core.py` `ranks`). -/
def later (l ρ i : ℕ) : ℕ := if i + 1 < l then l - 1 - i + ρ else 0

/-- `first_choices` indices. -/
def indsOf (second : List ℕ) : List ℕ := (second.reverse.zipIdx).flatMap fun p => List.replicate p.1 p.2

/-- Second-part offsets. -/
def defsOf (second : List ℕ) : List ℕ := (second.zipIdx).flatMap fun q => List.replicate q.1 q.2

/-- The averaged offsets `m_k` of `ranks`. -/
def mOf (second : List ℕ) (k : ℕ) : ℕ := ((Scr.accum (defsOf second) 0).getD k 0 + k) / (k + 1)

/-- Profile-level hypotheses. -/
structure ProfOK (h s l ρ e : ℕ) (ord : List (List ℕ)) (nb cnt : ℕ → ℕ) (first second : List ℕ) :
    Prop where
  hs1 : 1 ≤ s
  hfs : ∀ i < s, (first ++ second).getD i 0 = cnt i
  hlen : first.length + second.length = s
  hcnt1 : ∀ i < s, 1 ≤ cnt i
  hprof : ∀ p < h + s, lenO ord p = nb p + (if p < h then 0 else cnt (p - h))
  hzero : ∀ p < h + s, ∀ t < lenO ord p, ((ord.getD p []).getD t 0 = 0 ↔ t < nb p)
  hnb : ∀ i, first.length < i → i < s → nb (h + i) = 0
  hB : ∀ i < first.length, ∑ i' ∈ Ioo i s, nb (h + i') ≤ later l ρ i
  hD : lsO ord (h + s) (rsO ord (h + s)) = (∑ i ∈ range s, cnt i) + e

namespace ProfOK

variable {h s l ρ e : ℕ} {ord : List (List ℕ)} {nb cnt : ℕ → ℕ} {first second : List ℕ}

theorem nc_sum (cnt : ℕ → ℕ) (h n : ℕ) :
    ∑ p ∈ range (h + n), (if p < h then 0 else cnt (p - h)) = ∑ i ∈ range n, cnt i := by
  rw [sum_range_add, sum_eq_zero (fun x hx => if_pos (mem_range.1 hx)), zero_add]
  exact sum_congr rfl fun x _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem hN (H : ProfOK h s l ρ e ord nb cnt first second) :
    rsO ord (h + s) = (∑ p ∈ range (h + s), nb p) + ∑ i ∈ range s, cnt i := by
  have e1 : rsO ord (h + s) = ∑ p ∈ range (h + s), lenO ord p := rfl
  have e2 : ∑ p ∈ range (h + s), lenO ord p = ∑ p ∈ range (h + s), nb p +
      ∑ p ∈ range (h + s), (if p < h then 0 else cnt (p - h)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun p hp => H.hprof p (mem_range.1 hp)
  rw [e1, e2, nc_sum]

theorem hM (H : ProfOK h s l ρ e ord nb cnt first second) :
    first.sum = ∑ i ∈ range first.length, cnt i := by
  have := take_sum first first.length
  rw [List.take_length] at this
  rw [this]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [← H.hfs i (by have := H.hlen; omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']

theorem hS2 (H : ProfOK h s l ρ e ord nb cnt first second) :
    second.sum = ∑ i ∈ Ico first.length s, cnt i := by
  have := take_sum second second.length
  rw [List.take_length] at this
  rw [this, ← H.hlen, sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_left]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [← H.hfs _ (by have := H.hlen; omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- `T + M` is the first row after the first part. -/
theorem hTM (H : ProfOK h s l ρ e ord nb cnt first second) (ha : first.length < s) :
    (∑ p ∈ range (h + s), nb p) + first.sum = rsO ord (h + first.length) + nb (h + first.length) := by
  set a := first.length
  have e1 : rsO ord (h + a) = ∑ p ∈ range (h + a), lenO ord p := rfl
  have e2 : ∑ p ∈ range (h + a), lenO ord p = ∑ p ∈ range (h + a), nb p +
      ∑ p ∈ range (h + a), (if p < h then 0 else cnt (p - h)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p hp => H.hprof p (by have := mem_range.1 hp; omega)
  have hsplit : ∑ p ∈ range (h + s), nb p = ∑ p ∈ range (h + a), nb p + nb (h + a) := by
    have e3 : h + s = (h + a + 1) + (s - a - 1) := by omega
    rw [e3, sum_range_add, sum_range_succ]
    have : ∑ x ∈ range (s - a - 1), nb (h + a + 1 + x) = 0 := sum_eq_zero fun x hx => by
      rw [show h + a + 1 + x = h + (a + 1 + x) by omega]
      exact H.hnb _ (by omega) (by have := mem_range.1 hx; omega)
    rw [this, add_zero]
  rw [e1, e2, nc_sum, hsplit, H.hM]
  ring

theorem lenO_h (H : ProfOK h s l ρ e ord nb cnt first second) {i : ℕ} (hi : i < s) :
    lenO ord (h + i) = nb (h + i) + cnt i := by
  rw [H.hprof _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

/-- Second-part rows: the centres of parent `h + a + i2` start at `F + (second.take i2).sum`. -/
theorem secRow (H : ProfOK h s l ρ e ord nb cnt first second) (ha : first.length < s) :
    ∀ i2, first.length + i2 < s → rsO ord (h + first.length + i2) + nb (h + first.length + i2) =
      (∑ p ∈ range (h + s), nb p) + first.sum + (second.take i2).sum := by
  intro i2
  induction i2 with
  | zero => intro _; rw [H.hTM ha]; simp
  | succ i2 ih =>
    intro hi
    have e1 := rsO_succ ord (h + first.length + i2)
    have e2 := H.lenO_h (i := first.length + i2) (by omega)
    have e3 := H.hnb (first.length + i2 + 1) (by omega) hi
    have e4 : second.getD i2 0 = cnt (first.length + i2) := by
      rw [← H.hfs _ (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
    have e5 := take_sum second (i2 + 1)
    have e6 := take_sum second i2
    rw [sum_range_succ] at e5
    rw [show h + first.length + (i2 + 1) = h + first.length + i2 + 1 by omega, e1,
      show h + first.length + i2 + 1 = h + (first.length + i2 + 1) by omega, e3,
      show h + first.length + i2 = h + (first.length + i2) by omega, e2]
    have := ih (by omega)
    rw [show h + first.length + i2 = h + (first.length + i2) by omega] at this
    omega

/-- The block of second-part offset `j`. -/
theorem secBlk (H : ProfOK h s l ρ e ord nb cnt first second) {j : ℕ} (hj : j < second.sum) :
    ∃ i2 < second.length, (second.take i2).sum ≤ j ∧ j < (second.take (i2 + 1)).sum := by
  have hbs : ∀ n, bs (fun i => second.getD i 0) n = (second.take n).sum := fun n => (take_sum _ _).symm
  have hj' : j < bs (fun i => second.getD i 0) second.length := by rw [hbs, List.take_length]; exact hj
  have h1 := bp_spec _ hj'
  have h2 := bp_lt _ hj'
  rw [hbs, hbs] at h1
  exact ⟨_, h2, h1.1, h1.2⟩

theorem secPP (H : ProfOK h s l ρ e ord nb cnt first second) (ha : first.length < s) {j i2 : ℕ}
    (hi2 : i2 < second.length) (h1 : (second.take i2).sum ≤ j) (h2 : j < (second.take (i2 + 1)).sum) :
    ppO ord (h + s) ((∑ p ∈ range (h + s), nb p) + first.sum + j) = h + first.length + i2 := by
  have hl := H.hlen
  have e1 := H.secRow ha i2 (by omega)
  have e2 := H.lenO_h (i := first.length + i2) (by omega)
  have e4 : second.getD i2 0 = cnt (first.length + i2) := by
    rw [← H.hfs _ (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have e5 := take_sum second (i2 + 1)
  have e6 := take_sum second i2
  rw [sum_range_succ] at e5
  have key : (∑ p ∈ range (h + s), nb p) + first.sum + j =
      rsO ord (h + first.length + i2) + (nb (h + first.length + i2) + (j - (second.take i2).sum)) := by
    omega
  rw [key]
  exact ppO_blk (by omega) (by rw [show h + first.length + i2 = h + (first.length + i2) by omega, e2]; omega)

end ProfOK

end DsD

end SevenFifths
