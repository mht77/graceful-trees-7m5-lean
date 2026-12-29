import SFDsG6

/-!
# [R] Theorem 1 glue: centre rows and the entries of `ranks`
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace DsD

/-- `ranks`' first-part offsets `d_i`. -/
def dOf (h l ρ : ℕ) (i : ℕ) : ℤ := (h : ℤ) + (i : ℤ) - (if i + 1 < l then (l : ℤ) - 1 - (i : ℤ) + (ρ : ℤ) else 0)

def v1Of (h P l ρ : ℕ) (first : List ℕ) (c : ℕ) : List ℤ :=
  (((first.zipIdx).flatMap fun q => List.replicate q.1 (dOf h l ρ q.2)).zipIdx).map fun (q : ℤ × ℕ) =>
    min ((P : ℤ) - 1) ((q.2 : ℤ) + max (min ((first.foldr (· + ·) 0 : ℕ) - 1 - (q.2 : ℤ)) q.1) (q.1 - (c : ℤ)))

def v2Of (h P : ℕ) (first second : List ℕ) (b c : ℕ) : List ℤ :=
  ((Scr.accum (defsOf second) 0).zipIdx).map fun (q : ℕ × ℕ) =>
    min ((P : ℤ) - 1) (((first.foldr (· + ·) 0 : ℕ) : ℤ) + (q.2 : ℤ) +
      max ((((h + first.length) + 1) / 2 : ℕ) : ℤ)
        (min (((h + first.length : ℕ) : ℤ) + (second.length : ℤ) - (b : ℤ) - (c : ℤ))
          (((h + first.length : ℕ) : ℤ) + (((q.1 + q.2) / (q.2 + 1) : ℕ) : ℤ) - (c : ℤ))))

theorem ranks_eq (h P l ρ : ℕ) (first second : List ℕ) (b c : ℕ) :
    Scr.ranks h P l ρ first second b c = Scr.sortZ (v1Of h P l ρ first c ++ v2Of h P first second b c) :=
  rfl

theorem zipIdx_map_getD {α : Type*} (f : α × ℕ → ℤ) {X : List α} {j : ℕ} (d : α) (hj : j < X.length) :
    (X.zipIdx.map f).getD j 0 = f (X.getD j d, j) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getElem?_zipIdx]

theorem foldr_sum (l : List ℕ) : l.foldr (· + ·) 0 = l.sum := rfl

theorem v1_length (h P l ρ : ℕ) (first : List ℕ) (c : ℕ) : (v1Of h P l ρ first c).length = first.sum := by
  unfold v1Of; rw [List.length_map, List.length_zipIdx, flat_length]

theorem v2_length (h P : ℕ) (first second : List ℕ) (b c : ℕ) :
    (v2Of h P first second b c).length = second.sum := by
  unfold v2Of; rw [List.length_map, List.length_zipIdx, accum_length, defs_length]

theorem v1_getD {h P l ρ c : ℕ} {first : List ℕ} {i j : ℕ} (hi : i < first.length)
    (h1 : (first.take i).sum ≤ j) (h2 : j < (first.take (i + 1)).sum) :
    (v1Of h P l ρ first c).getD j 0 = min ((P : ℤ) - 1)
      ((j : ℤ) + max (min ((first.sum : ℤ) - 1 - j) (dOf h l ρ i)) (dOf h l ρ i - c)) := by
  have hj : j < first.sum := by
    have := List.Sublist.sum_le_sum (List.take_sublist (i + 1) first) (fun _ _ => Nat.zero_le _)
    omega
  unfold v1Of
  rw [zipIdx_map_getD _ 0 (by rw [flat_length]; exact hj),
    flat_getD (fun i => dOf h l ρ i) 0 first 0 i j hi h1 h2, zero_add, foldr_sum]

theorem v2_getD {h P c b : ℕ} {first second : List ℕ} {k : ℕ} (hk : k < second.sum) :
    (v2Of h P first second b c).getD k 0 = min ((P : ℤ) - 1) ((first.sum : ℤ) + k +
      max ((((h + first.length) + 1) / 2 : ℕ) : ℤ)
        (min (((h + first.length : ℕ) : ℤ) + (second.length : ℤ) - b - c)
          (((h + first.length : ℕ) : ℤ) + (mOf second k : ℤ) - c))) := by
  unfold v2Of
  rw [zipIdx_map_getD _ 0 (by rw [accum_length, defs_length]; exact hk), foldr_sum]
  rfl

theorem take_mono (l : List ℕ) {i i' : ℕ} (h : i ≤ i') : (l.take i).sum ≤ (l.take i').sum := by
  rw [take_sum, take_sum]; exact sum_le_sum_of_subset (range_subset_range.2 h)

theorem blk_unique (l : List ℕ) {i i' j : ℕ} (h1 : (l.take i).sum ≤ j) (h2 : j < (l.take (i + 1)).sum)
    (h1' : (l.take i').sum ≤ j) (h2' : j < (l.take (i' + 1)).sum) : i = i' := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := take_mono l (show i + 1 ≤ i' by omega); omega
  · have := take_mono l (show i' + 1 ≤ i by omega); omega

theorem sum_ind_ge (k n : ℕ) : ∑ t ∈ range n, (if k ≤ t then 1 else 0) = n - k := by
  rw [← card_filter]
  have : (range n).filter (fun t => k ≤ t) = Ico k n := by ext t; simp; omega
  rw [this, Nat.card_Ico]

namespace ProfOK

variable {h s l ρ e : ℕ} {ord : List (List ℕ)} {nb cnt : ℕ → ℕ} {first second : List ℕ}

theorem rsO_h (H : ProfOK h s l ρ e ord nb cnt first second) {i : ℕ} (hi : i ≤ s) :
    rsO ord (h + i) = (∑ p ∈ range (h + i), nb p) + ∑ i' ∈ range i, cnt i' := by
  have e1 : rsO ord (h + i) = ∑ p ∈ range (h + i), lenO ord p := rfl
  have e2 : ∑ p ∈ range (h + i), lenO ord p = ∑ p ∈ range (h + i), nb p +
      ∑ p ∈ range (h + i), (if p < h then 0 else cnt (p - h)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p hp => H.hprof p (by have := mem_range.1 hp; omega)
  rw [e1, e2, nc_sum]

theorem nb_le (H : ProfOK h s l ρ e ord nb cnt first second) {p : ℕ} (hp : p < h + s) :
    nb p ≤ lenO ord p := by rw [H.hprof p hp]; omega

/-- The centre rows: exactly `P` of them. -/
theorem card_centres (H : ProfOK h s l ρ e ord nb cnt first second) :
    #((range (rsO ord (h + s))).filter fun r => 1 ≤ lkO ord (h + s) r) = ∑ i ∈ range s, cnt i := by
  rw [card_filter, sum_rows]
  have : ∀ p ∈ range (h + s), ∑ t ∈ range (lenO ord p),
      (if 1 ≤ lkO ord (h + s) (rsO ord p + t) then 1 else 0) =
      (if p < h then 0 else cnt (p - h)) := by
    intro p hp
    have hp' := mem_range.1 hp
    have e1 : ∀ t ∈ range (lenO ord p), (if 1 ≤ lkO ord (h + s) (rsO ord p + t) then 1 else 0) =
        (if nb p ≤ t then 1 else 0) := by
      intro t ht
      rw [lkO_blk hp' (mem_range.1 ht)]
      have := H.hzero p hp' t (mem_range.1 ht)
      by_cases h1 : nb p ≤ t
      · rw [if_pos h1, if_pos]
        by_contra h2; exact absurd (this.1 (by omega)) (by omega)
      · rw [if_neg h1, if_neg]
        have := this.2 (by omega); omega
    rw [sum_congr rfl e1, sum_ind_ge, H.hprof p hp']; split_ifs <;> omega
  rw [sum_congr rfl this, nc_sum]

end ProfOK

end DsD

end SevenFifths
