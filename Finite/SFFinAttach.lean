import SFFinWord

/-!
# Attaching a member to a word

If `S` is enumerated by `w` from `u` and `D` by `k` from a child `x` of `u`, then `S ∪ D` is
enumerated by `w ++ 0 :: (k + |w| + 1)`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-- The word of `w` with a child of the root enumerated by `k` appended. -/
def attachW (w k : List ℕ) : List ℕ := w ++ 0 :: k.map (· + (w.length + 1))

theorem attachW_length (w k : List ℕ) : (attachW w k).length = w.length + 1 + k.length := by
  simp [attachW]; omega

theorem attachW_lo {w k : List ℕ} {i : ℕ} (hi : i < w.length) : (attachW w k).getD i 0 = w.getD i 0 := by
  simp [attachW, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem attachW_mid (w k : List ℕ) : (attachW w k).getD w.length 0 = 0 := by
  simp [attachW, List.getD_eq_getElem?_getD]

theorem attachW_hi {w k : List ℕ} {j : ℕ} (hj : j < k.length) :
    (attachW w k).getD (w.length + 1 + j) 0 = k.getD j 0 + (w.length + 1) := by
  simp only [attachW, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), show w.length + 1 + j - w.length = j + 1 by omega]
  simp [hj]

theorem shapeOn_attach {V : Type*} [DecidableEq V] {par : V → V} {S D : Finset V} {u x : V}
    {w k : List ℕ} (hS : IsShapeOn par S u w) (hD : IsShapeOn par D x k) (hx : par x = u)
    (hdisj : Disjoint S D) (hw : ∀ i < w.length, w.getD i 0 ≤ w.length) :
    IsShapeOn par (S ∪ D) u (attachW w k) := by
  obtain ⟨f, hf0, hfi, hSf, hfp⟩ := hS
  obtain ⟨g, hg0, hgi, hDg, hgp⟩ := hD
  set n := w.length
  let F : ℕ → V := fun j => if j ≤ n then f j else g (j - (n + 1))
  have hFlo : ∀ j ≤ n, F j = f j := fun j hj => if_pos hj
  have hFhi : ∀ j, F (n + 1 + j) = g j := fun j => by
    show (if n + 1 + j ≤ n then _ else _) = _
    rw [if_neg (by omega), show n + 1 + j - (n + 1) = j by omega]
  have hfS : ∀ j ≤ n, f j ∈ S := fun j hj => by rw [hSf]; exact mem_image_of_mem f (mem_range.2 (by omega))
  have hgD : ∀ j ≤ k.length, g j ∈ D := fun j hj => by
    rw [hDg]; exact mem_image_of_mem g (mem_range.2 (by omega))
  refine ⟨F, by rw [hFlo 0 (Nat.zero_le _), hf0], ?_, ?_, fun i hi => ?_⟩
  · intro a ha b hb e
    simp only [coe_range, Set.mem_Iio, attachW_length] at ha hb
    rcases Nat.lt_or_ge n a with h1 | h1 <;> rcases Nat.lt_or_ge n b with h2 | h2
    · obtain ⟨a', rfl⟩ : ∃ a', a = n + 1 + a' := ⟨a - (n + 1), by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = n + 1 + b' := ⟨b - (n + 1), by omega⟩
      rw [hFhi, hFhi] at e
      have := hgi (by simp; omega) (by simp; omega) e
      omega
    · obtain ⟨a', rfl⟩ : ∃ a', a = n + 1 + a' := ⟨a - (n + 1), by omega⟩
      rw [hFhi, hFlo b h2] at e
      exact absurd (e ▸ hgD a' (by omega)) (disjoint_left.1 hdisj (hfS b h2))
    · obtain ⟨b', rfl⟩ : ∃ b', b = n + 1 + b' := ⟨b - (n + 1), by omega⟩
      rw [hFhi, hFlo a h1] at e
      exact absurd (e ▸ hgD b' (by omega)) (disjoint_left.1 hdisj (hfS a h1))
    · rw [hFlo a h1, hFlo b h2] at e
      exact hfi (by simp; omega) (by simp; omega) e
  · rw [attachW_length]
    ext v
    simp only [mem_union, mem_image, mem_range]
    constructor
    · rintro (hv | hv)
      · rw [hSf] at hv
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
        exact ⟨j, by simp at hj; omega, hFlo j (by simp at hj; omega)⟩
      · rw [hDg] at hv
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
        exact ⟨n + 1 + j, by simp at hj; omega, hFhi j⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge n j with h | h
      · obtain ⟨j', rfl⟩ : ∃ j', j = n + 1 + j' := ⟨j - (n + 1), by omega⟩
        exact Or.inr (by rw [hFhi]; exact hgD j' (by omega))
      · exact Or.inl (by rw [hFlo j h]; exact hfS j h)
  · rw [attachW_length] at hi
    rcases Nat.lt_or_ge i n with h | h
    · rw [attachW_lo h, hFlo (i + 1) (by omega), hFlo _ (hw i h)]
      exact hfp i h
    · rcases Nat.eq_or_lt_of_le h with h | h
      · subst h
        rw [attachW_mid, hFlo 0 (Nat.zero_le _), hf0, show w.length + 1 = n + 1 + 0 by rfl, hFhi, hg0]
        exact hx
      · obtain ⟨j, rfl⟩ : ∃ j, i = n + 1 + j := ⟨i - (n + 1), by omega⟩
        rw [attachW_hi (by omega), show n + 1 + j + 1 = n + 1 + (j + 1) by omega, hFhi,
          show k.getD j 0 + (w.length + 1) = n + 1 + k.getD j 0 by omega, hFhi]
        exact hgp j (by omega)

/-- `IsShape` is `IsShapeOn` for the descendants. -/
theorem isShape_iff {V : Type*} [Fintype V] [DecidableEq V] {T : RTree V} {u : V} {w : List ℕ} :
    IsShape T u w ↔ IsShapeOn T.par (T.desc u) u w := Iff.rfl

end SevenFifths
