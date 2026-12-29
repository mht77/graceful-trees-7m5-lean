import SFScCert

/-!
# `trydesc` from per-partition witnesses

A witness for a partition is `(plan index, b, c, fcFlag, okFlag)`: `(b, c) ∈ firstChoices` is checked
by the `find?` for this `b` only (or assumed through `HyFC` when `fcFlag`), the final list by `okL`
(or `Hy` when `okFlag`). Witness lists are aligned with `allgroups` from an offset, so one tuple can
be split over several theorems.
-/

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Scr

abbrev Wit := ℕ × ℕ × ℕ × Bool × Bool

def fcFind (second : List ℕ) (b : ℕ) : Option ℕ :=
  let inds : List ℕ := (second.reverse.zipIdx).flatMap fun p => List.replicate p.1 p.2
  (List.range' 1 (second.length - b)).find? fun (c : ℕ) =>
    okL (inds.map fun (i : ℕ) => min ((i : ℤ) - (b : ℤ)) (c : ℤ))

def fcOK (HyFC : List (List ℕ × ℕ × ℕ)) (second : List ℕ) (b c : ℕ) (fl : Bool) : Bool :=
  if fl then HyFC.contains (second, b, c) else
  if second = [] then b == 0 && c == 0 else
  decide (1 ≤ b ∧ b < second.length) && fcFind second b == some c

theorem fcOK_sound {HyFC : List (List ℕ × ℕ × ℕ)} (hFC : ∀ x ∈ HyFC, (x.2.1, x.2.2) ∈ firstChoices x.1)
    {second : List ℕ} {b c : ℕ} {fl : Bool} (h : fcOK HyFC second b c fl = true) :
    (b, c) ∈ firstChoices second := by
  unfold fcOK at h
  split_ifs at h with h1 h2
  · exact hFC _ (List.contains_iff_mem.1 h)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [firstChoices, h2]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hb, hf⟩ := h
    unfold firstChoices
    rw [if_neg h2]
    refine List.mem_filterMap.2 ⟨b, List.mem_range'_1.2 ⟨hb.1, by omega⟩, ?_⟩
    unfold fcFind at hf
    simp only at hf
    rw [hf]
    rfl

def descVec (τ : Tup) (S : ℤ) (fs : List ℕ × List ℕ) (b c : ℕ) : List ℤ :=
  let v := ranks τ.h τ.P τ.l τ.ρ fs.1 fs.2 b c
  (List.replicate τ.e (v.headD 0) ++ v).map (· - max 0 (S - b))

def partOK (Hy : List (List ℤ)) (HyFC : List (List ℕ × ℕ × ℕ)) (τ : Tup) (S : ℤ)
    (mp : List ℕ × List ℕ) (w : Wit) : Bool :=
  match (plans mp.1 mp.2)[w.1]? with
  | none => false
  | some fs => fcOK HyFC fs.2 w.2.1 w.2.2.1 w.2.2.2.1 && decide (max 0 (S - w.2.1) < τ.P) &&
      okH Hy (descVec τ S fs w.2.1 w.2.2.1) w.2.2.2.2

theorem partOK_sound {Hy : List (List ℤ)} (hHy : ∀ w ∈ Hy, okL w = true)
    {HyFC : List (List ℕ × ℕ × ℕ)} (hFC : ∀ x ∈ HyFC, (x.2.1, x.2.2) ∈ firstChoices x.1)
    {τ : Tup} {S : ℤ} {mp : List ℕ × List ℕ} {w : Wit} (h : partOK Hy HyFC τ S mp w = true) :
    ((plans mp.1 mp.2).any fun fs => (firstChoices fs.2).any fun bc =>
      let u : ℤ := max 0 (S - bc.1)
      decide (u < τ.P) &&
        let v := ranks τ.h τ.P τ.l τ.ρ fs.1 fs.2 bc.1 bc.2
        okL ((List.replicate τ.e (v.headD 0) ++ v).map (· - u))) = true := by
  unfold partOK at h
  split at h
  · exact absurd h (by simp)
  · rename_i fs hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hfc, hu⟩, hok⟩ := h
    refine List.any_eq_true.2 ⟨fs, List.mem_of_getElem? hfs, List.any_eq_true.2
      ⟨(w.2.1, w.2.2.1), fcOK_sound hFC hfc, ?_⟩⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hu, okH_sound hHy hok⟩

/-- Witnesses for the partitions `k, k+1, …` of `allgroups`. -/
def chunkOK (Hy : List (List ℤ)) (HyFC : List (List ℕ × ℕ × ℕ)) (τ : Tup) (S : ℤ) (k : ℕ)
    (ws : List Wit) : Bool :=
  (((allgroups τ.s τ.P τ.l).drop k).zip ws).all fun p => partOK Hy HyFC τ S p.1 p.2

theorem zip_all_get {α β : Type*} {p : α × β → Bool} :
    ∀ {l : List α} {ws : List β}, (l.zip ws).all p = true → ∀ i (hi : i < l.length),
      i < ws.length → ∃ w, p (l[i], w) = true
  | a :: l, w :: ws, h, 0, _, _ => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    exact ⟨w, h.1⟩
  | a :: l, w :: ws, h, i + 1, hi, hw => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    exact zip_all_get h.2 i (by simp at hi; omega) (by simp at hw; omega)

/-- `trydesc` from chunks covering all partitions: chunk `j` starts at `ks j`. -/
def chunksCover (N : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], k => decide (N ≤ k)
  | (k', n) :: r, k => k' == k && chunksCover N r (k + n)

theorem trydesc_of_chunks {Hy : List (List ℤ)} (hHy : ∀ w ∈ Hy, okL w = true)
    {HyFC : List (List ℕ × ℕ × ℕ)} (hFC : ∀ x ∈ HyFC, (x.2.1, x.2.2) ∈ firstChoices x.1)
    (τ : Tup) (S : ℤ) (cs : List (ℕ × List Wit))
    (hc : ∀ c ∈ cs, chunkOK Hy HyFC τ S c.1 c.2 = true)
    (hcov : chunksCover (allgroups τ.s τ.P τ.l).length (cs.map fun c => (c.1, c.2.length)) 0 = true) :
    trydesc τ S = true := by
  unfold trydesc
  refine Bool.or_eq_true_iff.2 (Or.inr (List.all_eq_true.2 fun mp hmp => ?_))
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmp
  suffices H : ∀ (cs : List (ℕ × List Wit)) (k : ℕ), k ≤ i → (∀ c ∈ cs, chunkOK Hy HyFC τ S c.1 c.2 = true) →
      chunksCover (allgroups τ.s τ.P τ.l).length (cs.map fun c => (c.1, c.2.length)) k = true →
      ∃ w, partOK Hy HyFC τ S (allgroups τ.s τ.P τ.l)[i] w = true by
    obtain ⟨w, hw⟩ := H cs 0 (Nat.zero_le _) hc hcov
    exact partOK_sound hHy hFC hw
  intro cs
  induction cs with
  | nil => intro k hk _ h; simp [chunksCover] at h; omega
  | cons c r ih =>
    intro k hk hall h
    simp only [List.map_cons, chunksCover, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hk', hr⟩ := h
    by_cases hlt : i < k + c.2.length
    · have h1 := hall c (List.mem_cons_self ..)
      unfold chunkOK at h1
      have := zip_all_get h1 (i - k) (by simp; omega) (by omega)
      obtain ⟨w, hw⟩ := this
      refine ⟨w, ?_⟩
      have he : ((allgroups τ.s τ.P τ.l).drop c.1)[i - k]'(by simp; omega) =
          (allgroups τ.s τ.P τ.l)[i] := by
        rw [List.getElem_drop]; congr 1; omega
      rw [he] at hw
      exact hw
    · exact ih (k + c.2.length) (by omega) (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc')) hr

end Scr

end SevenFifths
