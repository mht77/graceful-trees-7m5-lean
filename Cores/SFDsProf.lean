import SFDsShp

/-!
# Parent profiles

`profOf c`: the sorted leaf counts of the children of `c` (`0` = bare). `enum_prof`: an `Enum`
from a parent indexing whose profiles are listed in `ord` (display order), via `enum_shape`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

theorem sorted_getD {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) {j k : ℕ}
    (h1 : l.countP (· < k) ≤ j) (h2 : j < l.countP (· ≤ k)) : l.getD j 0 = k := by
  have hj : j < l.length := lt_of_lt_of_le h2 (List.countP_le_length)
  have hle : ∀ (a b : ℕ) (ha : a < l.length) (hb : b < l.length), a ≤ b → l[a] ≤ l[b] := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with e | e
    · subst e; exact le_rfl
    · exact List.pairwise_iff_getElem.1 hs a b ha hb e
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rcases lt_trichotomy l[j] k with hx | hx | hx
  · exfalso
    have hc : (l.take (j + 1)).countP (· < k) = j + 1 := by
      rw [List.countP_eq_length.2, List.length_take]
      · omega
      · intro y hy
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        rw [List.getElem_take]
        simp only [List.length_take] at hi
        have := hle i j (by omega) hj (by omega)
        simp only [decide_eq_true_eq]; omega
    have : (l.take (j + 1)).countP (· < k) ≤ l.countP (· < k) :=
      List.Sublist.countP_le (List.take_sublist _ _)
    omega
  · exact hx
  · exfalso
    have hsplit : (l.take j ++ l.drop j).countP (· ≤ k) =
        (l.take j).countP (· ≤ k) + (l.drop j).countP (· ≤ k) := List.countP_append
    rw [List.take_append_drop] at hsplit
    have hd : (l.drop j).countP (· ≤ k) = 0 := by
      rw [List.countP_eq_zero]
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      rw [List.getElem_drop]
      simp only [List.length_drop] at hi
      have := hle j (j + i) hj (by omega) (by omega)
      simp only [decide_eq_true_eq]; omega
    have ht : (l.take j).countP (· ≤ k) ≤ j :=
      (List.countP_le_length).trans (by simp)
    omega

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- Sorted leaf counts of the children. -/
noncomputable def profOf (c : V) : List ℕ := ((T.ch c).val.map fun w => #(T.ch w)).sort (· ≤ ·)

theorem profOf_sorted (c : V) : (profOf T c).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _

theorem profOf_countP (c : V) (p : ℕ → Bool) :
    (profOf T c).countP p = #((T.ch c).filter fun w => p #(T.ch w) = true) := by
  have h := Multiset.coe_countP (p := fun x : ℕ => p x = true) (profOf T c)
  simp only [Bool.decide_eq_true] at h
  rw [← h]
  unfold profOf
  rw [Multiset.sort_eq, Multiset.countP_map]
  rfl

theorem profOf_length (c : V) : (profOf T c).length = #(T.ch c) := by
  unfold profOf; rw [Multiset.length_sort, Multiset.card_map]; rfl

theorem profOf_rank {c w : V} (hw : w ∈ T.ch c) :
    (profOf T c).getD (enumOf (T.ch c) (fun v => #(T.ch v)) w) 0 = #(T.ch w) := by
  set e := enumOf (T.ch c) (fun v => #(T.ch v)) with he
  have hE := enumOf_enum (T.ch c) (fun v => #(T.ch v))
  refine sorted_getD (profOf_sorted T c) ?_ ?_
  · rw [profOf_countP]
    simp only [decide_eq_true_eq]
    have := card_le_card_of_injOn e (s := (T.ch c).filter fun v => #(T.ch v) < #(T.ch w))
      (t := range (e w)) (fun v hv => by
        have hv' := mem_filter.1 (mem_coe.1 hv)
        exact mem_coe.2 (mem_range.2 (enumOf_lt hv'.1 hw hv'.2)))
      (fun a ha b hb h => hE.inj a (mem_filter.1 (mem_coe.1 ha)).1 b (mem_filter.1 (mem_coe.1 hb)).1 h)
    rw [card_range] at this
    exact this
  · rw [profOf_countP]
    simp only [decide_eq_true_eq]
    have h1 := hE.card_filter_lt (show e w + 1 ≤ #(T.ch c) from hE.lt w hw)
    have h2 : (T.ch c).filter (fun v => e v < e w + 1) ⊆
        (T.ch c).filter fun v => #(T.ch v) ≤ #(T.ch w) := fun v hv => by
      obtain ⟨hv, hlt⟩ := mem_filter.1 hv
      refine mem_filter.2 ⟨hv, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
      · exact enumOf_le (κ := fun v => #(T.ch v)) hv hw h
      · rw [hE.inj v hv w hw h]
    have h3 := card_le_card h2
    have h4 : #((T.ch c).filter (fun v => e v < e w + 1)) = e w + 1 := h1
    omega

/-- **Enumerations from profiles**: a parent indexing whose profiles are those of `ord`. -/
theorem enum_prof (u : V) {L N D : ℕ} {pp lc rs rc ls lk : ℕ → ℕ} {ord : List (List ℕ)}
    {eP : V → ℕ} (hP : ∀ v ∈ pars T u, eP v < L)
    (hPi : ∀ v ∈ pars T u, ∀ w ∈ pars T u, eP v = eP w → v = w)
    (hprof : ∀ c ∈ pars T u, profOf T c = ord.getD (eP c) [])
    (tP : ∀ p < L, ∀ i < rc p, rs p + i < N ∧ pp (rs p + i) = p)
    (tL : ∀ r < N, ∀ j < lk r, ls r + j < D ∧ lc (ls r + j) = r)
    (trc : ∀ p < L, (ord.getD p []).length ≤ rc p)
    (tlk : ∀ p < L, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i)) :
    Enum T u (tLv T u) L N D pp lc (oD T u) eP (eGs T eP rs) (eLs T eP rs ls) := by
  have hrc : ∀ c ∈ pars T u, #(T.ch c) ≤ rc (eP c) := fun c hc => by
    rw [← profOf_length, hprof c hc]; exact trc _ (hP c hc)
  refine enum_shape T u hP hPi hrc (fun w hw => ?_) tP tL
  obtain ⟨hp, hwc, -⟩ := gS_par T hw
  have hr := (rkS_lt T hwc).trans_le (hrc _ hp)
  have := profOf_rank T hwc
  rw [hprof _ hp] at this
  rw [← this]
  exact tlk _ (hP _ hp) _ hr

end Tree

end SevenFifths
