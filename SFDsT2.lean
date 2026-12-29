import SFDsT1
import SFDsDispF

/-!
# [R] Theorem 1, tree side: the parent order of a plan
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

theorem zero_prefix : ∀ (l : List ℕ) (k : ℕ), l.Pairwise (· ≤ ·) → l.countP (· == 0) = k →
    ∀ t < l.length, (l.getD t 0 = 0 ↔ t < k)
  | [], _, _, _, t, ht => by simp at ht
  | x :: xs, k, hs, hk, t, ht => by
    have hs' := List.pairwise_cons.1 hs
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [List.countP_cons] at hk
      simp only [beq_self_eq_true, if_true] at hk
      rcases t with _ | t
      · simp; omega
      · simp only [List.getD_cons_succ]
        rw [zero_prefix xs (k - 1) hs'.2 (by omega) t (by simp at ht; omega)]; omega
    · have h0 : xs.countP (· == 0) = 0 := List.countP_eq_zero.2 fun y hy => by
        have := hs'.1 y hy; simp; omega
      rw [List.countP_cons, h0] at hk
      simp only [beq_iff_eq, show x ≠ 0 by omega, if_false] at hk
      rcases t with _ | t
      · simp; omega
      · simp only [List.getD_cons_succ]
        have hmem : xs.getD t 0 ∈ xs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at ht; omega)]
          exact List.getElem_mem _
        have := hs'.1 _ hmem; omega

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

theorem sum_finv {S : Finset V} {e : V → ℕ} (h : IsEnum S e) (d : V) (F : V → ℕ) :
    ∑ p ∈ range #S, F (finv S e d p) = ∑ c ∈ S, F c := by
  symm
  refine sum_nbij' e (finv S e d) (fun c hc => mem_range.2 (h.lt c hc))
    (fun p hp => (finv_spec h d (mem_range.1 hp)).1) (fun c hc => finv_e h d hc)
    (fun p hp => (finv_spec h d (mem_range.1 hp)).2) (fun c hc => by rw [finv_e h d hc])

noncomputable def ccOf (c : V) : ℕ := #(cch T c)
noncomputable def nbOf (c : V) : ℕ := #(bch T c)
noncomputable def pureS (u : V) : Finset V := (sch T u).filter (· ∉ mixd T u)
noncomputable def rkM (u : V) : V → ℕ := enumOf (mixd T u) (ccOf T)
noncomputable def rkP (u : V) : V → ℕ := enumOf (pureS T u) (ccOf T)

noncomputable def mixL (u : V) : List ℕ :=
  (List.range #(mixd T u)).map fun j => ccOf T (finv (mixd T u) (rkM T u) u j)
noncomputable def pureL (u : V) : List ℕ :=
  (List.range #(pureS T u)).map fun j => ccOf T (finv (pureS T u) (rkP T u) u j)

/-- Height-two parents: mixed by rank, then pure in the plan's `piK` order. -/
noncomputable def epsK (u : V) (k : ℕ) (c : V) : ℕ :=
  if c ∈ mixd T u then rkM T u c else #(mixd T u) + DsD.piK #(pureS T u) k (rkP T u c)

noncomputable def ePK (u : V) (k : ℕ) (c : V) : ℕ :=
  if c ∈ hch T u then oR1 T u c else #(hch T u) + epsK T u k c

noncomputable def parK (u : V) (k p : ℕ) : V := finv (pars T u) (ePK T u k) u p

noncomputable def ordK (u : V) (k : ℕ) : List (List ℕ) :=
  (List.range (#(hch T u) + s2 T u)).map fun p => profOf T (parK T u k p)

theorem card_mix_pure (u : V) : #(mixd T u) + #(pureS T u) = s2 T u := by
  have h := card_filter_add_card_filter_not (s := sch T u) (p := fun c => c ∈ mixd T u)
  have e : (sch T u).filter (fun c => c ∈ mixd T u) = mixd T u := by
    ext c; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mixd_sub T u h, h⟩⟩
  rw [e] at h; rw [es2]; unfold pureS; omega

theorem mem_pureS {u c : V} : c ∈ pureS T u ↔ c ∈ sch T u ∧ c ∉ mixd T u := mem_filter

theorem epsK_lt {u : V} {k : ℕ} (hk : k ≤ #(pureS T u)) {c : V} (hc : c ∈ sch T u) :
    epsK T u k c < s2 T u := by
  have := card_mix_pure T u
  unfold epsK
  split_ifs with hm
  · have := (enumOf_enum (mixd T u) (ccOf T)).lt c hm; unfold rkM; omega
  · have h1 := (enumOf_enum (pureS T u) (ccOf T)).lt c ((mem_pureS T).2 ⟨hc, hm⟩)
    have := DsD.piK_lt hk h1; unfold rkP; omega

theorem epsK_inj {u : V} {k : ℕ} (hk : k ≤ #(pureS T u)) {c c' : V} (hc : c ∈ sch T u)
    (hc' : c' ∈ sch T u) (h : epsK T u k c = epsK T u k c') : c = c' := by
  have hE1 := enumOf_enum (mixd T u) (ccOf T)
  have hE2 := enumOf_enum (pureS T u) (ccOf T)
  unfold epsK at h
  split_ifs at h with h1 h2 h2
  · exact hE1.inj c h1 c' h2 h
  · have := hE1.lt c h1; unfold rkM at h; omega
  · have := hE1.lt c' h2; unfold rkM at h; omega
  · have m1 := (mem_pureS T).2 ⟨hc, h1⟩
    have m2 := (mem_pureS T).2 ⟨hc', h2⟩
    exact hE2.inj c m1 c' m2 (DsD.piK_inj hk (hE2.lt c m1) (hE2.lt c' m2) (by unfold rkP at h; omega))

theorem ePK_enum (u : V) {k : ℕ} (hk : k ≤ #(pureS T u)) : IsEnum (pars T u) (ePK T u k) := by
  have hcp := card_pars T u
  constructor
  · intro c hc
    rw [hcp]
    rcases mem_union.1 ((pars_eq T u) ▸ hc) with a | a
    · unfold ePK; rw [if_pos a]; have := oR1_lt T a; omega
    · unfold ePK; rw [if_neg (disjoint_right.1 (hch_sch_disj T u) a)]
      have := epsK_lt T hk a; omega
  · intro c hc c' hc' h
    rcases mem_union.1 ((pars_eq T u) ▸ hc) with a | a <;>
      rcases mem_union.1 ((pars_eq T u) ▸ hc') with b | b
    · unfold ePK at h; rw [if_pos a, if_pos b] at h
      exact (enumOf_enum (hch T u) fun c => #(T.ch c)).inj c a c' b h
    · unfold ePK at h; rw [if_pos a, if_neg (disjoint_right.1 (hch_sch_disj T u) b)] at h
      have := oR1_lt T a; omega
    · unfold ePK at h; rw [if_neg (disjoint_right.1 (hch_sch_disj T u) a), if_pos b] at h
      have := oR1_lt T b; omega
    · unfold ePK at h
      rw [if_neg (disjoint_right.1 (hch_sch_disj T u) a),
        if_neg (disjoint_right.1 (hch_sch_disj T u) b)] at h
      exact epsK_inj T hk a b (by omega)

theorem parK_spec (u : V) {k : ℕ} (hk : k ≤ #(pureS T u)) {p : ℕ} (hp : p < #(hch T u) + s2 T u) :
    parK T u k p ∈ pars T u ∧ ePK T u k (parK T u k p) = p := by
  have := finv_spec (ePK_enum T u hk) u (by rw [card_pars]; exact hp)
  exact this

/-- The parent at a height-one position. -/
theorem parK_hch (u : V) {k : ℕ} (hk : k ≤ #(pureS T u)) {p : ℕ} (hp : p < #(hch T u)) :
    parK T u k p ∈ hch T u := by
  obtain ⟨h1, h2⟩ := parK_spec T u hk (show p < #(hch T u) + s2 T u by omega)
  rcases mem_union.1 ((pars_eq T u) ▸ h1) with a | a
  · exact a
  · unfold ePK at h2; rw [if_neg (disjoint_right.1 (hch_sch_disj T u) a)] at h2; omega

/-- The parent at a height-two position. -/
theorem parK_sch (u : V) {k : ℕ} (hk : k ≤ #(pureS T u)) {j : ℕ} (hj : j < s2 T u) :
    parK T u k (#(hch T u) + j) ∈ sch T u ∧ epsK T u k (parK T u k (#(hch T u) + j)) = j := by
  obtain ⟨h1, h2⟩ := parK_spec T u hk (show #(hch T u) + j < #(hch T u) + s2 T u by omega)
  rcases mem_union.1 ((pars_eq T u) ▸ h1) with a | a
  · unfold ePK at h2; rw [if_pos a] at h2; have := oR1_lt T a; omega
  · unfold ePK at h2; rw [if_neg (disjoint_right.1 (hch_sch_disj T u) a)] at h2
    exact ⟨a, by omega⟩

theorem mixL_length (u : V) : (mixL T u).length = #(mixd T u) := by simp [mixL]
theorem pureL_length (u : V) : (pureL T u).length = #(pureS T u) := by simp [pureL]

/-- Centre count at a height-two position, as the plan list prescribes. -/
theorem cc_pos (u : V) {k : ℕ} (hk : k ≤ #(pureS T u)) {j : ℕ} (hj : j < s2 T u) :
    ccOf T (parK T u k (#(hch T u) + j)) = if j < #(mixd T u) then (mixL T u).getD j 0 else
      (pureL T u).getD (DsD.piInv #(pureS T u) k (j - #(mixd T u))) 0 := by
  obtain ⟨hs, he⟩ := parK_sch T u hk hj
  set c := parK T u k (#(hch T u) + j)
  have hcm := card_mix_pure T u
  have hE1 := enumOf_enum (mixd T u) (ccOf T)
  have hE2 := enumOf_enum (pureS T u) (ccOf T)
  unfold epsK at he
  by_cases hm : c ∈ mixd T u
  · rw [if_pos hm] at he
    have h1 : j < #(mixd T u) := by have := hE1.lt c hm; unfold rkM at he; omega
    rw [if_pos h1]
    unfold mixL
    rw [DsD.getD_map' _ 0 0 (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_range h1,
      Option.getD_some, ← he]
    unfold rkM; rw [finv_e hE1 u hm]
  · rw [if_neg hm] at he
    have hp := (mem_pureS T).2 ⟨hs, hm⟩
    have hlt := hE2.lt c hp
    rw [if_neg (by omega)]
    have e1 : DsD.piInv #(pureS T u) k (j - #(mixd T u)) = rkP T u c := by
      rw [← he, Nat.add_sub_cancel_left]; exact DsD.piInv_piK hk hlt
    unfold pureL
    rw [e1, DsD.getD_map' _ 0 0 (by simp; unfold rkP; omega), List.getD_eq_getElem?_getD,
      List.getElem?_range (by unfold rkP; omega), Option.getD_some]
    unfold rkP; rw [finv_e hE2 u hp]

theorem mix_pos (u : V) {k : ℕ} (hk : k ≤ #(pureS T u)) {j : ℕ} (hj : j < s2 T u) :
    parK T u k (#(hch T u) + j) ∈ mixd T u ↔ j < #(mixd T u) := by
  obtain ⟨hs, he⟩ := parK_sch T u hk hj
  have hE1 := enumOf_enum (mixd T u) (ccOf T)
  unfold epsK at he
  split_ifs at he with hm
  · exact ⟨fun _ => by have := hE1.lt _ hm; unfold rkM at he; omega, fun _ => hm⟩
  · exact ⟨fun h => absurd h hm, fun h => by omega⟩

theorem mixL_sorted (u : V) : (mixL T u).Pairwise (· ≤ ·) := by
  unfold mixL
  rw [List.pairwise_map]
  refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
  simp only [List.getElem_range]
  exact rows_mono (S := mixd T u) (κ := ccOf T) u hij.le (by simpa using hj)

theorem pureL_sorted (u : V) : (pureL T u).Pairwise (· ≤ ·) := by
  unfold pureL
  rw [List.pairwise_map]
  refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
  simp only [List.getElem_range]
  exact rows_mono (S := pureS T u) (κ := ccOf T) u hij.le (by simpa using hj)

theorem mixL_pos (u : V) : ∀ x ∈ mixL T u, 1 ≤ x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  exact sch_cch T (mixd_sub T u (finv_spec (enumOf_enum (mixd T u) (ccOf T)) u
    (List.mem_range.1 hj)).1)

theorem pureL_pos (u : V) : ∀ x ∈ pureL T u, 1 ≤ x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  exact sch_cch T ((mem_pureS T).1 (finv_spec (enumOf_enum (pureS T u) (ccOf T)) u
    (List.mem_range.1 hj)).1).1

theorem mixL_pureL_sum (u : V) : (mixL T u).sum + (pureL T u).sum = (tupOf T u).P := by
  unfold mixL pureL rkM rkP
  rw [sum_map_range, sum_map_range, sum_finv (enumOf_enum _ _), sum_finv (enumOf_enum _ _),
    ← sum_cent T u]
  have e : sch T u = mixd T u ∪ pureS T u := by
    ext c; simp only [mem_union, mem_pureS]
    constructor
    · intro h; by_cases hm : c ∈ mixd T u
      · exact Or.inl hm
      · exact Or.inr ⟨h, hm⟩
    · rintro (h | h); exact mixd_sub T u h; exact h.1
  rw [e, sum_union (disjoint_right.2 fun c hc => ((mem_pureS T).1 hc).2)]; rfl

end Tree

end SevenFifths
