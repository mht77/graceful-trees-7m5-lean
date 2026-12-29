import SFDsProf

/-!
# Shape dispatch by the profile vector

For `ρ = 0`: every height-one parent has one child, and the profiles of the height-two parents,
sorted by their index in a finite list `U`, form a vector `vsOf` among the nondecreasing vectors
over `U` (`sortedVecs`) with the three sums `P + ℓ`, `ℓ`, `P + e` (`vs_cand`). `enum_disp`: the
enumeration for a display order of the parents (`σ` permutes the height-two parents).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-- Nondecreasing lists of length `n` with entries in `[lo, hi]`. -/
def allSorted : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | n + 1, lo, hi => (List.range' lo (hi + 1 - lo)).flatMap fun x => (allSorted n x hi).map (x :: ·)

theorem mem_allSorted : ∀ (n lo hi : ℕ) (l : List ℕ), l.length = n → l.Pairwise (· ≤ ·) →
    (∀ x ∈ l, lo ≤ x ∧ x ≤ hi) → l ∈ allSorted n lo hi
  | 0, _, _, l, hl, _, _ => by rw [List.length_eq_zero_iff.1 hl]; simp [allSorted]
  | n + 1, lo, hi, l, hl, hs, hb => by
    obtain ⟨x, l', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    simp only [allSorted, List.mem_flatMap, List.mem_range', List.mem_map]
    have hx := hb x (by simp)
    refine ⟨x, ⟨x - lo, by omega, by omega⟩, l', mem_allSorted n x hi l' (by simpa using hl)
      (List.pairwise_cons.1 hs).2 fun y hy => ⟨(List.pairwise_cons.1 hs).1 y hy, (hb y (by simp [hy])).2⟩, rfl⟩

/-- Profiles of a height-two parent: lengths `1..m`, entries in `[lo, hi]`, a positive entry. -/
def profU (m lo hi : ℕ) : List (List ℕ) :=
  ((List.range m).flatMap fun n => allSorted (n + 1) lo hi).filter fun p => p.any (0 < ·)

theorem mem_profU {m lo hi : ℕ} {l : List ℕ} (h1 : 1 ≤ l.length) (h2 : l.length ≤ m)
    (hs : l.Pairwise (· ≤ ·)) (hb : ∀ x ∈ l, lo ≤ x ∧ x ≤ hi) (hp : ∃ x ∈ l, 0 < x) :
    l ∈ profU m lo hi := by
  simp only [profU, List.mem_filter, List.mem_flatMap, List.mem_range, List.any_eq_true,
    decide_eq_true_eq]
  exact ⟨⟨l.length - 1, by omega, mem_allSorted _ _ _ l (by omega) hs hb⟩, hp⟩

/-- Vectors of length `n` over `U` with nondecreasing indices `≥ i`. -/
def sortedVecs (U : List (List ℕ)) : ℕ → ℕ → List (List (List ℕ))
  | 0, _ => [[]]
  | n + 1, i => (List.range' i (U.length - i)).flatMap fun j => (sortedVecs U n j).map (U.getD j [] :: ·)

theorem mem_sortedVecs (U : List (List ℕ)) : ∀ (n i : ℕ) (idx : List ℕ), idx.length = n →
    idx.Pairwise (· ≤ ·) → (∀ j ∈ idx, i ≤ j ∧ j < U.length) →
    idx.map (U.getD · []) ∈ sortedVecs U n i
  | 0, _, idx, hl, _, _ => by rw [List.length_eq_zero_iff.1 hl]; simp [sortedVecs]
  | n + 1, i, idx, hl, hs, hb => by
    obtain ⟨j, idx', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    simp only [sortedVecs, List.map_cons, List.mem_flatMap, List.mem_range', List.mem_map]
    have hj := hb j (by simp)
    refine ⟨j, ⟨j - i, by omega, by omega⟩, idx'.map (U.getD · []), mem_sortedVecs U n j idx'
      (by simpa using hl) (List.pairwise_cons.1 hs).2
      fun k hk => ⟨(List.pairwise_cons.1 hs).1 k hk, (hb k (by simp [hk])).2⟩, rfl⟩

theorem getD_map_range' {α : Type*} (f : ℕ → α) (d : α) {n j : ℕ} (hj : j < n) :
    ((List.range n).map f).getD j d = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

theorem sum_map_range (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem length_one_zero {l : List ℕ} (h1 : l.length = 1) (h2 : l.countP (· == 0) = 1) : l = [0] := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h1
  simp only [List.countP_cons, List.countP_nil, beq_iff_eq] at h2
  split_ifs at h2 with hx
  · rw [hx]
  · omega

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- Profiles of the height-two parents in the order of `enumOf (sch T u) κ`. -/
noncomputable def vsOf (u : V) (κ : V → ℕ) : List (List ℕ) :=
  (List.range (s2 T u)).map fun j => profOf T (finv (sch T u) (enumOf (sch T u) κ) u j)

theorem es2 (u : V) : s2 T u = #(sch T u) := rfl

theorem vsOf_getD (u : V) (κ : V → ℕ) {c : V} (hc : c ∈ sch T u) :
    (vsOf T u κ).getD (enumOf (sch T u) κ c) [] = profOf T c := by
  have hE := enumOf_enum (sch T u) κ
  unfold vsOf
  rw [getD_map_range' _ _ (by rw [es2]; exact hE.lt c hc), finv_e hE u hc]

theorem sum_vsOf (u : V) (κ : V → ℕ) (g : List ℕ → ℕ) :
    ((vsOf T u κ).map g).sum = ∑ c ∈ sch T u, g (profOf T c) := by
  have hE := enumOf_enum (sch T u) κ
  unfold vsOf
  rw [List.map_map, sum_map_range, es2]
  refine sum_nbij' (fun j => finv (sch T u) (enumOf (sch T u) κ) u j) (enumOf (sch T u) κ)
    (fun j hj => (finv_spec hE u (mem_range.1 hj)).1) (fun c hc => mem_range.2 (hE.lt c hc))
    (fun j hj => (finv_spec hE u (mem_range.1 hj)).2) (fun c hc => finv_e hE u hc) (fun j _ => rfl)

/-- The profile vector is one of the candidates. -/
theorem vs_cand (u : V) (U : List (List ℕ)) (hU : ∀ c ∈ sch T u, profOf T c ∈ U)
    (F : List (List ℕ) → Bool) (hF : F (vsOf T u fun c => U.idxOf (profOf T c)) = true)
    {cand : List (List (List ℕ))}
    (hdec : ∀ v ∈ sortedVecs U (s2 T u) 0, F v = true → v ∈ cand) :
    vsOf T u (fun c => U.idxOf (profOf T c)) ∈ cand := by
  set κ : V → ℕ := fun c => U.idxOf (profOf T c) with hκ
  have hE := enumOf_enum (sch T u) κ
  refine hdec _ ?_ hF
  have hv : vsOf T u κ = ((List.range (s2 T u)).map fun j =>
      κ (finv (sch T u) (enumOf (sch T u) κ) u j)).map (U.getD · []) := by
    unfold vsOf
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hm := hU _ (finv_spec hE u (by rw [← es2]; exact List.mem_range.1 hj)).1
    simp only [Function.comp, hκ]
    rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf hm]; rfl
  rw [hv]
  refine mem_sortedVecs U _ 0 _ (by simp) ?_ fun j hj => ?_
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_range] at ha hb
    simp only [List.getElem_range]
    have fa := finv_spec hE u (show a < #(sch T u) by rw [← es2]; exact ha)
    have fb := finv_spec hE u (show b < #(sch T u) by rw [← es2]; exact hb)
    exact enumOf_le fa.1 fb.1 (by rw [fa.2, fb.2]; exact hab)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hj
    have hm := hU _ (finv_spec hE u (by rw [← es2]; exact List.mem_range.1 hk)).1
    exact ⟨Nat.zero_le _, List.idxOf_lt_length_of_mem hm⟩

/-- Display parent order: height-one parents by child count, height-two parents by `σ` of their
rank under `κ`. -/
noncomputable def eDisp (u : V) (κ : V → ℕ) (σ : ℕ → ℕ) (c : V) : ℕ :=
  if c ∈ hch T u then oR1 T u c else #(hch T u) + σ (enumOf (sch T u) κ c)

theorem enum_disp (u : V) (κ : V → ℕ) {H S L N D : ℕ} {pp lc rs rc ls lk σ : ℕ → ℕ}
    {ord vs : List (List ℕ)} (hH : #(hch T u) = H) (hS : s2 T u = S) (hL : H + S = L)
    (hh1 : ∀ c ∈ hch T u, #(T.ch c) = 1 ∧ #(bch T c) = 1) (hv : vsOf T u κ = vs)
    (tσ : ∀ j < S, σ j < S) (tσi : ∀ j < S, ∀ j' < S, σ j = σ j' → j = j')
    (tord0 : ∀ p < H, ord.getD p [] = [0]) (tordS : ∀ j < S, vs.getD j [] = ord.getD (H + σ j) [])
    (tP : ∀ p < L, ∀ i < rc p, rs p + i < N ∧ pp (rs p + i) = p)
    (tL : ∀ r < N, ∀ j < lk r, ls r + j < D ∧ lc (ls r + j) = r)
    (trc : ∀ p < L, (ord.getD p []).length ≤ rc p)
    (tlk : ∀ p < L, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i)) :
    Enum T u (tLv T u) L N D pp lc (oD T u) (eDisp T u κ σ) (eGs T (eDisp T u κ σ) rs)
      (eLs T (eDisp T u κ σ) rs ls) := by
  have hE := enumOf_enum (sch T u) κ
  have eh : ∀ c ∈ hch T u, eDisp T u κ σ c = oR1 T u c := fun c hc => by simp only [eDisp, if_pos hc]
  have es : ∀ c ∈ sch T u, eDisp T u κ σ c = H + σ (enumOf (sch T u) κ c) := fun c hc => by
    simp only [eDisp, if_neg (disjoint_right.1 (hch_sch_disj T u) hc), hH]
  have hsl : ∀ c ∈ sch T u, enumOf (sch T u) κ c < S := fun c hc => by
    rw [← hS, es2]; exact hE.lt c hc
  refine enum_prof T u (ord := ord) (fun v hv' => ?_) (fun v hv' w hw h => ?_) (fun c hc => ?_)
    tP tL trc tlk
  · rcases mem_union.1 ((pars_eq T u) ▸ hv') with a | a
    · rw [eh v a]; have := oR1_lt T a; omega
    · rw [es v a]; have := tσ _ (hsl v a); omega
  · rcases mem_union.1 ((pars_eq T u) ▸ hv') with a | a <;>
      rcases mem_union.1 ((pars_eq T u) ▸ hw) with b | b
    · rw [eh v a, eh w b] at h; exact (enumOf_enum (hch T u) fun c => #(T.ch c)).inj v a w b h
    · rw [eh v a, es w b] at h; have := oR1_lt T a; omega
    · rw [es v a, eh w b] at h; have := oR1_lt T b; omega
    · rw [es v a, es w b] at h
      exact hE.inj v a w b (tσi _ (hsl v a) _ (hsl w b) (by omega))
  · rcases mem_union.1 ((pars_eq T u) ▸ hc) with a | a
    · rw [eh c a, tord0 _ (by have := oR1_lt T a; omega)]
      refine length_one_zero (by rw [profOf_length]; exact (hh1 c a).1) ?_
      rw [profOf_countP]
      have := (hh1 c a).2
      unfold bch at this
      rw [← this]
      congr 1; ext w; simp [Finset.card_eq_zero]
    · rw [es c a, ← tordS _ (hsl c a), ← hv, vsOf_getD T u κ a]

end Tree

end SevenFifths
