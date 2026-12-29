import SFPlGen

/-!
# Splitting one expensive `segChk` / `rsegChk` check into several smaller kernel checks

Used by `work/place/deepsplit.py`: a generated theorem keeps its statement and is proved from
pieces, each a separate declaration, so that no single kernel check holds the whole computation.
-/

open Finset PairedSurplus

namespace SevenFifths

namespace PG

variable {α : Type} {chk : List (List ℕ) → α → Bool}

/-- `leafChk` on an explicit list of codes. -/
def lchk (chk : List (List ℕ) → α → Bool) (L : List (List (List ℕ))) (pre : List (List ℕ))
    (cs : List α) : Bool :=
  (L.length == cs.length) && (L.zip cs).all fun p => chk (pre ++ p.1) p.2

theorem leafChk_eq (B : List (List (List ℕ))) (n : ℕ) (lo : List ℕ) (lc zc pc S : ℕ)
    (pre : List (List ℕ)) (cs : List α) :
    leafChk chk B n lo lc zc pc S pre cs = lchk chk (genP B n lo lc zc pc S) pre cs := rfl

theorem lchk_append {L1 L2 : List (List (List ℕ))} {pre : List (List ℕ)} {c1 c2 : List α}
    (h1 : lchk chk L1 pre c1 = true) (h2 : lchk chk L2 pre c2 = true) :
    lchk chk (L1 ++ L2) pre (c1 ++ c2) = true := by
  simp only [lchk, Bool.and_eq_true, beq_iff_eq] at *
  refine ⟨by simp [h1.1, h2.1], ?_⟩
  rw [List.zip_append h1.1, List.all_append, h1.2, h2.2]; rfl

theorem lchk_map {L : List (List (List ℕ))} {pre : List (List ℕ)} {x : List ℕ} {cs : List α} :
    lchk chk (L.map (x :: ·)) pre cs = lchk chk L (pre ++ [x]) cs := by
  simp [lchk, List.zip_map_left, List.all_map, Function.comp_def]

theorem lchk_nil {pre : List (List ℕ)} : lchk chk [] pre ([] : List α) = true := rfl

theorem ctChk_leaf (B : List (List (List ℕ))) (n : ℕ) (lo : List ℕ) (lc zc pc S : ℕ)
    (pre : List (List ℕ)) (cs : List α) :
    ctChk chk B n lo lc zc pc S pre (.leaf cs) = leafChk chk B n lo lc zc pc S pre cs := by
  cases n <;> rfl

/-- The codes below a kid, with the kid in front. -/
def kidL (B : List (List (List ℕ))) (n : ℕ) (lc zc pc S : ℕ) (q : ℕ × List ℕ) :
    List (List (List ℕ)) :=
  (genP B n q.2 (lc - mx q.2) (zc - zC q.2) (pc - pC q.2) (S - q.1)).map (q.2 :: ·)

theorem genP_succ_eq (B : List (List (List ℕ))) (m : ℕ) (lo : List ℕ) (lc zc pc S : ℕ) :
    genP B (m + 1) lo lc zc pc S = (kidsP B m lo lc zc pc S).flatMap (kidL B m lc zc pc S) := by
  simp only [genP, kidsP, kidL, List.flatMap_assoc, List.flatMap_map]

/-- Codes below kids `a, a+1, …` of the node match `cs`. -/
def LeafFrom (chk : List (List ℕ) → α → Bool) (B : List (List (List ℕ))) (m : ℕ) (lo : List ℕ)
    (lc zc pc S : ℕ) (pre : List (List ℕ)) (a : ℕ) (cs : List α) : Prop :=
  lchk chk (((kidsP B m lo lc zc pc S).drop a).flatMap (kidL B m lc zc pc S)) pre cs = true

/-- Kids `a, …, a+k-1` checked together. -/
def lpChk (chk : List (List ℕ) → α → Bool) (B : List (List (List ℕ))) (m : ℕ) (lo : List ℕ)
    (lc zc pc S : ℕ) (pre : List (List ℕ)) (a k : ℕ) (cs : List α) : Bool :=
  lchk chk ((((kidsP B m lo lc zc pc S).drop a).take k).flatMap (kidL B m lc zc pc S)) pre cs

theorem leaf_of_from {B : List (List (List ℕ))} {m : ℕ} {lo : List ℕ} {lc zc pc S : ℕ}
    {pre : List (List ℕ)} {cs : List α} (h : LeafFrom chk B m lo lc zc pc S pre 0 cs) :
    leafChk chk B (m + 1) lo lc zc pc S pre cs = true := by
  rw [leafChk_eq, genP_succ_eq]; simpa [LeafFrom] using h

theorem from_end {B : List (List (List ℕ))} {m : ℕ} {lo : List ℕ} {lc zc pc S : ℕ}
    {pre : List (List ℕ)} {a : ℕ} (h : decide ((kidsP B m lo lc zc pc S).length ≤ a) = true) :
    LeafFrom chk B m lo lc zc pc S pre a [] := by
  simp only [decide_eq_true_eq] at h
  simp [LeafFrom, List.drop_eq_nil_of_le h, lchk_nil]

theorem from_piece {B : List (List (List ℕ))} {m : ℕ} {lo : List ℕ} {lc zc pc S : ℕ}
    {pre : List (List ℕ)} {a k : ℕ} {c1 c2 : List α}
    (h1 : lpChk chk B m lo lc zc pc S pre a k c1 = true)
    (h2 : LeafFrom chk B m lo lc zc pc S pre (a + k) c2) {cs : List α} (hc : c1 ++ c2 = cs := by rfl) :
    LeafFrom chk B m lo lc zc pc S pre a cs := by
  subst hc
  unfold LeafFrom
  rw [← List.take_append_drop k ((kidsP B m lo lc zc pc S).drop a), List.flatMap_append,
    List.drop_drop]
  exact lchk_append h1 h2

theorem from_big {B : List (List (List ℕ))} {m : ℕ} {lo : List ℕ} {lc zc pc S : ℕ}
    {pre : List (List ℕ)} {a σ : ℕ} {x : List ℕ} {lc' zc' pc' S' : ℕ} {pre' : List (List ℕ)}
    {c1 c2 : List α}
    (he : ((kidsP B m lo lc zc pc S)[a]? == some (σ, x)) && (lc - mx x == lc') &&
      (zc - zC x == zc') && (pc - pC x == pc') && (S - σ == S') && (pre ++ [x] == pre') = true)
    (h1 : leafChk chk B m x lc' zc' pc' S' pre' c1 = true)
    (h2 : LeafFrom chk B m lo lc zc pc S pre (a + 1) c2) {cs : List α} (hc : c1 ++ c2 = cs := by rfl) :
    LeafFrom chk B m lo lc zc pc S pre a cs := by
  subst hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨h0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := he
  unfold LeafFrom at *
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.1 h0).1,
    (List.getElem?_eq_some_iff.1 h0).2, List.flatMap_cons]
  refine lchk_append ?_ h2
  rw [kidL, lchk_map]
  exact h1

theorem seg_append {B : List (List (List ℕ))} {n : ℕ} {lo : List ℕ} {lc zc pc S : ℕ}
    {pre : List (List ℕ)} {a : ℕ} {t1 t2 : List (CT α)}
    (h1 : segChk chk B n lo lc zc pc S pre a t1 = true)
    (h2 : segChk chk B n lo lc zc pc S pre (a + t1.length) t2 = true) {ts : List (CT α)}
    (ht : t1 ++ t2 = ts := by rfl) : segChk chk B n lo lc zc pc S pre a ts = true := by
  subst ht
  simp only [segChk, Bool.and_eq_true, decide_eq_true_eq] at *
  set K := kidsP B n lo lc zc pc S
  obtain ⟨l1, z1⟩ := h1
  obtain ⟨l2, z2⟩ := h2
  simp only [List.length_drop] at l1 l2
  refine ⟨by simp only [List.length_drop, List.length_append]; omega, ?_⟩
  rw [← List.take_append_drop t1.length (K.drop a), List.zip_append (by simp; omega),
    List.all_append, List.drop_drop]
  have e : (K.drop a).zip t1 = ((K.drop a).take t1.length).zip t1 := by
    rw [List.zip_eq_zip_take_min, Nat.min_eq_right (by simp; omega),
      List.take_of_length_le (le_refl _)]
  rw [e] at z1
  simp only [z1, z2, Bool.and_self]

theorem seg_one {B : List (List (List ℕ))} {n : ℕ} {lo : List ℕ} {lc zc pc S : ℕ}
    {pre : List (List ℕ)} {a σ : ℕ} {x : List ℕ} {lc' zc' pc' S' : ℕ} {pre' : List (List ℕ)}
    {cs : List α}
    (he : ((kidsP B n lo lc zc pc S)[a]? == some (σ, x)) && (lc - mx x == lc') &&
      (zc - zC x == zc') && (pc - pC x == pc') && (S - σ == S') && (pre ++ [x] == pre') = true)
    (h : leafChk chk B n x lc' zc' pc' S' pre' cs = true) :
    segChk chk B n lo lc zc pc S pre a [.leaf cs] = true := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨h0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := he
  have hl := (List.getElem?_eq_some_iff.1 h0).1
  simp only [segChk, List.drop_eq_getElem_cons hl, (List.getElem?_eq_some_iff.1 h0).2,
    List.length_cons, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    ctChk_leaf, h, Bool.and_true, decide_eq_true_eq]
  simp

theorem rseg_append {τ : Tup} {a : ℕ} {t1 t2 : List (CT α)}
    (h1 : rsegChk chk τ a t1 = true) (h2 : rsegChk chk τ (a + t1.length) t2 = true)
    {ts : List (CT α)} (ht : t1 ++ t2 = ts := by rfl) : rsegChk chk τ a ts = true := by
  subst ht
  simp only [rsegChk, Bool.and_eq_true, decide_eq_true_eq] at *
  set K := rootsL τ
  obtain ⟨l1, z1⟩ := h1
  obtain ⟨l2, z2⟩ := h2
  simp only [List.length_drop] at l1 l2
  refine ⟨by simp only [List.length_drop, List.length_append]; omega, ?_⟩
  rw [← List.take_append_drop t1.length (K.drop a), List.zip_append (by simp; omega),
    List.all_append, List.drop_drop]
  have e : (K.drop a).zip t1 = ((K.drop a).take t1.length).zip t1 := by
    rw [List.zip_eq_zip_take_min, Nat.min_eq_right (by simp; omega),
      List.take_of_length_le (le_refl _)]
  rw [e] at z1
  simp only [z1, z2, Bool.and_self]

theorem rseg_one {τ : Tup} {j : ℕ} {p : ℕ × List (List ℕ)} {T' P' D' zc : ℕ}
    {pre : List (List ℕ)} {cs : List α}
    (he : ((rootsL τ)[j]? == some p) && (τ.h + τ.l + τ.ρ == T') && (τ.P == P') &&
      (τ.P + τ.e == D') && (T' - p.1 == zc) && (List.replicate τ.t [] ++ p.2 == pre) = true)
    (h : leafChk chk (blocks T' P' D') τ.s [] τ.l zc P' D' pre cs = true) :
    rsegChk chk τ j [.leaf cs] = true := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨h0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := he
  have hl := (List.getElem?_eq_some_iff.1 h0).1
  simp only [rsegChk, List.drop_eq_getElem_cons hl, (List.getElem?_eq_some_iff.1 h0).2,
    List.length_cons, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    ctChk_leaf, h, Bool.and_true, decide_eq_true_eq]
  simp

end PG

end SevenFifths
