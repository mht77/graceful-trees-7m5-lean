import SFFinXtwoChk

/-!
# Splitting the `x_two` check into small kernel checks

`GOK`: every code below a node of the `genP` recursion has a certificate. A node is checked
either at once (`ctChk` on a certificate tree `CT`) or child by child (`KidOK`), with the children
in index ranges. The same for the roots `(zh, Hs)` of a row and for the rows of `ttab`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-- Children of a `genP B (n + 1)` node: `(σ, x)`. -/
def kidsP (B : List (List (List ℕ))) (n : ℕ) (lo : List ℕ) (lc zc pc S : ℕ) :
    List (ℕ × List ℕ) :=
  (List.range' lo.sum (S / (n + 1) + 1 - lo.sum)).flatMap fun σ =>
    ((B.getD σ []).filter fun x => ckLe lo x && decide (mx x ≤ lc) && decide (zC x ≤ zc) &&
      decide (pC x ≤ pc)).map fun x => (σ, x)

theorem mem_genP_succ {B : List (List (List ℕ))} {n : ℕ} {lo : List ℕ} {lc zc pc S : ℕ}
    {Ps : List (List ℕ)} (h : Ps ∈ genP B (n + 1) lo lc zc pc S) :
    ∃ p ∈ kidsP B n lo lc zc pc S, ∃ Ps' ∈ genP B n p.2 (lc - mx p.2) (zc - zC p.2) (pc - pC p.2)
      (S - p.1), Ps = p.2 :: Ps' := by
  simp only [genP, List.mem_flatMap, List.mem_map] at h
  obtain ⟨σ, hσ, x, hx, Ps', hP, rfl⟩ := h
  exact ⟨(σ, x), by
    simp only [kidsP, List.mem_flatMap, List.mem_map]
    exact ⟨σ, hσ, x, hx, rfl⟩, Ps', hP, rfl⟩

/-- Every code below the node has a certificate. -/
def GOK (B : List (List (List ℕ))) (A B' : ℕ) (n : ℕ) (lo : List ℕ) (lc zc pc S : ℕ)
    (pre : List (List ℕ)) : Prop :=
  ∀ Ps ∈ genP B n lo lc zc pc S, ∃ x, xcChk (pre ++ Ps) A B' x = true

/-- One certificate per code, in order. -/
def leafChk (B : List (List (List ℕ))) (A B' : ℕ) (n : ℕ) (lo : List ℕ) (lc zc pc S : ℕ)
    (pre : List (List ℕ)) (cs : List XC) : Bool :=
  let L := genP B n lo lc zc pc S
  (L.length == cs.length) && (L.zip cs).all fun p => xcChk (pre ++ p.1) A B' p.2

theorem zip_all_of {α β : Type*} {L : List α} {cs : List β} {f : α → β → Bool}
    (hl : L.length ≤ cs.length) (h : (L.zip cs).all (fun p => f p.1 p.2) = true) :
    ∀ a ∈ L, ∃ b, f a b = true := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  rw [List.all_eq_true] at h
  have := h (L[i], cs[i]) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
  exact ⟨_, this⟩

theorem gok_of_leaf {B : List (List (List ℕ))} {A B' n : ℕ} {lo : List ℕ} {lc zc pc S : ℕ}
    {pre : List (List ℕ)} {cs : List XC} (h : leafChk B A B' n lo lc zc pc S pre cs = true) :
    GOK B A B' n lo lc zc pc S pre := by
  simp only [leafChk, Bool.and_eq_true, beq_iff_eq] at h
  exact zip_all_of h.1.le h.2

/-- A certificate tree. -/
inductive CT | leaf (cs : List XC) | node (ks : List CT)

/-- Check of a certificate tree at a node. -/
def ctChk (B : List (List (List ℕ))) (A B' : ℕ) :
    ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ) → CT → Bool
  | n, lo, lc, zc, pc, S, pre, .leaf cs => leafChk B A B' n lo lc zc pc S pre cs
  | 0, _, _, _, _, _, _, .node _ => false
  | n + 1, lo, lc, zc, pc, S, pre, .node ks =>
    ((kidsP B n lo lc zc pc S).length == ks.length) &&
    ((kidsP B n lo lc zc pc S).zip ks).all fun q =>
      ctChk B A B' n q.1.2 (lc - mx q.1.2) (zc - zC q.1.2) (pc - pC q.1.2) (S - q.1.1)
        (pre ++ [q.1.2]) q.2

theorem gok_of_ct {B : List (List (List ℕ))} {A B' : ℕ} :
    ∀ (n : ℕ) (lo : List ℕ) (lc zc pc S : ℕ) (pre : List (List ℕ)) (t : CT),
      ctChk B A B' n lo lc zc pc S pre t = true → GOK B A B' n lo lc zc pc S pre
  | n, lo, lc, zc, pc, S, pre, .leaf cs, h => by
    cases n <;> exact gok_of_leaf (cs := cs) (by simpa [ctChk] using h)
  | 0, _, _, _, _, _, _, .node _, h => by simp [ctChk] at h
  | n + 1, lo, lc, zc, pc, S, pre, .node ks, h => by
    simp only [ctChk, Bool.and_eq_true, beq_iff_eq] at h
    intro Ps hPs
    obtain ⟨p, hp, Ps', hP', rfl⟩ := mem_genP_succ hPs
    obtain ⟨t, ht⟩ := zip_all_of (f := fun q t => ctChk B A B' n q.2 (lc - mx q.2) (zc - zC q.2)
      (pc - pC q.2) (S - q.1) (pre ++ [q.2]) t) h.1.le h.2 p hp
    obtain ⟨x, hx⟩ := gok_of_ct n _ _ _ _ _ _ t ht Ps' hP'
    exact ⟨x, by simpa using hx⟩

/-- The `i`-th child is fine. -/
def KidOK (B : List (List (List ℕ))) (A B' : ℕ) (n : ℕ) (lo : List ℕ) (lc zc pc S : ℕ)
    (pre : List (List ℕ)) (i : ℕ) : Prop :=
  ∀ p, (kidsP B n lo lc zc pc S)[i]? = some p →
    GOK B A B' n p.2 (lc - mx p.2) (zc - zC p.2) (pc - pC p.2) (S - p.1) (pre ++ [p.2])

theorem gok_of_kids {B : List (List (List ℕ))} {A B' n : ℕ} {lo : List ℕ} {lc zc pc S : ℕ}
    {pre : List (List ℕ)} {m : ℕ} (hm : (kidsP B n lo lc zc pc S).length = m)
    (h : ∀ i < m, KidOK B A B' n lo lc zc pc S pre i) : GOK B A B' (n + 1) lo lc zc pc S pre := by
  intro Ps hPs
  obtain ⟨p, hp, Ps', hP', rfl⟩ := mem_genP_succ hPs
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  obtain ⟨x, hx⟩ := h i (hm ▸ hi) _ (List.getElem?_eq_getElem hi) Ps' hP'
  exact ⟨x, by simpa using hx⟩

/-- Children `a, a + 1, …` checked by certificate trees. -/
def segChk (B : List (List (List ℕ))) (A B' : ℕ) (n : ℕ) (lo : List ℕ) (lc zc pc S : ℕ)
    (pre : List (List ℕ)) (a : ℕ) (ts : List CT) : Bool :=
  let K := (kidsP B n lo lc zc pc S).drop a
  decide (ts.length ≤ K.length) && (K.zip ts).all fun q =>
    ctChk B A B' n q.1.2 (lc - mx q.1.2) (zc - zC q.1.2) (pc - pC q.1.2) (S - q.1.1)
      (pre ++ [q.1.2]) q.2

theorem kid_of_seg {B : List (List (List ℕ))} {A B' n : ℕ} {lo : List ℕ} {lc zc pc S : ℕ}
    {pre : List (List ℕ)} {a : ℕ} {ts : List CT} (h : segChk B A B' n lo lc zc pc S pre a ts = true) :
    ∀ i, a ≤ i → i < a + ts.length → KidOK B A B' n lo lc zc pc S pre i := by
  intro i h1 h2 p hp
  simp only [segChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  set K := (kidsP B n lo lc zc pc S).drop a
  have hK : K[i - a]? = some p := by
    simp only [K, List.getElem?_drop]; rw [show a + (i - a) = i by omega]; exact hp
  have hl : i - a < K.length := (List.getElem?_eq_some_iff.1 hK).1
  have hKi : K[i - a] = p := (List.getElem?_eq_some_iff.1 hK).2
  have := h.2 (K[i - a], ts[i - a]) (List.mem_iff_getElem.2 ⟨i - a, by simp; omega, by simp⟩)
  rw [hKi] at this
  exact gok_of_ct _ _ _ _ _ _ _ _ this

/-- A child proved separately. -/
theorem kid_of_big {B : List (List (List ℕ))} {A B' n : ℕ} {lo : List ℕ} {lc zc pc S : ℕ}
    {pre : List (List ℕ)} {i σ : ℕ} {x : List ℕ} {lc' zc' pc' S' : ℕ} {pre' : List (List ℕ)}
    (he : ((kidsP B n lo lc zc pc S)[i]? == some (σ, x)) && (lc - mx x == lc') &&
      (zc - zC x == zc') && (pc - pC x == pc') && (S - σ == S') && (pre ++ [x] == pre') = true)
    (hg : GOK B A B' n x lc' zc' pc' S' pre') : KidOK B A B' n lo lc zc pc S pre i := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨h1, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := he
  intro p hp
  rw [h1] at hp
  cases hp
  exact hg

/-! ## Roots of a row -/

/-- The roots `(zh, Hs)` of `codes τ`. -/
def rootsL (τ : Tup) : List (ℕ × List (List ℕ)) :=
  (List.range' τ.h (τ.h + τ.l + τ.ρ + 1 - τ.h)).flatMap fun zh => (genH τ.h 1 zh).map fun Hs => (zh, Hs)

/-- The root's `genP` node. -/
def RGOK (τ : Tup) (A B' : ℕ) (p : ℕ × List (List ℕ)) : Prop :=
  GOK (blocks (τ.h + τ.l + τ.ρ) τ.P (τ.P + τ.e)) A B' τ.s [] τ.l (τ.h + τ.l + τ.ρ - p.1) τ.P
    (τ.P + τ.e) (List.replicate τ.t [] ++ p.2)

theorem mem_codes {τ : Tup} {c : List (List ℕ)} (h : c ∈ codes τ) :
    ∃ p ∈ rootsL τ, ∃ Ps ∈ genP (blocks (τ.h + τ.l + τ.ρ) τ.P (τ.P + τ.e)) τ.s [] τ.l
      (τ.h + τ.l + τ.ρ - p.1) τ.P (τ.P + τ.e), c = List.replicate τ.t [] ++ p.2 ++ Ps := by
  simp only [codes, List.mem_flatMap, List.mem_map] at h
  obtain ⟨zh, hz, Hs, hH, Ps, hP, rfl⟩ := h
  exact ⟨(zh, Hs), by simp only [rootsL, List.mem_flatMap, List.mem_map]; exact ⟨zh, hz, Hs, hH, rfl⟩,
    Ps, hP, rfl⟩

/-- Every code of the row has a certificate. -/
def RowOK (τ : Tup) (A B' : ℕ) : Prop := ∀ c ∈ codes τ, ∃ x, xcChk c A B' x = true

def RootOK (τ : Tup) (A B' : ℕ) (j : ℕ) : Prop := ∀ p, (rootsL τ)[j]? = some p → RGOK τ A B' p

theorem row_of_roots {τ : Tup} {A B' m : ℕ} (hm : (rootsL τ).length = m)
    (h : ∀ j < m, RootOK τ A B' j) : RowOK τ A B' := by
  intro c hc
  obtain ⟨p, hp, Ps, hP, rfl⟩ := mem_codes hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
  obtain ⟨x, hx⟩ := h j (hm ▸ hj) _ (List.getElem?_eq_getElem hj) Ps hP
  exact ⟨x, by simpa using hx⟩

/-- Roots `a, a + 1, …` checked by certificate trees. -/
def rsegChk (τ : Tup) (A B' : ℕ) (a : ℕ) (ts : List CT) : Bool :=
  let K := (rootsL τ).drop a
  decide (ts.length ≤ K.length) && (K.zip ts).all fun q =>
    ctChk (blocks (τ.h + τ.l + τ.ρ) τ.P (τ.P + τ.e)) A B' τ.s [] τ.l (τ.h + τ.l + τ.ρ - q.1.1) τ.P
      (τ.P + τ.e) (List.replicate τ.t [] ++ q.1.2) q.2

theorem root_of_seg {τ : Tup} {A B' a : ℕ} {ts : List CT} (h : rsegChk τ A B' a ts = true) :
    ∀ j, a ≤ j → j < a + ts.length → RootOK τ A B' j := by
  intro j h1 h2 p hp
  simp only [rsegChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  set K := (rootsL τ).drop a
  have hK : K[j - a]? = some p := by
    simp only [K, List.getElem?_drop]; rw [show a + (j - a) = j by omega]; exact hp
  have hl : j - a < K.length := (List.getElem?_eq_some_iff.1 hK).1
  have hKi : K[j - a] = p := (List.getElem?_eq_some_iff.1 hK).2
  have := h.2 (K[j - a], ts[j - a]) (List.mem_iff_getElem.2 ⟨j - a, by simp; omega, by simp⟩)
  rw [hKi] at this
  exact gok_of_ct _ _ _ _ _ _ _ _ this

/-- A root proved separately. -/
theorem root_of_big {τ : Tup} {A B' j : ℕ} {p : ℕ × List (List ℕ)} {T' P' D' zc : ℕ}
    {pre : List (List ℕ)}
    (he : ((rootsL τ)[j]? == some p) && (τ.h + τ.l + τ.ρ == T') && (τ.P == P') &&
      (τ.P + τ.e == D') && (T' - p.1 == zc) && (List.replicate τ.t [] ++ p.2 == pre) = true)
    (hg : GOK (blocks T' P' D') A B' τ.s [] τ.l zc P' D' pre) : RootOK τ A B' j := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨h1, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := he
  intro q hq
  rw [h1] at hq
  cases hq
  exact hg

/-! ## Rows of the table -/

/-- The score-two rows of `ttab`. -/
def p2rows : List (Tup × Option (ℕ × ℕ)) :=
  (ttab.filter fun e => e.c == .p2).map fun e => (e.τ, e.w)

def RowOK' (r : Tup × Option (ℕ × ℕ)) : Prop := ∀ A B, r.2 = some (A, B) → RowOK r.1 A B

theorem tab_of_rows {L : List (Tup × Option (ℕ × ℕ))} (hL : p2rows = L) {m : ℕ}
    (hm : L.length = m) (h : ∀ i < m, ∀ r, L[i]? = some r → RowOK' r) :
    ∀ τ A B, termOf τ = some .p2 → twid τ = some (A, B) → RowOK τ A B := by
  intro τ A B ht hw
  unfold termOf at ht
  unfold twid at hw
  obtain ⟨e, he, hc⟩ := Option.map_eq_some_iff.1 ht
  rw [he, Option.bind_some] at hw
  have hm' := List.mem_of_find?_eq_some he
  have hτ := List.find?_some he
  rw [beq_iff_eq] at hτ
  subst hτ
  have hr : (e.τ, e.w) ∈ L := by
    rw [← hL]
    simp only [p2rows, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨e, ⟨hm', hc⟩, rfl⟩
  obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.1 hr
  exact h i (hm ▸ hi) _ (by rw [List.getElem?_eq_getElem hi, hi']) A B hw

/-! ## `x_two` from the table -/

section XTwo

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem x_two_of (hall : ∀ τ A B, termOf τ = some .p2 → twid τ = some (A, B) → RowOK τ A B)
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (h0 : memb T u = ∅) (ht : termOf (tupOf T u) = some .p2) {A B : ℕ}
    (hw : twid (tupOf T u) = some (A, B)) :
    Zero T.par col (shortT T u) u (A - 1) B ∨ IsE T u A B := by
  obtain ⟨hc, hs⟩ := shortT_code T u
  obtain ⟨x, hx⟩ := hall _ _ _ ht hw _ hc
  have hP : IsPiece T.par col (shortT T u) u := by
    have := piece_isPiece T col hcol u (W := ∅) (empty_subset _)
    rwa [piece_empty] at this
  rcases xc_sound hP hs hx with h | ⟨e, he, hse, hA, hB⟩
  · exact Or.inl h
  · refine Or.inr ⟨e, he, ?_, hA, hB⟩
    have hd : T.desc u = shortT T u := by rw [desc_eq_piece, h0, piece_empty]
    show IsShapeOn T.par (T.desc u) u e.1
    rw [hd]
    exact hse

end XTwo

end SevenFifths
