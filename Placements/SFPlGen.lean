import SFFinMemb
import SFFinXtwoGen

/-!
# Certificate trees over `codes` for any per-code check (a copy of `SFFinXtwoGen` with the check
as a parameter)
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace PG

variable {α : Type} {chk : List (List ℕ) → α → Bool}

/-- Every code below the node has a certificate. -/
def GOK (chk : List (List ℕ) → α → Bool) (B : List (List (List ℕ))) (n : ℕ) (lo : List ℕ) (lc zc pc S : ℕ)
    (pre : List (List ℕ)) : Prop :=
  ∀ Ps ∈ genP B n lo lc zc pc S, ∃ x, chk (pre ++ Ps) x = true

/-- One certificate per code, in order. -/
def leafChk (chk : List (List ℕ) → α → Bool) (B : List (List (List ℕ))) (n : ℕ) (lo : List ℕ) (lc zc pc S : ℕ)
    (pre : List (List ℕ)) (cs : List α) : Bool :=
  let L := genP B n lo lc zc pc S
  (L.length == cs.length) && (L.zip cs).all fun p => chk (pre ++ p.1) p.2

theorem zip_all_of {α β : Type*} {L : List α} {cs : List β} {f : α → β → Bool}
    (hl : L.length ≤ cs.length) (h : (L.zip cs).all (fun p => f p.1 p.2) = true) :
    ∀ a ∈ L, ∃ b, f a b = true := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  rw [List.all_eq_true] at h
  have := h (L[i], cs[i]) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
  exact ⟨_, this⟩

theorem gok_of_leaf {B : List (List (List ℕ))} {n : ℕ} {lo : List ℕ} {lc zc pc S : ℕ}
    {pre : List (List ℕ)} {cs : List α} (h : leafChk chk B n lo lc zc pc S pre cs = true) :
    GOK chk B n lo lc zc pc S pre := by
  simp only [leafChk, Bool.and_eq_true, beq_iff_eq] at h
  exact zip_all_of h.1.le h.2

/-- A certificate tree. -/
inductive CT (α : Type) | leaf (cs : List α) | node (ks : List (CT α))

/-- Check of a certificate tree at a node. -/
def ctChk (chk : List (List ℕ) → α → Bool) (B : List (List (List ℕ))) :
    ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ) → CT α → Bool
  | n, lo, lc, zc, pc, S, pre, .leaf cs => leafChk chk B n lo lc zc pc S pre cs
  | 0, _, _, _, _, _, _, .node _ => false
  | n + 1, lo, lc, zc, pc, S, pre, .node ks =>
    ((kidsP B n lo lc zc pc S).length == ks.length) &&
    ((kidsP B n lo lc zc pc S).zip ks).all fun q =>
      ctChk chk B n q.1.2 (lc - mx q.1.2) (zc - zC q.1.2) (pc - pC q.1.2) (S - q.1.1)
        (pre ++ [q.1.2]) q.2

theorem gok_of_ct {B : List (List (List ℕ))} :
    ∀ (n : ℕ) (lo : List ℕ) (lc zc pc S : ℕ) (pre : List (List ℕ)) (t : CT α),
      ctChk chk B n lo lc zc pc S pre t = true → GOK chk B n lo lc zc pc S pre
  | n, lo, lc, zc, pc, S, pre, .leaf cs, h => by
    cases n <;> exact gok_of_leaf (cs := cs) (by simpa [ctChk] using h)
  | 0, _, _, _, _, _, _, .node _, h => by simp [ctChk] at h
  | n + 1, lo, lc, zc, pc, S, pre, .node ks, h => by
    simp only [ctChk, Bool.and_eq_true, beq_iff_eq] at h
    intro Ps hPs
    obtain ⟨p, hp, Ps', hP', rfl⟩ := mem_genP_succ hPs
    obtain ⟨t, ht⟩ := zip_all_of (f := fun q t => ctChk chk B n q.2 (lc - mx q.2) (zc - zC q.2)
      (pc - pC q.2) (S - q.1) (pre ++ [q.2]) t) h.1.le h.2 p hp
    obtain ⟨x, hx⟩ := gok_of_ct n _ _ _ _ _ _ t ht Ps' hP'
    exact ⟨x, by simpa using hx⟩

/-- The `i`-th child is fine. -/
def KidOK (chk : List (List ℕ) → α → Bool) (B : List (List (List ℕ))) (n : ℕ) (lo : List ℕ) (lc zc pc S : ℕ)
    (pre : List (List ℕ)) (i : ℕ) : Prop :=
  ∀ p, (kidsP B n lo lc zc pc S)[i]? = some p →
    GOK chk B n p.2 (lc - mx p.2) (zc - zC p.2) (pc - pC p.2) (S - p.1) (pre ++ [p.2])

theorem gok_of_kids {B : List (List (List ℕ))} {n : ℕ} {lo : List ℕ} {lc zc pc S : ℕ}
    {pre : List (List ℕ)} {m : ℕ} (hm : (kidsP B n lo lc zc pc S).length = m)
    (h : ∀ i < m, KidOK chk B n lo lc zc pc S pre i) : GOK chk B (n + 1) lo lc zc pc S pre := by
  intro Ps hPs
  obtain ⟨p, hp, Ps', hP', rfl⟩ := mem_genP_succ hPs
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  obtain ⟨x, hx⟩ := h i (hm ▸ hi) _ (List.getElem?_eq_getElem hi) Ps' hP'
  exact ⟨x, by simpa using hx⟩

/-- Children `a, a + 1, …` checked by certificate trees. -/
def segChk (chk : List (List ℕ) → α → Bool) (B : List (List (List ℕ))) (n : ℕ) (lo : List ℕ) (lc zc pc S : ℕ)
    (pre : List (List ℕ)) (a : ℕ) (ts : List (CT α)) : Bool :=
  let K := (kidsP B n lo lc zc pc S).drop a
  decide (ts.length ≤ K.length) && (K.zip ts).all fun q =>
    ctChk chk B n q.1.2 (lc - mx q.1.2) (zc - zC q.1.2) (pc - pC q.1.2) (S - q.1.1)
      (pre ++ [q.1.2]) q.2

theorem kid_of_seg {B : List (List (List ℕ))} {n : ℕ} {lo : List ℕ} {lc zc pc S : ℕ}
    {pre : List (List ℕ)} {a : ℕ} {ts : List (CT α)} (h : segChk chk B n lo lc zc pc S pre a ts = true) :
    ∀ i, a ≤ i → i < a + ts.length → KidOK chk B n lo lc zc pc S pre i := by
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
theorem kid_of_big {B : List (List (List ℕ))} {n : ℕ} {lo : List ℕ} {lc zc pc S : ℕ}
    {pre : List (List ℕ)} {i σ : ℕ} {x : List ℕ} {lc' zc' pc' S' : ℕ} {pre' : List (List ℕ)}
    (he : ((kidsP B n lo lc zc pc S)[i]? == some (σ, x)) && (lc - mx x == lc') &&
      (zc - zC x == zc') && (pc - pC x == pc') && (S - σ == S') && (pre ++ [x] == pre') = true)
    (hg : GOK chk B n x lc' zc' pc' S' pre') : KidOK chk B n lo lc zc pc S pre i := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨h1, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := he
  intro p hp
  rw [h1] at hp
  cases hp
  exact hg

/-- The root's `genP` node. -/
def RGOK (chk : List (List ℕ) → α → Bool) (τ : Tup) (p : ℕ × List (List ℕ)) : Prop :=
  GOK chk (blocks (τ.h + τ.l + τ.ρ) τ.P (τ.P + τ.e)) τ.s [] τ.l (τ.h + τ.l + τ.ρ - p.1) τ.P
    (τ.P + τ.e) (List.replicate τ.t [] ++ p.2)

/-- Every code of the row has a certificate. -/
def RowOK (chk : List (List ℕ) → α → Bool) (τ : Tup) : Prop := ∀ c ∈ codes τ, ∃ x, chk c x = true

def RootOK (chk : List (List ℕ) → α → Bool) (τ : Tup) (j : ℕ) : Prop := ∀ p, (rootsL τ)[j]? = some p → RGOK chk τ p

theorem row_of_roots {τ : Tup} {m : ℕ} (hm : (rootsL τ).length = m)
    (h : ∀ j < m, RootOK chk τ j) : RowOK chk τ := by
  intro c hc
  obtain ⟨p, hp, Ps, hP, rfl⟩ := mem_codes hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
  obtain ⟨x, hx⟩ := h j (hm ▸ hj) _ (List.getElem?_eq_getElem hj) Ps hP
  exact ⟨x, by simpa using hx⟩

/-- Roots `a, a + 1, …` checked by certificate trees. -/
def rsegChk (chk : List (List ℕ) → α → Bool) (τ : Tup) (a : ℕ) (ts : List (CT α)) : Bool :=
  let K := (rootsL τ).drop a
  decide (ts.length ≤ K.length) && (K.zip ts).all fun q =>
    ctChk chk (blocks (τ.h + τ.l + τ.ρ) τ.P (τ.P + τ.e)) τ.s [] τ.l (τ.h + τ.l + τ.ρ - q.1.1) τ.P
      (τ.P + τ.e) (List.replicate τ.t [] ++ q.1.2) q.2

theorem root_of_seg {τ : Tup} {a : ℕ} {ts : List (CT α)} (h : rsegChk chk τ a ts = true) :
    ∀ j, a ≤ j → j < a + ts.length → RootOK chk τ j := by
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
theorem root_of_big {τ : Tup} {j : ℕ} {p : ℕ × List (List ℕ)} {T' P' D' zc : ℕ}
    {pre : List (List ℕ)}
    (he : ((rootsL τ)[j]? == some p) && (τ.h + τ.l + τ.ρ == T') && (τ.P == P') &&
      (τ.P + τ.e == D') && (T' - p.1 == zc) && (List.replicate τ.t [] ++ p.2 == pre) = true)
    (hg : GOK chk (blocks T' P' D') τ.s [] τ.l zc P' D' pre) : RootOK chk τ j := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨h1, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := he
  intro q hq
  rw [h1] at hq
  cases hq
  exact hg


end PG

end SevenFifths
