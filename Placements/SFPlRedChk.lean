import SFPlGen

/-!
# `P_redR`: the check per code and the reduction to the rows of `R` at score two

Per code of the short tree: a retained width index `j` and a zero-guard certificate of the word
with one attached `P` at `(a + 1, b + 2)`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- The check of `P_redR` for one code. -/
def rdChk (ws : List (ℕ × ℕ)) (code : List (List ℕ)) (x : ℕ × ZC) : Bool :=
  decide (x.1 < ws.length) && bdChk (wordC code) &&
    zcChk (attachW (wordC code) Shp.P.word) ((ws.getD x.1 (0, 0)).1 + 1)
      ((ws.getD x.1 (0, 0)).2 + 2) x.2

/-- The rows of `R` at score two. -/
def r2rows : List (Tup × List (ℕ × ℕ)) := (tab.filter fun e => e.c == .R2).map fun e => (e.τ, e.w)

def RdRow (r : Tup × List (ℕ × ℕ)) : Prop := PG.RowOK (rdChk r.2) r.1

theorem rd_of_rows {L : List (Tup × List (ℕ × ℕ))} (hL : r2rows = L) {m : ℕ} (hm : L.length = m)
    (h : ∀ i < m, ∀ r, L[i]? = some r → RdRow r) {τ : Tup} (hc : clsOf τ = some .R2) :
    PG.RowOK (rdChk (wdTab τ)) τ := by
  unfold clsOf at hc
  obtain ⟨e, he, hec⟩ := Option.map_eq_some_iff.1 hc
  have hτ := List.find?_some he
  rw [beq_iff_eq] at hτ
  have hw : wdTab τ = e.w := by unfold wdTab; rw [he]; rfl
  have hr : (e.τ, e.w) ∈ L := by
    rw [← hL]
    simp only [r2rows, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨e, ⟨List.mem_of_find?_eq_some he, hec⟩, rfl⟩
  obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.1 hr
  have := h i (hm ▸ hi) _ (by rw [List.getElem?_eq_getElem hi, hi'])
  rw [hw, ← hτ]
  exact this

theorem rowAtR {L : List (Tup × List (ℕ × ℕ))} {k : ℕ} {τ : Tup} {ws : List (ℕ × ℕ)}
    (hk : L[k]? = some (τ, ws)) (h : PG.RowOK (rdChk ws) τ) : ∀ r, L[k]? = some r → RdRow r := by
  intro r hr
  rw [hk] at hr
  cases hr
  exact h

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem redR_of (hall : ∀ τ, clsOf τ = some .R2 → PG.RowOK (rdChk (wdTab τ)) τ)
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {c : GD}
    (hc : clsOf (tupOf T u) = some c) :
    c.g = .R → c.d = 2 → ∀ x, memb T u = {x} → isP T x →
    ∃ ab ∈ wdT T u, Zero T.par col (piece T u {x}) u (ab.1 + 1) (ab.2 + 2) := by
  intro hg hd x h0 hx
  have hc2 : c = .R2 := by cases c <;> simp_all [GD.g, GD.d]
  subst hc2
  obtain ⟨⟨j, cz⟩, hch⟩ := hall _ hc _ (shortT_code T u).1
  simp only [rdChk, Bool.and_eq_true, decide_eq_true_eq] at hch
  obtain ⟨⟨hj, hb⟩, hz⟩ := hch
  have hxm : x ∈ memb T u := by rw [h0]; exact mem_singleton_self x
  have h1 : tupOf T u ≠ ⟨1, 3, 5, 0, 1, 0, 0⟩ := fun h => by rw [h] at hc; revert hc; decide +kernel
  have h2 : tupOf T u ≠ ⟨0, 3, 6, 0, 1, 0, 0⟩ := fun h => by rw [h] at hc; revert hc; decide +kernel
  refine ⟨(wdTab (tupOf T u)).getD j (0, 0), ?_, ?_⟩
  · unfold wdT; rw [wd_tab h1 h2]; exact mem_of_getD hj
  · exact zero_of_zc (piece_isPiece T col hcol u (by rw [h0])) (piece1_shape T hxm hx hb) hz

end Tree

end SevenFifths
