import SFFinMk

/-!
# Checks for `P_m4V`, `P_m4GK`, `P_m4C`

Per code of the short tree: a retained width index, a marker certificate on the word (no member,
`K` attached, or a member of `C` attached).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

def m0Chk (ws : List (ℕ × ℕ)) (code : List (List ℕ)) (j : ℕ) (cs : List (List ℕ × ℕ)) (m : ℕ) : Bool :=
  decide (j < ws.length) &&
    mkChk (wordC code) ((ws.getD j (0, 0)).1 - 1) ((ws.getD j (0, 0)).2 - 1) cs m

def mKChk (ws : List (ℕ × ℕ)) (code : List (List ℕ)) (j : ℕ) (cs : List (List ℕ × ℕ)) (m : ℕ) : Bool :=
  decide (j < ws.length) && bdChk (wordC code) &&
    mkChk (attachW (wordC code) Shp.K.word) ((ws.getD j (0, 0)).1 + 3) ((ws.getD j (0, 0)).2 + 4) cs m

def mCChk (ws : List (ℕ × ℕ)) (code : List (List ℕ)) (κ : Shp) (j : ℕ) (cs : List (List ℕ × ℕ))
    (m : ℕ) : Bool :=
  decide (j < ws.length) && bdChk (wordC code) &&
    mkChk (attachW (wordC code) κ.word) ((ws.getD j (0, 0)).1 + κ.B0) ((ws.getD j (0, 0)).2 + κ.A0) cs m

/-- Marker data for a code: with no member (`V`) or with `K` (`G`), and with any member of `C`. -/
def MCode (ws : List (ℕ × ℕ)) (code : List (List ℕ)) (isG : Bool) : Prop :=
  (if isG then ∃ j cs m, mKChk ws code j cs m = true else ∃ j cs m, m0Chk ws code j cs m = true) ∧
    ∀ κ : Shp, κ.IsC → ∃ j cs m, mCChk ws code κ j cs m = true

def TM (τ : Tup) (isG : Bool) : Prop :=
  τ ≠ ⟨1, 3, 5, 0, 1, 0, 0⟩ ∧ τ ≠ ⟨0, 3, 6, 0, 1, 0, 0⟩ ∧ ∀ code ∈ codes τ, MCode (wdTab τ) code isG

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem m4V_of {u : V} (hT : TM (tupOf T u) false) (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) :
    ∃ ab ∈ wdT T u, Marker T.par col (piece T u ∅) u (ab.1 - 1) (ab.2 - 1) := by
  obtain ⟨h1, h2, hall⟩ := hT
  obtain ⟨⟨j, cs, m, hch⟩, -⟩ := hall _ (shortT_code T u).1
  simp only [m0Chk, Bool.and_eq_true, decide_eq_true_eq, if_false] at hch
  obtain ⟨hj, hm⟩ := hch
  refine ⟨(wdTab (tupOf T u)).getD j (0, 0), ?_, ?_⟩
  · unfold wdT; rw [wd_tab h1 h2]; exact mem_of_getD hj
  · have hs := (shortT_code T u).2
    rw [← piece_empty] at hs
    exact marker_of_chk (piece_isPiece T col hcol u (empty_subset _)) hs hm

theorem m4GK_of {u : V} (hT : TM (tupOf T u) true) (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v)
    {x : V} (hx : x ∈ memb T u) (hK : isK T x) :
    ∃ ab ∈ wdT T u, Marker T.par col (piece T u {x}) u (ab.1 + 3) (ab.2 + 4) := by
  obtain ⟨h1, h2, hall⟩ := hT
  obtain ⟨⟨j, cs, m, hch⟩, -⟩ := hall _ (shortT_code T u).1
  simp only [mKChk, Bool.and_eq_true, decide_eq_true_eq, if_true] at hch
  obtain ⟨⟨hj, hb⟩, hm⟩ := hch
  refine ⟨(wdTab (tupOf T u)).getD j (0, 0), ?_, ?_⟩
  · unfold wdT; rw [wd_tab h1 h2]; exact mem_of_getD hj
  · exact marker_of_chk (piece_isPiece T col hcol u (by simpa using hx)) (piece1_shape T hx hK hb) hm

theorem m4C_of {u : V} {isG : Bool} (hT : TM (tupOf T u) isG)
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {x : V} (hx : x ∈ memb T u) {κ : Shp}
    (hC : isC T x κ) :
    ∃ ab ∈ wdT T u, Marker T.par col (piece T u {x}) u (ab.1 + κ.B0) (ab.2 + κ.A0) := by
  obtain ⟨h1, h2, hall⟩ := hT
  obtain ⟨-, hcC⟩ := hall _ (shortT_code T u).1
  obtain ⟨j, cs, m, hch⟩ := hcC κ hC.1
  simp only [mCChk, Bool.and_eq_true, decide_eq_true_eq] at hch
  obtain ⟨⟨hj, hb⟩, hm⟩ := hch
  refine ⟨(wdTab (tupOf T u)).getD j (0, 0), ?_, ?_⟩
  · unfold wdT; rw [wd_tab h1 h2]; exact mem_of_getD hj
  · exact marker_of_chk (piece_isPiece T col hcol u (by simpa using hx)) (piece1_shape T hx hC.2 hb) hm

end Tree

end SevenFifths
