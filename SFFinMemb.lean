import SFFinXtwoChk
import SFFinG4K

/-!
# Zero-guard certificates on attached words

`ZC`: a separated placement at `q = 0` (`lift`), a placement at `0` and a separated one at `1`
(`two`), or one placement for every `q ≤ Y` (`full`). `zero_of_zc`: any of them gives `Zero` for
a piece enumerated by the word. `piece1_shape`, `piece2_shape`: the piece of one or two members
is enumerated by the attached word.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

inductive ZC | lift (ps : List ℕ) | two (ps0 ps1 : List ℕ) | full (cs : List (List ℕ))

def fullF (w : List ℕ) (sd : List Bool) (X Y : ℕ) (cs : List (List ℕ)) : Bool :=
  (List.range (Y + 1)).all fun q => wokF w sd q [] X Y (cs.getD q [])

def zcChk (w : List ℕ) (X Y : ℕ) : ZC → Bool
  | .lift ps => decide (SideOK w (sidesOf w)) && wokF w (sidesOf w) 0 [] X Y ps && sepF w ps
  | .two ps0 ps1 => decide (SideOK w (sidesOf w)) && wokF w (sidesOf w) 0 [] X Y ps0 &&
      wokF w (sidesOf w) 1 [] X Y ps1 && sepF w ps1
  | .full cs => decide (SideOK w (sidesOf w)) && fullF w (sidesOf w) X Y cs

theorem wok_of_zc {w : List ℕ} {X Y : ℕ} {c : ZC} (h : zcChk w X Y c = true) :
    SideOK w (sidesOf w) ∧ ∀ q, ∃ ps, WOK w (sidesOf w) q ∅ X Y ps := by
  cases c with
  | lift ps =>
    simp only [zcChk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hsd, hw⟩, hs⟩ := h
    exact ⟨hsd, fun q => zero_lift hsd (wok_of_F hw ∅ (by simp)) (sep_of_F hs) q (Nat.zero_le _)⟩
  | two ps0 ps1 =>
    simp only [zcChk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hsd, hw0⟩, hw1⟩, hs⟩ := h
    refine ⟨hsd, fun q => ?_⟩
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact ⟨_, wok_of_F hw0 ∅ (by simp)⟩
    · exact zero_lift hsd (wok_of_F hw1 ∅ (by simp)) (sep_of_F hs) q hq
  | full cs =>
    simp only [zcChk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hsd, hc⟩ := h
    have hq : ∀ q ≤ Y, WOK w (sidesOf w) q ∅ X Y (cs.getD q []) := fun q hq =>
      wok_of_F (List.all_eq_true.1 hc q (List.mem_range.2 (by omega))) ∅ (by simp)
    refine ⟨hsd, fun q => ?_⟩
    by_cases h : q ≤ Y
    · exact ⟨_, hq q h⟩
    · have := (hq Y le_rfl).qshiftY hsd (q - Y) (by omega) (Z' := ∅) (by simp)
      rw [show Y + (q - Y) = q by omega] at this
      exact ⟨_, this⟩

theorem zero_of_zc {V : Type*} [Fintype V] [DecidableEq V] {par : V → V} {col : V → Bool}
    {S : Finset V} {u : V} (hP : IsPiece par col S u) {w : List ℕ} (hs : IsShapeOn par S u w)
    {X Y : ℕ} {c : ZC} (h : zcChk w X Y c = true) : Zero par col S u X Y := by
  obtain ⟨hsd, hq⟩ := wok_of_zc h
  intro q Z hZ
  subst hZ
  obtain ⟨ps, hw⟩ := hq q
  exact fit_of_shapeOn hP hs hsd hw

/-- Entries at most the length. -/
def bdChk (w : List ℕ) : Bool := w.all (· ≤ w.length)

theorem bd_of {w : List ℕ} (h : bdChk w = true) : ∀ i < w.length, w.getD i 0 ≤ w.length :=
  fun i hi => by rw [gd _ hi]; exact List.all_eq_true.1 h _ (List.getElem_mem hi) |> of_decide_eq_true

theorem mem_of_getD {α : Type*} {l : List α} {j : ℕ} {d : α} (hj : j < l.length) : l.getD j d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj

theorem wd_tab {τ : Tup} (h1 : τ ≠ ⟨1, 3, 5, 0, 1, 0, 0⟩) (h2 : τ ≠ ⟨0, 3, 6, 0, 1, 0, 0⟩)
    (m : ℕ) (p : Bool) : wd τ m p = wdTab τ := by
  simp [wd, h1, h2]

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem piece1_shape {u x : V} {k : List ℕ} (hx : x ∈ memb T u) (hk : IsShape T x k)
    (hb : bdChk (wordC (codeOf T u)) = true) :
    IsShapeOn T.par (piece T u {x}) u (attachW (wordC (codeOf T u)) k) := by
  have := shapeOn_attach (shortT_code T u).2 hk (memb_par T hx).1 (disj_short T hx) (bd_of hb)
  rwa [show piece T u {x} = shortT T u ∪ T.desc x by simp [piece]]

theorem piece2_shape {u x y : V} {k k' : List ℕ} (hxy : x ≠ y) (hx : x ∈ memb T u)
    (hy : y ∈ memb T u) (hk : IsShape T x k) (hk' : IsShape T y k')
    (hb : bdChk (wordC (codeOf T u)) = true)
    (hb' : bdChk (attachW (wordC (codeOf T u)) k) = true) :
    IsShapeOn T.par (piece T u {x, y}) u (attachW (attachW (wordC (codeOf T u)) k) k') := by
  have h1 := piece1_shape T hx hk hb
  have hd := disj_piece_desc T (W := {x}) (by simpa using hx) hy (by simpa using hxy.symm)
  have := shapeOn_attach h1 hk' (memb_par T hy).1 hd (bd_of hb')
  rwa [show piece T u {x, y} = piece T u {x} ∪ T.desc y by
    simp [piece, union_assoc, union_comm (T.desc x)]] at *

theorem tup_mem_rows {u : V} {c : GD} (hc : clsOf (tupOf T u) = some c) {p : GD → Bool}
    (hp : p c = true) {L : List Tup} (hL : (tab.filter fun e => p e.c).map (·.τ) = L) :
    tupOf T u ∈ L := by
  obtain ⟨e, he, h1, h2⟩ := mem_tab_of_cls hc
  rw [← hL, ← h1]
  exact List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, h2 ▸ hp⟩, rfl⟩

end Tree

end SevenFifths
