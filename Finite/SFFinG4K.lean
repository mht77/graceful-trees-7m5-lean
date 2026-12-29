import SFFinAttach
import SFFinGen

/-!
# `P_g4K`: group `G` at score four with a single member `K`

The only tuple of `G4` is `⟨0, 1, 2, 0, 0, 0, 0⟩`; its widths are `[(3, 5)]`; its short tree
with a `K` attached is the row `Elist[25]` (`(6, 9)`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

theorem mem_tab_of_cls {τ : Tup} {c : GD} (h : clsOf τ = some c) : ∃ e ∈ tab, e.τ = τ ∧ e.c = c := by
  unfold clsOf at h
  obtain ⟨e, he, hc⟩ := Option.map_eq_some_iff.1 h
  exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, hc⟩

/-- Every `G4` entry of `tab` has the tuple `τ`. -/
def g4Chk (l : List Ent) (τ : Tup) : Bool := l.all fun e => e.c != .G4 || e.τ == τ

theorem g4_0 : g4Chk tab0 ⟨0, 1, 2, 0, 0, 0, 0⟩ = true := by decide +kernel
theorem g4_1 : g4Chk tab1 ⟨0, 1, 2, 0, 0, 0, 0⟩ = true := by decide +kernel
theorem g4_2 : g4Chk tab2 ⟨0, 1, 2, 0, 0, 0, 0⟩ = true := by decide +kernel
theorem g4_3 : g4Chk tab3 ⟨0, 1, 2, 0, 0, 0, 0⟩ = true := by decide +kernel
theorem g4_4 : g4Chk tab4 ⟨0, 1, 2, 0, 0, 0, 0⟩ = true := by decide +kernel
theorem g4_5 : g4Chk tab5 ⟨0, 1, 2, 0, 0, 0, 0⟩ = true := by decide +kernel
theorem g4_6 : g4Chk tab6 ⟨0, 1, 2, 0, 0, 0, 0⟩ = true := by decide +kernel
theorem g4_7 : g4Chk tab7 ⟨0, 1, 2, 0, 0, 0, 0⟩ = true := by decide +kernel
theorem g4_8 : g4Chk tab8 ⟨0, 1, 2, 0, 0, 0, 0⟩ = true := by decide +kernel
theorem g4_9 : g4Chk tab9 ⟨0, 1, 2, 0, 0, 0, 0⟩ = true := by decide +kernel
theorem g4_10 : g4Chk tab10 ⟨0, 1, 2, 0, 0, 0, 0⟩ = true := by decide +kernel
theorem g4_11 : g4Chk tab11 ⟨0, 1, 2, 0, 0, 0, 0⟩ = true := by decide +kernel

theorem g4Chk_append (a b : List Ent) (τ : Tup) : g4Chk (a ++ b) τ = (g4Chk a τ && g4Chk b τ) :=
  List.all_append

theorem g4_tab : g4Chk tab ⟨0, 1, 2, 0, 0, 0, 0⟩ = true := by
  simp only [tab, g4Chk_append, g4_0, g4_1, g4_2, g4_3, g4_4, g4_5, g4_6, g4_7, g4_8, g4_9, g4_10,
    g4_11, Bool.and_self]

theorem g4_tup {τ : Tup} (h : clsOf τ = some .G4) : τ = ⟨0, 1, 2, 0, 0, 0, 0⟩ := by
  obtain ⟨e, he, rfl, hc⟩ := mem_tab_of_cls h
  have := List.all_eq_true.1 g4_tab e he
  simp only [hc, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
  exact this

/-- Attaching `k` to the word of `code` gives the `j`-th row of `E` via `σ`. -/
def attChk (code : List (List ℕ)) (k : List ℕ) (j : ℕ) (σ : List ℕ) : Bool :=
  decide (j < Elist.length) && (wordC code).all (· ≤ (wordC code).length) &&
    isoChk (attachW (wordC code) k) (Elist.getD j ([], 0, 0)).1 σ

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V)

theorem isE_attach {u x : V} {k : List ℕ} {j : ℕ} (h0 : memb T u = {x}) (hk : IsShape T x k)
    (hall : ∀ c ∈ codes (tupOf T u), ∃ σ, attChk c k j σ = true) :
    IsE T u (Elist.getD j ([], 0, 0)).2.1 (Elist.getD j ([], 0, 0)).2.2 := by
  obtain ⟨hc, hs⟩ := shortT_code T u
  obtain ⟨σ, hσ⟩ := hall _ hc
  simp only [attChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hσ
  obtain ⟨⟨hj, hb⟩, hi⟩ := hσ
  have hx : x ∈ memb T u := by rw [h0]; exact mem_singleton_self x
  have hd : T.desc u = shortT T u ∪ T.desc x := by
    rw [desc_eq_piece, h0, piece]; simp
  have hw : ∀ i < (wordC (codeOf T u)).length, (wordC (codeOf T u)).getD i 0 ≤
      (wordC (codeOf T u)).length := fun i hi => by
    rw [gd _ hi]; exact hb _ (List.getElem_mem hi)
  have ha := shapeOn_attach hs hk (memb_par T hx).1 (disj_short T hx) hw
  rw [← hd] at ha
  refine ⟨Elist.getD j ([], 0, 0), ?_, shapeOn_iso ha hi, rfl, rfl⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact List.getElem_mem hj

theorem g4_codes : codes ⟨0, 1, 2, 0, 0, 0, 0⟩ = [[[1, 1]]] := by decide +kernel

theorem g4_att : attChk [[1, 1]] Shp.K.word 25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] = true := by decide +kernel

variable (u : V) {c : GD} (hc : clsOf (tupOf T u) = some c)
include hc

/-- `P_g4K` of `SFPlace.lean`. -/
theorem P_g4K_fin : c.g = .G → c.d = 4 → ∀ x, memb T u = {x} → isK T x →
    (3, 5) ∈ wdT T u ∧ IsE T u 6 9 := by
  intro hg hd x h0 hK
  have hc4 : c = .G4 := by cases c <;> simp_all [GD.g, GD.d]
  subst hc4
  have hτ := g4_tup hc
  refine ⟨?_, ?_⟩
  · unfold wdT
    rw [hτ]
    simp [wd, wdTab]
    decide
  · have := isE_attach T h0 hK (j := 25) fun c' hc' => by
      rw [hτ, g4_codes] at hc'
      rw [List.mem_singleton.1 hc']
      exact ⟨_, g4_att⟩
    exact this

end Tree

end SevenFifths
