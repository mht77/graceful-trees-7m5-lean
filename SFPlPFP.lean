import SFPlPF2
import SFFinMemb

/-!
# `P_pathF` from the two constructions of `SFPlPF`, `SFPlPF2`

The twelve `F2` tuples (all in `tab11`). Rows `(1,0,0,0,0,0,0)` and `(2,0,0,0,0,1,0)` (fifth
l.1114–1142 and [D] Lemma 9) enter as hypotheses `h100`, `h210`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

theorem f2r_tab0 : (tab0.filter fun e => (fun c : GD => decide (c = .F2)) e.c).map (·.τ) = [] := by decide +kernel

theorem f2r_tab1 : (tab1.filter fun e => (fun c : GD => decide (c = .F2)) e.c).map (·.τ) = [] := by decide +kernel

theorem f2r_tab2 : (tab2.filter fun e => (fun c : GD => decide (c = .F2)) e.c).map (·.τ) = [] := by decide +kernel

theorem f2r_tab3 : (tab3.filter fun e => (fun c : GD => decide (c = .F2)) e.c).map (·.τ) = [] := by decide +kernel

theorem f2r_tab4 : (tab4.filter fun e => (fun c : GD => decide (c = .F2)) e.c).map (·.τ) = [] := by decide +kernel

theorem f2r_tab5 : (tab5.filter fun e => (fun c : GD => decide (c = .F2)) e.c).map (·.τ) = [] := by decide +kernel

theorem f2r_tab6 : (tab6.filter fun e => (fun c : GD => decide (c = .F2)) e.c).map (·.τ) = [] := by decide +kernel

theorem f2r_tab7 : (tab7.filter fun e => (fun c : GD => decide (c = .F2)) e.c).map (·.τ) = [] := by decide +kernel

theorem f2r_tab8 : (tab8.filter fun e => (fun c : GD => decide (c = .F2)) e.c).map (·.τ) = [] := by decide +kernel

theorem f2r_tab9 : (tab9.filter fun e => (fun c : GD => decide (c = .F2)) e.c).map (·.τ) = [] := by decide +kernel

theorem f2r_tab10 : (tab10.filter fun e => (fun c : GD => decide (c = .F2)) e.c).map (·.τ) = [] := by decide +kernel

theorem f2r_tab11 : (tab11.filter fun e => (fun c : GD => decide (c = .F2)) e.c).map (·.τ) = [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0, 1⟩, ⟨2, 0, 0, 0, 0, 1, 0⟩, ⟨4, 0, 0, 0, 0, 0, 0⟩, ⟨5, 0, 0, 0, 0, 0, 1⟩, ⟨5, 0, 0, 0, 0, 1, 0⟩, ⟨7, 0, 0, 0, 0, 0, 0⟩, ⟨8, 0, 0, 0, 0, 0, 1⟩, ⟨8, 0, 0, 0, 0, 1, 0⟩, ⟨10, 0, 0, 0, 0, 0, 0⟩, ⟨11, 0, 0, 0, 0, 0, 1⟩, ⟨11, 0, 0, 0, 0, 1, 0⟩] := by decide +kernel

theorem f2rows : (tab.filter fun e => (fun c : GD => decide (c = .F2)) e.c).map (·.τ) = [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0, 1⟩, ⟨2, 0, 0, 0, 0, 1, 0⟩, ⟨4, 0, 0, 0, 0, 0, 0⟩, ⟨5, 0, 0, 0, 0, 0, 1⟩, ⟨5, 0, 0, 0, 0, 1, 0⟩, ⟨7, 0, 0, 0, 0, 0, 0⟩, ⟨8, 0, 0, 0, 0, 0, 1⟩, ⟨8, 0, 0, 0, 0, 1, 0⟩, ⟨10, 0, 0, 0, 0, 0, 0⟩, ⟨11, 0, 0, 0, 0, 0, 1⟩, ⟨11, 0, 0, 0, 0, 1, 0⟩] := by
  simp only [tab, List.filter_append, List.map_append, f2r_tab0, f2r_tab1, f2r_tab2, f2r_tab3, f2r_tab4, f2r_tab5, f2r_tab6, f2r_tab7, f2r_tab8, f2r_tab9, f2r_tab10, f2r_tab11]
  rfl

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem wdT_row {u : V} {τ : Tup} {ab : ℕ × ℕ} (ht : tupOf T u = τ)
    (h1 : τ ≠ ⟨1, 3, 5, 0, 1, 0, 0⟩) (h2 : τ ≠ ⟨0, 3, 6, 0, 1, 0, 0⟩) (hw : wdTab τ = [ab]) :
    ab ∈ wdT T u := by
  unfold wdT; rw [ht, wd_tab h1 h2, hw]; exact List.mem_singleton_self _

theorem pathF_I' (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {h t b A B : ℕ}
    (htup : tupOf T u = ⟨h, 0, 0, 0, 0, 0, t⟩) (hb : b ≤ h + 1)
    (hd : Scr.ListOK ((List.range (h + 1)).map (fun j : ℕ => (j : ℤ) - b)))
    (hA : 2 * (h + 1) - b + 1 = A) (hB : t + (h + 1) + 1 = B) {x : V}
    (hx : x ∈ memb T u) (hP : isP T x) : UProf T.par col (piece T u {x}) u A B := by
  subst hA hB; exact pathF_I T col hcol u htup hb hd hx hP

theorem pathF_II' (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {h b A B : ℕ}
    (htup : tupOf T u = ⟨h, 0, 0, 0, 0, 1, 0⟩) (hh : 1 ≤ h) (hb : b ≤ h + 1 + h)
    (hd : Scr.ListOK ((List.range (h + 1)).map
      (fun r => (((if r < h then r else h - 1 : ℕ)) : ℤ) - b)))
    (hA : h + 1 + h + 3 - b = A) (hB : h + 2 = B) {x : V}
    (hx : x ∈ memb T u) (hP : isP T x) : UProf T.par col (piece T u {x}) u A B := by
  subst hA hB; exact pathF_II T col hcol u htup hh hb hd hx hP

/-- `P_pathF` of `SFPlace.lean`, given the two special rows. -/
theorem P_pathF_of (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {c : GD}
    (hc : clsOf (tupOf T u) = some c)
    (h100 : tupOf T u = ⟨1, 0, 0, 0, 0, 0, 0⟩ → ∀ x ∈ memb T u, isP T x →
      UProf T.par col (piece T u {x}) u 4 3)
    (h210 : tupOf T u = ⟨2, 0, 0, 0, 0, 1, 0⟩ → ∀ x ∈ memb T u, isP T x →
      UProf T.par col (piece T u {x}) u 7 4) :
    c.g = .F → c.d = 2 → ∀ x ∈ memb T u, isP T x →
      ∃ ab ∈ wdT T u, UProf T.par col (piece T u {x}) u (ab.1 + 1) (ab.2 + 2) := by
  intro hg hd x hx hP
  have hF : c = .F2 := by cases c <;> simp_all [GD.g, GD.d]
  have hm := tup_mem_rows T hc (p := fun c : GD => decide (c = .F2)) (by simp [hF]) f2rows
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨(3, 1), wdT_row T h (by decide) (by decide) (by decide +kernel), h100 h x hx hP⟩
  · exact ⟨(5, 3), wdT_row T h (by decide) (by decide) (by decide +kernel),
      pathF_I' T col hcol u h (b := 1) (by omega) (Scr.listOK_half (by decide)) rfl rfl hx hP⟩
  · exact ⟨(6, 2), wdT_row T h (by decide) (by decide) (by decide +kernel), h210 h x hx hP⟩
  · exact ⟨(8, 4), wdT_row T h (by decide) (by decide) (by decide +kernel),
      pathF_I' T col hcol u h (b := 2) (by omega) (Scr.listOK_half (by decide)) rfl rfl hx hP⟩
  · exact ⟨(10, 6), wdT_row T h (by decide) (by decide) (by decide +kernel),
      pathF_I' T col hcol u h (b := 2) (by omega) (Scr.listOK_half (by decide)) rfl rfl hx hP⟩
  · exact ⟨(11, 5), wdT_row T h (by decide) (by decide) (by decide +kernel),
      pathF_II' T col hcol u h (b := 2) (by omega) (by omega)
        (Scr.listOK_zl (by decide) (by decide) (Or.inr (by decide))) rfl rfl hx hP⟩
  · exact ⟨(13, 7), wdT_row T h (by decide) (by decide) (by decide +kernel),
      pathF_I' T col hcol u h (b := 3) (by omega) (Scr.listOK_half (by decide)) rfl rfl hx hP⟩
  · exact ⟨(15, 9), wdT_row T h (by decide) (by decide) (by decide +kernel),
      pathF_I' T col hcol u h (b := 3) (by omega) (Scr.listOK_half (by decide)) rfl rfl hx hP⟩
  · exact ⟨(16, 8), wdT_row T h (by decide) (by decide) (by decide +kernel),
      pathF_II' T col hcol u h (b := 3) (by omega) (by omega) (Scr.listOK_half (by decide)) rfl rfl
        hx hP⟩
  · exact ⟨(18, 10), wdT_row T h (by decide) (by decide) (by decide +kernel),
      pathF_I' T col hcol u h (b := 4) (by omega) (Scr.listOK_half (by decide)) rfl rfl hx hP⟩
  · exact ⟨(20, 12), wdT_row T h (by decide) (by decide) (by decide +kernel),
      pathF_I' T col hcol u h (b := 4) (by omega) (Scr.listOK_half (by decide)) rfl rfl hx hP⟩
  · exact ⟨(21, 11), wdT_row T h (by decide) (by decide) (by decide +kernel),
      pathF_II' T col hcol u h (b := 4) (by omega) (by omega) (Scr.listOK_half (by decide)) rfl rfl
        hx hP⟩

end Tree

end SevenFifths
