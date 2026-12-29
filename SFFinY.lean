import SFFinMemb

/-!
# Checks for `P_yV1` and `P_yG2`

Per code of the short tree and per member shape (not `K`): a retained width index `j` and a
zero-guard certificate on the attached word.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

def vShapes : List Shp := [.P, .Kt, .KT, .Ke, .B, .D]

theorem mem_vShapes {κ : Shp} (h : κ ≠ .K) : κ ∈ vShapes := by cases κ <;> simp_all [vShapes]

def yv1Chk (ws : List (ℕ × ℕ)) (code : List (List ℕ)) (κ : Shp) (j : ℕ) (c : ZC) : Bool :=
  decide (j < ws.length) && bdChk (wordC code) &&
    zcChk (attachW (wordC code) κ.word) ((ws.getD j (0, 0)).1 + κ.B0)
      ((ws.getD j (0, 0)).2 + κ.A0 - 1) c

def V1OK (ws : List (ℕ × ℕ)) (code : List (List ℕ)) : Prop :=
  ∀ κ : Shp, κ ≠ .K → ∃ j c, yv1Chk ws code κ j c = true

def v1All (ws : List (ℕ × ℕ)) (code : List (List ℕ)) (D : List (Shp × ℕ × ZC)) : Bool :=
  vShapes.all fun κ => D.any fun d => decide (d.1 = κ) && yv1Chk ws code κ d.2.1 d.2.2

theorem v1_of_all {ws : List (ℕ × ℕ)} {code : List (List ℕ)} {D : List (Shp × ℕ × ZC)}
    (h : v1All ws code D = true) : V1OK ws code := by
  intro κ hκ
  obtain ⟨d, -, hd⟩ := List.any_eq_true.1 (List.all_eq_true.1 h κ (mem_vShapes hκ))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  exact ⟨_, _, hd.2⟩

def yg2Chk (ws : List (ℕ × ℕ)) (code : List (List ℕ)) (κ κ' : Shp) (j : ℕ) (c : ZC) : Bool :=
  decide (j < ws.length) && bdChk (wordC code) && bdChk (attachW (wordC code) κ.word) &&
    zcChk (attachW (attachW (wordC code) κ.word) κ'.word) ((ws.getD j (0, 0)).1 + 1 + κ.B0 + κ'.B0)
      ((ws.getD j (0, 0)).2 + 1 + κ.A0 + κ'.A0 - 1) c

def G2OK (ws : List (ℕ × ℕ)) (code : List (List ℕ)) (κ : Shp) : Prop :=
  ∀ κ' : Shp, κ' ≠ .K → ∃ j c, yg2Chk ws code κ κ' j c = true

def g2All (ws : List (ℕ × ℕ)) (code : List (List ℕ)) (κ : Shp) (D : List (Shp × ℕ × ZC)) : Bool :=
  vShapes.all fun κ' => D.any fun d => decide (d.1 = κ') && yg2Chk ws code κ κ' d.2.1 d.2.2

theorem g2_of_all {ws : List (ℕ × ℕ)} {code : List (List ℕ)} {κ : Shp} {D : List (Shp × ℕ × ZC)}
    (h : g2All ws code κ D = true) : G2OK ws code κ := by
  intro κ' hκ
  obtain ⟨d, -, hd⟩ := List.any_eq_true.1 (List.all_eq_true.1 h κ' (mem_vShapes hκ))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  exact ⟨_, _, hd.2⟩

/-- A tuple of `V` is not one of the two partition-dependent tuples, and every code is fine. -/
def TV (τ : Tup) : Prop :=
  τ ≠ ⟨1, 3, 5, 0, 1, 0, 0⟩ ∧ τ ≠ ⟨0, 3, 6, 0, 1, 0, 0⟩ ∧ ∀ code ∈ codes τ, V1OK (wdTab τ) code

def TG (τ : Tup) : Prop :=
  τ ≠ ⟨1, 3, 5, 0, 1, 0, 0⟩ ∧ τ ≠ ⟨0, 3, 6, 0, 1, 0, 0⟩ ∧
    ∀ code ∈ codes τ, ∀ κ : Shp, κ ≠ .K → G2OK (wdTab τ) code κ

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem yV1_of {u : V} (hTV : TV (tupOf T u)) (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v)
    {x : V} {κ : Shp} (h0 : memb T u = {x}) (hx : IsShape T x κ.word) (hK : κ ≠ .K) :
    ∃ ab ∈ wdT T u, Concl.Y.Holds T.par col (piece T u {x}) u (ab.1 + κ.B0) (ab.2 + κ.A0) := by
  obtain ⟨h1, h2, hall⟩ := hTV
  obtain ⟨j, cz, hch⟩ := hall _ (shortT_code T u).1 κ hK
  simp only [yv1Chk, Bool.and_eq_true, decide_eq_true_eq] at hch
  obtain ⟨⟨hj, hb⟩, hz⟩ := hch
  have hxm : x ∈ memb T u := by rw [h0]; exact mem_singleton_self x
  refine ⟨(wdTab (tupOf T u)).getD j (0, 0), ?_, ?_⟩
  · unfold wdT; rw [wd_tab h1 h2]; exact mem_of_getD hj
  · exact zero_of_zc (piece_isPiece T col hcol u (by rw [h0])) (piece1_shape T hxm hx hb) hz

theorem yG2_of {u : V} (hTG : TG (tupOf T u)) (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v)
    {x y : V} {κ κ' : Shp} (hxy : x ≠ y) (h0 : memb T u = {x, y}) (hx : IsShape T x κ.word)
    (hy : IsShape T y κ'.word) (hK : κ ≠ .K) (hK' : κ' ≠ .K) :
    ∃ ab ∈ wdT T u, Concl.Y.Holds T.par col (piece T u {x, y}) u
      (ab.1 + 1 + κ.B0 + κ'.B0) (ab.2 + 1 + κ.A0 + κ'.A0) := by
  obtain ⟨h1, h2, hall⟩ := hTG
  obtain ⟨j, cz, hch⟩ := hall _ (shortT_code T u).1 κ hK κ' hK'
  simp only [yg2Chk, Bool.and_eq_true, decide_eq_true_eq] at hch
  obtain ⟨⟨⟨hj, hb⟩, hb'⟩, hz⟩ := hch
  have hxm : x ∈ memb T u := by rw [h0]; simp
  have hym : y ∈ memb T u := by rw [h0]; simp
  refine ⟨(wdTab (tupOf T u)).getD j (0, 0), ?_, ?_⟩
  · unfold wdT; rw [wd_tab h1 h2]; exact mem_of_getD hj
  · exact zero_of_zc (piece_isPiece T col hcol u (by rw [h0]))
      (piece2_shape T hxy hxm hym hx hy hb hb') hz

end Tree

end SevenFifths
