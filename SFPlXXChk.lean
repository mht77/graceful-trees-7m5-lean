import SFPlSep
import SFPlMany

/-!
# `P_xxKP`: the reduction to certificates per code

Up to `b + 9` attached `P`s by certificates on the words; from `b + 9` on by Lemma `many`
(`SFPlMany`) from one-guard certificates on the short tree with `K`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- `w` with `r` attached `P`s. -/
def attP (w : List ℕ) : ℕ → List ℕ
  | 0 => w
  | r + 1 => attachW (attP w r) Shp.P.word

theorem bd_attach {w k : List ℕ} (hw : bdChk w = true) (hk : bdChk k = true) :
    bdChk (attachW w k) = true := by
  simp only [bdChk, attachW, List.all_eq_true, List.mem_append, List.mem_cons, List.mem_map,
    decide_eq_true_eq, List.length_append, List.length_cons, List.length_map] at *
  rintro x (hx | rfl | ⟨y, hy, rfl⟩)
  · have := hw x hx; omega
  · omega
  · have := hk y hy; omega

theorem bd_attP {w : List ℕ} (hw : bdChk w = true) (r : ℕ) : bdChk (attP w r) = true := by
  induction r with
  | zero => exact hw
  | succ r ih => exact bd_attach ih (by decide)

/-- The certificate of one `r`. -/
def xxR (w0 : List ℕ) (a b r Nc : ℕ) (z : ZC) (cs : List (List ℕ)) (idx : List ℕ) : Bool :=
  zcChk (attP w0 r) (a + 2 + 3 * r) (b + 3 + 3 * r) z &&
    oneSepChk (attP w0 r) (a + 4 + 3 * r) (b + 4 + 3 * r) Nc cs idx

/-- One placement of `oneSepChk`. -/
def pOK (w : List ℕ) (X Y Nc : ℕ) (ps : List ℕ) : Bool :=
  wokF w (sidesOf w) 0 [] X Y ps && sepOK w ps Nc

/-- The rest of `oneSepChk`. -/
def covOK (w : List ℕ) (X Y Nc : ℕ) (cs : List (List ℕ)) (idx : List ℕ) : Bool :=
  decide (SideOK w (sidesOf w)) && decide (Nc ≤ idx.length) && decide (X + Y ≤ idx.length) &&
    decide (0 < idx.length) &&
    (List.range idx.length).all fun z =>
      decide (idx.getD z 0 < cs.length) && !((sumsL w (cs.getD (idx.getD z 0) [])).contains z)

theorem oneSep_of {w : List ℕ} {X Y Nc : ℕ} {cs : List (List ℕ)} {idx : List ℕ}
    (hc : covOK w X Y Nc cs idx = true) (hp : ∀ ps ∈ cs, pOK w X Y Nc ps = true) :
    oneSepChk w X Y Nc cs idx = true := by
  simp only [covOK, oneSepChk, pOK, Bool.and_eq_true, List.all_eq_true] at *
  exact ⟨⟨hc.1, fun ps h => hp ps h⟩, hc.2⟩

theorem xxR_of {w0 : List ℕ} {a b r Nc : ℕ} {z : ZC} {cs : List (List ℕ)} {idx : List ℕ}
    (h1 : zcChk (attP w0 r) (a + 2 + 3 * r) (b + 3 + 3 * r) z = true)
    (h2 : oneSepChk (attP w0 r) (a + 4 + 3 * r) (b + 4 + 3 * r) Nc cs idx = true) :
    xxR w0 a b r Nc z cs idx = true := by
  simp only [xxR, h1, h2, Bool.and_self]

/-- Certificates of one code with `r₀` the least number of attached `P`s. -/
def XXCode (ws : List (ℕ × ℕ)) (r0 : ℕ) (code : List (List ℕ)) : Prop :=
  ∃ j < ws.length, bdChk (wordC code) = true ∧
    (∃ Nc cs idx, oneSepChk (attachW (wordC code) Shp.K.word) ((ws.getD j (0, 0)).1 + 5)
      ((ws.getD j (0, 0)).2 + 5) Nc cs idx = true) ∧
    (∃ Nc cs idx, oneSepChk (attachW (wordC code) Shp.K.word) ((ws.getD j (0, 0)).1 + 7)
      ((ws.getD j (0, 0)).2 + 6) Nc cs idx = true) ∧
    ∀ r, r0 ≤ r → r < (ws.getD j (0, 0)).2 + 10 → ∃ Nc z cs idx,
      xxR (attachW (wordC code) Shp.K.word) (ws.getD j (0, 0)).1 (ws.getD j (0, 0)).2 r Nc z cs idx = true

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem shape_attP {u k : V} {W : Finset V} (hk : k ∈ memb T u) (hkK : isK T k)
    (hW : W ⊆ memb T u) (hkW : k ∉ W) (hP : ∀ x ∈ W, isP T x)
    (hb : bdChk (wordC (codeOf T u)) = true) :
    IsShapeOn T.par (piece T u (insert k W)) u
      (attP (attachW (wordC (codeOf T u)) Shp.K.word) #W) := by
  induction W using Finset.induction_on with
  | empty => simpa [attP] using piece1_shape T hk hkK hb
  | @insert x W hxW ih =>
    have hxm : x ∈ memb T u := hW (mem_insert_self x W)
    have ih' := ih (fun y hy => hW (mem_insert_of_mem hy)) (fun h => hkW (mem_insert_of_mem h))
      (fun y hy => hP y (mem_insert_of_mem hy))
    have hxk : x ≠ k := fun h => hkW (h ▸ mem_insert_self x W)
    have hsub : insert k W ⊆ memb T u := insert_subset hk fun y hy => hW (mem_insert_of_mem hy)
    have hd := disj_piece_desc T hsub hxm (by simp [hxk, hxW])
    have := shapeOn_attach ih' (hP x (mem_insert_self x W)) (memb_par T hxm).1 hd
      (bd_of (bd_attP (bd_attach hb (by decide)) _))
    rw [card_insert_of_notMem hxW, Finset.insert_comm, piece_insert]
    exact this

theorem xxKP_of_code (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u k : V} {r0 : ℕ}
    (hk : k ∈ memb T u) (hkK : isK T k) (hP : ∀ x ∈ memb T u, x ≠ k → isP T x)
    (hr0 : r0 ≤ #(memb T u) - 1) (hX : XXCode (wdT T u) r0 (codeOf T u)) :
    ∃ ab ∈ wdT T u, Concl.XX.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 4 + 3 * (#(memb T u) - 1)) (ab.2 + 3 + 3 * (#(memb T u) - 1)) := by
  obtain ⟨j, hj, hb, ⟨N1, c1, i1, h1⟩, ⟨N2, c2, i2, h2⟩, hsm⟩ := hX
  set ab := (wdT T u).getD j (0, 0) with hab
  refine ⟨ab, mem_of_getD hj, ?_⟩
  set W := (memb T u).erase k with hWdef
  have hWm : W ⊆ memb T u := erase_subset k _
  have hkW : k ∉ W := notMem_erase k _
  have hWP : ∀ x ∈ W, isP T x := fun x hx => hP x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
  have hcard : #(memb T u) - 1 = #W := by rw [hWdef, card_erase_of_mem hk]
  have hpm : piece T u (insert k W) = piece T u (memb T u) := by rw [hWdef, insert_erase hk]
  have hPc := piece_isPiece T col hcol u (subset_refl (memb T u))
  rw [hcard] at hr0 ⊢
  by_cases hsmall : #W < ab.2 + 10
  · obtain ⟨Nc, z, cs, idx, hc⟩ := hsm #W hr0 hsmall
    simp only [xxR, Bool.and_eq_true] at hc
    have hs := shape_attP T hk hkK hWm hkW hWP hb
    rw [hpm] at hs
    refine ⟨?_, ?_⟩
    · rw [show ab.1 + 4 + 3 * #W - 2 = ab.1 + 2 + 3 * #W by omega]; exact zero_of_zc hPc hs hc.1
    · rw [show ab.2 + 3 + 3 * #W + 1 = ab.2 + 4 + 3 * #W by omega]; exact oneG_of_sep hPc hs hc.2
  · have hk1 : {k} ⊆ memb T u := singleton_subset_iff.2 hk
    have hS := piece_isPiece T col hcol u hk1
    have hs1 := piece1_shape T hk hkK hb
    obtain ⟨hA, hU⟩ := arms_P T col hcol u hk1 hWm (disjoint_singleton_left.2 hkW) hWP
    have hU' : piece T u {k} ∪ (range (4 * #W)).image (avW T u W) = piece T u (memb T u) := by
      rw [hU, ← hpm, insert_eq]
    rw [← hU']
    refine ⟨?_, ?_⟩
    · have := many_zero T.par col hS hA (a := ab.1 + 4) (b := ab.2 + 4) (by omega) (by omega)
        (by omega) (oneG_of_sep hS hs1 h1)
      rwa [show ab.1 + 4 + 3 * #W - 2 = ab.1 + 4 + 3 * #W - 2 from rfl,
        show ab.2 + 4 + 3 * #W - 1 = ab.2 + 3 + 3 * #W by omega] at this
    · have := many_oneG T.par col hS hA (a := ab.1 + 6) (b := ab.2 + 5) (by omega) (by omega)
        (by omega) (oneG_of_sep hS hs1 h2)
      rwa [show ab.1 + 6 + 3 * #W - 2 = ab.1 + 4 + 3 * #W by omega,
        show ab.2 + 5 + 3 * #W - 1 = ab.2 + 3 + 3 * #W + 1 by omega] at this

end Tree

end SevenFifths
