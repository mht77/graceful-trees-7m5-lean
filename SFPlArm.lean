import SFLay
import SFPlGlue

/-!
# The compressed arm test: tree-free soundness (`source-18b/zero/placements.tex`, "Compressed arm
test", `places.py` `arms`)

A skeleton fixes the root block `[0, NN)` (direct leaves, parents, arm roots), the first positions
of the grandchild rows and the arms `w_i, a + 2i + ε_i, b + i, a + 2i + 1 - ε_i`. `Sk.chk` verifies
it at `q = 0` against the guard list `G0` and tests the leaf lists `[NN, b)` (less the used or
guarded sums) by `okL`, with `e` extra copies of the least list and slack `sl`. `Sk.core`: at
every `q` and every admissible guard the skeleton, shifted by `q`, extends to a `Lay` of the short
tree with guards `G ∪ AS` (`AS` = the arm sums), whatever the distribution of the extra leaves.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Arm

/-- `∀ i < n, p i` as a Boolean. -/
def allB (n : ℕ) (p : ℕ → Bool) : Bool := (List.range n).all p

theorem allB_iff {n : ℕ} {p : ℕ → Bool} : allB n p = true ↔ ∀ i < n, p i = true := by
  simp [allB]

/-- Injectivity of `f` below `n`. -/
def injB (n : ℕ) (f : ℕ → ℕ) : Bool := allB n fun i => allB n fun j => i == j || f i != f j

theorem injB_spec {n : ℕ} {f : ℕ → ℕ} (h : injB n f = true) {i j : ℕ} (hi : i < n) (hj : j < n)
    (e : f i = f j) : i = j := by
  have := allB_iff.1 (allB_iff.1 h i hi) j hj
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  tauto

theorem foldr_min_le : ∀ (l : List ℤ) (m : ℤ), ∀ x ∈ l, l.foldr min m ≤ x
  | [], _, _, h => by simp at h
  | a :: l, m, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (foldr_min_le l m x h)

/-- `x ∉ l` by `contains` (fast in the kernel). -/
def nm (x : ℕ) (l : List ℕ) : Bool := !(l.contains x)

theorem nm_iff {x : ℕ} {l : List ℕ} : nm x l = true ↔ x ∉ l := by simp [nm]

/-- `l.Nodup` by `contains`. -/
def nd : List ℕ → Bool
  | [] => true
  | a :: l => nm a l && nd l

theorem nd_iff : ∀ {l : List ℕ}, nd l = true ↔ l.Nodup
  | [] => by simp [nd]
  | a :: l => by simp only [nd, Bool.and_eq_true, nm_iff, nd_iff, List.nodup_cons]

/-- Injectivity below `n`. -/
def Inj (n : ℕ) (f : ℕ → ℕ) : Prop := ∀ {i j : ℕ}, i < n → j < n → f i = f j → i = j

theorem inj_of_nodup {n : ℕ} {f : ℕ → ℕ} (h : ((List.range n).map f).Nodup) : Inj n f :=
  fun hi hj e => List.inj_on_of_nodup_map h (List.mem_range.2 hi) (List.mem_range.2 hj) e

theorem map_range_getD {α β : Type*} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun i => f (l.getD i d)) = l.map f := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem map_range_zipIdx {α β : Type*} (l : List α) (d : α) (g : α × ℕ → β) :
    (List.range l.length).map (fun i => g (l.getD i d, i)) = l.zipIdx.map g := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem getD_mem' {α : Type*} {l : List α} {d : α} {j : ℕ} (hj : j < l.length) : l.getD j d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

/-- `ListOK` is invariant under permutation. -/
theorem listOK_perm {d d' : List ℤ} (hp : d.Perm d') (hd : Scr.ListOK d) : Scr.ListOK d' := by
  refine Scr.listOK_of_fin fun S y hS => ?_
  have hlen : d.length = d'.length := hp.length_eq
  let f : Fin d.length → Fin d'.length := hp.idxBij
  let g : Fin d'.length → Fin d.length := hp.symm.idxBij
  have hfg : ∀ k, f (g k) = k := fun k => hp.idxBij_idxBij_symm
  have hgf : ∀ k, g (f k) = k := fun k => hp.idxBij_symm_idxBij
  have hdf : ∀ k : Fin d.length, d'[(f k : ℕ)] = d[(k : ℕ)] := fun k => hp.getElem_idxBij_eq_getElem k
  obtain ⟨x, hxS, hx⟩ := hd (fun j => if hj : j < d.length then S (f ⟨j, hj⟩) else ∅)
    (fun j => if hj : j < d.length then y (f ⟨j, hj⟩) else 0) (fun j hj => by
      simp only [dif_pos hj]
      have := hS (f ⟨j, hj⟩)
      rw [Fin.getElem_fin, hdf, ← hlen] at this
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact this)
  refine ⟨fun k => x (g k), fun k => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · have := hxS (g k) (g k).2
    simp only [dif_pos (g k).2, Fin.eta, hfg] at this
    exact this
  · by_contra hne
    have hne' : (g a : ℕ) ≠ g b := fun h => hne (by
      have := congrArg f (Fin.ext h); rwa [hfg, hfg] at this)
    exact (hx _ (g a).2 _ (g b).2 hne').1 hab
  · by_contra hne
    have hne' : (g a : ℕ) ≠ g b := fun h => hne (by
      have := congrArg f (Fin.ext h); rwa [hfg, hfg] at this)
    have := (hx _ (g a).2 _ (g b).2 hne').2
    simp only [dif_pos (g a).2, dif_pos (g b).2, Fin.eta, hfg] at this
    exact this hab

end Arm

open Arm

/-- A skeleton of the compressed arm test. -/
structure Sk where
  NN : ℕ
  a : ℕ
  b : ℕ
  dl : List ℕ
  yp : List ℕ
  rw : List (ℕ × ℕ × Bool)
  ar : List (ℕ × ℕ)
  deriving Repr

namespace Sk

variable (s : Sk)

def t : ℕ := s.dl.length
def L : ℕ := s.yp.length
def r : ℕ := s.ar.length

/-- Grandchild rows: first position, parent index, centre flag. -/
def rows : List (ℕ × ℕ × Bool) := s.rw

def N : ℕ := s.rows.length
def dA (j : ℕ) : ℕ := s.dl.getD j 0
def yA (i : ℕ) : ℕ := s.yp.getD i 0
def xA (k : ℕ) : ℕ := (s.rows.getD k (0, 0, false)).1
def pA (k : ℕ) : ℕ := (s.rows.getD k (0, 0, false)).2.1
def cA (k : ℕ) : Bool := (s.rows.getD k (0, 0, false)).2.2
def wA (i : ℕ) : ℕ := (s.ar.getD i (0, 0)).1
def eA (i : ℕ) : ℕ := (s.ar.getD i (0, 0)).2
/-- Grandchild sum at `q = 0`. -/
def gA (k : ℕ) : ℕ := s.xA k + s.yA (s.pA k)
/-- First nonroot arm sum at `q = 0`. -/
def s1 (i : ℕ) : ℕ := s.wA i + s.a + 2 * i + s.eA i
/-- Centre rows. -/
def crows : List ℕ := (List.range s.N).filter s.cA
def C : ℕ := s.crows.length
/-- Sums a leaf must avoid at `q = 0`. -/
def wl : List ℕ := s.ar.map Prod.fst
def s1l : List ℕ := s.ar.zipIdx.map fun p => p.1.1 + s.a + 2 * p.2 + p.1.2
def gl : List ℕ := s.rw.map fun p => p.1 + s.yp.getD p.2.1 0
def xl : List ℕ := s.rw.map Prod.fst
def U (G0 : List ℕ) : List ℕ := s.gl ++ s.s1l ++ G0
/-- Size of the leaf list of a centre at `x`. -/
def cnt (G0 : List ℕ) (x : ℕ) : ℕ :=
  ((List.range' s.NN (s.b - s.NN)).filter fun y => decide (y + x ∉ s.U G0)).length
/-- List deviations of the centres (in row order). -/
def ds (G0 : List ℕ) (D sl : ℕ) : List ℤ := s.crows.map fun k => (s.cnt G0 (s.xA k) : ℤ) - D - sl
/-- The least deviation. -/
def mn (G0 : List ℕ) (D sl : ℕ) : ℤ := (s.ds G0 D sl).foldr min ((s.ds G0 D sl).headD 0)
/-- `cnt` by one pass over `U` (equal to `cnt` when `U` has no repetition). -/
def cntE (G0 : List ℕ) (x : ℕ) : ℕ :=
  (s.b - s.NN) - ((s.U G0).filter fun u => decide (s.NN + x ≤ u ∧ u < s.b + x)).length
/-- `ds` computed along the rows. -/
def dsE (G0 : List ℕ) (D sl : ℕ) : List ℤ :=
  (s.rw.filter (·.2.2)).map fun p => (s.cntE G0 p.1 : ℤ) - D - sl
def vecE (G0 : List ℕ) (sl e : ℕ) : List ℤ :=
  s.dsE G0 (s.C + e) sl ++ List.replicate e ((s.dsE G0 (s.C + e) sl).foldr min
    ((s.dsE G0 (s.C + e) sl).headD 0))
/-- The tested vector: the centres and `e` copies of the least. -/
def vec (G0 : List ℕ) (sl e : ℕ) : List ℤ :=
  s.ds G0 (s.C + e) sl ++ List.replicate e (s.mn G0 (s.C + e) sl)

/-- **The check** at lengths `(W, H)`, guards `G0`, leaf slack `sl`, `e` extra leaves. -/
def chk (G0 : List ℕ) (W H sl e : ℕ) : Bool :=
  [s.dl.all (fun d => decide (d < s.NN) && nm (d) (G0) && s.yp.all fun y => decide (d < y)),
    s.yp.all (fun y => decide (y < s.NN) && nm (y) (G0)),
    s.ar.zipIdx.all (fun p => decide (p.1.1 < s.NN) && nm (p.1.1) (G0) && decide (p.1.2 ≤ 1) &&
      decide (s.NN ≤ p.1.1 + s.a + 2 * p.2 + p.1.2) &&
      decide (p.1.1 + s.a + 2 * p.2 + p.1.2 < s.a + s.b) &&
      nm (p.1.1 + s.a + 2 * p.2 + p.1.2) (G0) && nm (s.a + s.b + 3 * p.2) (G0) &&
      nm (s.a + s.b + 3 * p.2 + 1) (G0) && nm (p.1.1) (s.dl) && nm (p.1.1) (s.yp)),
    nd s.dl, nd s.yp, nd s.wl, nd s.s1l,
    s.rw.all (fun p => decide (1 ≤ p.1) && decide (p.1 < s.a) && decide (p.2.1 < s.L) &&
      decide (s.NN ≤ p.1 + s.yp.getD p.2.1 0) && nm (p.1 + s.yp.getD p.2.1 0) (G0) &&
      nm (p.1 + s.yp.getD p.2.1 0) (s.s1l)),
    nd s.xl, nd s.gl, nd (s.U G0),
    decide (s.NN ≤ s.b), decide (1 ≤ s.a), decide (s.a + 2 * s.r ≤ W), decide (s.b + s.r ≤ H),
    Scr.okL ((s.vecE G0 sl e).insertionSort (· ≤ ·))].all id

/-- Arm positions at `q`: arm `i`, depth `j + 1`. -/
def ap (q i j : ℕ) : ℕ :=
  if j = 0 then s.wA i else if j = 1 then s.a + 2 * i + s.eA i + q else if j = 2 then s.b + i
  else s.a + 2 * i + 1 - s.eA i + q

/-- The arm sums at `q`. -/
def AS (q : ℕ) : Finset ℕ := ((range s.r) ×ˢ (range 4)).image fun p => asm (s.ap q) p.1 p.2

/-- An admissible guard at `q` for a skeleton checked against `G0` with slack `sl`. -/
def Gd (G0 : List ℕ) (sl q z : ℕ) : Prop :=
  (∀ j < s.t, z ≠ s.dA j) ∧ (∀ i < s.L, z ≠ s.yA i) ∧ (∀ i < s.r, z ≠ s.wA i) ∧
    (z < s.NN + q ∨ z - q ∈ G0 ∨ ((∀ k < s.N, z - q ≠ s.gA k) ∧
      (∀ i < s.r, z - q ≠ s.s1 i ∧ z - q ≠ s.a + s.b + 3 * i ∧ z - q ≠ s.a + s.b + 3 * i + 1) ∧
      (1 ≤ sl ∨ s.a + s.b ≤ z - q)))

/-- The facts of a passing check. -/
structure F (G0 : List ℕ) (W H sl e : ℕ) : Prop where
  d1 : ∀ j < s.t, s.dA j < s.NN ∧ s.dA j ∉ G0 ∧ ∀ i < s.L, s.dA j < s.yA i
  y1 : ∀ i < s.L, s.yA i < s.NN ∧ s.yA i ∉ G0
  w1 : ∀ i < s.r, s.wA i < s.NN ∧ s.wA i ∉ G0 ∧ s.eA i ≤ 1 ∧ s.NN ≤ s.s1 i ∧ s.s1 i < s.a + s.b ∧
    s.s1 i ∉ G0 ∧ s.a + s.b + 3 * i ∉ G0 ∧ s.a + s.b + 3 * i + 1 ∉ G0 ∧
    (∀ j < s.t, s.dA j ≠ s.wA i) ∧ ∀ j < s.L, s.yA j ≠ s.wA i
  di : Inj s.t s.dA
  yi : Inj s.L s.yA
  wi : Inj s.r s.wA
  si : Inj s.r s.s1
  x1 : ∀ k < s.N, 1 ≤ s.xA k ∧ s.xA k < s.a ∧ s.pA k < s.L ∧ s.NN ≤ s.gA k ∧ s.gA k ∉ G0 ∧
    ∀ i < s.r, s.gA k ≠ s.s1 i
  xi : Inj s.N s.xA
  gi : Inj s.N s.gA
  nb : s.NN ≤ s.b
  a1 : 1 ≤ s.a
  aW : s.a + 2 * s.r ≤ W
  bH : s.b + s.r ≤ H
  ok : Scr.ListOK (s.vec G0 sl e)

theorem wl_eq : s.wl = (List.range s.r).map s.wA := (map_range_getD s.ar (0, 0) Prod.fst).symm
theorem s1l_eq : s.s1l = (List.range s.r).map s.s1 :=
  (map_range_zipIdx s.ar (0, 0) fun p => p.1.1 + s.a + 2 * p.2 + p.1.2).symm
theorem gl_eq : s.gl = (List.range s.N).map s.gA :=
  (map_range_getD s.rw (0, 0, false) fun p => p.1 + s.yp.getD p.2.1 0).symm
theorem xl_eq : s.xl = (List.range s.N).map s.xA := (map_range_getD s.rw (0, 0, false) Prod.fst).symm
theorem dl_eq : s.dl = (List.range s.t).map s.dA := by
  have := map_range_getD s.dl 0 id; simp only [List.map_id] at this; exact this.symm
theorem yp_eq : s.yp = (List.range s.L).map s.yA := by
  have := map_range_getD s.yp 0 id; simp only [List.map_id] at this; exact this.symm

theorem cnt_eq {G0 : List ℕ} (hU : (s.U G0).Nodup) (x : ℕ) : s.cnt G0 x = s.cntE G0 x := by
  unfold cnt cntE
  set R := List.range' s.NN (s.b - s.NN)
  have hR : R.Nodup := List.nodup_range' ..
  have h1 := List.length_eq_length_filter_add (l := R) (fun y => decide (y + x ∉ s.U G0))
  have hRl : R.length = s.b - s.NN := by simp [R]
  have h2 : (R.filter fun y => !decide (y + x ∉ s.U G0)).length =
      ((s.U G0).filter fun u => decide (s.NN + x ≤ u ∧ u < s.b + x)).length := by
    have hm : ((R.filter fun y => !decide (y + x ∉ s.U G0)).map (· + x)).Nodup :=
      (hR.filter _).map (fun a b h => by simpa using h)
    have hf : ((R.filter fun y => !decide (y + x ∉ s.U G0)).map (· + x)).toFinset =
        ((s.U G0).filter fun u => decide (s.NN + x ≤ u ∧ u < s.b + x)).toFinset := by
      ext v
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, R, List.mem_range'_1,
        decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
      constructor
      · rintro ⟨y, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨h3, by omega, by omega⟩
      · rintro ⟨h3, h4, h5⟩; exact ⟨v - x, ⟨⟨by omega, by omega⟩, by rwa [Nat.sub_add_cancel (by omega)]⟩,
          Nat.sub_add_cancel (by omega)⟩
    have := congrArg Finset.card hf
    rw [List.toFinset_card_of_nodup hm, List.toFinset_card_of_nodup (hU.filter _),
      List.length_map] at this
    exact this
  omega

theorem ds_eq {G0 : List ℕ} (hU : (s.U G0).Nodup) (D sl : ℕ) : s.ds G0 D sl = s.dsE G0 D sl := by
  have h := map_range_getD s.rw (0, 0, false) id
  simp only [List.map_id] at h
  unfold ds dsE crows
  conv => rhs; rw [← h]
  rw [List.filter_map, List.map_map]
  simp only [Function.comp, cnt_eq s hU]
  rfl

theorem vec_eq {G0 : List ℕ} (hU : (s.U G0).Nodup) (sl e : ℕ) : s.vec G0 sl e = s.vecE G0 sl e := by
  unfold vec vecE mn; rw [ds_eq s hU]

theorem facts {G0 : List ℕ} {W H sl e : ℕ} (h : s.chk G0 W H sl e = true) : s.F G0 W H sl e := by
  simp only [chk, List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hU, h11, h12, h13, h14, h15⟩ := h
  have hU' : (s.U G0).Nodup := nd_iff.1 hU
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, nm_iff, nd_iff] at h1 h2 h3 h8 h4 h5 h6 h7 h9 h10
  rw [dl_eq] at h4; rw [yp_eq] at h5; rw [wl_eq] at h6; rw [s1l_eq] at h7; rw [xl_eq] at h9
  rw [gl_eq] at h10
  refine ⟨fun j hj => ?_, fun i hi => ?_, fun i hi => ?_, inj_of_nodup h4, inj_of_nodup h5,
    inj_of_nodup h6, inj_of_nodup h7, fun k hk => ?_, inj_of_nodup h9, inj_of_nodup h10,
    of_decide_eq_true h11, of_decide_eq_true h12, of_decide_eq_true h13, of_decide_eq_true h14,
    listOK_perm (List.perm_insertionSort _ _)
      (Scr.okL_sound (List.pairwise_insertionSort _ _) (by rw [vec_eq s hU']; exact h15))⟩
  · obtain ⟨⟨a1, a2⟩, a3⟩ := h1 _ (getD_mem' hj)
    exact ⟨a1, a2, fun i hi => a3 _ (getD_mem' hi)⟩
  · exact h2 _ (getD_mem' hi)
  · have hm : (s.ar.getD i (0, 0), i) ∈ s.ar.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩ := h3 _ hm
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, fun j hj e => a9 ?_, fun j hj e => a10 ?_⟩
    · have := getD_mem' (d := 0) hj; rw [show s.dl.getD j 0 = s.dA j from rfl, e] at this; exact this
    · have := getD_mem' (d := 0) hj; rw [show s.yp.getD j 0 = s.yA j from rfl, e] at this; exact this
  · obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h8 _ (getD_mem' hk)
    rw [s1l_eq] at a6
    exact ⟨a1, a2, a3, a4, a5, fun i hi e => a6 (List.mem_map.2 ⟨i, List.mem_range.2 hi, e.symm⟩)⟩

theorem getD_mem0 {l : List ℕ} {j : ℕ} (hj : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

theorem len_le_one {l : List ℕ} (hl : l.Nodup) {y0 : ℕ} (h : ∀ y ∈ l, y = y0) : l.length ≤ 1 := by
  match l, hl, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: _, hl, h =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hl
    exact absurd (ha.trans hb.symm) hl.1.1

theorem asm_val {q i j : ℕ} (he : s.eA i ≤ 1) (hj : j < 4) :
    asm (s.ap q) i j = if j = 0 then s.wA i else if j = 1 then s.s1 i + q
      else if j = 2 then s.a + s.b + 3 * i + s.eA i + q else s.a + s.b + 3 * i + 1 - s.eA i + q := by
  unfold asm ap s1
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals simp
  all_goals omega

theorem mem_AS {q z : ℕ} : z ∈ s.AS q ↔ ∃ i < s.r, ∃ j < 4, asm (s.ap q) i j = z := by
  unfold AS
  simp only [mem_image, mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, h⟩; exact ⟨i, hi, j, hj, h⟩
  · rintro ⟨i, hi, j, hj, h⟩; exact ⟨i, j, ⟨hi, hj⟩, h⟩

theorem mem_U {G0 : List ℕ} {v : ℕ}
    (h : (∃ k < s.N, s.gA k = v) ∨ (∃ i < s.r, s.s1 i = v) ∨ v ∈ G0) : v ∈ s.U G0 := by
  unfold U
  rw [gl_eq, s1l_eq]
  simp only [List.mem_append, List.mem_map, List.mem_range]
  rcases h with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- A skeleton sum at `q = 0` (not a root sum) misses an admissible guard after the shift. -/
theorem gd_nr {G0 : List ℕ} {sl q z : ℕ} (hz : s.Gd G0 sl q z) {v : ℕ} (hvN : s.NN ≤ v)
    (hv0 : v ∉ G0) (hvs : (∃ k < s.N, v = s.gA k) ∨
      ∃ i < s.r, v = s.s1 i ∨ v = s.a + s.b + 3 * i ∨ v = s.a + s.b + 3 * i + 1) : v + q ≠ z := by
  intro h
  subst h
  obtain ⟨-, -, -, h4 | h4 | ⟨h5, h6, -⟩⟩ := hz
  · omega
  · rw [Nat.add_sub_cancel] at h4; exact hv0 h4
  · rw [Nat.add_sub_cancel] at h5 h6
    rcases hvs with ⟨k, hk, h⟩ | ⟨i, hi, h | h | h⟩
    · exact h5 k hk h
    · exact (h6 i hi).1 h
    · exact (h6 i hi).2.1 h
    · exact (h6 i hi).2.2 h

/-- Arm sums at `q`: root sum, then at least `NN + q`; above `a + b + q` from depth three. -/
theorem asm_lo {G0 : List ℕ} {W H sl e : ℕ} (hF : s.F G0 W H sl e) {q i j : ℕ} (hi : i < s.r)
    (hj : j < 4) :
    (j = 0 → asm (s.ap q) i j = s.wA i) ∧ (j = 1 → asm (s.ap q) i j = s.s1 i + q) ∧
      (2 ≤ j → s.a + s.b + q ≤ asm (s.ap q) i j ∧
        (asm (s.ap q) i j = s.a + s.b + 3 * i + q ∨ asm (s.ap q) i j = s.a + s.b + 3 * i + 1 + q)) := by
  have he := (hF.w1 i hi).2.2.1
  rw [asm_val s he hj]
  refine ⟨fun h => by simp [h], fun h => by simp [h], fun h => ?_⟩
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs <;> omega

/-- **Soundness of the compressed arm test** (one skeleton): every admissible guard at every `q`
and every distribution of the `e` extra leaves (one leaf row per centre first, `lc`). -/
theorem core {G0 : List ℕ} {W H sl e : ℕ} (hF : s.F G0 W H sl e) (q : ℕ) (G : Finset ℕ)
    (hG1 : #G ≤ 1) (hG : ∀ z ∈ G, s.Gd G0 sl q z) {D : ℕ} (hD : D = s.C + e) {lc : ℕ → ℕ}
    (hl1 : ∀ l < s.C, lc l = s.crows.getD l 0) (hl2 : ∀ l < D, s.C ≤ l → lc l ∈ s.crows) :
    ∃ lp : ℕ → ℕ, Lay q (G ∪ s.AS q) s.a s.b s.t s.L s.N D s.pA lc s.dA s.yA
      (fun k => s.xA k + q) lp ∧
      ∀ i < s.r, LayNe s.t s.L D s.dA s.yA lp (s.wA i) ∧ LayNe s.t s.L D s.dA s.yA lp (s.b + i) := by
  subst hD
  have hcr : ∀ k ∈ s.crows, k < s.N := fun k hk => List.mem_range.1 (List.mem_filter.1 hk).1
  have hlcN : ∀ l < s.C + e, lc l < s.N := fun l hl => by
    by_cases h : l < s.C
    · rw [hl1 l h]; exact hcr _ (getD_mem0 h)
    · exact hcr _ (hl2 l hl (by omega))
  have hya : ∀ k < s.N, s.yA (s.pA k) < s.NN := fun k hk => (hF.y1 _ (hF.x1 k hk).2.2.1).1
  -- leaf lists
  let p0 : ℕ → ℕ → Bool := fun l y => decide (y + s.xA (lc l) ∉ s.U G0)
  let p1 : ℕ → ℕ → Bool := fun l y => decide (y + s.xA (lc l) + q ∉ G)
  let F : ℕ → List ℕ := fun l => (List.range' s.NN (s.b - s.NN)).filter (p0 l)
  let S : ℕ → Finset ℕ := fun l => ((F l).filter (p1 l)).toFinset
  have hFnd : ∀ l, (F l).Nodup := fun l => List.Nodup.filter _ (List.nodup_range' ..)
  have memS : ∀ l y, y ∈ S l ↔ (s.NN ≤ y ∧ y < s.b) ∧ y + s.xA (lc l) ∉ s.U G0 ∧
      y + s.xA (lc l) + q ∉ G := fun l y => by
    simp only [S, F, p0, p1, List.mem_toFinset, List.mem_filter, List.mem_range'_1,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, by have := hF.nb; omega⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, by have := hF.nb; omega⟩, h3⟩, h4⟩
  have hsize : ∀ l < s.C + e, (s.cnt G0 (s.xA (lc l)) : ℤ) - sl ≤ #(S l) := by
    intro l hl
    have hx := (hF.x1 _ (hlcN l hl)).2.1
    have hcard : #(S l) = ((F l).filter (p1 l)).length :=
      List.toFinset_card_of_nodup ((hFnd l).filter _)
    have hsplit := List.length_eq_length_filter_add (l := F l) (p1 l)
    have hcnt : s.cnt G0 (s.xA (lc l)) = (F l).length := rfl
    have hbad : ((F l).filter fun y => !p1 l y).length ≤ sl := by
      have key : ∀ y ∈ (F l).filter (fun y => !p1 l y),
          ∃ z ∈ G, y + s.xA (lc l) + q = z ∧ 1 ≤ sl := by
        intro y hy
        simp only [F, p0, p1, List.mem_filter, List.mem_range'_1, Bool.not_eq_true',
          decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hy
        obtain ⟨⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩ := hy
        refine ⟨_, hy4, rfl, ?_⟩
        obtain ⟨-, -, -, h4 | h4 | ⟨-, -, h7⟩⟩ := hG _ hy4
        · omega
        · exact absurd (s.mem_U (Or.inr (Or.inr (by rwa [Nat.add_sub_cancel] at h4)))) hy3
        · rcases h7 with h7 | h7
          · exact h7
          · rw [Nat.add_sub_cancel] at h7; have := hF.nb; omega
      rcases hfl : (F l).filter (fun y => !p1 l y) with _ | ⟨y, rest⟩
      · simp
      · have hy : y ∈ (F l).filter (fun y => !p1 l y) := by rw [hfl]; simp
        obtain ⟨z, hz, hyz, hsl⟩ := key y hy
        have hle : ((F l).filter fun y => !p1 l y).length ≤ 1 := by
          refine len_le_one ((hFnd l).filter _) (y0 := z - q - s.xA (lc l)) fun y' hy' => ?_
          obtain ⟨z', hz', hyz', -⟩ := key y' hy'
          have : z' = z := by
            rcases (show G = ∅ ∨ ∃ z0, G = {z0} by
              rcases Nat.lt_or_ge #G 1 with h | h
              · exact Or.inl (card_eq_zero.1 (by omega))
              · exact Or.inr (card_eq_one.1 (by omega))) with rfl | ⟨z0, rfl⟩
            · simp at hz
            · rw [mem_singleton] at hz hz'; rw [hz, hz']
          omega
        rw [hfl] at hle
        omega
    omega
  -- the tested vector
  have hlen : (s.vec G0 sl e).length = s.C + e := by
    simp [vec, ds, C]
  have hok : Scr.ListOK (s.vec G0 sl e) := hF.ok
  have hvec : ∀ l < s.C + e, ((s.C + e : ℕ) : ℤ) + (s.vec G0 sl e).getD l 0 ≤ #(S l) := by
    intro l hl
    have hs := hsize l hl
    have hdsm : ∀ k ∈ s.crows, s.mn G0 (s.C + e) sl ≤ (s.cnt G0 (s.xA k) : ℤ) - (s.C + e : ℕ) - sl :=
      fun k hk => foldr_min_le _ _ _ (List.mem_map_of_mem hk)
    by_cases h : l < s.C
    · have e1 : (s.vec G0 sl e).getD l 0 = (s.cnt G0 (s.xA (s.crows.getD l 0)) : ℤ) - (s.C + e : ℕ) - sl := by
        have h' : l < s.crows.length := h
        simp only [vec, ds, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simpa using h'), List.getElem?_map,
          List.getElem?_eq_getElem h']
        simp
      rw [e1, ← hl1 l h]; omega
    · have e1 : (s.vec G0 sl e).getD l 0 = s.mn G0 (s.C + e) sl := by
        simp only [vec, List.getD_eq_getElem?_getD]
        have hdl : (s.ds G0 (s.C + e) sl).length = s.C := by simp [ds, C]
        rw [List.getElem?_append_right (by rw [hdl]; omega), List.getElem?_replicate,
          if_pos (by rw [hdl]; omega)]
        rfl
      have := hdsm _ (hl2 l hl (by omega))
      rw [e1]; omega
  obtain ⟨lp, hlpS, hlpd⟩ := Stage.list_pick hok hlen S (fun l => s.xA (lc l) + q) hvec
  have hlp : ∀ l < s.C + e, (s.NN ≤ lp l ∧ lp l < s.b) ∧ lp l + s.xA (lc l) ∉ s.U G0 ∧
      lp l + s.xA (lc l) + q ∉ G := fun l hl => (memS l (lp l)).1 (hlpS l hl)
  -- the arm sums
  have notAS : ∀ v, (∀ i < s.r, v ≠ s.wA i) → (∀ i < s.r, v ≠ s.s1 i + q) →
      v < s.a + s.b + q → v ∉ s.AS q := by
    intro v h0 h1 h2 hv
    obtain ⟨i, hi, j, hj, he⟩ := s.mem_AS.1 hv
    have := s.asm_lo hF (q := q) hi hj
    obtain rfl | rfl | h3 : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
    · exact h0 i hi (he ▸ this.1 rfl)
    · exact h1 i hi (he ▸ this.2.1 rfl)
    · have := (this.2.2 h3).1; omega
  have rootG : ∀ v, (∀ z ∈ G, z ≠ v) → v < s.NN → (∀ i < s.r, v ≠ s.wA i) → v ∉ G ∪ s.AS q := by
    intro v h0 h1 h2 hv
    rcases mem_union.1 hv with hv | hv
    · exact h0 v hv rfl
    · exact notAS v h2 (fun i hi => by have := (hF.w1 i hi).2.2.2.1; omega) (by have := hF.nb; omega) hv
  refine ⟨lp, ⟨fun k hk => (hF.x1 k hk).2.2.1, hlcN, fun j hj => ((hF.d1 j hj).1.trans_le hF.nb),
    fun j hj j' hj' e => hF.di hj hj' e, fun j hj => ?_, fun j hj i hi => (hF.d1 j hj).2.2 i hi,
    fun j hj l hl => ?_, fun i hi => (hF.y1 i hi).1.trans_le hF.nb,
    fun i hi i' hi' e => hF.yi hi hi' e, fun i hi => ?_, fun i hi l hl => ?_,
    fun i hi k hk => ?_, fun k hk => ?_, fun k hk k' hk' e => hF.xi hk hk' (by omega),
    fun k hk k' hk' e => hF.gi hk hk' (by unfold gA; omega), fun k hk => ?_,
    fun k hk l hl => ?_, fun l hl => (hlp l hl).1.2, fun l hl l' hl' e => ?_,
    fun l hl l' hl' e => ?_, fun l hl => ?_⟩, fun i hi => ⟨⟨fun j hj => ?_, fun j hj => ?_,
    fun l hl => ?_⟩, ⟨fun j hj => ?_, fun j hj => ?_, fun l hl => ?_⟩⟩⟩
  · exact rootG _ (fun z hz => (hG z hz).1 j hj) (hF.d1 j hj).1
      (fun i hi => (hF.w1 i hi).2.2.2.2.2.2.2.2.1 j hj)
  · have := (hF.d1 j hj).1; have := (hlp l hl).1.1; omega
  · exact rootG _ (fun z hz => (hG z hz).2.1 i hi) (hF.y1 i hi).1
      (fun i' hi' => (hF.w1 i' hi').2.2.2.2.2.2.2.2.2 i hi)
  · have := (hF.y1 i hi).1; have := (hlp l hl).1.1; omega
  · have := (hF.y1 i hi).1; have := (hF.x1 k hk).2.2.2.1; unfold gA at this; omega
  · have := (hF.x1 k hk).1; have := (hF.x1 k hk).2.1; omega
  · -- row sums
    have hx := hF.x1 k hk
    have hg : s.xA k + q + s.yA (s.pA k) = s.gA k + q := by unfold gA; omega
    rw [hg]
    intro hv
    rcases mem_union.1 hv with hv | hv
    · exact s.gd_nr (hG _ hv) hx.2.2.2.1 hx.2.2.2.2.1 (Or.inl ⟨k, hk, rfl⟩) rfl
    · refine notAS _ (fun i hi => ?_) (fun i hi => ?_) ?_ hv
      · have := (hF.w1 i hi).1; omega
      · have := hx.2.2.2.2.2 i hi; omega
      · have := hya k hk; have := hF.nb; unfold gA; omega
  · have h3 := (hlp l hl).2.1
    intro e
    exact h3 (s.mem_U (Or.inl ⟨k, hk, by unfold gA at *; omega⟩))
  · by_contra hne; exact (hlpd l hl l' hl' hne).1 e
  · by_contra hne; exact (hlpd l hl l' hl' hne).2 e
  · intro hv
    rcases mem_union.1 hv with hv | hv
    · exact (hlp l hl).2.2 (by rwa [Nat.add_assoc])
    · refine notAS _ (fun i hi => ?_) (fun i hi => ?_) ?_ hv
      · have := (hF.w1 i hi).1; have := (hlp l hl).1.1; omega
      · intro e
        exact (hlp l hl).2.1 (s.mem_U (Or.inr (Or.inl ⟨i, hi, by omega⟩)))
      · have := (hlp l hl).1.2; have := (hF.x1 _ (hlcN l hl)).2.1; omega
  · exact (hF.w1 i hi).2.2.2.2.2.2.2.2.1 j hj
  · exact (hF.w1 i hi).2.2.2.2.2.2.2.2.2 j hj
  · have := (hF.w1 i hi).1; have := (hlp l hl).1.1; omega
  · have := (hF.d1 j hj).1; have := hF.nb; omega
  · have := (hF.y1 j hj).1; have := hF.nb; omega
  · have := (hlp l hl).1.2; omega

/-- The arm facts of `arms_glue` at lengths `(W, H)`. -/
theorem arms {G0 : List ℕ} {W H sl e : ℕ} (hF : s.F G0 W H sl e) (q : ℕ) (G : Finset ℕ)
    (hG : ∀ z ∈ G, s.Gd G0 sl q z) :
    (∀ i < s.r, ∀ j < 4, j % 2 = 1 → q + s.a ≤ s.ap q i j ∧ q + 1 ≤ s.ap q i j ∧ s.ap q i j < q + W) ∧
    (∀ i < s.r, ∀ j < 4, j % 2 = 0 → s.ap q i j < H) ∧
    (∀ i < s.r, s.ap q i 0 = s.wA i ∧ s.ap q i 2 = s.b + i) ∧
    (∀ i < s.r, ∀ j < 4, ∀ i' < s.r, ∀ j' < 4, j % 2 = j' % 2 → s.ap q i j = s.ap q i' j' →
      i = i' ∧ j = j') ∧
    (∀ i < s.r, ∀ j < 4, ∀ i' < s.r, ∀ j' < 4, asm (s.ap q) i j = asm (s.ap q) i' j' →
      i = i' ∧ j = j') ∧
    (∀ i < s.r, ∀ j < 4, asm (s.ap q) i j ∉ G) ∧
    (∀ i < s.r, ∀ j < 4, asm (s.ap q) i j ∈ s.AS q) := by
  have a1 := hF.a1; have aW := hF.aW; have bH := hF.bH; have nb := hF.nb
  refine ⟨fun i hi j hj ho => ?_, fun i hi j hj ho => ?_, fun i hi => ⟨by simp [ap], by simp [ap]⟩,
    fun i hi j hj i' hi' j' hj' hp e => ?_, fun i hi j hj i' hi' j' hj' e => ?_,
    fun i hi j hj hz => ?_, fun i hi j hj => s.mem_AS.2 ⟨i, hi, j, hj, rfl⟩⟩
  · have he := (hF.w1 i hi).2.2.1
    unfold ap
    obtain rfl | rfl : j = 1 ∨ j = 3 := by omega
    all_goals simp
    all_goals omega
  · have hw := (hF.w1 i hi).1
    unfold ap
    obtain rfl | rfl : j = 0 ∨ j = 2 := by omega
    all_goals simp
    all_goals omega
  · have he := (hF.w1 i hi).2.2.1; have he' := (hF.w1 i' hi').2.2.1
    have hw := (hF.w1 i hi).1; have hw' := (hF.w1 i' hi').1
    unfold ap at e
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals obtain rfl | rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 := by omega
    all_goals simp at e hp
    all_goals first
      | exact ⟨hF.wi hi hi' e, rfl⟩
      | (rcases Nat.lt_trichotomy i i' with h' | rfl | h' <;> omega)
  · have hi1 := hF.w1 i hi; have hi2 := hF.w1 i' hi'
    rw [s.asm_val hi1.2.2.1 hj, s.asm_val hi2.2.2.1 hj'] at e
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals obtain rfl | rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 := by omega
    all_goals simp at e
    all_goals first
      | exact ⟨hF.wi hi hi' e, rfl⟩
      | exact ⟨hF.si hi hi' (by omega), rfl⟩
      | (rcases Nat.lt_trichotomy i i' with h' | rfl | h' <;> omega)
  · have hi1 := hF.w1 i hi
    have hn1 := hi1.2.2.2.1
    have hn2 := hi1.2.2.2.2.1
    have := s.asm_lo hF (q := q) hi hj
    obtain rfl | rfl | hj2 : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
    · exact (hG _ hz).2.2.1 i hi (this.1 rfl)
    · rw [this.2.1 rfl] at hz
      exact s.gd_nr (hG _ hz) hn1 hi1.2.2.2.2.2.1 (Or.inr ⟨i, hi, Or.inl rfl⟩) rfl
    · obtain ⟨-, h4 | h4⟩ := this.2.2 hj2
      · rw [h4] at hz
        exact s.gd_nr (hG _ hz) (by omega) hi1.2.2.2.2.2.2.1 (Or.inr ⟨i, hi, Or.inr (Or.inl rfl)⟩) rfl
      · rw [h4] at hz
        exact s.gd_nr (hG _ hz) (by omega) hi1.2.2.2.2.2.2.2.1
          (Or.inr ⟨i, hi, Or.inr (Or.inr rfl)⟩) rfl

end Sk

end SevenFifths
