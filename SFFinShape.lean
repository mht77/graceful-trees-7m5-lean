import SFFinCore
import SFBridge

/-!
# Shape bridge: the short tree as a parent word

A depth-three forest below a root is listed child by child (child, then each grandchild followed
by its leaves). `build` appends vertices and parent indices; the parent word depends only on the
leaf counts (`wordC`). `IsShapeOn` is `IsShape` for an arbitrary vertex set.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-- `S` is enumerated by the parent word `w` from `u` (as `IsShape`, for any set). -/
def IsShapeOn {V : Type*} [DecidableEq V] (par : V → V) (S : Finset V) (u : V) (w : List ℕ) :
    Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ Set.InjOn f (range (w.length + 1) : Set ℕ) ∧
    S = (range (w.length + 1)).image f ∧ ∀ i < w.length, par (f (i + 1)) = f (w.getD i 0)

/-! ## Building lists -/

section Build

variable {α : Type*}

/-- Depth-three data: children, each with grandchildren, each with leaves. -/
abbrev Tr (α : Type*) := List (α × List (α × List α))

def push (st : List α × List ℕ) (v : α) (p : ℕ) : List α × List ℕ := (st.1 ++ [v], st.2 ++ [p])

def bL (gi : ℕ) : List α × List ℕ → List α → List α × List ℕ
  | st, [] => st
  | st, l :: ls => bL gi (push st l gi) ls

def bG (ci : ℕ) : List α × List ℕ → List (α × List α) → List α × List ℕ
  | st, [] => st
  | st, (g, ls) :: gs => bG ci (bL st.1.length (push st g ci) ls) gs

def bC : List α × List ℕ → Tr α → List α × List ℕ
  | st, [] => st
  | st, (c, gs) :: cs => bC (bG st.1.length (push st c 0) gs) cs

/-- The parent word of a code (leaf counts per grandchild per child), starting at `n` vertices. -/
def wL (gi : ℕ) : List ℕ → ℕ → List ℕ
  | w, 0 => w
  | w, k + 1 => wL gi (w ++ [gi]) k

def wG (ci : ℕ) : List ℕ → List ℕ → List ℕ
  | w, [] => w
  | w, k :: ks => wG ci (wL (w.length + 1) (w ++ [ci]) k) ks

def wC : List ℕ → List (List ℕ) → List ℕ
  | w, [] => w
  | w, c :: cs => wC (wG (w.length + 1) (w ++ [0]) c) cs

/-- The word of a code. -/
def wordC (code : List (List ℕ)) : List ℕ := wC [] code

/-- Shape (leaf counts) of depth-three data. -/
def shp (t : Tr α) : List (List ℕ) := t.map fun cg => cg.2.map fun gl => gl.2.length

/-- Flattened vertex list (without the root). -/
def flat (t : Tr α) : List α := t.flatMap fun cg => cg.1 :: cg.2.flatMap fun gl => gl.1 :: gl.2

theorem wL_length (gi : ℕ) (w : List ℕ) (k : ℕ) : (wL gi w k).length = w.length + k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp [wL, ih]; omega

theorem wG_length (ci : ℕ) (w : List ℕ) (ks : List ℕ) :
    (wG ci w ks).length = w.length + (ks.map (· + 1)).sum := by
  induction ks generalizing w with
  | nil => simp [wG]
  | cons k ks ih => simp [wG, ih, wL_length]; omega

theorem bL_eq (gi : ℕ) (st : List α × List ℕ) (ls : List α) :
    bL gi st ls = (st.1 ++ ls, wL gi st.2 ls.length) := by
  induction ls generalizing st with
  | nil => simp [bL, wL]
  | cons l ls ih => simp [bL, wL, ih, push]

theorem bL_inv (gi : ℕ) (st : List α × List ℕ) (hst : st.1.length = st.2.length + 1)
    (ls : List α) : (bL gi st ls).1.length = (bL gi st ls).2.length + 1 := by
  induction ls generalizing st with
  | nil => simpa [bL]
  | cons l ls ih => exact ih _ (by simp [push, hst])

theorem bG_inv (ci : ℕ) (st : List α × List ℕ) (hst : st.1.length = st.2.length + 1)
    (gs : List (α × List α)) : (bG ci st gs).1.length = (bG ci st gs).2.length + 1 := by
  induction gs generalizing st with
  | nil => simpa [bG]
  | cons g gs ih => exact ih _ (bL_inv _ _ (by simp [push, hst]) _)

theorem bG_eq (ci : ℕ) (st : List α × List ℕ) (hst : st.1.length = st.2.length + 1)
    (gs : List (α × List α)) :
    bG ci st gs = (st.1 ++ gs.flatMap (fun gl => gl.1 :: gl.2),
      wG ci st.2 (gs.map fun gl => gl.2.length)) := by
  induction gs generalizing st with
  | nil => simp [bG, wG]
  | cons g gs ih =>
    obtain ⟨g, ls⟩ := g
    simp only [bG, wG, List.map_cons, List.flatMap_cons]
    rw [ih _ (bL_inv _ _ (by simp [push, hst]) _)]
    simp [bL_eq, push, hst]

theorem bC_eq (st : List α × List ℕ) (hst : st.1.length = st.2.length + 1) (t : Tr α) :
    bC st t = (st.1 ++ flat t, wC st.2 (shp t)) := by
  induction t generalizing st with
  | nil => simp [bC, wC, flat, shp]
  | cons cg t ih =>
    obtain ⟨c, gs⟩ := cg
    simp only [bC, wC, shp, flat, List.map_cons, List.flatMap_cons]
    have h1 : (push st c 0).1.length = (push st c 0).2.length + 1 := by simp [push, hst]
    rw [ih _ (bG_inv _ _ h1 _), bG_eq _ _ h1]
    simp [push, hst, flat, shp]

end Build

/-! ## The parent invariant -/

section Inv

variable {V : Type*} [DecidableEq V] (par : V → V) (d : V)

/-- Lengths match and every pushed vertex has the pushed parent index. -/
def BInv (st : List V × List ℕ) : Prop :=
  st.1.length = st.2.length + 1 ∧
    ∀ i < st.2.length, st.2.getD i 0 ≤ i ∧ par (st.1.getD (i + 1) d) = st.1.getD (st.2.getD i 0) d

variable {par d}

theorem getD_app {l l' : List V} {i : ℕ} (h : i < l.length) : (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_n {l l' : List ℕ} {i : ℕ} (h : i < l.length) : (l ++ l').getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem BInv.push {st : List V × List ℕ} (h : BInv par d st) {v : V} {p : ℕ}
    (hp : p < st.1.length) (hv : par v = st.1.getD p d) : BInv par d (push st v p) := by
  obtain ⟨hl, hi⟩ := h
  refine ⟨by simp [SevenFifths.push, hl], fun i hi' => ?_⟩
  simp only [SevenFifths.push, List.length_append, List.length_singleton] at hi' ⊢
  rcases Nat.lt_or_ge i st.2.length with h1 | h1
  · rw [getD_app_n h1, getD_app (by omega), getD_app (by have := (hi i h1).1; omega)]
    exact hi i h1
  · have e : i = st.2.length := by omega
    subst e
    have h2 : (st.2 ++ [p]).getD st.2.length 0 = p := by simp [List.getD_eq_getElem?_getD]
    have h3 : (st.1 ++ [v]).getD (st.2.length + 1) d = v := by
      simp [List.getD_eq_getElem?_getD, hl]
    rw [h2, h3, getD_app hp]
    exact ⟨by omega, hv⟩

theorem BInv.bL {st : List V × List ℕ} (h : BInv par d st) {gi : ℕ} (hg : gi < st.1.length)
    {ls : List V} (hl : ∀ l ∈ ls, par l = st.1.getD gi d) : BInv par d (bL gi st ls) := by
  induction ls generalizing st with
  | nil => simpa [SevenFifths.bL]
  | cons l ls ih =>
    refine ih (h.push hg (hl l (by simp))) (by simp [SevenFifths.push]; omega) fun l' hl' => ?_
    rw [hl l' (by simp [hl']), show (SevenFifths.push st l gi).1 = st.1 ++ [l] from rfl, getD_app hg]

theorem BInv.bG {st : List V × List ℕ} (h : BInv par d st) {ci : ℕ} (hc : ci < st.1.length)
    {gs : List (V × List V)}
    (hg : ∀ gl ∈ gs, par gl.1 = st.1.getD ci d ∧ ∀ l ∈ gl.2, par l = gl.1) :
    BInv par d (bG ci st gs) := by
  induction gs generalizing st with
  | nil => simpa [SevenFifths.bG]
  | cons gl gs ih =>
    obtain ⟨g, ls⟩ := gl
    simp only [SevenFifths.bG]
    have h1 := h.push hc (hg (g, ls) (by simp)).1
    have hgi : st.1.length < (SevenFifths.push st g ci).1.length := by simp [SevenFifths.push]
    have hgv : (SevenFifths.push st g ci).1.getD st.1.length d = g := by
      simp [SevenFifths.push, List.getD_eq_getElem?_getD]
    have h2 := h1.bL hgi (ls := ls) fun l hl => by rw [hgv]; exact (hg (g, ls) (by simp)).2 l hl
    refine ih h2 ?_ fun gl hgl => ?_
    · rw [bL_eq]; simp [SevenFifths.push]; omega
    · rw [bL_eq]
      have := hg gl (by simp [hgl])
      refine ⟨?_, this.2⟩
      rw [this.1, show (SevenFifths.push st g ci).1 = st.1 ++ [g] from rfl, List.append_assoc,
        getD_app hc]

theorem BInv.bC {st : List V × List ℕ} (h : BInv par d st) {u : V} (hu : st.1.getD 0 d = u)
    (h0 : 0 < st.1.length) {t : Tr V}
    (ht : ∀ cg ∈ t, par cg.1 = u ∧ ∀ gl ∈ cg.2, par gl.1 = cg.1 ∧ ∀ l ∈ gl.2, par l = gl.1) :
    BInv par d (bC st t) := by
  induction t generalizing st with
  | nil => simpa [SevenFifths.bC]
  | cons cg t ih =>
    obtain ⟨c, gs⟩ := cg
    simp only [SevenFifths.bC]
    have h1 := h.push h0 (by rw [hu]; exact (ht (c, gs) (by simp)).1)
    have hci : st.1.length < (SevenFifths.push st c 0).1.length := by simp [SevenFifths.push]
    have hcv : (SevenFifths.push st c 0).1.getD st.1.length d = c := by
      simp [SevenFifths.push, List.getD_eq_getElem?_getD]
    have h2 := h1.bG hci (gs := gs) fun gl hgl => by
      rw [hcv]; exact (ht (c, gs) (by simp)).2 gl hgl
    have hl1 : (SevenFifths.push st c 0).1.length = (SevenFifths.push st c 0).2.length + 1 := h1.1
    refine ih h2 ?_ ?_ fun cg hcg => ht cg (by simp [hcg])
    · rw [bG_eq _ _ hl1, getD_app (by simp [SevenFifths.push])]
      show (st.1 ++ [c]).getD 0 d = u
      rw [getD_app h0, hu]
    · rw [bG_eq _ _ hl1]; simp [SevenFifths.push]

end Inv

/-- A root with depth-three data, all vertices distinct, enumerates its vertex set by the word of
its shape. -/
theorem shapeOn_of_tr {V : Type*} [DecidableEq V] {par : V → V} {u : V} {t : Tr V}
    (ht : ∀ cg ∈ t, par cg.1 = u ∧ ∀ gl ∈ cg.2, par gl.1 = cg.1 ∧ ∀ l ∈ gl.2, par l = gl.1)
    (hnd : (u :: flat t).Nodup) :
    IsShapeOn par (u :: flat t).toFinset u (wordC (shp t)) := by
  have h0 : BInv par u ([u], []) := ⟨rfl, fun i hi => by simp at hi⟩
  have hb := h0.bC (u := u) rfl (by simp) ht
  rw [bC_eq _ rfl] at hb
  simp only [List.singleton_append] at hb
  obtain ⟨hlen, hpar⟩ := hb
  simp only at hlen hpar
  unfold wordC
  refine ⟨fun i => (u :: flat t).getD i u, rfl, ?_, ?_, fun i hi => ?_⟩
  · intro i hi j hj e
    simp only [coe_range, Set.mem_Iio] at hi hj
    rw [← hlen] at hi hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] at e
    exact (List.Nodup.getElem_inj_iff hnd).1 e
  · ext v
    simp only [List.mem_toFinset, mem_image, mem_range]
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact ⟨i, by omega, by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]⟩
    · rintro ⟨i, hi, rfl⟩
      have : i < (u :: flat t).length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
      exact List.getElem_mem this
  · exact (hpar i hi).2


/-! ## Lexicographic order on codes -/

/-- Lexicographic `≤` on lists of naturals. -/
def lexLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (decide (a = b) && lexLe as bs)

theorem lexLe_total : ∀ a b : List ℕ, lexLe a b = true ∨ lexLe b a = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: as, b :: bs => by
    simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
    rcases Nat.lt_trichotomy a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · rcases lexLe_total as bs with h | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · exact Or.inr (Or.inl h)

theorem lexLe_trans : ∀ a b c : List ℕ, lexLe a b = true → lexLe b c = true → lexLe a c = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [lexLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexLe] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, lexLe_trans as bs cs h1 h2⟩

instance : IsTotal (List ℕ) fun a b => lexLe a b = true := ⟨lexLe_total⟩
instance : IsTrans (List ℕ) fun a b => lexLe a b = true := ⟨lexLe_trans⟩

/-- Recursive counts of zeros and positive entries. -/
def zC : List ℕ → ℕ
  | [] => 0
  | a :: x => (if a = 0 then 1 else 0) + zC x

def pC : List ℕ → ℕ
  | [] => 0
  | a :: x => (if 0 < a then 1 else 0) + pC x

/-- Rank of a child code: leaf `0`, height one `1`, height two `2`. -/
def rk (x : List ℕ) : ℕ := if x = [] then 0 else if pC x = 0 then 1 else 2

/-- Order on child codes: rank, then sum, then lexicographic. -/
def ckLe (x y : List ℕ) : Bool :=
  decide (rk x < rk y) || (decide (rk x = rk y) &&
    (decide (x.sum < y.sum) || (decide (x.sum = y.sum) && lexLe x y)))

theorem ckLe_total (x y : List ℕ) : ckLe x y = true ∨ ckLe y x = true := by
  simp only [ckLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases Nat.lt_trichotomy (rk x) (rk y) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases Nat.lt_trichotomy x.sum y.sum with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h, Or.inl h2⟩)
    · rcases lexLe_total x y with h3 | h3
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h2, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨h2.symm, h3⟩⟩)
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl h2⟩)
  · exact Or.inr (Or.inl h)

theorem ckLe_trans (x y z : List ℕ) (h1 : ckLe x y = true) (h2 : ckLe y z = true) :
    ckLe x z = true := by
  simp only [ckLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, h1 | ⟨f1, l1⟩⟩ <;> rcases h2 with h2 | ⟨e2, h2 | ⟨f2, l2⟩⟩
  all_goals first
    | exact Or.inl (by omega)
    | exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    | exact Or.inr ⟨by omega, Or.inr ⟨by omega, lexLe_trans _ _ _ l1 l2⟩⟩

instance : IsTotal (List ℕ) fun a b => ckLe a b = true := ⟨ckLe_total⟩
instance : IsTrans (List ℕ) fun a b => ckLe a b = true := ⟨ckLe_trans⟩

/-! ## The short tree as depth-three data -/

section TreeData

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V)

/-- Blocks below distinct children of `x`, each inside the child's branch, are disjoint. -/
theorem nodup_blocks {x : V} {L : List V} (hL : L.Nodup) (hch : ∀ y ∈ L, y ∈ T.ch x)
    {F : V → List V} (hF : ∀ y ∈ L, (F y).Nodup ∧ ∀ z ∈ F y, z ∈ T.desc y) :
    (L.flatMap F).Nodup ∧ ∀ z ∈ L.flatMap F, z ∈ T.desc x ∧ z ≠ x := by
  refine ⟨List.nodup_flatMap.2 ⟨fun y hy => (hF y hy).1, ?_⟩, fun z hz => ?_⟩
  · refine hL.imp_of_mem fun {a b} ha hb hab => ?_
    intro z hza hzb
    exact disjoint_left.1 (RTree.disj_desc (hch a ha) (hch b hb) hab) ((hF a ha).2 z hza)
      ((hF b hb).2 z hzb)
  · obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.1 hz
    have h1 := (hF y hy).2 z hzy
    exact ⟨RTree.desc_ch_sub (hch y hy) h1, fun e => RTree.not_mem_desc_ch (hch y hy) (e ▸ h1)⟩

open Classical in
/-- Sorted leaf counts of the grandchildren under `c`. -/
noncomputable def gcode (c : V) : List ℕ := ((T.ch c).toList.map fun g => #(T.ch g)).insertionSort (· ≤ ·)

open Classical in
/-- Grandchildren under `c`, by leaf count. -/
noncomputable def glist (c : V) : List V :=
  (T.ch c).toList.insertionSort fun a b => #(T.ch a) ≤ #(T.ch b)

open Classical in
/-- Short children of `u`, by code (lexicographic). -/
noncomputable def clist (u : V) : List V :=
  (sC T u).toList.insertionSort fun a b => ckLe (gcode T a) (gcode T b) = true

open Classical in
/-- The depth-three data of the short tree. -/
noncomputable def strD (u : V) : Tr V :=
  (clist T u).map fun c => (c, (glist T c).map fun g => (g, (T.ch g).toList))

open Classical in
/-- The code of the short tree: sorted codes of the short children. -/
noncomputable def codeOf (u : V) : List (List ℕ) :=
  ((sC T u).toList.map (gcode T)).insertionSort fun a b => ckLe a b = true

theorem glist_map (c : V) : (glist T c).map (fun g => #(T.ch g)) = gcode T c := by
  classical
  unfold glist gcode
  rw [List.map_insertionSort (r := fun a b => #(T.ch a) ≤ #(T.ch b)) (s := (· ≤ ·))]
  intro a _ b _; rfl

theorem clist_map (u : V) : (clist T u).map (gcode T) = codeOf T u := by
  classical
  unfold clist codeOf
  rw [List.map_insertionSort (r := fun a b => ckLe (gcode T a) (gcode T b) = true)
    (s := fun a b => ckLe a b = true)]
  intro a _ b _; rfl

theorem shp_strD (u : V) : shp (strD T u) = codeOf T u := by
  classical
  unfold shp strD
  rw [← clist_map, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, List.map_map]
  rw [← glist_map]
  refine List.map_congr_left fun g _ => ?_
  simp

theorem mem_glist {c g : V} : g ∈ glist T c ↔ g ∈ T.ch c := by
  classical
  unfold glist; rw [(List.perm_insertionSort (fun a b => #(T.ch a) ≤ #(T.ch b)) _).mem_iff]; simp

theorem mem_clist {u c : V} : c ∈ clist T u ↔ c ∈ sC T u := by
  classical
  unfold clist; rw [(List.perm_insertionSort (fun a b => ckLe (gcode T a) (gcode T b) = true) _).mem_iff]; simp

theorem strD_par (u : V) : ∀ cg ∈ strD T u, T.par cg.1 = u ∧
    ∀ gl ∈ cg.2, T.par gl.1 = cg.1 ∧ ∀ l ∈ gl.2, T.par l = gl.1 := by
  classical
  intro cg hcg
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcg
  have hc' := (mem_filter.1 ((mem_clist T).1 hc)).1
  refine ⟨ch_par T hc', fun gl hgl => ?_⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hgl
  refine ⟨ch_par T ((mem_glist T).1 hg), fun l hl => ch_par T (by simpa using hl)⟩

theorem strD_nodup (u : V) : (u :: flat (strD T u)).Nodup := by
  classical
  have hflat : flat (strD T u) = (clist T u).flatMap fun c =>
      c :: (glist T c).flatMap fun g => g :: (T.ch g).toList := by
    unfold flat strD; rw [List.flatMap_map]
    refine List.flatMap_congr fun c _ => ?_
    simp [List.flatMap_map]
  have hlev : ∀ c ∈ T.ch u, ((c :: (glist T c).flatMap fun g => g :: (T.ch g).toList).Nodup ∧
      ∀ z ∈ c :: (glist T c).flatMap (fun g => g :: (T.ch g).toList), z ∈ T.desc c) := by
    intro c _
    have hg : ∀ g ∈ glist T c, (g :: (T.ch g).toList).Nodup ∧ ∀ z ∈ g :: (T.ch g).toList, z ∈ T.desc g := by
      intro g _
      have := nodup_blocks T (x := g) (L := (T.ch g).toList) (Finset.nodup_toList _)
        (fun y hy => by simpa using hy) (F := fun y => [y])
        (fun y _ => ⟨List.nodup_singleton y, fun z hz => by
          rw [List.mem_singleton] at hz; subst hz; exact RTree.self_mem_desc _⟩)
      simp only [List.flatMap_singleton'] at this
      refine ⟨List.nodup_cons.2 ⟨fun h => (this.2 g h).2 rfl, this.1⟩, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact RTree.self_mem_desc _
      · exact (this.2 z hz).1
    have hgn : (glist T c).Nodup :=
      (List.perm_insertionSort (fun a b => #(T.ch a) ≤ #(T.ch b)) _).nodup_iff.2 (Finset.nodup_toList _)
    have := nodup_blocks T (x := c) hgn (fun y hy => (mem_glist T).1 hy) hg
    refine ⟨List.nodup_cons.2 ⟨fun h => (this.2 c h).2 rfl, this.1⟩, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact RTree.self_mem_desc _
    · exact (this.2 z hz).1
  have hcn : (clist T u).Nodup :=
    (List.perm_insertionSort (fun a b => ckLe (gcode T a) (gcode T b) = true) _).nodup_iff.2 (Finset.nodup_toList _)
  have hch : ∀ c ∈ clist T u, c ∈ T.ch u := fun c hc => (mem_filter.1 ((mem_clist T).1 hc)).1
  have := nodup_blocks T (x := u) hcn hch fun c hc => hlev c (hch c hc)
  rw [hflat]
  exact List.nodup_cons.2 ⟨fun h => (this.2 u h).2 rfl, this.1⟩

theorem flat_strD (u : V) : flat (strD T u) = (clist T u).flatMap fun c =>
    c :: (glist T c).flatMap fun g => g :: (T.ch g).toList := by
  unfold flat strD; rw [List.flatMap_map]
  refine List.flatMap_congr fun c _ => ?_
  simp [List.flatMap_map]

theorem mem_flat_strD {u v : V} : v ∈ flat (strD T u) ↔
    v ∈ sC T u ∨ v ∈ gS T u ∨ v ∈ (gS T u).biUnion T.ch := by
  classical
  have hgS : ∀ w, w ∈ gS T u ↔ ∃ c ∈ sC T u, w ∈ T.ch c := fun w => by
    rw [mem_gS]; simp only [sC, mem_filter, and_assoc]
  rw [flat_strD, mem_biUnion]
  simp only [List.mem_flatMap, List.mem_cons, mem_clist, mem_glist, hgS, Finset.mem_toList]
  constructor
  · rintro ⟨c, hc, rfl | ⟨g, hg, rfl | hv⟩⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨c, hc, hg⟩)
    · exact Or.inr (Or.inr ⟨g, ⟨c, hc, hg⟩, hv⟩)
  · rintro (hv | ⟨c, hc, hg⟩ | ⟨g, ⟨c, hc, hg⟩, hv⟩)
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨c, hc, Or.inr ⟨v, hg, Or.inl rfl⟩⟩
    · exact ⟨c, hc, Or.inr ⟨g, hg, Or.inr hv⟩⟩

theorem strD_set (u : V) : (u :: flat (strD T u)).toFinset = shortT T u := by
  classical
  ext v
  rw [shortT_eq, List.mem_toFinset, List.mem_cons, mem_flat_strD]
  simp only [mem_insert, mem_union, or_assoc]

/-- **Shape bridge**: the short tree is enumerated by the word of its code. -/
theorem shapeOn_shortT (u : V) : IsShapeOn T.par (shortT T u) u (wordC (codeOf T u)) := by
  have := shapeOn_of_tr (strD_par T u) (strD_nodup T u)
  rwa [strD_set, shp_strD] at this

end TreeData

/-! ## Statistics of a code -/

def ind (b : Bool) : ℕ := if b then 1 else 0

/-- Sum of `F` over a list. -/
def sumF {β : Type*} (F : β → ℕ) (l : List β) : ℕ := (l.map F).sum

def isHc (x : List ℕ) : Bool := !x.isEmpty && x.all (· == 0)
def isSc (x : List ℕ) : Bool := x.any (0 < ·)
def isMc (x : List ℕ) : Bool := isSc x && x.contains 0

/-- The tuple `(h, s, P, e, ℓ, ρ, t)` of a code. -/
def cstat (c : List (List ℕ)) : Tup :=
  let h := sumF (fun x => ind (isHc x)) c
  let s := sumF (fun x => ind (isSc x)) c
  let P := sumF (sumF fun a => ind (0 < a)) c
  let sm := sumF (sumF id) c
  let l := sumF (fun x => ind (isMc x)) c
  let z := sumF (sumF fun a => ind (a = 0)) c
  ⟨h, s, P, sm - P, l, z - h - l, sumF (fun x => ind x.isEmpty) c⟩

section Stats

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V)

theorem sumF_perm {β : Type*} (F : β → ℕ) {l l' : List β} (h : l.Perm l') : sumF F l = sumF F l' :=
  (h.map F).sum_eq

theorem sumF_finset {β : Type*} (F : β → ℕ) (s : Finset β) : sumF F s.toList = ∑ x ∈ s, F x :=
  Finset.sum_map_toList s F

theorem sumF_map {β γ : Type*} (F : γ → ℕ) (g : β → γ) (l : List β) :
    sumF F (l.map g) = sumF (F ∘ g) l := by simp [sumF, List.map_map]

theorem gcode_perm (c : V) : (gcode T c).Perm ((T.ch c).toList.map fun g => #(T.ch g)) := by
  classical
  unfold gcode; exact List.perm_insertionSort _ _

theorem codeOf_perm (u : V) : (codeOf T u).Perm ((sC T u).toList.map (gcode T)) := by
  classical
  unfold codeOf; exact List.perm_insertionSort _ _

/-- Sums over the code are sums over the short children. -/
theorem sumF_codeOf (F : List ℕ → ℕ) (u : V) : sumF F (codeOf T u) = ∑ c ∈ sC T u, F (gcode T c) := by
  rw [sumF_perm F (codeOf_perm T u), sumF_map, sumF_finset]; rfl

theorem sumF_gcode (F : ℕ → ℕ) (c : V) : sumF F (gcode T c) = ∑ g ∈ T.ch c, F #(T.ch g) := by
  rw [sumF_perm F (gcode_perm T c), sumF_map, sumF_finset]; rfl

theorem mem_gcode {c : V} {a : ℕ} : a ∈ gcode T c ↔ ∃ g ∈ T.ch c, #(T.ch g) = a := by
  rw [(gcode_perm T c).mem_iff]; simp

theorem htGe2_iff {c : V} : T.HtGe 2 c ↔ ∃ g ∈ T.ch c, T.ch g ≠ ∅ := by
  rw [htGe_succ]; simp only [htGe_one]

theorem isHc_gcode (c : V) : isHc (gcode T c) = true ↔ T.HtGe 1 c ∧ ¬ T.HtGe 2 c := by
  rw [htGe2_iff, htGe_one]
  have he : (gcode T c).isEmpty = true ↔ T.ch c = ∅ := by
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff, (gcode_perm T c).length_eq]
    simp
  simp only [isHc, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => by rw [← he] at e; simp [e] at h1, ?_⟩
    rintro ⟨g, hg, hne⟩
    have := h2 _ ((mem_gcode T).2 ⟨g, hg, rfl⟩)
    exact hne (card_eq_zero.1 this)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun a ha => ?_⟩
    · cases h : (gcode T c).isEmpty
      · rfl
      · exact absurd (he.1 h) h1
    · obtain ⟨g, hg, rfl⟩ := (mem_gcode T).1 ha
      by_contra hne
      exact h2 ⟨g, hg, fun e => hne (by rw [e]; rfl)⟩

theorem isSc_gcode (c : V) : isSc (gcode T c) = true ↔ T.HtGe 2 c := by
  rw [htGe2_iff]
  simp only [isSc, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, hpos⟩
    obtain ⟨g, hg, rfl⟩ := (mem_gcode T).1 ha
    exact ⟨g, hg, fun e => by rw [e] at hpos; simp at hpos⟩
  · rintro ⟨g, hg, hne⟩
    exact ⟨_, (mem_gcode T).2 ⟨g, hg, rfl⟩, card_pos.2 (nonempty_iff_ne_empty.2 hne)⟩

theorem isMc_gcode (c : V) :
    isMc (gcode T c) = true ↔ T.HtGe 2 c ∧ ∃ g ∈ T.ch c, T.ch g = ∅ := by
  simp only [isMc, Bool.and_eq_true, isSc_gcode, List.contains_iff_mem, mem_gcode,
    card_eq_zero]

theorem empty_gcode (c : V) : (gcode T c).isEmpty = true ↔ T.ch c = ∅ := by
  rw [List.isEmpty_iff, ← List.length_eq_zero_iff, (gcode_perm T c).length_eq]
  simp

theorem sum_ind {S : Finset V} {b : V → Bool} {p : V → Prop} [DecidablePred p]
    (h : ∀ c ∈ S, b c = true ↔ p c) : ∑ c ∈ S, ind (b c) = #(S.filter p) := by
  rw [card_filter]
  refine sum_congr rfl fun c hc => ?_
  have := h c hc
  unfold ind
  by_cases hp : p c
  · rw [if_pos (this.2 hp), if_pos hp]
  · rw [if_neg (fun e => hp (this.1 e)), if_neg hp]

theorem gS_eq (u : V) : gS T u = (sC T u).biUnion T.ch := by
  ext w; rw [mem_gS, mem_biUnion]; simp only [sC, mem_filter, and_assoc]

theorem card_gS_filter (u : V) (q : V → Prop) [DecidablePred q] :
    #((gS T u).filter q) = ∑ c ∈ sC T u, #((T.ch c).filter q) := by
  rw [gS_eq, filter_biUnion, card_biUnion]
  intro a _ b _ hab
  exact (ch_disj T hab).mono (filter_subset _ _) (filter_subset _ _)

theorem sC_sub (u : V) : sC T u ⊆ T.ch u := by
  classical exact fun _ hc => (mem_filter.1 hc).1

theorem filter_sC (u : V) (p : V → Prop) [DecidablePred p] (hp : ∀ c, p c → ¬ T.HtGe 3 c) :
    (sC T u).filter p = (T.ch u).filter p := by
  classical
  ext c; simp only [sC, mem_filter]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hp c h2⟩, h2⟩

/-- **Statistics**: the code of the short tree has the tuple of `u`. -/
theorem cstat_codeOf (u : V) : cstat (codeOf T u) = tupOf T u := by
  classical
  have m23 : ∀ c, T.HtGe 3 c → T.HtGe 2 c := fun c => htGe_mono T
  have m12 : ∀ c, T.HtGe 2 c → T.HtGe 1 c := fun c => htGe_mono T
  have hh : sumF (fun x => ind (isHc x)) (codeOf T u) = #(hch T u) := by
    rw [sumF_codeOf, sum_ind (p := fun c => T.HtGe 1 c ∧ ¬ T.HtGe 2 c) fun c _ => isHc_gcode T c,
      filter_sC T u _ fun c h h3 => h.2 (m23 c h3)]
    unfold hch; congr 1
  have hs : sumF (fun x => ind (isSc x)) (codeOf T u) = s2 T u := by
    rw [sumF_codeOf, sum_ind (p := T.HtGe 2) fun c _ => isSc_gcode T c]
    unfold s2
    have : (sC T u).filter (T.HtGe 2) = (T.ch u).filter fun c => T.HtGe 2 c ∧ ¬ T.HtGe 3 c := by
      ext c; simp only [sC, mem_filter]; tauto
    rw [this]
  have hP : sumF (sumF fun a => ind (0 < a)) (codeOf T u) = #(cents T u) := by
    rw [sumF_codeOf]
    unfold cents
    rw [card_gS_filter]
    refine sum_congr rfl fun c _ => ?_
    rw [sumF_gcode, sum_ind (p := fun g => T.ch g ≠ ∅) fun g _ => by
      simp [card_pos, nonempty_iff_ne_empty]]
  have hsm : sumF (sumF id) (codeOf T u) = #((cents T u).biUnion T.ch) := by
    rw [sumF_codeOf, ← L3_eq, card_biUnion_ch, gS_eq, sum_biUnion]
    · refine sum_congr rfl fun c _ => ?_
      rw [sumF_gcode]; rfl
    · intro a _ b _ hab; exact ch_disj T hab
  have hl : sumF (fun x => ind (isMc x)) (codeOf T u) = #(mixd T u) := by
    rw [sumF_codeOf, sum_ind (p := fun c => T.HtGe 2 c ∧ ∃ g ∈ T.ch c, T.ch g = ∅)
      fun c _ => isMc_gcode T c]
    unfold mixd sch
    congr 1
    ext c; simp only [sC, mem_filter]; tauto
  have hz : sumF (sumF fun a => ind (a = 0)) (codeOf T u) = #(bareG T u) := by
    rw [sumF_codeOf]
    unfold bareG
    rw [card_gS_filter]
    refine sum_congr rfl fun c _ => ?_
    rw [sumF_gcode, sum_ind (p := fun g => T.ch g = ∅) fun g _ => by simp]
  have ht : sumF (fun x => ind x.isEmpty) (codeOf T u) = tLv T u := by
    rw [sumF_codeOf, sum_ind (p := fun c => T.ch c = ∅) fun c _ => empty_gcode T c,
      filter_sC T u _ fun c h h3 => (htGe_one T).1 (m12 c (m23 c h3)) h]
    unfold tLv; congr 1
  unfold cstat tupOf
  simp only [hh, hs, hP, hsm, hl, hz, ht]

end Stats

end SevenFifths
