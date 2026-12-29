import SFPlArmT

/-!
# Relative skeletons: the compressed arm test for every number of arms at once

A family `Rel` is a skeleton at `r₁` arms; `Rel.at d k` is its member at `r₁ + d` arms, with the
arm pattern switched at index `k`. One kernel check at `r₁` gives `Sk.F` for every member.
-/

namespace SevenFifths

open Finset

namespace Sk

variable (s : Sk)

theorem cnt_eq_card (G0 : List ℕ) (x : ℕ) :
    s.cnt G0 x = ((Finset.Ico s.NN s.b).filter fun y => y + x ∉ s.U G0).card := by
  unfold cnt
  rw [← List.toFinset_card_of_nodup ((List.nodup_range' ..).filter _), List.toFinset_filter]
  congr 1
  ext y; simp [List.mem_range'_1, Finset.mem_Ico]
  omega

/-- The lower bound `phi` on a leaf count. -/
theorem cnt_lb {G0 : List ℕ} {x lI m : ℕ} {G : List ℕ} (hG : G.Nodup) (hGl : ∀ u ∈ G, u < lI)
    (h1 : s.NN + x ≤ lI) (h2 : lI ≤ s.b + x)
    (hU : ∀ u ∈ s.U G0, s.NN + x ≤ u → u < s.b + x → u ∈ G ∨ (lI ≤ u ∧ u < lI + m)) :
    (lI - (s.NN + x) - (G.filter fun u => decide (s.NN + x ≤ u)).length) + (s.b + x - (lI + m)) ≤
      s.cnt G0 x := by
  rw [cnt_eq_card]
  set A1 := (Finset.Ico (s.NN + x) lI).filter fun v => v ∉ G
  set A2 := Finset.Ico (lI + m) (s.b + x)
  set Gf := G.toFinset.filter fun u => s.NN + x ≤ u
  have hGf : Gf.card = (G.filter fun u => decide (s.NN + x ≤ u)).length := by
    rw [← List.toFinset_card_of_nodup (hG.filter _), List.toFinset_filter]; simp [Gf]
  have hsub : Finset.Ico (s.NN + x) lI ⊆ A1 ∪ Gf := by
    intro v hv
    by_cases h : v ∈ G
    · exact mem_union_right _ (by simp [Gf, h]; exact (mem_Ico.1 hv).1)
    · exact mem_union_left _ (by simp [A1, h]; exact mem_Ico.1 hv)
  have hc1 : lI - (s.NN + x) ≤ A1.card + Gf.card := by
    have := card_le_card hsub
    rw [Nat.card_Ico] at this
    exact this.trans (card_union_le _ _)
  have hdis : Disjoint A1 A2 := by
    rw [disjoint_left]; intro v h1 h2
    simp only [A1, A2, mem_filter, mem_Ico] at h1 h2; omega
  have hmap : (A1 ∪ A2).image (fun v => v - x) ⊆
      (Finset.Ico s.NN s.b).filter fun y => y + x ∉ s.U G0 := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hy
    have hvr : s.NN + x ≤ v ∧ v < s.b + x ∧ v ∉ G ∧ (v < lI ∨ lI + m ≤ v) := by
      rcases mem_union.1 hv with h | h
      · simp only [A1, mem_filter, mem_Ico] at h; exact ⟨h.1.1, by omega, h.2, Or.inl h.1.2⟩
      · simp only [A2, mem_Ico] at h
        exact ⟨by omega, h.2, fun hm => absurd (hGl v hm) (by omega), Or.inr h.1⟩
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨by omega, by omega⟩, fun hu => ?_⟩
    rw [Nat.sub_add_cancel (by omega)] at hu
    rcases hU v hu hvr.1 hvr.2.1 with h | h
    · exact hvr.2.2.1 h
    · omega
  have hinj : Set.InjOn (fun v => v - x) ↑(A1 ∪ A2) := by
    intro v hv w hw e
    have : s.NN + x ≤ v := by
      rcases mem_union.1 hv with h | h
      · simp only [A1, mem_filter, mem_Ico] at h; omega
      · simp only [A2, mem_Ico] at h; omega
    have : s.NN + x ≤ w := by
      rcases mem_union.1 hw with h | h
      · simp only [A1, mem_filter, mem_Ico] at h; omega
      · simp only [A2, mem_Ico] at h; omega
    simp only at e; omega
  have := card_le_card hmap
  rw [card_image_of_injOn hinj, card_union_of_disjoint hdis, Nat.card_Ico] at this
  omega

end Sk

theorem foldr_min_le2 : ∀ {l l' : List ℤ} {c c' : ℤ}, c ≤ c' → l.length = l'.length →
    (∀ j < l.length, l.getD j 0 ≤ l'.getD j 0) → l.foldr min c ≤ l'.foldr min c'
  | [], [], _, _, hc, _, _ => hc
  | a :: l, a' :: l', _, _, hc, hl, h => by
    simp only [List.foldr_cons]
    refine min_le_min (by simpa using h 0 (by simp)) (foldr_min_le2 hc (by simpa using hl) fun j hj => ?_)
    simpa using h (j + 1) (by simp; omega)
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl

theorem foldr_min_mono {l l' : List ℤ} (hl : l.length = l'.length)
    (h : ∀ j < l.length, l.getD j 0 ≤ l'.getD j 0) :
    l.foldr min (l.headD 0) ≤ l'.foldr min (l'.headD 0) := by
  refine foldr_min_le2 ?_ hl h
  cases l with
  | nil => cases l' with
    | nil => exact le_refl _
    | cons => simp at hl
  | cons a l => cases l' with
    | nil => simp at hl
    | cons a' l' => simpa using h 0 (by simp)

/-- Raising the deviations keeps a vector with `e` copies of the least one `ListOK`. -/
theorem listOK_vec {l l' : List ℤ} (e : ℕ) (hl : l.length = l'.length)
    (h : ∀ j < l.length, l.getD j 0 ≤ l'.getD j 0)
    (hok : Scr.ListOK (l ++ List.replicate e (l.foldr min (l.headD 0)))) :
    Scr.ListOK (l' ++ List.replicate e (l'.foldr min (l'.headD 0))) := by
  refine Scr.listOK_mono hok (by simp [hl]) fun j hj => ?_
  have hm := foldr_min_mono hl h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate] at hj ⊢
  by_cases hj' : j < l.length
  · have := h j hj'
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
      List.getElem?_eq_getElem (hl ▸ hj'), Option.getD_some] at this
    simp [hj', hl ▸ hj', this]
  · simp only [List.length_append, List.length_replicate] at hj
    simp [hj', show ¬ j < l'.length by omega, show j - l.length < e by omega,
      show j - l'.length < e by omega]
    simpa [List.headD_eq_head?_getD] using hm

/-- A relative skeleton: a skeleton at `r1` arms without its arms. The arm block is
`[lo, lo + r1 + hb)`; `pz = 1` marks the family with every `eps` on. -/
structure Rel where
  NN : ℕ
  a : ℕ
  b : ℕ
  lo : ℕ
  r1 : ℕ
  hb : ℕ
  pz : ℕ
  dl : List ℕ
  yp : List ℕ
  rw : List (ℕ × ℕ × Bool)
  deriving Repr

namespace Rel

variable (R : Rel)

/-- The base skeleton (no arms). -/
def s0 : Sk := ⟨R.NN, R.a, R.b, R.dl, R.yp, R.rw, []⟩

/-- Root positions at `r1 + d` arms. -/
def mv (d p : ℕ) : ℕ := if p < R.lo then p else p + d

/-- Shift of a grandchild position. -/
def sx (d : ℕ) (q : ℕ × ℕ × Bool) : ℕ := if R.yp.getD q.2.1 0 < R.lo then d else 0

/-- The member at `r1 + d` arms with the arm pattern switched at `k`. -/
def mem (d k : ℕ) : Sk where
  NN := R.NN + d
  a := R.a + d
  b := R.b + 2 * d
  dl := R.dl.map (R.mv d)
  yp := R.yp.map (R.mv d)
  rw := R.rw.map fun q => (q.1 + R.sx d q, q.2.1, q.2.2)
  ar := (List.range (R.r1 + d)).map fun i =>
    (R.lo + (R.r1 + d) - 1 + R.hb - i - (if k ≤ i then R.hb else 0), if k ≤ i then 1 else 0)

/-- The lower end of the depth-1 arm sums at `r1` arms. -/
def lI : ℕ := R.a + R.lo + R.r1 - 1 + R.hb + R.pz

/-- The bound `phi` of a leaf count at `r1` arms (`Gh`: guards of slope one at or above `NN`). -/
def phi (Gh : List ℕ) (x : ℕ) : ℕ :=
  (R.lI - (R.NN + x) - ((R.s0.gl ++ Gh).filter fun u => decide (R.NN + x ≤ u)).length) +
    (R.b + x - (R.lI + R.r1))

def pds (Gh : List ℕ) (sl e : ℕ) : List ℤ :=
  R.s0.crows.map fun k => (R.phi Gh (R.s0.xA k) : ℤ) - (R.s0.C + e) - sl

def pvec (Gh : List ℕ) (sl e : ℕ) : List ℤ :=
  R.pds Gh sl e ++ List.replicate e ((R.pds Gh sl e).foldr min ((R.pds Gh sl e).headD 0))

/-- The facts at `r1` arms. -/
structure Hy (W Ht sl e : ℕ) (Gh : List ℕ) : Prop where
  hb1 : R.hb ≤ 1
  pz1 : R.pz ≤ 1
  hbpz : R.hb = 1 → R.pz = 0
  r1p : 1 ≤ R.r1
  d1 : ∀ j < R.s0.t, R.s0.dA j < R.NN ∧ (R.s0.dA j < R.lo ∨ R.lo + R.r1 + R.hb ≤ R.s0.dA j) ∧
    ∀ i < R.s0.L, R.s0.dA j < R.s0.yA i
  y1 : ∀ i < R.s0.L, R.s0.yA i < R.NN ∧ (R.s0.yA i < R.lo ∨ R.lo + R.r1 + R.hb ≤ R.s0.yA i)
  top : R.lo + R.r1 + R.hb ≤ R.NN
  lIN : R.NN ≤ R.a + R.lo + R.r1 - 1 + R.hb
  lIab : R.lI + R.r1 + 1 ≤ R.a + R.b
  di : Arm.Inj R.s0.t R.s0.dA
  yi : Arm.Inj R.s0.L R.s0.yA
  x1 : ∀ k < R.s0.N, 1 ≤ R.s0.xA k ∧ R.s0.xA k < R.a ∧ R.s0.pA k < R.s0.L ∧
    R.NN ≤ R.s0.gA k ∧ R.s0.gA k < R.lI
  xi : Arm.Inj R.s0.N R.s0.xA
  gi : Arm.Inj R.s0.N R.s0.gA
  s3 : ∀ k < R.s0.N, ∀ k' < R.s0.N, R.s0.yA (R.s0.pA k) < R.lo → R.lo ≤ R.s0.yA (R.s0.pA k') →
    R.s0.xA k' < R.s0.xA k
  s2 : ∀ k < R.s0.N, R.s0.cA k = true → R.NN + R.s0.xA k ≤ R.lI ∧ R.lI ≤ R.b + R.s0.xA k
  gh : (R.s0.gl ++ Gh).Nodup
  gh1 : ∀ u ∈ Gh, R.NN ≤ u ∧ u < R.lI
  nb : R.NN ≤ R.b
  a1 : 1 ≤ R.a
  aW : R.a + 2 * R.r1 ≤ W
  bH : R.b + R.r1 ≤ Ht
  ok : Scr.ListOK (R.pvec Gh sl e)

theorem getD_map_lt {α β : Type*} {l : List α} {f : α → β} {j : ℕ} (d : α) (d' : β)
    (hj : j < l.length) : (l.map f).getD j d' = f (l.getD j d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

variable {R} {d k : ℕ}

theorem mem_t : (R.mem d k).t = R.s0.t := by simp [mem, Sk.t, s0]
theorem mem_L : (R.mem d k).L = R.s0.L := by simp [mem, Sk.L, s0]
theorem mem_N : (R.mem d k).N = R.s0.N := by simp [mem, Sk.N, Sk.rows, s0]
theorem mem_r : (R.mem d k).r = R.r1 + d := by simp [mem, Sk.r]

theorem mem_dA {j : ℕ} (hj : j < R.s0.t) : (R.mem d k).dA j = R.mv d (R.s0.dA j) :=
  getD_map_lt 0 0 hj

theorem mem_yA {i : ℕ} (hi : i < R.s0.L) : (R.mem d k).yA i = R.mv d (R.s0.yA i) :=
  getD_map_lt 0 0 hi

theorem mem_row {j : ℕ} (hj : j < R.s0.N) :
    (R.mem d k).rows.getD j (0, 0, false) =
      (R.s0.xA j + (if R.s0.yA (R.s0.pA j) < R.lo then d else 0), R.s0.pA j, R.s0.cA j) :=
  getD_map_lt (0, 0, false) _ hj

theorem mem_xA {j : ℕ} (hj : j < R.s0.N) :
    (R.mem d k).xA j = R.s0.xA j + (if R.s0.yA (R.s0.pA j) < R.lo then d else 0) := by
  simp only [Sk.xA, mem_row hj]

theorem mem_pA {j : ℕ} (hj : j < R.s0.N) : (R.mem d k).pA j = R.s0.pA j := by
  simp only [Sk.pA, mem_row hj]

theorem mem_cA {j : ℕ} (hj : j < R.s0.N) : (R.mem d k).cA j = R.s0.cA j := by
  simp only [Sk.cA, mem_row hj]

theorem mem_crows : (R.mem d k).crows = R.s0.crows := by
  unfold Sk.crows; rw [mem_N]
  exact List.filter_congr fun j hj => mem_cA (List.mem_range.1 hj)

theorem mem_C : (R.mem d k).C = R.s0.C := by unfold Sk.C; rw [mem_crows]

theorem mem_ar {i : ℕ} (hi : i < R.r1 + d) :
    (R.mem d k).ar.getD i (0, 0) =
      (R.lo + (R.r1 + d) - 1 + R.hb - i - (if k ≤ i then R.hb else 0), if k ≤ i then 1 else 0) := by
  simp [mem, List.getD_eq_getElem?_getD, hi]

theorem mem_wA {i : ℕ} (hi : i < R.r1 + d) :
    (R.mem d k).wA i = R.lo + (R.r1 + d) - 1 + R.hb - i - (if k ≤ i then R.hb else 0) := by
  simp only [Sk.wA, mem_ar hi]

theorem mem_eA {i : ℕ} (hi : i < R.r1 + d) : (R.mem d k).eA i = if k ≤ i then 1 else 0 := by
  simp only [Sk.eA, mem_ar hi]

theorem mv_lt {p q : ℕ} (h : p < q) : R.mv d p < R.mv d q := by
  unfold mv; split_ifs <;> omega

theorem mv_inj {p q : ℕ} (h : R.mv d p = R.mv d q) : p = q := by
  unfold mv at h; split_ifs at h <;> omega

theorem mem_gA {j : ℕ} (hj : j < R.s0.N) (hp : R.s0.pA j < R.s0.L) :
    (R.mem d k).gA j = R.s0.gA j + d := by
  unfold Sk.gA
  rw [mem_xA hj, mem_pA hj, mem_yA hp]
  unfold mv; split_ifs <;> omega

/-- `1` when the switched pattern needs one more place for its arm sums. -/
def pen (R : Rel) (d k : ℕ) : ℕ := if R.hb = 0 ∧ R.pz = 0 ∧ k < R.r1 + d then 1 else 0

theorem mem_s1 {W Ht sl e : ℕ} {Gh : List ℕ} (h : R.Hy W Ht sl e Gh) (hpz : R.pz = 1 → k = 0)
    {i : ℕ} (hi : i < R.r1 + d) :
    R.lI + 2 * d ≤ (R.mem d k).s1 i ∧ (R.mem d k).s1 i < R.lI + 2 * d + (R.r1 + d) + R.pen d k ∧
    (R.mem d k).s1 i + 1 ≤ R.lI + 2 * d + i + 1 + (if k ≤ i then 1 else 0) - R.pz ∧
    R.lI + 2 * d + i - R.pz ≤ (R.mem d k).s1 i := by
  have := h.hb1; have := h.pz1; have := h.hbpz; have := h.r1p
  unfold Sk.s1 lI pen
  rw [mem_wA hi, mem_eA hi]
  simp only [mem]
  by_cases hp : R.pz = 1
  · have hk := hpz hp; subst hk
    have : R.hb = 0 := by omega
    simp only [Nat.zero_le, if_true]; omega
  · split_ifs <;> omega

theorem mem_s1_lt {W Ht sl e : ℕ} {Gh : List ℕ} (h : R.Hy W Ht sl e Gh) (hpz : R.pz = 1 → k = 0)
    {i j : ℕ} (hi : i < j) (hj : j < R.r1 + d) : (R.mem d k).s1 i < (R.mem d k).s1 j := by
  have := h.hb1; have := h.pz1; have := h.r1p
  unfold Sk.s1
  rw [mem_wA (by omega), mem_eA (by omega), mem_wA hj, mem_eA hj]
  simp only [mem]
  split_ifs <;> omega

/-- **Every member passes.** The guard hypotheses are checked per guard class. -/
theorem F_mem {W Ht sl e : ℕ} {Gh : List ℕ} (h : R.Hy W Ht sl e Gh) {sl' : ℕ} {G : List ℕ}
    (hpz : R.pz = 1 → k = 0) (hsl : sl' + R.pen d k ≤ sl)
    (gd : ∀ j < R.s0.t, R.mv d (R.s0.dA j) ∉ G)
    (gy : ∀ i < R.s0.L, R.mv d (R.s0.yA i) ∉ G)
    (gw : ∀ i < R.r1 + d, (R.mem d k).wA i ∉ G)
    (gs : ∀ i < R.r1 + d, (R.mem d k).s1 i ∉ G)
    (gab : ∀ z ∈ G, z < R.a + R.b + 3 * d)
    (gg : ∀ j < R.s0.N, R.s0.gA j + d ∉ G)
    (gU : ∀ z ∈ G, z < R.NN + d ∨ z ∈ Gh.map (· + d) ∨
      (R.lI + 2 * d ≤ z ∧ z < R.lI + 2 * d + (R.r1 + d) + R.pen d k)) :
    (R.mem d k).F G (W + 3 * d) (Ht + 3 * d) sl' e := by
  have hb1 := h.hb1; have pz1 := h.pz1; have hbpz := h.hbpz; have r1p := h.r1p
  have top := h.top; have lIN := h.lIN; have lIab := h.lIab
  have hlI : R.lI = R.a + R.lo + R.r1 - 1 + R.hb + R.pz := rfl
  have eN : (R.mem d k).NN = R.NN + d := rfl
  have ea : (R.mem d k).a = R.a + d := rfl
  have eb : (R.mem d k).b = R.b + 2 * d := rfl
  have hwA : ∀ i < R.r1 + d, R.lo ≤ (R.mem d k).wA i ∧ (R.mem d k).wA i < R.lo + R.r1 + d + R.hb := by
    intro i hi; rw [mem_wA hi]; split_ifs <;> omega
  have hdA : ∀ j < R.s0.t, R.mv d (R.s0.dA j) < R.lo ∨ R.lo + R.r1 + d + R.hb ≤ R.mv d (R.s0.dA j) := by
    intro j hj; have := (h.d1 j hj).2.1; unfold mv; split_ifs <;> omega
  have hyA : ∀ i < R.s0.L, R.mv d (R.s0.yA i) < R.lo ∨ R.lo + R.r1 + d + R.hb ≤ R.mv d (R.s0.yA i) := by
    intro i hi; have := (h.y1 i hi).2; unfold mv; split_ifs <;> omega
  have hmvN : ∀ p, p < R.NN → R.mv d p < R.NN + d := by intro p hp; unfold mv; split_ifs <;> omega
  have habG : ∀ z, R.a + R.b + 3 * d ≤ z → z ∉ G := fun z hz hm => by have := gab z hm; omega
  have hgA : ∀ j < R.s0.N, (R.mem d k).gA j = R.s0.gA j + d := fun j hj =>
    mem_gA hj (h.x1 j hj).2.2.1
  refine ⟨fun j hj => ?_, fun i hi => ?_, fun i hi => ?_, fun {i j} hi hj e => ?_,
    fun {i j} hi hj e => ?_, fun {i j} hi hj e => ?_, fun {i j} hi hj e => ?_, fun j hj => ?_,
    fun {i j} hi hj e => ?_, fun {i j} hi hj e => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_t] at hj
    rw [mem_dA hj]
    obtain ⟨h1, -, h3⟩ := h.d1 j hj
    refine ⟨hmvN _ h1, gd j hj, fun i hi => ?_⟩
    rw [mem_L] at hi; rw [mem_yA hi]; exact mv_lt (h3 i hi)
  · rw [mem_L] at hi; rw [mem_yA hi]
    exact ⟨hmvN _ (h.y1 i hi).1, gy i hi⟩
  · rw [mem_r] at hi
    obtain ⟨s1a, s1b, -, -⟩ := mem_s1 h hpz hi
    have hw := hwA i hi
    have hpe : R.pen d k ≤ 1 := by unfold pen; split_ifs <;> omega
    refine ⟨by omega, gw i hi, by rw [mem_eA hi]; split_ifs <;> omega,
      by omega, by omega, gs i hi,
      habG _ (by omega), habG _ (by omega), fun j hj => ?_,
      fun j hj => ?_⟩
    · rw [mem_t] at hj; rw [mem_dA hj]; have := hdA j hj; omega
    · rw [mem_L] at hj; rw [mem_yA hj]; have := hyA j hj; omega
  · rw [mem_t] at hi hj; rw [mem_dA hi, mem_dA hj] at e; exact h.di hi hj (mv_inj e)
  · rw [mem_L] at hi hj; rw [mem_yA hi, mem_yA hj] at e; exact h.yi hi hj (mv_inj e)
  · rw [mem_r] at hi hj; rw [mem_wA hi, mem_wA hj] at e
    split_ifs at e <;> omega
  · rw [mem_r] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact absurd e (mem_s1_lt h hpz h' hj).ne
    · exact absurd e (mem_s1_lt h hpz h' hi).ne'
  · rw [mem_N] at hj
    obtain ⟨x1, x2, x3, x4, x5⟩ := h.x1 j hj
    rw [mem_xA hj, mem_pA hj, mem_L, hgA j hj]
    refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, x3,
      by omega, gg j hj, fun i hi => ?_⟩
    rw [mem_r] at hi
    have := (mem_s1 h hpz hi).1; omega
  · rw [mem_N] at hi hj; rw [mem_xA hi, mem_xA hj] at e
    have s3 := h.s3 i hi j hj; have s3' := h.s3 j hj i hi
    have := h.xi hi hj
    split_ifs at e with c1 c2 c2 <;> first | exact this (by omega) | omega
  · rw [mem_N] at hi hj; rw [hgA i hi, hgA j hj] at e; exact h.gi hi hj (by omega)
  · have := h.nb; omega
  · have := h.a1; omega
  · simp only [mem, Sk.r, List.length_map, List.length_range]; have := h.aW; omega
  · simp only [mem, Sk.r, List.length_map, List.length_range]; have := h.bH; omega
  · have hcr : ∀ j ∈ R.s0.crows, j < R.s0.N ∧ R.s0.cA j = true := fun j hj =>
      ⟨List.mem_range.1 (List.mem_filter.1 hj).1, (List.mem_filter.1 hj).2⟩
    have hpe : R.pen d k ≤ 1 := by unfold pen; split_ifs <;> omega
    have hcnt : ∀ j < R.s0.N, R.s0.cA j = true →
        (R.phi Gh (R.s0.xA j) : ℤ) - R.pen d k ≤ (R.mem d k).cnt G ((R.mem d k).xA j) := by
      intro j hj hc
      obtain ⟨c1, c2⟩ := h.s2 j hj hc
      set x := R.s0.xA j
      set δ := if R.s0.yA (R.s0.pA j) < R.lo then d else 0 with hδ
      have hxm : (R.mem d k).xA j = x + δ := mem_xA hj
      have hδd : δ = d ∨ δ = 0 := by rw [hδ]; split_ifs <;> simp
      set Gd := (R.s0.gl ++ Gh).map (· + d)
      have hG0 : ∀ v ∈ R.s0.gl ++ Gh, v < R.lI := by
        intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · rw [Sk.gl_eq] at hv
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
          exact (h.x1 i (List.mem_range.1 hi)).2.2.2.2
        · exact (h.gh1 v hv).2
      have hGl : ∀ u ∈ Gd, u < R.lI + 2 * d := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
        have := hG0 v hv; omega
      have hlb := (R.mem d k).cnt_lb (G0 := G) (x := x + δ) (lI := R.lI + 2 * d)
        (m := R.r1 + d + R.pen d k) (G := Gd) (h.gh.map (fun a b e => by simpa using e)) hGl
        (by rw [eN]; rcases hδd with h' | h' <;> rw [h'] <;> omega)
        (by rw [eb]; rcases hδd with h' | h' <;> rw [h'] <;> omega) (by
          intro u hu h1 h2
          simp only [Sk.U, List.mem_append] at hu
          rcases hu with (hu | hu) | hu
          · left
            rw [Sk.gl_eq, mem_N] at hu
            obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
            have hi' := List.mem_range.1 hi
            rw [hgA i hi']
            exact List.mem_map.2 ⟨R.s0.gA i, List.mem_append_left _
              (by rw [Sk.gl_eq]; exact List.mem_map.2 ⟨i, hi, rfl⟩), rfl⟩
          · right
            rw [Sk.s1l_eq, mem_r] at hu
            obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
            have := mem_s1 h hpz (List.mem_range.1 hi); omega
          · rcases gU u hu with g1 | g1 | g1
            · rw [eN] at h1; omega
            · left; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 g1
              exact List.mem_map.2 ⟨v, List.mem_append_right _ hv, rfl⟩
            · right; omega)
      have hfl : (Gd.filter fun u => decide ((R.mem d k).NN + (x + δ) ≤ u)).length ≤
          ((R.s0.gl ++ Gh).filter fun u => decide (R.NN + x ≤ u)).length := by
        simp only [Gd, List.filter_map, List.length_map, ← List.countP_eq_length_filter]
        exact List.countP_mono_left fun u _ hu => by
          simp only [Function.comp, decide_eq_true_eq, eN] at hu ⊢; omega
      have hcntd : ((R.s0.gl ++ Gh).filter fun u => decide (R.NN + x ≤ u)).length ≤ R.lI - (R.NN + x) := by
        rw [← List.toFinset_card_of_nodup (h.gh.filter _)]
        have : ((R.s0.gl ++ Gh).filter fun u => decide (R.NN + x ≤ u)).toFinset ⊆
            Finset.Ico (R.NN + x) R.lI := by
          intro u hu
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
          exact Finset.mem_Ico.2 ⟨hu.2, hG0 u hu.1⟩
        exact (Finset.card_le_card this).trans (by simp)
      rw [hxm]
      unfold phi
      rw [eN, eb] at hlb; rw [eN] at hfl
      rcases hδd with h' | h' <;> rw [h'] at hlb hfl ⊢ <;> push_cast <;> omega
    have hl : (R.pds Gh sl e).length = ((R.mem d k).ds G ((R.mem d k).C + e) sl').length := by
      simp [pds, Sk.ds, mem_crows]
    refine listOK_vec e hl (fun j hj => ?_) h.ok
    have hj' : j < R.s0.crows.length := by simpa [pds] using hj
    have hm := Arm.getD_mem' (d := 0) hj'
    obtain ⟨hN, hc⟩ := hcr _ hm
    unfold pds Sk.ds
    rw [mem_crows, getD_map_lt 0 0 hj', getD_map_lt 0 0 hj', mem_C]
    have := hcnt _ hN hc
    omega

/-- **The kernel check** of a relative skeleton at `r1` arms. -/
def chk (R : Rel) (W Ht sl e : ℕ) (Gh : List ℕ) : Bool :=
  [decide (R.hb ≤ 1), decide (R.pz ≤ 1), decide (R.hb = 1 → R.pz = 0), decide (1 ≤ R.r1),
    R.dl.all (fun p => decide (p < R.NN) && decide (p < R.lo ∨ R.lo + R.r1 + R.hb ≤ p) &&
      R.yp.all fun y => decide (p < y)),
    R.yp.all (fun y => decide (y < R.NN) && decide (y < R.lo ∨ R.lo + R.r1 + R.hb ≤ y)),
    decide (R.lo + R.r1 + R.hb ≤ R.NN), decide (R.NN ≤ R.a + R.lo + R.r1 - 1 + R.hb),
    decide (R.lI + R.r1 + 1 ≤ R.a + R.b), Arm.nd R.dl, Arm.nd R.yp,
    R.rw.all (fun q => decide (1 ≤ q.1) && decide (q.1 < R.a) && decide (q.2.1 < R.yp.length) &&
      decide (R.NN ≤ q.1 + R.yp.getD q.2.1 0) && decide (q.1 + R.yp.getD q.2.1 0 < R.lI)),
    Arm.nd R.s0.xl, Arm.nd R.s0.gl,
    R.rw.all (fun q => R.rw.all fun q' =>
      !(decide (R.yp.getD q.2.1 0 < R.lo) && decide (R.lo ≤ R.yp.getD q'.2.1 0)) ||
        decide (q'.1 < q.1)),
    R.rw.all (fun q => !q.2.2 || (decide (R.NN + q.1 ≤ R.lI) && decide (R.lI ≤ R.b + q.1))),
    Arm.nd (R.s0.gl ++ Gh), Gh.all (fun u => decide (R.NN ≤ u) && decide (u < R.lI)),
    decide (R.NN ≤ R.b), decide (1 ≤ R.a), decide (R.a + 2 * R.r1 ≤ W), decide (R.b + R.r1 ≤ Ht),
    Scr.okL ((R.pvec Gh sl e).insertionSort (· ≤ ·))].all id

theorem hy_of_chk {W Ht sl e : ℕ} {Gh : List ℕ} (hc : R.chk W Ht sl e Gh = true) :
    R.Hy W Ht sl e Gh := by
  simp only [chk, List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23⟩ := hc
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Arm.nd_iff, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_false_iff_not, not_le] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22
  have hrow : ∀ j < R.s0.N, R.rw.getD j (0, 0, false) ∈ R.rw := fun j hj => Arm.getD_mem' hj
  have hdl : R.s0.dl = R.dl := rfl
  refine ⟨c1, c2, c3, c4, fun j hj => ?_, fun i hi => c6 _ (Arm.getD_mem' hi), c7, c8, c9,
    Arm.inj_of_nodup (by rw [← Sk.dl_eq]; exact c10), Arm.inj_of_nodup (by rw [← Sk.yp_eq]; exact c11),
    fun j hj => ?_, Arm.inj_of_nodup (by rw [← Sk.xl_eq]; exact c13),
    Arm.inj_of_nodup (by rw [← Sk.gl_eq]; exact c14), fun j hj j' hj' h1 h2 => ?_,
    fun j hj hcj => ?_, c17, fun u hu => c18 u hu, c19, c20, c21, c22,
    Arm.listOK_perm (List.perm_insertionSort _ _) (Scr.okL_sound (List.pairwise_insertionSort _ _) c23)⟩
  · obtain ⟨⟨a1, a2⟩, a3⟩ := c5 _ (Arm.getD_mem' hj)
    exact ⟨a1, a2, fun i hi => a3 _ (Arm.getD_mem' hi)⟩
  · obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := c12 _ (hrow j hj)
    exact ⟨a1, a2, a3, a4, a5⟩
  · rcases c15 _ (hrow j hj) _ (hrow j' hj') with h | h
    · exact absurd (h h1) (by simpa [Sk.yA, Sk.pA, Sk.rows, s0] using h2)
    · exact h
  · rcases c16 _ (hrow j hj) with h | h
    · exact absurd hcj (by show ¬ (R.rw.getD j (0, 0, false)).2.2 = true; rw [h]; simp)
    · exact h

theorem mem_s1_eq0 (hb0 : R.hb = 0) (pz0 : R.pz = 0) (r1p : 1 ≤ R.r1) {i : ℕ} (hi : i < R.r1 + d) :
    (R.mem d k).s1 i = R.lI + 2 * d + i + (if k ≤ i then 1 else 0) := by
  unfold Sk.s1 lI
  rw [mem_wA hi, mem_eA hi]
  simp only [mem, hb0, pz0]
  split_ifs <;> omega

/-- Guard classes of a family. -/
inductive Gc
  | none
  | cst (z : ℕ)
  | up (z : ℕ)
  | hit
  | hole
  deriving Repr, DecidableEq

/-- The guard list of the member `(d, k)`. -/
def gG (R : Rel) : Gc → ℕ → ℕ → List ℕ
  | .none, _, _ => []
  | .cst z, _, _ => [z]
  | .up z, d, _ => [z + d]
  | .hit, d, k => [R.lI + 2 * d + k]
  | .hole, d, k => [R.lo + (R.r1 + d) - k]

/-- The guards of slope one at or above `NN`. -/
def gh (R : Rel) : Gc → List ℕ
  | .up z => if R.NN ≤ z then [z] else []
  | _ => []

/-- Facts of a guard class at `r1` arms. -/
def gok (R : Rel) : Gc → Bool
  | .none => true
  | .cst z => decide (z < R.lo) && Arm.nm z R.dl && Arm.nm z R.yp
  | .up z => (decide (R.NN ≤ z) && decide (z < R.lI)) ||
      (decide (R.lo + R.r1 + R.hb ≤ z) && decide (z < R.NN) && Arm.nm z R.dl && Arm.nm z R.yp)
  | .hit => decide (R.hb = 0) && decide (R.pz = 0)
  | .hole => decide (R.hb = 1)

/-- Which switch indices a class allows. -/
def kok (R : Rel) (c : Gc) (d k : ℕ) : Prop :=
  k ≤ R.r1 + d ∧ (R.pz = 1 → k = 0) ∧ (c = .hit → k < R.r1 + d)

theorem F_cls {W Ht sl e : ℕ} {c : Gc} (hc : R.chk W Ht sl e (R.gh c) = true) (hg : R.gok c = true)
    {sl' : ℕ} (hk : R.kok c d k) (hsl : sl' + R.pen d k ≤ sl) :
    (R.mem d k).F (R.gG c d k) (W + 3 * d) (Ht + 3 * d) sl' e := by
  have h := R.hy_of_chk hc
  obtain ⟨hk1, hpz, hkh⟩ := hk
  have hb1 := h.hb1; have pz1 := h.pz1; have hbpz := h.hbpz; have r1p := h.r1p
  have top := h.top; have lIN := h.lIN; have lIab := h.lIab; have nb := h.nb
  have hlI : R.lI = R.a + R.lo + R.r1 - 1 + R.hb + R.pz := rfl
  have hwA : ∀ i < R.r1 + d, R.lo ≤ (R.mem d k).wA i ∧ (R.mem d k).wA i < R.lo + R.r1 + d + R.hb := by
    intro i hi; rw [mem_wA hi]; split_ifs <;> omega
  have hs1 : ∀ i < R.r1 + d, R.lI + 2 * d ≤ (R.mem d k).s1 i := fun i hi => (mem_s1 h hpz hi).1
  have hdl : ∀ j < R.s0.t, R.s0.dA j ∈ R.dl := fun j hj => Arm.getD_mem' hj
  have hyl : ∀ i < R.s0.L, R.s0.yA i ∈ R.yp := fun i hi => Arm.getD_mem' hi
  have hdN : ∀ j < R.s0.t, R.mv d (R.s0.dA j) < R.NN + d := fun j hj => by
    have := (h.d1 j hj).1; unfold mv; split_ifs <;> omega
  have hyN : ∀ i < R.s0.L, R.mv d (R.s0.yA i) < R.NN + d := fun i hi => by
    have := (h.y1 i hi).1; unfold mv; split_ifs <;> omega
  have hgN : ∀ j < R.s0.N, R.NN ≤ R.s0.gA j ∧ R.s0.gA j < R.lI := fun j hj =>
    ⟨(h.x1 j hj).2.2.2.1, (h.x1 j hj).2.2.2.2⟩
  cases c with
  | none =>
    exact F_mem h hpz hsl (by simp [gG]) (by simp [gG]) (by simp [gG]) (by simp [gG])
      (by simp [gG]) (by simp [gG]) (by simp [gG])
  | cst z =>
    simp only [gok, Bool.and_eq_true, decide_eq_true_eq, Arm.nm_iff] at hg
    obtain ⟨⟨hz, hzd⟩, hzy⟩ := hg
    refine F_mem h hpz hsl (fun j hj => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
      (fun z' hz' => ?_) (fun j hj => ?_) (fun z' hz' => ?_) <;> simp only [gG, List.mem_singleton] at *
    · unfold mv; split_ifs
      · exact fun e => hzd (e ▸ hdl j hj)
      · omega
    · unfold mv; split_ifs
      · exact fun e => hzy (e ▸ hyl i hi)
      · omega
    · have := hwA i hi; omega
    · have := hs1 i hi; omega
    · omega
    · have := hgN j hj; omega
    · omega
  | up z =>
    simp only [gok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Arm.nm_iff] at hg
    rcases hg with ⟨hz1, hz2⟩ | ⟨⟨⟨hz1, hz2⟩, hzd⟩, hzy⟩
    · refine F_mem h hpz hsl (fun j hj => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
        (fun z' hz' => ?_) (fun j hj => ?_) (fun z' hz' => ?_) <;>
        simp only [gG, List.mem_singleton] at *
      · have := hdN j hj; omega
      · have := hyN i hi; omega
      · have := hwA i hi; omega
      · have := hs1 i hi; omega
      · omega
      · intro e
        have hn := h.gh
        simp only [gh, if_pos hz1] at hn
        have hm : R.s0.gA j ∈ R.s0.gl := by rw [Sk.gl_eq]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
        exact (List.nodup_append.1 hn).2.2 _ hm _ (List.mem_singleton.2 rfl) (by omega)
      · right; left; simp [gh, if_pos hz1, hz']
    · refine F_mem h hpz hsl (fun j hj => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
        (fun z' hz' => ?_) (fun j hj => ?_) (fun z' hz' => ?_) <;>
        simp only [gG, List.mem_singleton] at *
      · have := (h.d1 j hj).2.1; unfold mv; split_ifs
        · omega
        · exact fun e => hzd (by rw [show z = R.s0.dA j by omega]; exact hdl j hj)
      · have := (h.y1 i hi).2; unfold mv; split_ifs
        · omega
        · exact fun e => hzy (by rw [show z = R.s0.yA i by omega]; exact hyl i hi)
      · have := hwA i hi; omega
      · have := hs1 i hi; omega
      · omega
      · have := hgN j hj; omega
      · left; omega
  | hit =>
    simp only [gok, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hb0, pz0⟩ := hg
    have hkr := hkh rfl
    have hpen : R.pen d k = 1 := by unfold pen; simp [hb0, pz0, hkr]
    refine F_mem h hpz hsl (fun j hj => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
      (fun z' hz' => ?_) (fun j hj => ?_) (fun z' hz' => ?_) <;> simp only [gG, List.mem_singleton] at *
    · have := hdN j hj; omega
    · have := hyN i hi; omega
    · have := hwA i hi; omega
    · rw [mem_s1_eq0 hb0 pz0 r1p hi]; split_ifs <;> omega
    · omega
    · have := hgN j hj; omega
    · right; right; omega
  | hole =>
    simp only [gok, decide_eq_true_eq] at hg
    refine F_mem h hpz hsl (fun j hj => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
      (fun z' hz' => ?_) (fun j hj => ?_) (fun z' hz' => ?_) <;> simp only [gG, List.mem_singleton] at *
    · have := (h.d1 j hj).2.1; unfold mv; split_ifs <;> omega
    · have := (h.y1 i hi).2; unfold mv; split_ifs <;> omega
    · rw [mem_wA hi]; split_ifs <;> omega
    · have := hs1 i hi; omega
    · omega
    · have := hgN j hj; omega
    · left; omega

end Rel

end SevenFifths
