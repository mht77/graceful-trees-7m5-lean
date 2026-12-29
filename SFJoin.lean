import SFLocal
import Mathlib.Tactic.IntervalCases

/-!
# Joins of members at a vertex of `J`

Proofs of the join interfaces of `SFInd.lean`: a general glue lemma for placements of a prefix
and a member, the direct and reflected joins of `source/arc/proof.tex` Lemma 2 for unit data,
the marker tests of `source/cut/proof.tex` l.242–252 and `source/zero/proof.tex` l.247–255, the
offset insertion of `K` (`source/cut/proof.tex` Lemma `off`, `source/fifth/proof.tex` L17–L18),
the path-first prefix (`source/fifth/proof.tex` L19) and the bare shape `shape_J`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The bare shape (`shape_J`) -/

section Shape

open Classical

variable (T : RTree V)

theorem ch_ne_of_ht3 {x : V} (hx : T.HtGe 3 x) : T.ch x ≠ ∅ := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨c1, hc1, -⟩ := (mem_lvl3 T).1 hy
  exact ne_empty_of_mem hc1

theorem getD_of_lt {α : Type*} (l : List α) {n : ℕ} (h : n < l.length) (d : α) :
    l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem getD_word_le {t i : ℕ} {w : List ℕ} (h : i ≤ t) :
    (List.replicate t 0 ++ 0 :: w.map (· + t + 1)).getD i 0 = 0 := by
  rw [getD_of_lt _ (by simp; omega)]
  rcases Nat.lt_or_ge i t with h' | h'
  · rw [List.getElem_append_left (by simpa using h')]; simp
  · obtain rfl : i = t := by omega
    rw [List.getElem_append_right (by simp)]; simp

theorem getD_word_gt {t j : ℕ} {w : List ℕ} (hj : j < w.length) :
    (List.replicate t 0 ++ 0 :: w.map (· + t + 1)).getD (t + 1 + j) 0 = w.getD j 0 + t + 1 := by
  rw [getD_of_lt _ (by simp; omega), getD_of_lt _ hj, List.getElem_append_right (by simp; omega)]
  have : t + 1 + j - (List.replicate t 0).length = j + 1 := by simp; omega
  simp only [this, List.getElem_cons_succ, List.getElem_map]

theorem shape_J_proof (u : V) (hJ : JType T u) {x : V} (hm : memb T u = {x}) {w : List ℕ}
    (hs : IsShape T x w) :
    IsShape T u (List.replicate (tLv T u) 0 ++ 0 :: w.map (· + tLv T u + 1)) := by
  obtain ⟨f, hf0, hfi, hfd, hfp⟩ := hs
  obtain ⟨Lv, ht, hLv⟩ : ∃ Lv : Finset V, tLv T u = #Lv ∧
      ∀ c, c ∈ Lv ↔ c ∈ T.ch u ∧ T.ch c = ∅ := ⟨_, rfl, fun c => mem_filter⟩
  set t := tLv T u with htdef
  have hxm : x ∈ memb T u := hm ▸ mem_singleton_self x
  have hxc : x ∈ T.ch u := ((mem_memb T).1 hxm).1
  have hx3 : T.HtGe 3 x := ((mem_memb T).1 hxm).2
  have hxL : x ∉ Lv := fun h => ch_ne_of_ht3 T hx3 ((hLv x).1 h).2
  have hch : ∀ c, c ∈ T.ch u ↔ c = x ∨ c ∈ Lv := by
    intro c; constructor
    · intro hc
      by_cases h3 : T.HtGe 3 c
      · left
        have : c ∈ memb T u := (mem_memb T).2 ⟨hc, h3⟩
        rw [hm] at this; exact mem_singleton.1 this
      · right; exact (hLv c).2 ⟨hc, hJ c hc h3⟩
    · rintro (rfl | h)
      · exact hxc
      · exact ((hLv c).1 h).1
  set l := Lv.toList with hl
  have hll : l.length = t := by rw [ht, hl, length_toList]
  have hlnd : l.Nodup := nodup_toList Lv
  have hlm : ∀ c, c ∈ l ↔ c ∈ Lv := fun c => mem_toList
  let g : ℕ → V := fun n =>
    if n = 0 then u else if n ≤ t then l.getD (n - 1) u else f (n - (t + 1))
  have hg0 : g 0 = u := by simp [g]
  have hgl : ∀ n, 1 ≤ n → n ≤ t → ∃ h : n - 1 < l.length, g n = l[n - 1] := by
    intro n h1 h2
    refine ⟨by omega, ?_⟩
    simp only [g, if_neg (show n ≠ 0 by omega), if_pos h2]
    exact getD_of_lt _ _ _
  have hgf : ∀ n, t < n → g n = f (n - (t + 1)) := by
    intro n hn
    simp only [g, if_neg (show n ≠ 0 by omega), if_neg (show ¬ n ≤ t by omega)]
  have hfmem : ∀ j, j < w.length + 1 → f j ∈ T.desc x := by
    intro j hj; rw [hfd]; exact mem_image_of_mem f (mem_range.2 hj)
  have hux : ∀ v ∈ T.desc x, v ≠ u := fun v hv h => RTree.not_mem_desc_ch hxc (h ▸ hv)
  have hleaf_ch : ∀ c ∈ Lv, c ∈ T.ch u := fun c hc => ((hLv c).1 hc).1
  have hLx : ∀ c ∈ Lv, ∀ v ∈ T.desc x, v ≠ c := by
    intro c hc v hv h
    have hcx : c ≠ x := fun e => hxL (e ▸ hc)
    exact disjoint_left.1 (RTree.disj_desc (hleaf_ch c hc) hxc hcx) (h ▸ RTree.self_mem_desc (T := T) c) hv
  have hLu : ∀ c ∈ Lv, c ≠ u := by
    intro c hc h
    have := (RTree.mem_ch).1 (hleaf_ch c hc)
    exact RTree.par_ne_self this.1 (by rw [this.2, h])
  have hlen : (List.replicate t 0 ++ 0 :: w.map (· + t + 1)).length = t + 1 + w.length := by
    simp; omega
  refine ⟨g, hg0, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio, hlen] at ha hb
    rcases Nat.eq_zero_or_pos a with rfl | ha0 <;> rcases Nat.eq_zero_or_pos b with rfl | hb0
    · rfl
    · exfalso
      rw [hg0] at hab
      rcases Nat.lt_or_ge t b with hbt | hbt
      · rw [hgf b hbt] at hab; exact hux _ (hfmem _ (by omega)) hab.symm
      · obtain ⟨h, e⟩ := hgl b hb0 hbt
        rw [e] at hab; exact hLu _ ((hlm _).1 (List.getElem_mem h)) hab.symm
    · exfalso
      rw [hg0] at hab
      rcases Nat.lt_or_ge t a with hat | hat
      · rw [hgf a hat] at hab; exact hux _ (hfmem _ (by omega)) hab
      · obtain ⟨h, e⟩ := hgl a ha0 hat
        rw [e] at hab; exact hLu _ ((hlm _).1 (List.getElem_mem h)) hab
    · rcases Nat.lt_or_ge t a with hat | hat <;> rcases Nat.lt_or_ge t b with hbt | hbt
      · rw [hgf a hat, hgf b hbt] at hab
        have := hfi (by simp; omega) (by simp; omega) hab
        omega
      · exfalso
        obtain ⟨h, e⟩ := hgl b hb0 hbt
        rw [hgf a hat, e] at hab
        exact hLx _ ((hlm _).1 (List.getElem_mem h)) _ (hfmem _ (by omega)) hab
      · exfalso
        obtain ⟨h, e⟩ := hgl a ha0 hat
        rw [hgf b hbt, e] at hab
        exact hLx _ ((hlm _).1 (List.getElem_mem h)) _ (hfmem _ (by omega)) hab.symm
      · obtain ⟨h, e⟩ := hgl a ha0 hat
        obtain ⟨h', e'⟩ := hgl b hb0 hbt
        rw [e, e'] at hab
        have := (List.Nodup.getElem_inj_iff hlnd).1 hab
        omega
  · ext v
    rw [RTree.mem_desc_iff, mem_image, hlen]
    constructor
    · rintro (rfl | ⟨c, hc, hv⟩)
      · exact ⟨0, mem_range.2 (by omega), hg0⟩
      · rcases (hch c).1 hc with rfl | hcL
        · rw [hfd] at hv
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
          rw [mem_range] at hj
          exact ⟨j + (t + 1), mem_range.2 (by omega), by rw [hgf _ (by omega)]; simp⟩
        · rw [RTree.desc_leaf ((hLv c).1 hcL).2, mem_singleton] at hv
          subst hv
          obtain ⟨n, hn, e⟩ := List.getElem_of_mem ((hlm v).2 hcL)
          refine ⟨n + 1, mem_range.2 (by omega), ?_⟩
          obtain ⟨h, e'⟩ := hgl (n + 1) (by omega) (by omega)
          rw [e']; simpa using e
    · rintro ⟨n, hn, rfl⟩
      rw [mem_range] at hn
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · exact Or.inl hg0
      · right
        rcases Nat.lt_or_ge t n with hnt | hnt
        · exact ⟨x, hxc, by rw [hgf n hnt]; exact hfmem _ (by omega)⟩
        · obtain ⟨h, e⟩ := hgl n hn0 hnt
          have hm' := (hlm _).1 (List.getElem_mem h)
          exact ⟨_, hleaf_ch _ hm', by rw [e]; exact RTree.self_mem_desc (T := T) _⟩
  · intro i hi
    rw [hlen] at hi
    rcases Nat.lt_or_ge i t with hit | hit
    · rw [getD_word_le (by omega), hg0]
      obtain ⟨h, e⟩ := hgl (i + 1) (by omega) (by omega)
      rw [e]
      exact ((RTree.mem_ch).1 (hleaf_ch _ ((hlm _).1 (List.getElem_mem h)))).2
    · rcases Nat.eq_or_lt_of_le hit with rfl | hit'
      · rw [getD_word_le le_rfl, hg0, hgf _ (by omega)]
        simp only [Nat.add_sub_cancel_left, Nat.sub_self, hf0]
        exact ((RTree.mem_ch).1 hxc).2
      · obtain ⟨j, rfl⟩ : ∃ j, i = t + 1 + j := ⟨i - (t + 1), by omega⟩
        have hj : j < w.length := by omega
        rw [getD_word_gt hj, hgf _ (by omega), hgf _ (by omega)]
        have e1 : t + 1 + j + 1 - (t + 1) = j + 1 := by omega
        have e2 : w.getD j 0 + t + 1 - (t + 1) = w.getD j 0 := by omega
        rw [e1, e2]
        exact hfp j hj

end Shape

/-! ## Gluing a member placement to a prefix placement -/

section Glue

variable {par : V → V} {col : V → Bool}

theorem bool3 {a b c : Bool} (h1 : a ≠ c) (h2 : b ≠ c) : a = b := by
  revert h1 h2; cases a <;> cases b <;> cases c <;> simp

/-- Changing positions outside a parent-closed set does not affect its placement. -/
theorem FitQ.congr {S : Finset V} {ρ : V} {q : ℕ} {Z : Finset ℕ} {X Y : ℕ} {p p' : V → ℕ}
    (h : FitQ par col S ρ q Z X Y p) (hS : IsPiece par col S ρ) (he : ∀ v ∈ S, p' v = p v) :
    FitQ par col S ρ q Z X Y p' := by
  have hs : ∀ v ∈ S, v ≠ ρ → p' v + p' (par v) = p v + p (par v) := fun v hv hvρ => by
    rw [he v hv, he _ (hS.par_mem v hv hvρ)]
  refine ⟨by rw [he ρ hS.mem, h.root], fun v hv w hw hc hp => ?_, fun v hv hc hvρ => ?_,
    fun v hv hc => ?_, fun v hv w hw hvρ hwρ hp => ?_, fun v hv hvρ => ?_⟩
  · rw [he v hv, he w hw] at hp; exact h.inj v hv w hw hc hp
  · rw [he v hv]; exact h.mid v hv hc hvρ
  · rw [he v hv]; exact h.lt2 v hv hc
  · rw [hs v hv hvρ, hs w hw hwρ] at hp; exact h.sums v hv w hw hvρ hwρ hp
  · rw [hs v hv hvρ]; exact h.avoid v hv hvρ

/-- The general glue: a prefix placement and a member's positions that are separated from it. -/
theorem glue {S0 S1 : Finset V} {ρ : V} {q : ℕ} {Z Z0 : Finset ℕ} {X0 Y0 X Y : ℕ}
    {pos : V → ℕ} (h0 : FitQ par col S0 ρ q Z0 X0 Y0 pos) (hX : X0 ≤ X) (hY : Y0 ≤ Y)
    (_hρ1 : ρ ∉ S1)
    (h0Z : ∀ v ∈ S0, v ≠ ρ → pos v + pos (par v) ∉ Z)
    (h1inj : ∀ v ∈ S1, ∀ w ∈ S1, col v = col w → pos v = pos w → v = w)
    (h1sum : ∀ v ∈ S1, ∀ w ∈ S1, pos v + pos (par v) = pos w + pos (par w) → v = w)
    (h1mid : ∀ v ∈ S1, col v = col ρ → q + 1 ≤ pos v ∧ pos v < q + X)
    (h1lt : ∀ v ∈ S1, col v ≠ col ρ → pos v < Y)
    (h1Z : ∀ v ∈ S1, pos v + pos (par v) ∉ Z)
    (hsep : ∀ v ∈ S0, ∀ w ∈ S1, col v = col w → pos v ≠ pos w)
    (hsepS : ∀ v ∈ S0, v ≠ ρ → ∀ w ∈ S1, pos v + pos (par v) ≠ pos w + pos (par w)) :
    FitQ par col (S0 ∪ S1) ρ q Z X Y pos := by
  refine ⟨h0.root, fun v hv w hw hc hp => ?_, fun v hv hc hvρ => ?_, fun v hv hc => ?_,
    fun v hv w hw hvρ hwρ hp => ?_, fun v hv hvρ => ?_⟩
  · rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hw with hw | hw
    · exact h0.inj v hv w hw hc hp
    · exact absurd hp (hsep v hv w hw hc)
    · exact absurd hp.symm (hsep w hw v hv hc.symm)
    · exact h1inj v hv w hw hc hp
  · rcases mem_union.1 hv with hv | hv
    · have := h0.mid v hv hc hvρ; omega
    · exact h1mid v hv hc
  · rcases mem_union.1 hv with hv | hv
    · exact (h0.lt2 v hv hc).trans_le hY
    · exact h1lt v hv hc
  · rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hw with hw | hw
    · exact h0.sums v hv w hw hvρ hwρ hp
    · exact absurd hp (hsepS v hv hvρ w hw)
    · exact absurd hp.symm (hsepS w hw hwρ v hv)
    · exact h1sum v hv w hw hp
  · rcases mem_union.1 hv with hv | hv
    · exact h0Z v hv hvρ
    · exact h1Z v hv

/-- Translation of a member by `a` on its own side and `b` on the other side. -/
theorem glue_tr {S0 S1 : Finset V} {ρ x : V} (hp0 : IsPiece par col S0 ρ)
    (hp1 : IsPiece par col S1 x) (hpx : par x = ρ) (hcx : col x ≠ col ρ) (hdisj : Disjoint S0 S1)
    {q q1 : ℕ} {Z Z0 Z1 : Finset ℕ} {X0 Y0 X Y A B : ℕ} {p0 p1 : V → ℕ}
    (h0 : FitQ par col S0 ρ q Z0 X0 Y0 p0) (h1 : FitQ par col S1 x q1 Z1 A B p1) (a b : ℕ)
    (hb : q + 1 ≤ b) (hXb : b + B ≤ q + X) (hX0 : X0 ≤ X) (hY0 : Y0 ≤ Y) (haY : a < Y)
    (hYa : a + q1 + A ≤ Y)
    (h0a : ∀ v ∈ S0, col v ≠ col ρ → p0 v ≠ a ∧ p0 v < a + q1 + 1)
    (h0b : ∀ v ∈ S0, col v = col ρ → p0 v < b)
    (h0s : ∀ v ∈ S0, v ≠ ρ → p0 v + p0 (par v) < a + b ∧ p0 v + p0 (par v) ≠ a)
    (hZ0 : ∀ z ∈ Z, z < a + b → z ∈ Z0) (haZ : a ∉ Z)
    (hZ1 : ∀ z ∈ Z, a + b ≤ z → z - (a + b) ∈ Z1) :
    ∃ pos, FitQ par col (S0 ∪ S1) ρ q Z X Y pos := by
  let pos : V → ℕ := fun v => if v ∈ S1 then (if col v = col x then p1 v + a else p1 v + b)
    else p0 v
  have e0 : ∀ v ∈ S0, pos v = p0 v := fun v hv => by
    simp only [pos, if_neg (disjoint_left.1 hdisj hv)]
  have e1 : ∀ v ∈ S1, col v = col x → pos v = p1 v + a := fun v hv hc => by
    simp only [pos, if_pos hv, if_pos hc]
  have e2 : ∀ v ∈ S1, col v ≠ col x → pos v = p1 v + b := fun v hv hc => by
    simp only [pos, if_pos hv, if_neg hc]
  have hρ1 : ρ ∉ S1 := disjoint_left.1 hdisj hp0.mem
  have hside : ∀ v, col v ≠ col ρ ↔ col v = col x := fun v =>
    ⟨fun h => bool3 h hcx, fun h => h ▸ hcx⟩
  have sx : pos x + pos (par x) = a := by
    rw [e1 x hp1.mem rfl, hpx, e0 ρ hp0.mem, h1.root, h0.root]; simp
  have s1 : ∀ v ∈ S1, v ≠ x → pos v + pos (par v) = p1 v + p1 (par v) + (a + b) := by
    intro v hv hvx
    have hpv := hp1.par_mem v hv hvx
    have hc := hp1.par_col v hv hvx
    by_cases hcv : col v = col x
    · rw [e1 v hv hcv, e2 _ hpv (by rw [← hcv]; exact hc)]; omega
    · rw [e2 v hv hcv, e1 _ hpv (bool3 hc (Ne.symm hcv))]; omega
  have s0 : ∀ v ∈ S0, v ≠ ρ → pos v + pos (par v) = p0 v + p0 (par v) := fun v hv hvρ => by
    rw [e0 v hv, e0 _ (hp0.par_mem v hv hvρ)]
  refine ⟨pos, glue (h0.congr hp0 e0) hX0 hY0 hρ1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro v hv hvρ hz
    rw [s0 v hv hvρ] at hz
    exact h0.avoid v hv hvρ (hZ0 _ hz (h0s v hv hvρ).1)
  · intro v hv w hw hc hp
    by_cases hcv : col v = col x
    · rw [e1 v hv hcv, e1 w hw (hc ▸ hcv)] at hp; exact h1.inj v hv w hw hc (by omega)
    · rw [e2 v hv hcv, e2 w hw (hc ▸ hcv)] at hp; exact h1.inj v hv w hw hc (by omega)
  · intro v hv w hw hp
    by_cases hvx : v = x <;> by_cases hwx : w = x
    · rw [hvx, hwx]
    · rw [hvx, sx, s1 w hw hwx] at hp; omega
    · rw [hwx, sx, s1 v hv hvx] at hp; omega
    · rw [s1 v hv hvx, s1 w hw hwx] at hp; exact h1.sums v hv w hw hvx hwx (by omega)
  · intro v hv hc
    have hc' : col v ≠ col x := fun h => hcx (h ▸ hc)
    rw [e2 v hv hc']
    have := h1.lt2 v hv hc'
    omega
  · intro v hv hc
    have hc' := (hside v).1 hc
    rw [e1 v hv hc']
    by_cases hvx : v = x
    · rw [hvx, h1.root]; omega
    · have := h1.mid v hv hc' hvx; omega
  · intro v hv
    by_cases hvx : v = x
    · rw [hvx, sx]; exact haZ
    · rw [s1 v hv hvx]
      intro hz
      have := hZ1 _ hz (by omega)
      rw [show p1 v + p1 (par v) + (a + b) - (a + b) = p1 v + p1 (par v) by omega] at this
      exact h1.avoid v hv hvx this
  · intro v hv w hw hc
    rw [e0 v hv]
    by_cases hcw : col w = col x
    · rw [e1 w hw hcw]
      have := h0a v hv (by rw [hc, hside]; exact hcw)
      by_cases hwx : w = x
      · rw [hwx, h1.root]; omega
      · have := h1.mid w hw hcw hwx; omega
    · rw [e2 w hw hcw]
      have := h0b v hv (by by_contra h; exact hcw (hc ▸ (hside v).1 h))
      omega
  · intro v hv hvρ w hw
    rw [s0 v hv hvρ]
    have := h0s v hv hvρ
    by_cases hwx : w = x
    · rw [hwx, sx]; exact this.2
    · rw [s1 w hw hwx]; omega

/-- Reflection of a member (`source/arc/proof.tex` l.140–163): its own side `a ↦ y - a`, the
other side `b ↦ c - b`; sums become `y + c - s`. -/
theorem glue_rf {S0 S1 : Finset V} {ρ x : V} (hp0 : IsPiece par col S0 ρ)
    (hp1 : IsPiece par col S1 x) (hpx : par x = ρ) (hcx : col x ≠ col ρ) (hdisj : Disjoint S0 S1)
    {q : ℕ} {Z Z0 Z1 : Finset ℕ} {X0 Y0 X Y A B : ℕ} {p0 p1 : V → ℕ}
    (h0 : FitQ par col S0 ρ q Z0 X0 Y0 p0) (h1 : FitQ par col S1 x 0 Z1 A B p1) (y c P : ℕ)
    (hA1 : 1 ≤ A) (hyA : A ≤ y + 1) (hcB : B ≤ c + 1) (hc : q + 1 + B ≤ c + 1)
    (hXc : c + 1 ≤ q + X) (hX0 : X0 ≤ X) (hY0 : Y0 ≤ Y) (hyY : y < Y)
    (h0a : ∀ v ∈ S0, col v ≠ col ρ → p0 v + A < y + 1)
    (h0b : ∀ v ∈ S0, col v = col ρ → p0 v + B < c + 1)
    (h0s : ∀ v ∈ S0, v ≠ ρ → p0 v + p0 (par v) < P ∧ p0 v + p0 (par v) ≠ y)
    (hP : P + A + B ≤ y + c + 2)
    (hZ0 : ∀ z ∈ Z, z < P → z ∈ Z0) (hyZ : y ∉ Z)
    (hZ1 : ∀ z ∈ insert y Z, P ≤ z → z ≤ y + c → y + c - z ∈ Z1) :
    ∃ pos, FitQ par col (S0 ∪ S1) ρ q Z X Y pos := by
  let pos : V → ℕ := fun v => if v ∈ S1 then (if col v = col x then y - p1 v else c - p1 v)
    else p0 v
  have e0 : ∀ v ∈ S0, pos v = p0 v := fun v hv => by
    simp only [pos, if_neg (disjoint_left.1 hdisj hv)]
  have e1 : ∀ v ∈ S1, col v = col x → pos v = y - p1 v := fun v hv hc => by
    simp only [pos, if_pos hv, if_pos hc]
  have e2 : ∀ v ∈ S1, col v ≠ col x → pos v = c - p1 v := fun v hv hc => by
    simp only [pos, if_pos hv, if_neg hc]
  have b1 : ∀ v ∈ S1, col v = col x → p1 v + 1 ≤ A ∧ (v ≠ x → 1 ≤ p1 v) := by
    intro v hv hc
    by_cases hvx : v = x
    · rw [hvx, h1.root]; exact ⟨by omega, fun h => absurd rfl h⟩
    · have := h1.mid v hv hc hvx; exact ⟨by omega, fun _ => by omega⟩
  have b2 : ∀ v ∈ S1, col v ≠ col x → p1 v + 1 ≤ B := fun v hv hc => by
    have := h1.lt2 v hv hc; omega
  have hρ1 : ρ ∉ S1 := disjoint_left.1 hdisj hp0.mem
  have hside : ∀ v, col v ≠ col ρ ↔ col v = col x := fun v =>
    ⟨fun h => bool3 h hcx, fun h => h ▸ hcx⟩
  have sx : pos x + pos (par x) = y := by
    rw [e1 x hp1.mem rfl, hpx, e0 ρ hp0.mem, h1.root, h0.root]; simp
  have s1 : ∀ v ∈ S1, v ≠ x → pos v + pos (par v) = y + c - (p1 v + p1 (par v)) ∧
      p1 v + p1 (par v) + 2 ≤ A + B := by
    intro v hv hvx
    have hpv := hp1.par_mem v hv hvx
    have hc := hp1.par_col v hv hvx
    by_cases hcv : col v = col x
    · have hc' : col (par v) ≠ col x := by rw [← hcv]; exact hc
      have := b1 v hv hcv; have := b2 _ hpv hc'
      rw [e1 v hv hcv, e2 _ hpv hc']; omega
    · have hc' : col (par v) = col x := bool3 hc (Ne.symm hcv)
      have := b2 v hv hcv; have := b1 _ hpv hc'
      rw [e2 v hv hcv, e1 _ hpv hc']; omega
  have s0 : ∀ v ∈ S0, v ≠ ρ → pos v + pos (par v) = p0 v + p0 (par v) := fun v hv hvρ => by
    rw [e0 v hv, e0 _ (hp0.par_mem v hv hvρ)]
  have hcZ : P ≤ y → c ∈ Z1 := fun h => by
    have := hZ1 y (mem_insert_self _ _) h (by omega); rwa [show y + c - y = c by omega] at this
  refine ⟨pos, glue (h0.congr hp0 e0) hX0 hY0 hρ1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro v hv hvρ hz
    rw [s0 v hv hvρ] at hz
    exact h0.avoid v hv hvρ (hZ0 _ hz (h0s v hv hvρ).1)
  · intro v hv w hw hc hp
    by_cases hcv : col v = col x
    · have := b1 v hv hcv; have := b1 w hw (hc ▸ hcv)
      rw [e1 v hv hcv, e1 w hw (hc ▸ hcv)] at hp; exact h1.inj v hv w hw hc (by omega)
    · have := b2 v hv hcv; have := b2 w hw (hc ▸ hcv)
      rw [e2 v hv hcv, e2 w hw (hc ▸ hcv)] at hp; exact h1.inj v hv w hw hc (by omega)
  · intro v hv w hw hp
    by_cases hvx : v = x <;> by_cases hwx : w = x
    · rw [hvx, hwx]
    · exfalso
      obtain ⟨e, hb⟩ := s1 w hw hwx
      rw [hvx, sx, e] at hp
      by_cases hPy : P ≤ y
      · exact h1.avoid w hw hwx (by rw [show p1 w + p1 (par w) = c by omega]; exact hcZ hPy)
      · omega
    · exfalso
      obtain ⟨e, hb⟩ := s1 v hv hvx
      rw [hwx, sx, e] at hp
      by_cases hPy : P ≤ y
      · exact h1.avoid v hv hvx (by rw [show p1 v + p1 (par v) = c by omega]; exact hcZ hPy)
      · omega
    · obtain ⟨e, hb⟩ := s1 v hv hvx
      obtain ⟨e', hb'⟩ := s1 w hw hwx
      rw [e, e'] at hp; exact h1.sums v hv w hw hvx hwx (by omega)
  · intro v hv hc
    have hc' : col v ≠ col x := fun h => hcx (h ▸ hc)
    rw [e2 v hv hc']
    have := b2 v hv hc'
    omega
  · intro v hv hc
    have hc' := (hside v).1 hc
    rw [e1 v hv hc']
    omega
  · intro v hv
    by_cases hvx : v = x
    · rw [hvx, sx]; exact hyZ
    · obtain ⟨e, hb⟩ := s1 v hv hvx
      rw [e]
      intro hz
      have := hZ1 _ (mem_insert_of_mem hz) (by omega) (by omega)
      rw [show y + c - (y + c - (p1 v + p1 (par v))) = p1 v + p1 (par v) by omega] at this
      exact h1.avoid v hv hvx this
  · intro v hv w hw hc
    rw [e0 v hv]
    by_cases hcw : col w = col x
    · rw [e1 w hw hcw]
      have := h0a v hv (by rw [hc, hside]; exact hcw)
      have := b1 w hw hcw
      omega
    · rw [e2 w hw hcw]
      have := h0b v hv (by by_contra h; exact hcw (hc ▸ (hside v).1 h))
      have := b2 w hw hcw
      omega
  · intro v hv hvρ w hw
    rw [s0 v hv hvρ]
    have := h0s v hv hvρ
    by_cases hwx : w = x
    · rw [hwx, sx]; exact this.2
    · obtain ⟨e, hb⟩ := s1 w hw hwx
      rw [e]; omega

end Glue

/-! ## Pieces of a vertex of `J` -/

section PieceJ

open Classical

variable (T : RTree V) (col : V → Bool)

theorem memb_par {u x : V} (hx : x ∈ memb T u) : T.par x = u ∧ x ≠ T.root :=
  ⟨((RTree.mem_ch).1 ((mem_memb T).1 hx).1).2, ((RTree.mem_ch).1 ((mem_memb T).1 hx).1).1⟩

theorem piece_insert (u x : V) (W : Finset V) :
    piece T u (insert x W) = piece T u W ∪ T.desc x := by
  ext v; simp only [mem_piece, mem_union, mem_insert, exists_eq_or_imp]
  constructor
  · rintro (h | h | h)
    exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]
  · rintro ((h | h) | h)
    exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]

theorem disj_piece_desc {u x : V} {W : Finset V} (hW : W ⊆ memb T u) (hx : x ∈ memb T u)
    (hxW : x ∉ W) : Disjoint (piece T u W) (T.desc x) := by
  rw [piece, disjoint_union_left]
  refine ⟨disj_short T hx, (disjoint_biUnion_left _ _ _).2 fun y hy => ?_⟩
  exact RTree.disj_desc ((mem_memb T).1 (hW hy)).1 ((mem_memb T).1 hx).1
    (fun e => hxW (e ▸ hy))

theorem piece_sub_desc {u : V} {W : Finset V} (hW : W ⊆ memb T u) :
    piece T u W ⊆ T.desc u := by
  intro v hv
  rw [desc_eq_piece, mem_piece]
  rcases (mem_piece T).1 hv with h | ⟨x, hx, hv⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, hW hx, hv⟩

theorem piece_isPiece (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    (hW : W ⊆ memb T u) : IsPiece T.par col (piece T u W) u := by
  have hD := RTree.desc_piece (T := T) col hcol u
  refine ⟨(mem_piece T).2 (Or.inl ((mem_shortT T).2 (Or.inl rfl))), fun v hv hvu => ?_,
    fun v hv hvu => hD.par_col v (piece_sub_desc T hW hv) hvu⟩
  have hsub : ∀ c ∈ T.ch u, (∀ w ∈ T.desc c, w ∈ piece T u W) → v ∈ T.desc c →
      T.par v ∈ piece T u W := by
    intro c hc hall hvc
    by_cases hvc' : v = c
    · rw [hvc', ((RTree.mem_ch).1 hc).2]
      exact (mem_piece T).2 (Or.inl ((mem_shortT T).2 (Or.inl rfl)))
    · exact hall _ ((RTree.desc_piece (T := T) col hcol c).par_mem v hvc hvc')
  rcases (mem_piece T).1 hv with h | ⟨x, hx, hvx⟩
  · rcases (mem_shortT T).1 h with rfl | ⟨c, hc, h3, hvc⟩
    · exact absurd rfl hvu
    · exact hsub c hc (fun w hw => (mem_piece T).2 (Or.inl ((mem_shortT T).2
        (Or.inr ⟨c, hc, h3, hw⟩)))) hvc
  · exact hsub x ((mem_memb T).1 (hW hx)).1
      (fun w hw => (mem_piece T).2 (Or.inr ⟨x, hx, hw⟩)) hvx

/-- A vertex of height at least two has a grandchild, of its own colour. -/
theorem exists_gch (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {x : V} (hx : T.HtGe 3 x) :
    ∃ v ∈ T.desc x, v ≠ x ∧ col v = col x := by
  obtain ⟨w, hw⟩ := hx
  obtain ⟨c1, hc1, c2, hc2, -⟩ := (mem_lvl3 T).1 hw
  have h1 := (RTree.mem_ch).1 hc1
  have h2 := (RTree.mem_ch).1 hc2
  refine ⟨c2, RTree.desc_ch_sub hc1 (RTree.desc_ch_sub hc2 (RTree.self_mem_desc (T := T) c2)), ?_, ?_⟩
  · intro h
    have k1 := T.key_lt c2 h2.1
    have k2 := T.key_lt c1 h1.1
    rw [h2.2] at k1; rw [h1.2] at k2
    rw [h] at k1; omega
  · have a := hcol c2 h2.1
    have b := hcol c1 h1.1
    rw [h2.2] at a; rw [h1.2] at b
    revert a b; cases col c2 <;> cases col c1 <;> cases col x <;> simp

theorem two_le_of_prof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {x : V}
    (hx : T.HtGe 3 x) {X Y : ℕ → ℕ} (h : Prof T.par col (T.desc x) x X Y) : 2 ≤ X 0 := by
  obtain ⟨v, hv, hvx, hc⟩ := exists_gch T col hcol hx
  obtain ⟨pos, hp⟩ := h 0 ∅ trivial
  simpa using hp.two_le hv hc hvx

/-- Sums of a placement lie below `q + X + Y - 1`. -/
theorem FitQ.sum_le {par : V → V} {S : Finset V} {ρ : V} {q : ℕ} {Z : Finset ℕ} {X Y : ℕ}
    {p : V → ℕ} (h : FitQ par col S ρ q Z X Y p) (hS : IsPiece par col S ρ) (hX : 1 ≤ q + X)
    {v : V} (hv : v ∈ S) (hvρ : v ≠ ρ) : p v + p (par v) + 2 ≤ q + X + Y := by
  have hpv := hS.par_mem v hv hvρ
  have hc := hS.par_col v hv hvρ
  by_cases hcv : col v = col ρ
  · have := h.mid v hv hcv hvρ
    have := h.lt2 _ hpv (by rw [← hcv]; exact hc)
    omega
  · have := h.lt2 v hv hcv
    have hc' : col (par v) = col ρ := bool3 hc (Ne.symm hcv)
    by_cases hp : par v = ρ
    · rw [hp, h.root]; omega
    · have := h.mid _ hpv hc' hp; omega

theorem memb_two_le (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u x : V}
    (hx : x ∈ memb T u) {A B : ℕ} (h : UProf T.par col (T.desc x) x A B) : 2 ≤ A := by
  simpa using two_le_of_prof T col hcol ((mem_memb T).1 hx).2 h

/-- The data of a member as the second piece of a join. -/
theorem memb_data (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u x : V} {W : Finset V}
    (hW : W ⊆ memb T u) (hx : x ∈ memb T u) (hxW : x ∉ W) :
    IsPiece T.par col (piece T u W) u ∧ IsPiece T.par col (T.desc x) x ∧ T.par x = u ∧
      col x ≠ col u ∧ Disjoint (piece T u W) (T.desc x) := by
  obtain ⟨h1, h2⟩ := memb_par T hx
  refine ⟨piece_isPiece T col hcol u hW, RTree.desc_piece (T := T) col hcol x, h1, ?_,
    disj_piece_desc T hW hx hxW⟩
  have := hcol x h2; rw [h1] at this; exact Ne.symm this

end PieceJ

/-! ## Marker tests (`source/cut/proof.tex` l.242–252, `source/zero/proof.tex` l.247–255) -/

section Marker

variable (T : RTree V) (col : V → Bool)

theorem markerLast_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {W : Finset V} {X0 Y0 : ℕ} (hW : W ⊆ memb T u) (h : Marker T.par col (piece T u W) u X0 Y0)
    {x : V} (hx : x ∈ memb T u) (hxW : x ∉ W) {A' B' : ℕ}
    (hp : UProf T.par col (T.desc x) x A' B') :
    Concl.Y.Holds T.par col (piece T u (insert x W)) u (X0 + 1 + B') (Y0 + 1 + A') := by
  have hA := memb_two_le T col hcol hx hp
  obtain ⟨hP0, hP1, hpx, hcx, hd⟩ := memb_data T col hcol hW hx hxW
  intro q Z hZ
  subst hZ
  obtain ⟨p0, y, hy, h0, hsec, hsum⟩ := h q
  obtain ⟨p1, h1⟩ := hp (Y0 - y) ∅ trivial
  simp only [card_empty, Nat.add_zero] at h1
  show ∃ pos, FitQ T.par col (piece T u (insert x W)) u q ∅ (X0 + 1 + B') (Y0 + 1 + A' - 1) pos
  rw [piece_insert]
  refine glue_tr hP0 hP1 hpx hcx hd h0 h1 y (q + X0 + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (fun v hv hc => ⟨hsec v hv hc, ?_⟩) (fun v hv hc => ?_)
    (fun v hv hvu => ⟨by have := (hsum v hv hvu).2; omega, (hsum v hv hvu).1⟩)
    (by simp) (by simp) (by simp)
  · have := h0.lt2 v hv hc; omega
  · by_cases hvu : v = u
    · rw [hvu, h0.root]; omega
    · have := h0.mid v hv hc hvu; omega

theorem allow_single (h : ℕ → ℕ) (h0 : h 0 = 0) (y : ℕ) : allow h {y} y = y := by
  refine le_antisymm (Nat.find_min' _ ?_) (le_allow _ _ _)
  simp [filter_singleton, h0]

theorem lastRed_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    {X0 Y0 : ℕ} (hW : W ⊆ memb T u) (h : Chain T col false u W X0 Y0 false) {x : V}
    (hx : x ∈ memb T u) (hxW : x ∉ W) {A' B' : ℕ} (hp : UProf T.par col (T.desc x) x A' B')
    (hr : Zero T.par col (T.desc x) x (A' - 1) B') :
    Concl.Y.Holds T.par col (piece T u (insert x W)) u (X0 + 1 + B') (Y0 + 1 + A') := by
  have hA := memb_two_le T col hcol hx hp
  obtain ⟨hP0, hP1, hpx, hcx, hd⟩ := memb_data T col hcol hW hx hxW
  intro q Z hZ
  subst hZ
  obtain ⟨p0, h0⟩ := h.1 q {Y0 + 1} ⟨by simp, by simp⟩
  simp only [card_singleton] at h0
  rw [allow_single _ (by simp [enH, h2])] at h0
  obtain ⟨p1, h1⟩ := hr 0 ∅ rfl
  beta_reduce at h1
  show ∃ pos, FitQ T.par col (piece T u (insert x W)) u q ∅ (X0 + 1 + B') (Y0 + 1 + A' - 1) pos
  rw [piece_insert]
  refine glue_tr hP0 hP1 hpx hcx hd h0 h1 (Y0 + 1) (q + X0 + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (fun v hv hc => ?_) (fun v hv hc => ?_)
    (fun v hv hvu => ⟨?_, ?_⟩) (by simp) (by simp) (by simp)
  · have := h0.lt2 v hv hc; omega
  · by_cases hvu : v = u
    · rw [hvu, h0.root]; omega
    · have := h0.mid v hv hc hvu; omega
  · have := h0.sum_le col hP0 (by omega) hv hvu; omega
  · intro e'; exact h0.avoid v hv hvu (by rw [e']; simp)

end Marker

/-! ## The direct and reflected join of a unit (`source/arc/proof.tex` Lemma 2, unit data) -/

section UnitJoin

theorem allow_eq {H : ℕ → ℕ} (hH : Monotone H) (Z : Finset ℕ) (y : ℕ) :
    allow H Z y = y + H #(Z.filter (· < allow H Z y)) := by
  refine le_antisymm (Nat.find_min' _ ?_) (allow_spec H Z y)
  have hs := allow_spec H Z y
  have : #(Z.filter (· < y + H #(Z.filter (· < allow H Z y)))) ≤
      #(Z.filter (· < allow H Z y)) :=
    card_le_card (monotone_filter_right _ fun z _ hz => by omega)
  have := hH this
  omega

theorem exists_nf (Z : Finset ℕ) (t : ℕ) : ∃ s, t ≤ s ∧ s ∉ Z := by
  refine ⟨t + Z.sup id + 1, by omega, fun h => ?_⟩
  have : t + Z.sup id + 1 ≤ Z.sup id := le_sup (f := id) h
  omega

/-- The least integer `≥ t` outside `Z`. -/
noncomputable def nf (Z : Finset ℕ) (t : ℕ) : ℕ := Nat.find (exists_nf Z t)

theorem le_nf (Z : Finset ℕ) (t : ℕ) : t ≤ nf Z t := (Nat.find_spec (exists_nf Z t)).1
theorem nf_notMem (Z : Finset ℕ) (t : ℕ) : nf Z t ∉ Z := (Nat.find_spec (exists_nf Z t)).2
theorem nf_min (Z : Finset ℕ) {t s : ℕ} (h1 : t ≤ s) (h2 : s < nf Z t) : s ∈ Z := by
  by_contra h; exact Nat.find_min (exists_nf Z t) h2 ⟨h1, h⟩
theorem nf_mono (Z : Finset ℕ) {t t' : ℕ} (h : t ≤ t') : nf Z t ≤ nf Z t' :=
  Nat.find_min' _ ⟨h.trans (le_nf Z t'), nf_notMem Z t'⟩
theorem nf_self (Z : Finset ℕ) {t : ℕ} (h : t ∉ Z) : nf Z t = t :=
  le_antisymm (Nat.find_min' _ ⟨le_rfl, h⟩) (le_nf Z t)

/-- A monotone map with `a ≤ G a` and `G n ≤ n` has a fixed point in `[a, n]`. -/
theorem fixpt_between {G : ℕ → ℕ} (hG : Monotone G) {a n : ℕ} (han : a ≤ n) (ha : a ≤ G a)
    (hn : G n ≤ n) : ∃ t, a ≤ t ∧ t ≤ n ∧ G t = t := by
  have hφ : Monotone fun s => G (s + a) - a := fun s s' h => by
    have := hG (show s + a ≤ s' + a by omega)
    show G (s + a) - a ≤ G (s' + a) - a; omega
  obtain ⟨s, hs, e⟩ := exists_fixed hφ (k := n - a) (by
    show G (n - a + a) - a ≤ n - a
    rw [Nat.sub_add_cancel han]; omega)
  have : a ≤ G (s + a) := ha.trans (hG (by omega))
  have e' : G (s + a) - a = s := e
  exact ⟨s + a, by omega, by omega, by omega⟩

theorem card_lt_add_ge (Z : Finset ℕ) (S : ℕ) :
    #(Z.filter (· < S)) + #(Z.filter (S ≤ ·)) = #Z := by
  have := card_filter_add_card_filter_not (s := Z) (fun z => z < S)
  simpa only [not_lt] using this

variable {par : V → V} {col : V → Bool}

/-- **Arc Lemma 2 for unit data**, one `(q, Z)`: a prefix available at every positive guard count
(lengths `X + k`, `allow H Z (Y + k)`; at `q = 0, Z = {2}` possibly only through the path
substitute) joined with a member of unit profile `(A + k, B + k)`, `A ≥ 2`, gives lengths
`(X + 1 + B + k, allow H Z (Y + 1 + A + k))`. -/
theorem join_unit {S0 S1 : Finset V} {ρ x : V} (hp0 : IsPiece par col S0 ρ)
    (hp1 : IsPiece par col S1 x) (hpx : par x = ρ) (hcx : col x ≠ col ρ) (hdisj : Disjoint S0 S1)
    {H : ℕ → ℕ} (hHm : Monotone H) (hHc : ∀ u b, u ≤ b → b - u < H b - H u + 2)
    {X Y A B : ℕ} (hA : 2 ≤ A) (h1 : Prof par col S1 x (A + ·) (B + ·)) (q : ℕ) (Z : Finset ℕ)
    (hpre : ∀ Z' : Finset ℕ, 1 ≤ #Z' →
      (∃ p, FitQ par col S0 ρ q Z' (X + #Z') (allow H Z' (Y + #Z')) p) ∨
      (q = 0 ∧ Z' = {2} ∧ 1 ≤ Y ∧ ∃ p, FitQ par col S0 ρ 0 {1} (X + 1) (Y + 2) p ∧
        (∀ v ∈ S0, col v ≠ col ρ → p v ≠ 1) ∧ ∀ v ∈ S0, v ≠ ρ → p v + p (par v) < X + 2)) :
    ∃ pos, FitQ par col (S0 ∪ S1) ρ q Z (X + 1 + B + #Z) (allow H Z (Y + 1 + A + #Z)) pos := by
  set k := #Z with hk
  set Lout := allow H Z (Y + 1 + A + k) with hLout
  set b := #(Z.filter (· < Lout)) with hb
  have hLe : Lout = Y + 1 + A + k + H b := allow_eq hHm Z _
  set T : ℕ → ℕ := fun t => allow H Z (Y + t) with hT
  set yy : ℕ → ℕ := fun t => nf Z (T t) with hyy
  have hTm : Monotone T := fun t t' h => allow_mono_y H Z (by omega)
  have hyym : Monotone yy := fun t t' h => nf_mono Z (hTm h)
  set F : ℕ → ℕ := fun t => 1 + #(Z.filter (· < q + X + t + yy t)) with hF
  have hFm : Monotone F := fun t t' h => by
    have := hyym h
    exact Nat.add_le_add_left (card_le_card (monotone_filter_right _ fun z _ hz => by omega)) 1
  have hFk : F (k + 1) ≤ k + 1 := by
    have := card_filter_le Z (· < q + X + (k + 1) + yy (k + 1)); simp only [hF]; omega
  obtain ⟨i0, hi0k, hi0⟩ := exists_fixed hFm hFk
  have hex : ∃ i, F i = i := ⟨i0, hi0⟩
  set i := Nat.find hex with hidef
  have hi : F i = i := Nat.find_spec hex
  have hmin : ∀ t, F t = t → i ≤ t := fun t ht => Nat.find_min' hex ht
  have hik : i ≤ k + 1 := (hmin i0 hi0).trans hi0k
  have hi1 : 1 ≤ i := by rw [← hi]; simp only [hF]; omega
  have hcnt : #(Z.filter (· < q + X + i + yy i)) = i - 1 := by
    have := hi; simp only [hF] at this; omega
  have hTle : ∀ t, t ≤ k + 1 → T t + A + (k + 1 - t) ≤ Lout ∧
      #(Z.filter (· < T t)) ≤ b := by
    intro t ht
    have h1' : T t ≤ Lout := allow_mono_y H Z (by omega)
    have hu : #(Z.filter (· < T t)) ≤ b :=
      card_le_card (monotone_filter_right _ fun z _ hz => by omega)
    have e : T t = Y + t + H #(Z.filter (· < T t)) := allow_eq hHm Z (Y + t)
    have := hHm hu
    refine ⟨?_, hu⟩
    omega
  by_cases hcase : yy i + A + (k + 1 - i) ≤ Lout
  · -- the direct join
    have hyZ : yy i ∉ Z := nf_notMem Z (T i)
    have hTy : T i ≤ yy i := le_nf Z (T i)
    set Z' := insert (yy i) (Z.filter (· < q + X + i + yy i)) with hZ'
    have hZ'c : #Z' = i := by
      rw [hZ', card_insert_of_notMem (by simp [hyZ]), hcnt]; omega
    set Z1 := (Z.filter (yy i + (q + X + i) ≤ ·)).image (· - (yy i + (q + X + i))) with hZ1
    have hZ1c : #Z1 ≤ k + 1 - i := by
      have h3 := card_lt_add_ge Z (yy i + (q + X + i))
      have h2 : Z.filter (· < yy i + (q + X + i)) = Z.filter (· < q + X + i + yy i) :=
        filter_congr fun z _ => ⟨fun h => by omega, fun h => by omega⟩
      rw [h2, hcnt] at h3
      have : #Z1 ≤ #(Z.filter (yy i + (q + X + i) ≤ ·)) := card_image_le
      omega
    obtain ⟨p1, hq1⟩ := h1.pad 0 Z1 hZ1c
    have hA' : allow H Z' (Y + i) ≤ T i := by
      refine Nat.find_min' _ ?_
      have hs : Y + i + H #(Z.filter (· < T i)) ≤ T i := allow_spec H Z (Y + i)
      have : #(Z'.filter (· < T i)) ≤ #(Z.filter (· < T i)) := by
        refine card_le_card fun z hz => ?_
        obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
        rcases mem_insert.1 hz1 with rfl | hz1
        · omega
        · exact mem_filter.2 ⟨(mem_filter.1 hz1).1, hz2⟩
      have := hHm this
      omega
    rcases hpre Z' (by omega) with ⟨p0, h0⟩ | ⟨hq0, hZ2, hY1, p0, h0, hsec, hsum⟩
    · rw [hZ'c] at h0
      refine glue_tr hp0 hp1 hpx hcx hdisj h0 hq1 (yy i) (q + X + i) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (fun v hv hc => ?_) (fun v hv hc => ?_)
        (fun v hv hvρ => ⟨?_, ?_⟩) (fun z hz hz' => ?_) hyZ (fun z hz hz' => ?_)
      · have := h0.lt2 v hv hc; omega
      · by_cases hvρ : v = ρ
        · rw [hvρ, h0.root]; omega
        · have := h0.mid v hv hc hvρ; omega
      · have := h0.sum_le col hp0 (by omega) hv hvρ; omega
      · intro e; exact h0.avoid v hv hvρ (by rw [e, hZ']; exact mem_insert_self _ _)
      · rw [hZ']; exact mem_insert_of_mem (mem_filter.2 ⟨hz, by omega⟩)
      · exact mem_image.2 ⟨z, mem_filter.2 ⟨hz, hz'⟩, rfl⟩
    · -- the path substitute (`source/fifth/proof.tex` l.1296–1303)
      subst hq0
      have hy2 : yy i = 2 := by
        have : yy i ∈ Z' := mem_insert_self _ _
        rw [hZ2] at this; exact mem_singleton.1 this
      have hF0 : ∀ z ∈ Z, ¬ z < 0 + X + i + yy i := by
        intro z hz hlt
        have : z ∈ Z' := mem_insert_of_mem (mem_filter.2 ⟨hz, hlt⟩)
        rw [hZ2, mem_singleton] at this
        exact hyZ (hy2 ▸ this ▸ hz)
      have hi' : i = 1 := by
        have : Z.filter (· < 0 + X + i + yy i) = ∅ :=
          filter_eq_empty_iff.2 fun z hz => hF0 z hz
        rw [this, card_empty] at hcnt; omega
      have hT1 : Y + i ≤ T i := le_allow H Z (Y + i)
      have hY : Y = 1 := by omega
      have hLo : Y + 1 + A + k ≤ Lout := le_allow H Z _
      set Z1s := (Z.filter (1 + (X + 1) ≤ ·)).image (· - (1 + (X + 1))) with hZ1s
      have hZ1sc : #Z1s ≤ k + 1 - i := by
        have : #Z1s ≤ #(Z.filter (1 + (X + 1) ≤ ·)) := card_image_le
        have := card_filter_le Z (1 + (X + 1) ≤ ·)
        omega
      obtain ⟨p1', hq1'⟩ := h1.pad 1 Z1s hZ1sc
      refine glue_tr hp0 hp1 hpx hcx hdisj h0 hq1' 1 (X + 1) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (fun v hv hc => ⟨hsec v hv hc, ?_⟩)
        (fun v hv hc => ?_) (fun v hv hvρ => ⟨by have := hsum v hv hvρ; omega, ?_⟩)
        (fun z hz hz' => ?_) (fun hz => hF0 1 hz (by omega)) (fun z hz hz' => ?_)
      · have := h0.lt2 v hv hc; omega
      · by_cases hvρ : v = ρ
        · rw [hvρ, h0.root]; omega
        · have := h0.mid v hv hc hvρ; omega
      · intro e; exact h0.avoid v hv hvρ (by rw [e]; exact mem_singleton_self 1)
      · exact absurd hz' (by have := hF0 z hz; omega)
      · exact mem_image.2 ⟨z, mem_filter.2 ⟨hz, hz'⟩, rfl⟩
  · -- the reflected join
    push Not at hcase
    have hyZ : yy i ∉ Z := nf_notMem Z (T i)
    obtain ⟨hTi, hui⟩ := hTle i hik
    have eTi : T i = Y + i + H #(Z.filter (· < T i)) := allow_eq hHm Z (Y + i)
    have hHu := hHm hui
    have hLo : Y + 1 + A + k ≤ Lout := le_allow H Z _
    -- the high marker `Lout - 1` is free (condition (1) of arc Lemma 2 with `m = 2`)
    have hL1 : Lout - 1 ∉ Z := by
      intro hz
      set d := H b - H #(Z.filter (· < T i)) with hd
      have hrun : ∀ s, T i ≤ s → s ≤ T i + d → s ∈ Z := fun s h1 h2 =>
        nf_min Z h1 (by simp only [hyy] at hcase ⊢; omega)
      set F2 := (Z.filter (· < Lout)).filter (T i ≤ ·) with hF2
      have hF2c : #F2 = b - #(Z.filter (· < T i)) := by
        have h4 : (Z.filter (· < Lout)).filter (· < T i) = Z.filter (· < T i) := by
          rw [filter_filter]
          exact filter_congr fun z _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
        have h3 : #(Z.filter (· < T i)) + #F2 = b := by
          have := card_lt_add_ge (Z.filter (· < Lout)) (T i)
          rw [h4] at this; exact this
        omega
      have hsub : insert (Lout - 1) (Ico (T i) (T i + d + 1)) ⊆ F2 := by
        intro s hs
        rcases mem_insert.1 hs with rfl | hs
        · exact mem_filter.2 ⟨mem_filter.2 ⟨hz, by omega⟩, by omega⟩
        · obtain ⟨h1, h2⟩ := mem_Ico.1 hs
          exact mem_filter.2 ⟨mem_filter.2 ⟨hrun s h1 (by omega), by omega⟩, h1⟩
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp only [mem_Ico]; omega), Nat.card_Ico] at hc
      have := hHc _ _ hui
      omega
    set y := Lout - 1 with hydef
    set G : ℕ → ℕ := fun t => #((insert y Z).filter (· < q + X + t + T t)) with hG
    have hGm : Monotone G := fun t t' h => by
      have := hTm h
      exact card_le_card (monotone_filter_right _ fun z _ hz => by omega)
    have hcard_ins : #(insert y Z) = k + 1 := card_insert_of_notMem hL1
    have hGi : G i ≤ i := by
      have : (insert y Z).filter (· < q + X + i + T i) ⊆
          insert y (Z.filter (· < q + X + i + yy i)) := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
        rcases mem_insert.1 hz1 with rfl | hz1
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_filter.2 ⟨hz1, by have := le_nf Z (T i); omega⟩)
      have := (card_le_card this).trans (card_insert_le _ _)
      simp only [hG]; omega
    have hG1 : 1 ≤ G 1 := by
      by_contra hG0
      have hem : ∀ z ∈ Z, ¬ z < q + X + 1 + T 1 := fun z hz hlt => by
        have : z ∈ (insert y Z).filter (· < q + X + 1 + T 1) :=
          mem_filter.2 ⟨mem_insert_of_mem hz, hlt⟩
        have := card_pos.2 ⟨z, this⟩
        simp only [hG] at hG0; omega
      have hT1 : T 1 ∉ Z := fun h => hem _ h (by omega)
      have hy1 : yy 1 = T 1 := nf_self Z hT1
      have hF1 : F 1 = 1 := by
        have : Z.filter (· < q + X + 1 + yy 1) = ∅ :=
          filter_eq_empty_iff.2 fun z hz => by rw [hy1]; exact hem z hz
        simp only [hF, this, card_empty]
      have hi1' : i = 1 := le_antisymm (hmin 1 hF1) hi1
      have := (hTle 1 (by omega)).1
      rw [hi1', hy1] at hcase
      omega
    obtain ⟨t0, ht01, ht0i, hGt0⟩ := fixpt_between hGm hi1 hG1 hGi
    set i' := Nat.findGreatest (fun t => 1 ≤ t ∧ G t = t) i with hi'def
    have hi'P : 1 ≤ i' ∧ G i' = i' := Nat.findGreatest_spec (P := fun t => 1 ≤ t ∧ G t = t) ht0i ⟨ht01, hGt0⟩
    have hi'i : i' ≤ i := Nat.findGreatest_le i
    have hgreat : ∀ t, t ≤ i → 1 ≤ t → G t = t → t ≤ i' := fun t h1 h2 h3 =>
      Nat.le_findGreatest h1 ⟨h2, h3⟩
    obtain ⟨hTi', hui'⟩ := hTle i' (by omega)
    have hT'ge : Y + i' ≤ T i' := le_allow H Z (Y + i')
    set P := q + X + i' + T i' with hP
    set Z'' := (insert y Z).filter (· < P) with hZ''
    have hZ''c : #Z'' = i' := hi'P.2
    have hyT : T i' + 1 ≤ y := by omega
    rcases hpre Z'' (by omega) with ⟨p0, h0⟩ | ⟨hq0, hZ2, hY1, -⟩
    · rw [hZ''c] at h0
      have hA' : allow H Z'' (Y + i') ≤ T i' := by
        refine Nat.find_min' _ ?_
        have hs : Y + i' + H #(Z.filter (· < T i')) ≤ T i' := allow_spec H Z (Y + i')
        have : #(Z''.filter (· < T i')) ≤ #(Z.filter (· < T i')) := by
          refine card_le_card fun z hz => ?_
          obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
          rcases mem_insert.1 (mem_filter.1 hz1).1 with rfl | hz3
          · omega
          · exact mem_filter.2 ⟨hz3, hz2⟩
        have := hHm this
        omega
      set c := q + X + i' + B + (k + 1 - i') - 1 with hc
      set Z1 := ((insert y Z).filter (fun z => P ≤ z ∧ z ≤ y + c)).image (fun z => y + c - z)
        with hZ1
      have hZ1c : #Z1 ≤ k + 1 - i' := by
        have h3 := card_lt_add_ge (insert y Z) P
        have h4 : #Z1 ≤ #((insert y Z).filter (fun z => P ≤ z ∧ z ≤ y + c)) := card_image_le
        have h5 : #((insert y Z).filter (fun z => P ≤ z ∧ z ≤ y + c)) ≤
            #((insert y Z).filter (P ≤ ·)) :=
          card_le_card (monotone_filter_right _ fun z _ hz => hz.1)
        rw [← hZ'', hZ''c, hcard_ins] at h3
        omega
      obtain ⟨p1, hq1⟩ := h1.pad 0 Z1 hZ1c
      refine glue_rf hp0 hp1 hpx hcx hdisj h0 hq1 y c P (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (fun v hv hc => ?_)
        (fun v hv hc => ?_) (fun v hv hvρ => ⟨?_, ?_⟩) (by omega) (fun z hz hz' => ?_) hL1
        (fun z hz hz1 hz2 => ?_)
      · have := h0.lt2 v hv hc; omega
      · by_cases hvρ : v = ρ
        · rw [hvρ, h0.root]; omega
        · have := h0.mid v hv hc hvρ; omega
      · have := h0.sum_le col hp0 (by omega) hv hvρ; omega
      · intro e
        by_cases hyP : y < P
        · exact h0.avoid v hv hvρ (by rw [e]; exact mem_filter.2 ⟨mem_insert_self _ _, hyP⟩)
        · have := h0.sum_le col hp0 (by omega) hv hvρ; omega
      · exact mem_filter.2 ⟨mem_insert_of_mem hz, hz'⟩
      · exact mem_image.2 ⟨z, mem_filter.2 ⟨hz, hz1, hz2⟩, rfl⟩
    · -- the path substitute is never needed here (`source/fifth/proof.tex` l.1281–1294)
      exfalso
      subst hq0
      have h2Z'' : (2 : ℕ) ∈ Z'' := by rw [hZ2]; exact mem_singleton_self 2
      have hi'1 : i' = 1 := by rw [← hZ''c, hZ2, card_singleton]
      obtain ⟨h2in, h2P⟩ := mem_filter.1 h2Z''
      have hy3 : 3 ≤ y := by omega
      have h2Z : (2 : ℕ) ∈ Z := by
        rcases mem_insert.1 h2in with h | h
        · omega
        · exact h
      have hi2 : 2 ≤ i := by
        by_contra hlt
        have hi1' : i = 1 := by omega
        have : (2 : ℕ) ∈ Z.filter (· < 0 + X + i + yy i) :=
          mem_filter.2 ⟨h2Z, by
            have := le_nf Z (T i)
            have e1 : T i = T i' := by rw [hi1', hi'1]
            omega⟩
        have := card_pos.2 ⟨2, this⟩
        omega
      have hG2 : G 2 ≤ 1 := by
        by_contra hG2
        obtain ⟨t, ht2, hti, hGt⟩ := fixpt_between hGm hi2 (by omega) hGi
        have := hgreat t hti (by omega) hGt
        omega
      have hT2 : Y + 2 ≤ T 2 := le_allow H Z (Y + 2)
      have hT12 : T 1 ≤ T 2 := hTm (by omega)
      have h2G : (2 : ℕ) ∈ (insert y Z).filter (· < 0 + X + 2 + T 2) :=
        mem_filter.2 ⟨mem_insert_of_mem h2Z, by
          have e2 : T i' = T 1 := by rw [hi'1]
          omega⟩
      have hone : ∀ z ∈ (insert y Z).filter (· < 0 + X + 2 + T 2), z = 2 := by
        intro z hz
        by_contra hz2
        have : ({2, z} : Finset ℕ) ⊆ (insert y Z).filter (· < 0 + X + 2 + T 2) := by
          intro w hw
          rcases mem_insert.1 hw with rfl | hw
          · exact h2G
          · rw [mem_singleton.1 hw]; exact hz
        have := card_le_card this
        rw [card_pair (Ne.symm hz2)] at this
        simp only [hG] at hG2
        omega
      have hT2Z : T 2 ∉ Z := fun h =>
        absurd (hone _ (mem_filter.2 ⟨mem_insert_of_mem h, by omega⟩)) (by omega)
      have hy2 : yy 2 = T 2 := nf_self Z hT2Z
      have hF2 : F 2 = 2 := by
        have : Z.filter (· < 0 + X + 2 + yy 2) = {2} := by
          ext z
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hz, hlt⟩
            exact hone z (mem_filter.2 ⟨mem_insert_of_mem hz, by rw [hy2] at hlt; exact hlt⟩)
          · rintro rfl; exact ⟨h2Z, by rw [hy2]; omega⟩
        simp only [hF, this, card_singleton]
      have hi2' : i = 2 := le_antisymm (hmin 2 hF2) hi2
      have := (hTle 2 (by omega)).1
      rw [hi2', hy2] at hcase
      omega

end UnitJoin

section ChainUnit

variable (T : RTree V) (col : V → Bool)

theorem enH_cond (en : Bool) (u b : ℕ) (h : u ≤ b) : b - u < enH en b - enH en u + 2 := by
  cases en <;> simp only [enH, h2, Bool.false_eq_true, ↓reduceIte, id] <;> omega

/-- `chain_unit` (`source/arc/proof.tex` Lemma 2 with unit data, `source/fifth/proof.tex`
l.1281–1303 for `ex`). -/
theorem chain_unit_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {ex en : Bool}
    {W : Finset V} {X Y : ℕ} (hW : W ⊆ memb T u) (h : Chain T col ex u W X Y en) {x : V}
    (hx : x ∈ memb T u) (hxW : x ∉ W) {A' B' : ℕ} (hp : UProf T.par col (T.desc x) x A' B')
    (hA : 2 ≤ A') : ChainAll T col u (insert x W) (X + 1 + B') (Y + 1 + A') en := by
  obtain ⟨hP0, hP1, hpx, hcx, hd⟩ := memb_data T col hcol hW hx hxW
  intro q Z _
  rw [piece_insert]
  refine join_unit hP0 hP1 hpx hcx hd (enH_mono en) (enH_cond en) hA hp q Z fun Z' hZ' => ?_
  by_cases hex : ex = true ∧ q = 0 ∧ Z' = {2}
  · obtain ⟨hex, rfl, rfl⟩ := hex
    rcases h.2 hex with ⟨p, hp'⟩ | ⟨hY, p, hp', h1, h2⟩
    · exact Or.inl ⟨p, by simpa using hp'⟩
    · exact Or.inr ⟨rfl, rfl, hY, p, hp', h1, h2⟩
  · exact Or.inl (h.1 q Z' ⟨hZ', fun he hq => hex ⟨he, hq.1, hq.2⟩⟩)

end ChainUnit

/-! ## `K` with its root at one (`source/fifth/proof.tex` Lemma `off`, l.1167–1219) -/

section KOff

/-- The positions `(v, c, d, l, r)` of `K` (root at one; `v` its child, `c, d` the children of
`v`, `l, r` their leaves): both ranges `[0, L]`, distinct sums `1+v, c+v, d+v, c+l, d+r` outside
`Z`. -/
structure KOK (Z : Finset ℕ) (L v c d l r : ℕ) : Prop where
  hv : v ≤ L
  hc : c ≤ L
  hd : d ≤ L
  hl : l ≤ L
  hr : r ≤ L
  c1 : c ≠ 1
  d1 : d ≠ 1
  cd : c ≠ d
  vl : v ≠ l
  vr : v ≠ r
  lr : l ≠ r
  s41 : c + l ≠ 1 + v
  s51 : d + r ≠ 1 + v
  s43 : c + l ≠ d + v
  s52 : d + r ≠ c + v
  s45 : c + l ≠ d + r
  z1 : 1 + v ∉ Z
  z2 : c + v ∉ Z
  z3 : d + v ∉ Z
  z4 : c + l ∉ Z
  z5 : d + r ∉ Z

/-- Two leaf lists (`source/deeper/proof.tex` Lemma 5 for two lists). -/
theorem two_lists {Lc Ld : Finset ℕ} {c d : ℕ} (hcd : c ≠ d)
    (h : (2 ≤ #Lc ∧ 2 ≤ #Ld) ∨ (1 ≤ #Lc ∧ 3 ≤ #Ld)) :
    ∃ l ∈ Lc, ∃ r ∈ Ld, l ≠ r ∧ c + l ≠ d + r := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_contra hno
    push Not at hno
    obtain ⟨l1, hl1, l2, hl2, hl12⟩ := one_lt_card.1 (by omega : 1 < #Lc)
    obtain ⟨r1, hr1, r2, hr2, hr12⟩ := one_lt_card.1 (by omega : 1 < #Ld)
    have a := hno l1 hl1 r1 hr1
    have b := hno l1 hl1 r2 hr2
    have e := hno l2 hl2 r1 hr1
    have f := hno l2 hl2 r2 hr2
    omega
  · obtain ⟨l, hl⟩ := card_pos.1 (by omega : 0 < #Lc)
    have hb : #(Ld.filter fun r => r = l ∨ d + r = c + l) ≤ 2 := by
      have : Ld.filter (fun r => r = l ∨ d + r = c + l) ⊆ {l, c + l - d} := by
        intro r hr
        rcases (mem_filter.1 hr).2 with h | h
        · simp [h]
        · simp only [mem_insert, mem_singleton]; right; omega
      exact (card_le_card this).trans (card_insert_le _ _)
    have := card_filter_add_card_filter_not (s := Ld) (fun r => r = l ∨ d + r = c + l)
    obtain ⟨r, hr⟩ := card_pos.1 (by omega : 0 < #(Ld.filter fun r => ¬ (r = l ∨ d + r = c + l)))
    obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
    push Not at hr2
    exact ⟨l, hl, r, hr1, hr2.1.symm, hr2.2.symm⟩

/-- Counting a leaf list `{t ≤ L : t ∉ E, s + t ∉ B}`. -/
theorem list_card (L s : ℕ) (E B : Finset ℕ) :
    L + 1 ≤ #((range (L + 1)).filter fun t => t ∉ E ∧ s + t ∉ B) + #E +
      #(B.filter fun z => s ≤ z ∧ z ≤ s + L) := by
  have hsub : range (L + 1) ⊆ ((range (L + 1)).filter fun t => t ∉ E ∧ s + t ∉ B) ∪ E ∪
      (B.filter fun z => s ≤ z ∧ z ≤ s + L).image (· - s) := by
    intro t ht
    by_cases h1 : t ∈ E
    · exact mem_union_left _ (mem_union_right _ h1)
    · by_cases h2 : s + t ∈ B
      · refine mem_union_right _ (mem_image.2 ⟨s + t, mem_filter.2 ⟨h2, ?_, ?_⟩, by omega⟩)
        · omega
        · have := mem_range.1 ht; omega
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨ht, h1, h2⟩))
  have := card_le_card hsub
  rw [card_range] at this
  have h3 := card_union_le (((range (L + 1)).filter fun t => t ∉ E ∧ s + t ∉ B) ∪ E)
    ((B.filter fun z => s ≤ z ∧ z ≤ s + L).image (· - s))
  have h4 := card_union_le ((range (L + 1)).filter fun t => t ∉ E ∧ s + t ∉ B) E
  have h5 : #((B.filter fun z => s ≤ z ∧ z ≤ s + L).image (· - s)) ≤
      #(B.filter fun z => s ≤ z ∧ z ≤ s + L) := card_image_le
  omega

theorem filter_union_card (Z E : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    #((Z ∪ E).filter p) ≤ #(Z.filter p) + #(E.filter p) := by
  rw [filter_union]; exact card_union_le _ _


theorem card_Icc_filter_mem (Z : Finset ℕ) (a b : ℕ) :
    #((Icc a b).filter (· ∈ Z)) ≤ #Z := card_le_card fun z hz => (mem_filter.1 hz).2

/-- Lemma `off`, case `1 ∉ Z` (`source/fifth/proof.tex` l.1201–1219). -/
theorem koff_B (k : ℕ) (Z : Finset ℕ) (hk : #Z = k) (h1 : 1 ∉ Z) :
    ∃ v c d l r, KOK Z (k + 2) v c d l r := by
  have hIcc : #(Icc 2 (k + 2)) = k + 1 := by rw [Nat.card_Icc]; omega
  set Pm := (Icc 2 (k + 2)).filter (· ∉ Z) with hPm
  have hPm1 : 1 ≤ #Pm := by
    have h1 : #((Icc 2 (k + 2)).filter (· ∈ Z)) + #Pm = #(Icc 2 (k + 2)) :=
      card_filter_add_card_filter_not _
    have h2 := card_Icc_filter_mem Z 2 (k + 2)
    omega
  have memPm : ∀ t, t ∈ Pm ↔ (2 ≤ t ∧ t ≤ k + 2) ∧ t ∉ Z := fun t => by
    rw [hPm, mem_filter, mem_Icc]
  by_cases hB1 : ∃ c ∈ Pm, ∃ d ∈ Pm, c < d ∧ ∃ z ∈ Z, z ≤ d
  · obtain ⟨c, hc, d, hd, hcd, z, hz, hzd⟩ := hB1
    rw [memPm] at hc hd
    have hLc := list_card (k + 2) c {0} (Z ∪ {1, d})
    have hLd := list_card (k + 2) d {0} (Z ∪ {1, c})
    have a1 := filter_union_card Z {1, d} fun z => c ≤ z ∧ z ≤ c + (k + 2)
    have a2 := filter_union_card Z {1, c} fun z => d ≤ z ∧ z ≤ d + (k + 2)
    have a3 : #(({1, d} : Finset ℕ).filter fun z => c ≤ z ∧ z ≤ c + (k + 2)) ≤ 1 := by
      refine (card_le_card fun t ht => ?_).trans (card_singleton d).le
      simp only [mem_filter, mem_insert, mem_singleton] at ht
      simp only [mem_singleton]; omega
    have a4 : ({1, c} : Finset ℕ).filter (fun z => d ≤ z ∧ z ≤ d + (k + 2)) = ∅ := by
      refine filter_eq_empty_iff.2 fun t ht => ?_
      simp only [mem_insert, mem_singleton] at ht; omega
    have a5 : #(Z.filter fun z => c ≤ z ∧ z ≤ c + (k + 2)) ≤ k := hk ▸ card_filter_le _ _
    have a6 : #(Z.filter fun z => d ≤ z ∧ z ≤ d + (k + 2)) ≤ k - 1 := by
      have : Z.filter (fun z => d ≤ z ∧ z ≤ d + (k + 2)) ⊆ Z.erase z := by
        intro t ht
        obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
        refine mem_erase.2 ⟨fun e => ?_, ht1⟩
        subst e
        exact hd.2 (by rw [show t = d by omega] at ht1; exact ht1)
      have := card_le_card this
      rw [card_erase_of_mem hz] at this; omega
    rw [a4, card_empty] at a2
    rw [card_singleton] at hLc hLd
    obtain ⟨l, hl, r, hr, hlr, hs⟩ := two_lists
      (Lc := (range (k + 2 + 1)).filter fun t => t ∉ ({0} : Finset ℕ) ∧ c + t ∉ Z ∪ {1, d})
      (Ld := (range (k + 2 + 1)).filter fun t => t ∉ ({0} : Finset ℕ) ∧ d + t ∉ Z ∪ {1, c})
      (c := c) (d := d) (by omega) (Or.inr ⟨by omega, by omega⟩)
    simp only [mem_filter, mem_range, mem_singleton, mem_union, mem_insert, not_or] at hl hr
    exact ⟨0, c, d, l, r, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, hlr, by omega, by omega, by omega, by omega, hs,
      by simpa using h1, by simpa using hc.2, by simpa using hd.2, hl.2.2.1, hr.2.2.1⟩⟩
  push Not at hB1
  by_cases h2 : 2 ≤ #Pm
  · -- no guard below the largest permitted value
    have hne : Pm.Nonempty := card_pos.1 (by omega)
    set d := Pm.max' hne with hdd
    have hd : d ∈ Pm := max'_mem Pm hne
    obtain ⟨c, hc, hcd⟩ := exists_mem_ne (by omega : 1 < #Pm) d
    have hcd' : c < d := lt_of_le_of_ne (le_max' Pm c hc) hcd
    have hZd : ∀ z ∈ Z, d < z := fun z hz => by
      by_contra h; exact absurd (hB1 c hc d hd hcd' z hz) (by omega)
    rw [memPm] at hc hd
    obtain ⟨r, hr, hr2⟩ : ∃ r ∈ Icc 2 (k + 2), r + 2 ∉ Z := by
      by_contra hall
      push Not at hall
      have : (Icc 2 (k + 2)).image (· + 2) ⊆ Z := fun t ht => by
        obtain ⟨s, hs, rfl⟩ := mem_image.1 ht; exact hall s hs
      have := card_le_card this
      rw [card_image_of_injective _ (add_left_injective 2), hIcc] at this
      omega
    rw [mem_Icc] at hr
    have hz : ∀ t, t ≤ 3 → t ∉ Z := fun t ht h => by have := hZd t h; omega
    exact ⟨1, 0, 2, 0, r, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      hz 2 (by omega), hz 1 (by omega), hz 3 (by omega), hz 0 (by omega),
      by rwa [add_comm] at hr2⟩⟩
  · -- exactly one permitted value `a` in `[2, L]`
    obtain ⟨a, ha⟩ := card_eq_one.1 (show #Pm = 1 by omega)
    have haP : a ∈ Pm := ha ▸ mem_singleton_self a
    rw [memPm] at haP
    have hsub : (Icc 2 (k + 2)).erase a ⊆ Z := by
      intro t ht
      obtain ⟨hta, ht⟩ := mem_erase.1 ht
      by_contra htZ
      have : t ∈ Pm := mem_filter.2 ⟨ht, htZ⟩
      rw [ha, mem_singleton] at this; exact hta this
    have hZ : Z = (Icc 2 (k + 2)).erase a := by
      symm; refine eq_of_subset_of_card_le hsub ?_
      rw [card_erase_of_mem (mem_Icc.2 haP.1), hIcc, hk]; omega
    have hZm : ∀ t, t ∈ Z ↔ t ≠ a ∧ 2 ≤ t ∧ t ≤ k + 2 := fun t => by
      rw [hZ, mem_erase, mem_Icc]
    by_cases ha2 : a = 2
    · subst ha2
      exact ⟨1, 0, k + 2, 0, 2, ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by rw [hZm]; omega, by rw [hZm]; omega, by rw [hZm]; omega,
        by rw [hZm]; omega, by rw [hZm]; omega⟩⟩
    by_cases hk3 : 3 ≤ k
    · set v := a - 1 with hv
      have hv2 : 2 ≤ v := by omega
      have b0 : #((Icc 2 (k + 2)).erase v) ≥ k := by
        have := pred_card_le_card_erase (s := Icc 2 (k + 2)) (a := v)
        omega
      have b1 : #(((Icc 2 (k + 2)).erase v).erase (v + 1)) ≥ k - 1 := by
        have := pred_card_le_card_erase (s := (Icc 2 (k + 2)).erase v) (a := v + 1)
        omega
      have b2 : #(((Icc 2 (k + 2)).erase v).erase (v - 1)) ≥ k - 1 := by
        have := pred_card_le_card_erase (s := (Icc 2 (k + 2)).erase v) (a := v - 1)
        omega
      obtain ⟨l, hl, r, hr, hlr, hs⟩ := two_lists (Lc := ((Icc 2 (k + 2)).erase v).erase (v + 1))
        (Ld := ((Icc 2 (k + 2)).erase v).erase (v - 1)) (c := k + 1) (d := k + 2) (by omega)
        (Or.inl ⟨by omega, by omega⟩)
      simp only [mem_erase, mem_Icc] at hl hr
      exact ⟨v, k + 1, k + 2, l, r, ⟨by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, hlr, by omega, by omega, by omega,
        by omega, hs, by rw [hZm]; omega, by rw [hZm]; omega, by rw [hZm]; omega,
        by rw [hZm]; omega, by rw [hZm]; omega⟩⟩
    · have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl
      · obtain rfl : a = 3 := by omega
        subst hZ
        exact ⟨3, 0, 3, 0, 2, by constructor <;> decide⟩
      · rcases (show a = 3 ∨ a = 4 by omega) with rfl | rfl
        · subst hZ; exact ⟨4, 2, 4, 1, 3, by constructor <;> decide⟩
        · subst hZ; exact ⟨4, 0, 3, 0, 3, by constructor <;> decide⟩


/-- Lemma `off`, case `1 ∈ Z` (`source/fifth/proof.tex` l.1179–1199). -/
theorem koff_A (k : ℕ) (Z : Finset ℕ) (hk : #Z = k) (h1 : 1 ∈ Z) :
    ∃ v c d l r, KOK Z (k + 2) v c d l r := by
  have hex : ∃ v, 1 ≤ v ∧ v + 1 ∉ Z := by
    obtain ⟨s, hs1, hs2⟩ := exists_nf Z 2
    exact ⟨s - 1, by omega, by rwa [show s - 1 + 1 = s by omega]⟩
  obtain ⟨hv1, hvZ⟩ := Nat.find_spec hex
  set v := Nat.find hex with hvdef
  have hvmin : ∀ w, 1 ≤ w → w < v → w + 1 ∈ Z := fun w hw1 hw2 => by
    by_contra h; exact Nat.find_min hex hw2 ⟨hw1, h⟩
  have hIv : Icc 1 v ⊆ Z := fun t ht => by
    rw [mem_Icc] at ht
    by_cases ht1 : t = 1
    · rw [ht1]; exact h1
    · have := hvmin (t - 1) (by omega) (by omega); rwa [show t - 1 + 1 = t by omega] at this
  have hvk : v ≤ k := by
    have := card_le_card hIv; rw [Nat.card_Icc, hk] at this; omega
  have hwin : ∀ s M, v + 1 ≤ s → #(Z.filter fun z => s ≤ z ∧ z ≤ M) ≤ k - v := by
    intro s M hs
    have hd : Disjoint (Z.filter fun z => s ≤ z ∧ z ≤ M) (Icc 1 v) := by
      rw [disjoint_left]; intro t ht ht'
      have := (mem_filter.1 ht).2.1; have := (mem_Icc.1 ht').2; omega
    have := card_le_card (union_subset (filter_subset (fun z => s ≤ z ∧ z ≤ M) Z) hIv)
    rw [card_union_of_disjoint hd, Nat.card_Icc, hk] at this; omega
  have hIcc : #(Icc 2 (k + 2)) = k + 1 := by rw [Nat.card_Icc]; omega
  set Pos := (Icc 2 (k + 2)).filter (fun x => x + v ∉ Z) with hPosd
  have memPos : ∀ t, t ∈ Pos ↔ (2 ≤ t ∧ t ≤ k + 2) ∧ t + v ∉ Z := fun t => by
    rw [hPosd, mem_filter, mem_Icc]
  have hPos : v + 1 ≤ #Pos := by
    have h1 : #((Icc 2 (k + 2)).filter (fun x => x + v ∈ Z)) + #Pos = #(Icc 2 (k + 2)) :=
      card_filter_add_card_filter_not _
    have h2 : ((Icc 2 (k + 2)).filter (fun x => x + v ∈ Z)).image (· + v) ⊆
        Z.filter fun z => v + 2 ≤ z ∧ z ≤ k + 2 + v := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      rw [mem_Icc] at hx1
      exact mem_filter.2 ⟨hx2, by omega, by omega⟩
    have h3 := card_le_card h2
    rw [card_image_of_injective _ (add_left_injective v)] at h3
    have := hwin (v + 2) (k + 2 + v) (by omega)
    omega
  have hne : Pos.Nonempty := card_pos.1 (by omega)
  set d := Pos.max' hne with hdd
  have hdP : d ∈ Pos := max'_mem Pos hne
  have hne' : (Pos.erase d).Nonempty := card_pos.1 (by rw [card_erase_of_mem hdP]; omega)
  set c := (Pos.erase d).max' hne' with hcd
  have hcP' : c ∈ Pos.erase d := max'_mem _ hne'
  have hcP : c ∈ Pos := mem_of_mem_erase hcP'
  have hcd' : c < d := lt_of_le_of_ne (le_max' Pos c hcP) (ne_of_mem_erase hcP')
  have hcv : v + 1 ≤ c := by
    have hsub : Pos.erase d ⊆ Icc 2 c := fun t ht => by
      have := le_max' _ t ht
      have := ((memPos t).1 (mem_of_mem_erase ht)).1
      rw [mem_Icc]; omega
    have := card_le_card hsub
    rw [card_erase_of_mem hdP, Nat.card_Icc] at this
    omega
  have hmax : ∀ x, x ≤ k + 2 → c < x → x ≠ d → x + v ∈ Z := by
    intro x hx hcx hxd
    by_contra hxZ
    have : x ∈ Pos.erase d := mem_erase.2 ⟨hxd, (memPos x).2 ⟨⟨by omega, hx⟩, hxZ⟩⟩
    have := le_max' _ x this
    omega
  rw [memPos] at hcP hdP
  by_cases hsp : v = 1 ∧ c = 2 ∧ d = 3
  · obtain ⟨ev, ec, ed⟩ := hsp
    have hk1 : 1 ≤ k := by have := hk ▸ card_pos.2 ⟨1, h1⟩; omega
    have hsub : insert 1 (Icc 5 (k + 3)) ⊆ Z := by
      intro t ht
      rcases mem_insert.1 ht with rfl | ht
      · exact h1
      · rw [mem_Icc] at ht
        have := hmax (t - 1) (by omega) (by omega) (by omega)
        rwa [ev, show t - 1 + 1 = t by omega] at this
    have hZ : Z = insert 1 (Icc 5 (k + 3)) := by
      symm; refine eq_of_subset_of_card_le hsub ?_
      rw [card_insert_of_notMem (by simp), Nat.card_Icc, hk]; omega
    have hZm : ∀ t, t ∈ Z ↔ t = 1 ∨ 5 ≤ t ∧ t ≤ k + 3 := fun t => by
      rw [hZ, mem_insert, mem_Icc]
    exact ⟨2, 0, k + 2, 0, 3, ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by rw [hZm]; omega, by rw [hZm]; omega, by rw [hZm]; omega,
      by rw [hZm]; omega, by rw [hZm]; omega⟩⟩
  · have hLc := list_card (k + 2) c {v} (Z ∪ {1 + v, d + v})
    have hLd := list_card (k + 2) d {v} (Z ∪ {1 + v, c + v})
    have a1 := filter_union_card Z {1 + v, d + v} fun z => c ≤ z ∧ z ≤ c + (k + 2)
    have a2 := filter_union_card Z {1 + v, c + v} fun z => d ≤ z ∧ z ≤ d + (k + 2)
    have w1 := hwin c (c + (k + 2)) hcv
    have w2 := hwin d (d + (k + 2)) (by omega)
    have eC : #(({1 + v, d + v} : Finset ℕ).filter fun z => c ≤ z ∧ z ≤ c + (k + 2)) ≤
        if v + 2 ≤ c then 1 else 2 := by
      split_ifs with hc2
      · refine (card_le_card fun t ht => ?_).trans (card_singleton (d + v)).le
        simp only [mem_filter, mem_insert, mem_singleton] at ht
        simp only [mem_singleton]; omega
      · exact (card_filter_le _ _).trans (card_insert_le _ _)
    have eD : #(({1 + v, c + v} : Finset ℕ).filter fun z => d ≤ z ∧ z ≤ d + (k + 2)) ≤
        if c + v < d then 0 else 1 := by
      split_ifs with hc2
      · refine Nat.le_zero.2 (card_eq_zero.2 (filter_eq_empty_iff.2 fun t ht => ?_))
        simp only [mem_insert, mem_singleton] at ht; omega
      · refine (card_le_card fun t ht => ?_).trans (card_singleton (c + v)).le
        simp only [mem_filter, mem_insert, mem_singleton] at ht
        simp only [mem_singleton]; omega
    rw [card_singleton] at hLc hLd
    have hsizes : (2 ≤ #((range (k + 2 + 1)).filter fun t => t ∉ ({v} : Finset ℕ) ∧
          c + t ∉ Z ∪ {1 + v, d + v}) ∧
        2 ≤ #((range (k + 2 + 1)).filter fun t => t ∉ ({v} : Finset ℕ) ∧
          d + t ∉ Z ∪ {1 + v, c + v})) ∨
        (1 ≤ #((range (k + 2 + 1)).filter fun t => t ∉ ({v} : Finset ℕ) ∧
          c + t ∉ Z ∪ {1 + v, d + v}) ∧
        3 ≤ #((range (k + 2 + 1)).filter fun t => t ∉ ({v} : Finset ℕ) ∧
          d + t ∉ Z ∪ {1 + v, c + v})) := by
      split_ifs at eC eD <;> omega
    obtain ⟨l, hl, r, hr, hlr, hs⟩ := two_lists (c := c) (d := d) (by omega) hsizes
    simp only [mem_filter, mem_range, mem_singleton, mem_union, mem_insert, not_or] at hl hr
    exact ⟨v, c, d, l, r, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, hlr, hl.2.2.2.1, hr.2.2.2.1, hl.2.2.2.2, hr.2.2.2.2, hs,
      by rw [add_comm]; exact hvZ, hcP.2, hdP.2, hl.2.2.1, hr.2.2.1⟩⟩

/-- Lemma `off` (`source/fifth/proof.tex` l.1167–1219). -/
theorem koff (Z : Finset ℕ) : ∃ v c d l r, KOK Z (#Z + 2) v c d l r := by
  by_cases h1 : 1 ∈ Z
  · exact koff_A _ Z rfl h1
  · exact koff_B _ Z rfl h1

end KOff

/-! ## Offset insertion of `K` (`source/cut/proof.tex` Lemma `off`, l.205–232) -/

section OffK

variable (T : RTree V) (col : V → Bool)

/-- `K` placed after a prefix with its own side translated by `yb` (root at `yb + 1`) and its
other side by `w`; all its sums are `w + yb + s` with `s` a sum of Lemma `off`. -/
theorem glue_K (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u x : V} {W : Finset V}
    (hW : W ⊆ memb T u) (hx : x ∈ memb T u) (hxW : x ∉ W) (hK : isK T x) {q : ℕ}
    {Z Z0 ZK : Finset ℕ} {X0 Y0 Xo Yo LK v c d l r : ℕ} {p0 : V → ℕ}
    (h0 : FitQ T.par col (piece T u W) u q Z0 X0 Y0 p0) (hk : KOK ZK LK v c d l r) (w yb : ℕ)
    (hX0 : X0 ≤ Xo) (hY0 : Y0 ≤ Yo) (hw : q + 1 ≤ w) (hw2 : 2 ≤ w)
    (hXo : w + LK < q + Xo) (hYo : yb + LK < Yo)
    (h0a : ∀ a ∈ piece T u W, col a ≠ col u → p0 a < yb)
    (h0b : ∀ a ∈ piece T u W, col a = col u → p0 a < w)
    (h0s : ∀ a ∈ piece T u W, a ≠ u →
      p0 a + p0 (T.par a) < w + yb ∧ p0 a + p0 (T.par a) ≠ yb + 1)
    (hZ0 : ∀ z ∈ Z, z < w + yb → z ∈ Z0) (hyZ : yb + 1 ∉ Z)
    (hZK : ∀ z ∈ Z, w + yb ≤ z → z - (w + yb) ∈ ZK) :
    ∃ pos, FitQ T.par col (piece T u (insert x W)) u q Z Xo Yo pos := by
  classical
  obtain ⟨hP0, hP1, hpx, hcx, hd⟩ := memb_data T col hcol hW hx hxW
  obtain ⟨f, hf0, hfi, hfd, hfp⟩ := hK
  simp only [Shp.word, List.length_cons, List.length_nil] at hfd hfi hfp
  have hmem : ∀ a ∈ T.desc x, ∃ j < 6, f j = a := fun a ha => by
    rw [hfd] at ha; obtain ⟨j, hj, rfl⟩ := mem_image.1 ha; exact ⟨j, mem_range.1 hj, rfl⟩
  have hfm : ∀ j < 6, f j ∈ T.desc x := fun j hj => by
    rw [hfd]; exact mem_image_of_mem f (mem_range.2 hj)
  have hinj : ∀ j < 6, ∀ j' < 6, f j = f j' → j = j' := fun j hj j' hj' e =>
    hfi (by simp; omega) (by simp; omega) e
  have par1 : T.par (f 1) = f 0 := hfp 0 (by omega)
  have par2 : T.par (f 2) = f 1 := hfp 1 (by omega)
  have par3 : T.par (f 3) = f 1 := hfp 2 (by omega)
  have par4 : T.par (f 4) = f 2 := hfp 3 (by omega)
  have par5 : T.par (f 5) = f 3 := hfp 4 (by omega)
  have pc : ∀ j, 1 ≤ j → j < 6 → col (T.par (f j)) ≠ col (f j) := fun j h1 h2 =>
    hP1.par_col _ (hfm j h2) (fun e => by rw [← hf0] at e; have := hinj j h2 0 (by omega) e; omega)
  have c0 : col (f 0) = col x := by rw [hf0]
  have c1 : col (f 1) = col u := by
    have := pc 1 le_rfl (by omega); rw [par1, c0] at this; exact bool3 (Ne.symm this) (Ne.symm hcx)
  have c2 : col (f 2) = col x := by
    have := pc 2 (by omega) (by omega); rw [par2, c1] at this
    exact bool3 (Ne.symm this) hcx
  have c3 : col (f 3) = col x := by
    have := pc 3 (by omega) (by omega); rw [par3, c1] at this
    exact bool3 (Ne.symm this) hcx
  have c4 : col (f 4) = col u := by
    have := pc 4 (by omega) (by omega); rw [par4, c2] at this
    exact bool3 (Ne.symm this) (Ne.symm hcx)
  have c5 : col (f 5) = col u := by
    have := pc 5 (by omega) (by omega); rw [par5, c3] at this
    exact bool3 (Ne.symm this) (Ne.symm hcx)
  let sd : ℕ → Bool := fun j => [true, false, true, true, false, false].getD j false
  let g : ℕ → ℕ := fun j => [yb + 1, w + v, yb + c, yb + d, w + l, w + r].getD j 0
  let sg : ℕ → ℕ := fun j => [yb + 1, w + yb + (1 + v), w + yb + (c + v), w + yb + (d + v),
    w + yb + (c + l), w + yb + (d + r)].getD j 0
  have hcolj : ∀ j < 6, col (f j) = if sd j then col x else col u := by
    intro j hj
    interval_cases j <;> simp [sd, c0, c1, c2, c3, c4, c5]
  have hxu : col x ≠ col u := hcx
  let pos : V → ℕ := fun a => if h : ∃ j < 6, f j = a then g (Nat.find h) else p0 a
  have hposf : ∀ j < 6, pos (f j) = g j := by
    intro j hj
    have h : ∃ j' < 6, f j' = f j := ⟨j, hj, rfl⟩
    simp only [pos, dif_pos h]
    congr 1
    have hs := Nat.find_spec h
    exact hinj _ hs.1 _ hj hs.2
  have hpos0 : ∀ a ∈ piece T u W, pos a = p0 a := by
    intro a ha
    have h : ¬ ∃ j < 6, f j = a := fun ⟨j, hj, e⟩ =>
      disjoint_left.1 hd ha (e ▸ hfm j hj)
    simp only [pos, dif_neg h]
  have hu0 : pos u = 0 := by
    rw [hpos0 u hP0.mem, h0.root]
  have hsumj : ∀ j < 6, pos (f j) + pos (T.par (f j)) = sg j := by
    intro j hj
    interval_cases j
    · rw [hf0, hpx, hu0, ← hf0, hposf 0 (by omega)]; simp [g, sg]
    · rw [par1, hposf 1 (by omega), hposf 0 (by omega)]; simp [g, sg]; omega
    · rw [par2, hposf 2 (by omega), hposf 1 (by omega)]; simp [g, sg]; omega
    · rw [par3, hposf 3 (by omega), hposf 1 (by omega)]; simp [g, sg]; omega
    · rw [par4, hposf 4 (by omega), hposf 2 (by omega)]; simp [g, sg]; omega
    · rw [par5, hposf 5 (by omega), hposf 3 (by omega)]; simp [g, sg]; omega
  obtain ⟨hv, hc, hdd, hl, hr, c1', d1', cd, vl, vr, lr, s41, s51, s43, s52, s45, z1, z2, z3, z4,
    z5⟩ := hk
  have kinj : ∀ j < 6, ∀ j' < 6, sd j = sd j' → g j = g j' → j = j' := by
    intro j hj j' hj'
    interval_cases j <;> interval_cases j' <;> simp [sd, g] <;> omega
  have ksum : ∀ j < 6, ∀ j' < 6, sg j = sg j' → j = j' := by
    intro j hj j' hj'
    interval_cases j <;> interval_cases j' <;> simp [sg] <;> omega
  have kZ : ∀ j < 6, sg j ∉ Z := by
    intro j hj hz
    interval_cases j
    · exact hyZ hz
    all_goals
      have := hZK _ hz (by simp only [sg, List.getD_cons_succ, List.getD_cons_zero]; omega)
      simp only [sg, List.getD_cons_succ, List.getD_cons_zero] at this
      first
        | (rw [show w + yb + (1 + v) - (w + yb) = 1 + v by omega] at this; exact z1 this)
        | (rw [show w + yb + (c + v) - (w + yb) = c + v by omega] at this; exact z2 this)
        | (rw [show w + yb + (d + v) - (w + yb) = d + v by omega] at this; exact z3 this)
        | (rw [show w + yb + (c + l) - (w + yb) = c + l by omega] at this; exact z4 this)
        | (rw [show w + yb + (d + r) - (w + yb) = d + r by omega] at this; exact z5 this)
  have krng : ∀ j < 6, (sd j = false → q + 1 ≤ g j ∧ g j < q + Xo) ∧
      (sd j = true → yb ≤ g j ∧ g j < Yo) ∧ (sd j = false → w ≤ g j) := by
    intro j hj
    interval_cases j <;> simp [sd, g] <;> omega
  have ksg : ∀ j < 6, sg j = yb + 1 ∨ w + yb ≤ sg j := by
    intro j hj
    interval_cases j <;> simp [sg]
  rw [piece_insert]
  refine ⟨pos, glue (h0.congr hP0 hpos0) hX0 hY0 (disjoint_left.1 hd hP0.mem) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_⟩
  · intro a ha hau hz
    rw [hpos0 a ha, hpos0 _ (hP0.par_mem a ha hau)] at hz
    exact h0.avoid a ha hau (hZ0 _ hz (h0s a ha hau).1)
  · intro a ha b hb hab hp
    obtain ⟨j, hj, rfl⟩ := hmem a ha
    obtain ⟨j', hj', rfl⟩ := hmem b hb
    rw [hposf j hj, hposf j' hj'] at hp
    rw [hcolj j hj, hcolj j' hj'] at hab
    refine congrArg f (kinj j hj j' hj' ?_ hp)
    cases h1 : sd j <;> cases h2 : sd j' <;>
      simp only [h1, h2, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true] at hab ⊢
    all_goals first | exact hxu hab | exact hxu hab.symm
  · intro a ha b hb hp
    obtain ⟨j, hj, rfl⟩ := hmem a ha
    obtain ⟨j', hj', rfl⟩ := hmem b hb
    rw [hsumj j hj, hsumj j' hj'] at hp
    exact congrArg f (ksum j hj j' hj' hp)
  · intro a ha hac
    obtain ⟨j, hj, rfl⟩ := hmem a ha
    rw [hcolj j hj] at hac
    rw [hposf j hj]
    cases h1 : sd j
    · exact (krng j hj).1 h1
    · simp [h1] at hac; exact absurd hac hxu
  · intro a ha hac
    obtain ⟨j, hj, rfl⟩ := hmem a ha
    rw [hcolj j hj] at hac
    rw [hposf j hj]
    cases h1 : sd j
    · simp [h1] at hac
    · exact ((krng j hj).2.1 h1).2
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := hmem a ha
    rw [hsumj j hj]; exact kZ j hj
  · intro a ha b hb hab
    obtain ⟨j, hj, rfl⟩ := hmem b hb
    rw [hpos0 a ha, hposf j hj]
    rw [hcolj j hj] at hab
    cases h1 : sd j
    · simp only [h1] at hab
      have := h0b a ha hab
      have := (krng j hj).2.2 h1
      omega
    · simp only [h1, if_true] at hab
      have := h0a a ha (by rw [hab]; exact hxu)
      have := ((krng j hj).2.1 h1).1
      omega
  · intro a ha hau b hb
    obtain ⟨j, hj, rfl⟩ := hmem b hb
    rw [hpos0 a ha, hpos0 _ (hP0.par_mem a ha hau), hsumj j hj]
    have := h0s a ha hau
    rcases ksg j hj with e | e <;> omega


/-- `chain_offK` (`source/cut/proof.tex` Lemma `off`, `source/fifth/proof.tex` L17–L18; after the
path-first prefix, `source/zero/proof.tex` l.222–224). -/
theorem chain_offK_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {ex en : Bool} {W : Finset V} {X Y : ℕ} (hW : W ⊆ memb T u) (h : Chain T col ex u W X Y en)
    (hX : 1 ≤ X) {x : V} (hx : x ∈ memb T u) (hxW : x ∉ W) (hK : isK T x) :
    ChainAll T col u (insert x W) (X + 4) (Y + 4) true := by
  have hP0 := piece_isPiece T col hcol u hW
  intro q Z _
  show ∃ pos, FitQ T.par col (piece T u (insert x W)) u q Z (X + 4 + #Z)
    (allow (enH true) Z (Y + 4 + #Z)) pos
  set k := #Z with hk
  set yf : ℕ → ℕ := fun i => pz Z (Y + i + 2) with hyf
  have hyfm : Monotone yf := fun a b hab => by
    have := pz_gap Z (a := Y + a + 2) (b := Y + b + 2) (by omega); simp only [hyf]; omega
  set φ : ℕ → ℕ := fun i => #(Z.filter (· < q + X + i + 1 + (yf i - 1))) with hφ
  have hφm : Monotone φ := fun a b hab => by
    have := hyfm hab
    exact card_le_card (monotone_filter_right _ fun z _ hz => by omega)
  obtain ⟨i, hik, hi⟩ := exists_fixed hφm (k := k) (card_filter_le _ _)
  set w := q + X + i + 1 with hw
  set y := yf i with hy
  obtain ⟨hyZ, hyfree⟩ := pz_spec Z (Y + i + 2)
  change y ∉ Z at hyZ
  change free Z y = Y + i + 2 at hyfree
  have hyge : Y + i + 2 ≤ y := hyfree ▸ free_le Z y
  set yb := y - 1 with hyb
  have hcnt : #(Z.filter (· < w + yb)) = i := hi
  set Z' := insert y (Z.filter (· < w + yb)) with hZ'
  have hZ'c : #Z' = i + 1 := by
    rw [hZ', card_insert_of_notMem (by simp [hyZ]), hcnt]
  -- the prefix at `i + 1` exclusions (the path substitute is never needed: marker `≥ 3`)
  obtain ⟨p0, h0⟩ : ∃ p0, FitQ T.par col (piece T u W) u q Z' (X + #Z')
      (allow (enH en) Z' (Y + #Z')) p0 := by
    by_cases hex : ex = true ∧ q = 0 ∧ Z' = {2}
    · obtain ⟨hex, hq, hZ2⟩ := hex
      rcases h.2 hex with ⟨p, hp⟩ | ⟨hY1, -⟩
      · refine ⟨p, ?_⟩; rw [hq, hZ2]; simpa using hp
      · exfalso
        have : y ∈ Z' := mem_insert_self _ _
        rw [hZ2, mem_singleton] at this
        omega
    · exact h.1 q Z' ⟨by omega, fun he hq => hex ⟨he, hq.1, hq.2⟩⟩
  rw [hZ'c] at h0
  have hA' : allow (enH en) Z' (Y + (i + 1)) ≤ yb := by
    refine Nat.find_min' _ ?_
    have h1 : #(Z'.filter (· < yb)) ≤ #(Z.filter (· < yb)) := by
      refine card_le_card fun z hz => ?_
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      rcases mem_insert.1 hz1 with rfl | hz1
      · omega
      · exact mem_filter.2 ⟨(mem_filter.1 hz1).1, hz2⟩
    have h2 := free_add_card Z yb
    have h3 := free_succ Z yb
    rw [show yb + 1 = y by omega] at h3
    have h4 : enH en #(Z'.filter (· < yb)) ≤ #(Z'.filter (· < yb)) := by
      cases en <;> simp [enH, SevenFifths.h2]
    split_ifs at h3 <;> omega
  set ZK := (Z.filter (w + yb ≤ ·)).image (· - (w + yb)) with hZK
  have hZKc : #ZK ≤ k - i := by
    have h3 := card_lt_add_ge Z (w + yb)
    have h4 : #ZK ≤ #(Z.filter (w + yb ≤ ·)) := card_image_le
    omega
  obtain ⟨v, c, d, l, r, hkk⟩ := koff ZK
  have hLout : y + (k - i) + 1 < allow (enH true) Z (Y + 4 + k) := by
    by_contra hle
    push Not at hle
    have hs : Y + 4 + k + #(Z.filter (· < allow (enH true) Z (Y + 4 + k))) ≤
        allow (enH true) Z (Y + 4 + k) := allow_spec (enH true) Z (Y + 4 + k)
    have e1 := free_add_card Z (allow (enH true) Z (Y + 4 + k))
    have e2 := free_mono Z hle
    have e3 := free_add_le Z (y + 1) (k - i)
    have e4 := free_succ Z y
    rw [if_neg hyZ] at e4
    rw [show y + 1 + (k - i) = y + (k - i) + 1 by omega] at e3
    omega
  refine glue_K T col hcol hW hx hxW hK h0 hkk w yb (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun a ha hc => ?_) (fun a ha hc => ?_) (fun a ha hau => ⟨?_, ?_⟩)
    (fun z hz hz' => ?_) (by rw [show yb + 1 = y by omega]; exact hyZ) (fun z hz hz' => ?_)
  · have := h0.lt2 a ha hc; omega
  · by_cases hau : a = u
    · rw [hau, h0.root]; omega
    · have := h0.mid a ha hc hau; omega
  · have := h0.sum_le col hP0 (by omega) ha hau; omega
  · intro e
    exact h0.avoid a ha hau (by rw [e, show yb + 1 = y by omega]; exact mem_insert_self _ _)
  · exact mem_insert_of_mem (mem_filter.2 ⟨hz, hz'⟩)
  · exact mem_image.2 ⟨z, mem_filter.2 ⟨hz, hz'⟩, rfl⟩

end OffK

/-! ## The path-first prefix (`source/fifth/proof.tex` L19, l.1253–1280) -/

section PathFirst

/-- Positions `a, c, b, d` of the path after the root (`a, b` on the second side): `a, b ≤ k`,
`c, d ∈ [q+1, q+k+2]`, distinct sums `a, a+c, c+b, b+d` outside `Z`. -/
structure POK (Z : Finset ℕ) (q k a c b d : ℕ) : Prop where
  ha : a ≤ k
  hb : b ≤ k
  ab : a ≠ b
  hc : q + 1 ≤ c ∧ c ≤ q + k + 2
  hd : q + 1 ≤ d ∧ d ≤ q + k + 2
  cd : c ≠ d
  s12 : a ≠ a + c
  s13 : a ≠ c + b
  s14 : a ≠ b + d
  s23 : a + c ≠ c + b
  s24 : a + c ≠ b + d
  s34 : c + b ≠ b + d
  z1 : a ∉ Z
  z2 : a + c ∉ Z
  z3 : c + b ∉ Z
  z4 : b + d ∉ Z

theorem div_gap {x y m : ℕ} (hm : 0 < m) (hxy : x ≤ y) (h : x / m = y / m) : y - x < m := by
  have h1 := Nat.div_add_mod x m
  have h2 := Nat.div_add_mod y m
  have h3 := Nat.mod_lt x hm
  have h4 := Nat.mod_lt y hm
  rw [h] at h1
  generalize m * (y / m) = P at h1 h2
  omega

/-- Guards in a window above `a` when `[0, a) ⊆ Z`. -/
theorem window_count {Z : Finset ℕ} {a : ℕ} (hlow : ∀ t < a, t ∈ Z) (s n : ℕ) (hs : a ≤ s) :
    n ≤ #((Icc s (s + n - 1)).filter (· ∉ Z)) + (#Z - a) := by
  have h1 : #((Icc s (s + n - 1)).filter (· ∈ Z)) + #((Icc s (s + n - 1)).filter (· ∉ Z)) =
      #(Icc s (s + n - 1)) := card_filter_add_card_filter_not _
  have hd : Disjoint ((Icc s (s + n - 1)).filter (· ∈ Z)) (range a) := by
    rw [disjoint_left]; intro t ht ht'
    have := (mem_Icc.1 (mem_filter.1 ht).1).1; have := mem_range.1 ht'; omega
  have h2 := card_le_card (union_subset (fun t ht => (mem_filter.1 ht).2)
    (fun t ht => hlow t (mem_range.1 ht)) : (Icc s (s + n - 1)).filter (· ∈ Z) ∪ range a ⊆ Z)
  rw [card_union_of_disjoint hd, card_range] at h2
  have h3 : #(Icc s (s + n - 1)) + 1 ≥ n := by rw [Nat.card_Icc]; omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  · have : #(Icc s (s + n - 1)) = n := by rw [Nat.card_Icc]; omega
    omega

/-- The path placement of fifth L19, l.1262–1279 (all `q`, `k ≥ 1` guards, except `q = 0`,
`Z = {2}`). -/
theorem path_place (q : ℕ) (Z : Finset ℕ) (hk : 1 ≤ #Z) (hex : ¬ (q = 0 ∧ Z = {2})) :
    ∃ a c b d, POK Z q #Z a c b d := by
  obtain ⟨k, hkd⟩ : ∃ k, #Z = k := ⟨_, rfl⟩
  rw [hkd]
  rw [hkd] at hk
  have hexa : ∃ a, a ∉ Z := ⟨_, (Nat.find_spec (exists_nf Z 0)).2⟩
  obtain ⟨a, haZ, hlow⟩ : ∃ a, a ∉ Z ∧ ∀ t < a, t ∈ Z :=
    ⟨Nat.find hexa, Nat.find_spec hexa, fun t ht => by by_contra h; exact Nat.find_min hexa ht h⟩
  have hak : a ≤ k := by
    have := card_le_card (fun t ht => hlow t (mem_range.1 ht) : range a ⊆ Z)
    rw [card_range] at this; omega
  by_cases hak' : a = k
  · -- `Z = [0, k)`
    have hZ : ∀ t, t ∈ Z ↔ t < k := by
      intro t
      have hsub : range a ⊆ Z := fun t ht => hlow t (mem_range.1 ht)
      have heq : range a = Z := eq_of_subset_of_card_le hsub (by rw [card_range]; omega)
      rw [← heq, mem_range, hak']
    exact ⟨k, q + k + 2, k - 1, q + k + 1, ⟨le_rfl, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by rw [hZ]; omega, by rw [hZ]; omega, by rw [hZ]; omega, by rw [hZ]; omega⟩⟩
  have hak2 : a < k := by omega
  obtain ⟨S, hS⟩ : ∃ S, S = (Icc (a + q + 1) (a + q + 1 + (k + 2) - 1)).filter (· ∉ Z) :=
    ⟨_, rfl⟩
  have hSc : a + 2 ≤ #S := by
    have := window_count hlow (a + q + 1) (k + 2) (by omega); rw [← hS, hkd] at this; omega
  have memS : ∀ t, t ∈ S ↔ (a + q + 1 ≤ t ∧ t ≤ a + q + k + 2) ∧ t ∉ Z := fun t => by
    rw [hS, mem_filter, mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, by omega⟩, h3⟩
  -- a second-side choice `b` given two sums `u < v` (`c = u - a`, `b = a + v - u`)
  have finish : ∀ u v, u ∈ S → v ∈ S → u < v → v - u ≤ k - a → 0 < a →
      ∃ a c b d, POK Z q k a c b d := by
    intro u v hu hv huv hgap ha0
    rw [memS] at hu hv
    obtain ⟨b, hb⟩ : ∃ b, b = a + (v - u) := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = (Icc (b + q + 1) (b + q + 1 + (k + 2) - 1)).filter (· ∉ Z) :=
      ⟨_, rfl⟩
    have hDc : a + 2 ≤ #D := by
      have := window_count hlow (b + q + 1) (k + 2) (by omega); rw [← hD, hkd] at this; omega
    obtain ⟨s, hs, hsu, hsv⟩ : ∃ s ∈ D, s ≠ u ∧ s ≠ v := by
      have := card_le_card (fun t (ht : t ∈ D) => show t ∈ insert u ({v} : Finset ℕ) ∪
        D.filter (fun t => t ≠ u ∧ t ≠ v) by
          by_cases h1 : t = u
          · exact mem_union_left _ (by simp [h1])
          · by_cases h2 : t = v
            · exact mem_union_left _ (by simp [h2])
            · exact mem_union_right _ (mem_filter.2 ⟨ht, h1, h2⟩))
      have h2 := card_union_le (insert u ({v} : Finset ℕ)) (D.filter fun t => t ≠ u ∧ t ≠ v)
      have h3 := card_insert_le u ({v} : Finset ℕ)
      rw [card_singleton] at h3
      obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < #(D.filter fun t => t ≠ u ∧ t ≠ v))
      exact ⟨s, (mem_filter.1 hs).1, (mem_filter.1 hs).2⟩
    rw [hD, mem_filter, mem_Icc] at hs
    refine ⟨a, u - a, b, s - b, ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, haZ, ?_, ?_, ?_⟩⟩
    · rw [show a + (u - a) = u by omega]; exact hu.2
    · rw [show u - a + b = v by omega]; exact hv.2
    · rw [show b + (s - b) = s by omega]; exact hs.2
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · -- `a = 0`: the first two permitted sums
    have hne : S.Nonempty := card_pos.1 (by omega)
    set u := S.min' hne with hu
    have huS : u ∈ S := min'_mem S hne
    have hne' : (S.erase u).Nonempty := card_pos.1 (by rw [card_erase_of_mem huS]; omega)
    set v := (S.erase u).min' hne' with hv
    have hvS' : v ∈ S.erase u := min'_mem _ hne'
    have hvS : v ∈ S := mem_of_mem_erase hvS'
    have huv : u < v := lt_of_le_of_ne (min'_le S v hvS) (Ne.symm (ne_of_mem_erase hvS'))
    have hbetween : ∀ t, u < t → t < v → t ∉ S := fun t h1 h2 htS => by
      have : v ≤ t := by rw [hv]; exact min'_le (S.erase u) t (mem_erase.2 ⟨by omega, htS⟩)
      omega
    have hbelow : ∀ t ∈ S, u ≤ t := fun t ht => min'_le S t ht
    rw [memS] at huS hvS
    by_cases hgap : v - u ≤ k
    · -- a third permitted sum above both, at most `q + k + 3`
      obtain ⟨S3, hS3⟩ : ∃ S3, S3 = (Icc (q + 1) (q + 1 + (k + 3) - 1)).filter (· ∉ Z) :=
        ⟨_, rfl⟩
      have hS3c : 3 ≤ #S3 := by
        have := window_count hlow (q + 1) (k + 3) (by omega); rw [← hS3, hkd] at this; omega
      obtain ⟨s, hs, hsu, hsv⟩ : ∃ s ∈ S3, s ≠ u ∧ s ≠ v := by
        have := card_le_card (fun t (ht : t ∈ S3) => show t ∈ insert u ({v} : Finset ℕ) ∪
          S3.filter (fun t => t ≠ u ∧ t ≠ v) by
            by_cases h1 : t = u
            · exact mem_union_left _ (by simp [h1])
            · by_cases h2 : t = v
              · exact mem_union_left _ (by simp [h2])
              · exact mem_union_right _ (mem_filter.2 ⟨ht, h1, h2⟩))
        have h2 := card_union_le (insert u ({v} : Finset ℕ)) (S3.filter fun t => t ≠ u ∧ t ≠ v)
        have h3 := card_insert_le u ({v} : Finset ℕ)
        rw [card_singleton] at h3
        obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < #(S3.filter fun t => t ≠ u ∧ t ≠ v))
        exact ⟨s, (mem_filter.1 hs).1, (mem_filter.1 hs).2⟩
      rw [hS3, mem_filter, mem_Icc] at hs
      have hsv' : v < s := by
        by_contra hle
        have hsS : s ∈ S := (memS s).2 ⟨by omega, hs.2⟩
        have := hbelow s hsS
        exact hbetween s (by omega) (by omega) hsS
      refine ⟨0, u, v - u, s - (v - u), ⟨by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by rw [← ha0]; exact haZ, by simpa using huS.2, ?_, ?_⟩⟩
      · rw [show u + (v - u) = v by omega]; exact hvS.2
      · rw [show v - u + (s - (v - u)) = s by omega]; exact hs.2
    · -- the outstanding case `Z = [q+2, q+k+1]`
      have hsub : Icc (q + 2) (q + k + 1) ⊆ Z := by
        intro t ht
        rw [mem_Icc] at ht
        by_contra htZ
        exact hbetween t (by omega) (by omega) ((memS t).2 ⟨by omega, htZ⟩)
      have hZ : Icc (q + 2) (q + k + 1) = Z :=
        eq_of_subset_of_card_le hsub (by rw [Nat.card_Icc]; omega)
      have hZm : ∀ t, t ∈ Z ↔ q + 2 ≤ t ∧ t ≤ q + k + 1 := fun t => by rw [← hZ, mem_Icc]
      by_cases hq : 0 < q
      · exact ⟨1, q + k + 2, 0, q + 1, ⟨by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by rw [hZm]; omega, by rw [hZm]; omega, by rw [hZm]; omega, by rw [hZm]; omega⟩⟩
      · have hq0 : q = 0 := by omega
        have hk2 : 2 ≤ k := by
          by_contra hk1
          apply hex
          refine ⟨hq0, ?_⟩
          rw [← hZ, hq0, show k = 1 by omega]; rfl
        exact ⟨1, k + 1, 2, k + 2, ⟨by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by rw [hZm]; omega, by rw [hZm]; omega, by rw [hZm]; omega, by rw [hZm]; omega⟩⟩
  · -- `0 < a < k`: two permitted sums at gap at most `k - a` (pigeonhole on blocks)
    have hm : 0 < k - a + 1 := by omega
    have hmaps : ∀ t ∈ S, (t - (a + q + 1)) / (k - a + 1) ∈ range (a + 1) := by
      intro t ht
      rw [memS] at ht
      rw [mem_range, Nat.div_lt_iff_lt_mul hm]
      obtain ⟨m, hm'⟩ : ∃ m, k = a + m := ⟨k - a, by omega⟩
      have e1 : k - a + 1 = m + 1 := by omega
      rw [e1]
      have : 1 * 1 ≤ a * m := Nat.mul_le_mul (by omega) (by omega)
      have e2 : (a + 1) * (m + 1) = a * m + a + m + 1 := by ring
      rw [e2]
      omega
    obtain ⟨t1, ht1, t2, ht2, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (by rw [card_range]; omega) hmaps
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := div_gap hm (by have := (memS t1).1 ht1; have := (memS t2).1 ht2; omega) heq
      exact finish t1 t2 ht1 ht2 hlt
        (by have := (memS t1).1 ht1; have := (memS t2).1 ht2; omega) ha0
    · have := div_gap hm (by have := (memS t1).1 ht1; have := (memS t2).1 ht2; omega) heq.symm
      exact finish t2 t1 ht2 ht1 hlt
        (by have := (memS t1).1 ht1; have := (memS t2).1 ht2; omega) ha0

end PathFirst

section PathPiece

open Classical

variable (T : RTree V) (col : V → Bool)

theorem piece_J {u x : V} (hJ : JType T u) (ht : tLv T u = 0) :
    piece T u {x} = insert u (T.desc x) := by
  ext v
  rw [mem_piece, mem_shortT, mem_insert]
  simp only [mem_singleton, exists_eq_left]
  constructor
  · rintro ((rfl | ⟨c, hc, h3, hv⟩) | hv)
    · exact Or.inl rfl
    · exfalso
      have : 0 < tLv T u := card_pos.2 ⟨c, mem_filter.2 ⟨hc, hJ c hc h3⟩⟩
      omega
    · exact Or.inr hv
  · rintro (rfl | hv)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr hv

/-- An explicit placement of `u` followed by a path `x = f 0, f 1, f 2, f 3` at positions
`0, a, c, b, d`. -/
theorem path_fit (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u x : V} (hx : x ∈ memb T u)
    (hs : isP T x) {q X Y : ℕ} {Z : Finset ℕ} {a c b d : ℕ} (hab : a ≠ b) (hcd : c ≠ d)
    (ha : a < Y) (hb : b < Y) (hc : q + 1 ≤ c ∧ c < q + X) (hd : q + 1 ≤ d ∧ d < q + X)
    (s12 : a ≠ a + c) (s13 : a ≠ c + b) (s14 : a ≠ b + d) (s23 : a + c ≠ c + b)
    (s24 : a + c ≠ b + d) (s34 : c + b ≠ b + d)
    (z1 : a ∉ Z) (z2 : a + c ∉ Z) (z3 : c + b ∉ Z) (z4 : b + d ∉ Z) :
    ∃ pos, FitQ T.par col (insert u (T.desc x)) u q Z X Y pos ∧
      (∀ v ∈ insert u (T.desc x), col v ≠ col u → pos v = a ∨ pos v = b) ∧
      ∀ v ∈ insert u (T.desc x), v ≠ u → pos v + pos (T.par v) = a ∨
        pos v + pos (T.par v) = a + c ∨ pos v + pos (T.par v) = c + b ∨
        pos v + pos (T.par v) = b + d := by
  obtain ⟨hpx, hxr⟩ := memb_par T hx
  have hP1 := RTree.desc_piece (T := T) col hcol x
  have hux : u ∉ T.desc x := RTree.not_mem_desc_ch ((mem_memb T).1 hx).1
  have hcx : col x ≠ col u := by have := hcol x hxr; rw [hpx] at this; exact Ne.symm this
  obtain ⟨f, hf0, hfi, hfd, hfp⟩ := hs
  simp only [Shp.word, List.length_cons, List.length_nil] at hfd hfi hfp
  have hmem : ∀ v ∈ T.desc x, ∃ j < 4, f j = v := fun v hv => by
    rw [hfd] at hv; obtain ⟨j, hj, rfl⟩ := mem_image.1 hv; exact ⟨j, mem_range.1 hj, rfl⟩
  have hfm : ∀ j < 4, f j ∈ T.desc x := fun j hj => by
    rw [hfd]; exact mem_image_of_mem f (mem_range.2 hj)
  have hinj : ∀ j < 4, ∀ j' < 4, f j = f j' → j = j' := fun j hj j' hj' e =>
    hfi (by simp; omega) (by simp; omega) e
  have par1 : T.par (f 1) = f 0 := hfp 0 (by omega)
  have par2 : T.par (f 2) = f 1 := hfp 1 (by omega)
  have par3 : T.par (f 3) = f 2 := hfp 2 (by omega)
  have pc : ∀ j, 1 ≤ j → j < 4 → col (T.par (f j)) ≠ col (f j) := fun j h1 h2 =>
    hP1.par_col _ (hfm j h2) (fun e => by rw [← hf0] at e; have := hinj j h2 0 (by omega) e; omega)
  have c0 : col (f 0) = col x := by rw [hf0]
  have c1 : col (f 1) = col u := by
    have := pc 1 le_rfl (by omega); rw [par1, c0] at this; exact bool3 (Ne.symm this) (Ne.symm hcx)
  have c2 : col (f 2) = col x := by
    have := pc 2 (by omega) (by omega); rw [par2, c1] at this; exact bool3 (Ne.symm this) hcx
  have c3 : col (f 3) = col u := by
    have := pc 3 (by omega) (by omega); rw [par3, c2] at this
    exact bool3 (Ne.symm this) (Ne.symm hcx)
  let sd : ℕ → Bool := fun j => [true, false, true, false].getD j false
  let g : ℕ → ℕ := fun j => [a, c, b, d].getD j 0
  let sg : ℕ → ℕ := fun j => [a, a + c, c + b, b + d].getD j 0
  have hcolj : ∀ j < 4, col (f j) = if sd j then col x else col u := by
    intro j hj
    interval_cases j <;> simp [sd, c0, c1, c2, c3]
  let pos : V → ℕ := fun v => if v = u then 0 else
    if h : ∃ j < 4, f j = v then g (Nat.find h) else 0
  have hposf : ∀ j < 4, pos (f j) = g j := by
    intro j hj
    have hne : f j ≠ u := fun e => hux (e ▸ hfm j hj)
    have h : ∃ j' < 4, f j' = f j := ⟨j, hj, rfl⟩
    simp only [pos, if_neg hne, dif_pos h]
    congr 1
    have hs := Nat.find_spec h
    exact hinj _ hs.1 _ hj hs.2
  have hu0 : pos u = 0 := by simp [pos]
  have hsumj : ∀ j < 4, pos (f j) + pos (T.par (f j)) = sg j := by
    intro j hj
    interval_cases j
    · rw [hf0, hpx, hu0, ← hf0, hposf 0 (by omega)]; simp [g, sg]
    · rw [par1, hposf 1 (by omega), hposf 0 (by omega)]; simp [g, sg]; omega
    · rw [par2, hposf 2 (by omega), hposf 1 (by omega)]; simp [g, sg]; omega
    · rw [par3, hposf 3 (by omega), hposf 2 (by omega)]; simp [g, sg]; omega
  have kinj : ∀ j < 4, ∀ j' < 4, sd j = sd j' → g j = g j' → j = j' := by
    intro j hj j' hj'
    interval_cases j <;> interval_cases j' <;> simp [sd, g] <;> omega
  have ksum : ∀ j < 4, ∀ j' < 4, sg j = sg j' → j = j' := by
    intro j hj j' hj'
    interval_cases j <;> interval_cases j' <;> simp [sg] <;> omega
  have kZ : ∀ j < 4, sg j ∉ Z := by
    intro j hj
    interval_cases j <;> simpa [sg]
  have krng : ∀ j < 4, (sd j = false → q + 1 ≤ g j ∧ g j < q + X) ∧ (sd j = true → g j < Y) := by
    intro j hj
    interval_cases j <;> simp [sd, g] <;> omega
  have hcases : ∀ v ∈ insert u (T.desc x), v = u ∨ ∃ j < 4, f j = v := fun v hv => by
    rcases mem_insert.1 hv with rfl | hv
    · exact Or.inl rfl
    · exact Or.inr (hmem v hv)
  have hfu : ∀ j < 4, f j ≠ u := fun j hj e => hux (e ▸ hfm j hj)
  have hside : ∀ j < 4, col (f j) = col u ↔ sd j = false := by
    intro j hj
    rw [hcolj j hj]
    cases sd j <;> simp [hcx]
  refine ⟨pos, ⟨hu0, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v hv w hw hvw hp
    rcases hcases v hv with rfl | ⟨j, hj, rfl⟩ <;> rcases hcases w hw with rfl | ⟨j', hj', rfl⟩
    · rfl
    · exfalso
      have := (hside j' hj').1 hvw.symm
      rw [hu0, hposf j' hj'] at hp
      have := ((krng j' hj').1 this).1; omega
    · exfalso
      have := (hside j hj).1 hvw
      rw [hu0, hposf j hj] at hp
      have := ((krng j hj).1 this).1; omega
    · rw [hposf j hj, hposf j' hj'] at hp
      rw [hcolj j hj, hcolj j' hj'] at hvw
      refine congrArg f (kinj j hj j' hj' ?_ hp)
      cases h1 : sd j <;> cases h2 : sd j' <;>
        simp only [h1, h2, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true] at hvw ⊢
      all_goals first | exact hcx hvw | exact hcx hvw.symm
  · intro v hv hvc hvu
    rcases hcases v hv with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hvu
    · rw [hposf j hj]; exact (krng j hj).1 ((hside j hj).1 hvc)
  · intro v hv hvc
    rcases hcases v hv with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hvc
    · rw [hposf j hj]
      have : sd j = true := by
        by_contra h; exact hvc ((hside j hj).2 (by simpa using h))
      exact (krng j hj).2 this
  · intro v hv w hw hvu hwu hp
    rcases hcases v hv with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hvu
    rcases hcases w hw with rfl | ⟨j', hj', rfl⟩
    · exact absurd rfl hwu
    rw [hsumj j hj, hsumj j' hj'] at hp
    exact congrArg f (ksum j hj j' hj' hp)
  · intro v hv hvu
    rcases hcases v hv with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hvu
    rw [hsumj j hj]; exact kZ j hj
  · intro v hv hvc
    rcases hcases v hv with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hvc
    rw [hposf j hj]
    have : sd j = true := by
      by_contra h; exact hvc ((hside j hj).2 (by simpa using h))
    interval_cases j
    · exact Or.inl rfl
    · exact absurd this (by decide)
    · exact Or.inr rfl
    · exact absurd this (by decide)
  · intro v hv hvu
    rcases hcases v hv with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hvu
    rw [hsumj j hj]
    interval_cases j <;> simp [sg]

/-- `chain_Jpath` (`source/fifth/proof.tex` L19, l.1253–1303). -/
theorem chain_Jpath_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hJ : JType T u) (ht : tLv T u = 0) {x : V} (hx : x ∈ memb T u) (hs : isP T x) :
    Chain T col true u {x} 3 1 false := by
  rw [Chain, piece_J T hJ ht]
  refine ⟨fun q Z hqZ => ?_, fun _ => Or.inr ⟨le_rfl, ?_⟩⟩
  · obtain ⟨a, c, b, d, hp⟩ := path_place q Z hqZ.1 (hqZ.2 rfl)
    have hY : 1 + #Z ≤ allow (enH false) Z (1 + #Z) := le_allow _ _ _
    obtain ⟨pos, hpos, -, -⟩ := path_fit T col hcol hx hs (X := 3 + #Z) (Y := allow (enH false) Z (1 + #Z))
      hp.ab hp.cd (by have := hp.ha; omega) (by have := hp.hb; omega)
      ⟨hp.hc.1, by have := hp.hc.2; omega⟩ ⟨hp.hd.1, by have := hp.hd.2; omega⟩
      hp.s12 hp.s13 hp.s14 hp.s23 hp.s24 hp.s34 hp.z1 hp.z2 hp.z3 hp.z4
    exact ⟨pos, hpos⟩
  · rw [piece_J T hJ ht]
    obtain ⟨pos, hpos, h2nd, hsum⟩ := path_fit T col hcol hx hs (q := 0) (X := 3 + 1) (Y := 1 + 2)
      (Z := {1}) (a := 0) (c := 2) (b := 2) (d := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨pos, hpos, fun v hv hc => ?_, fun v hv hvu => ?_⟩
    · rcases h2nd v hv hc with h | h <;> omega
    · rcases hsum v hv hvu with h | h | h | h <;> omega

end PathPiece

end SevenFifths
