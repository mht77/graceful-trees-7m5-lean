import SFPlArmT

/-!
# The compressed arm test with several guards

`core2`, `armFit2`: as `Sk.core`, `armFit`, with `#G ≤ 1` replaced by: the guards that can
remove a leaf candidate (at least `NN + q`, outside `G0`, below `a + b + q`) number at most the
slack `sl`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

open Arm

namespace Sk

variable (s : Sk)

theorem core2 {G0 : List ℕ} {W H sl e : ℕ} (hF : s.F G0 W H sl e) (q : ℕ) (G : Finset ℕ)
    (hG1 : #(G.filter fun z => s.NN + q ≤ z ∧ z - q ∉ G0 ∧ z < s.a + s.b + q) ≤ sl) (hG : ∀ z ∈ G, s.Gd G0 sl q z) {D : ℕ} (hD : D = s.C + e) {lc : ℕ → ℕ}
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
      rw [← List.toFinset_card_of_nodup ((hFnd l).filter _)]
      refine le_trans (card_le_card_of_injOn (fun y => y + s.xA (lc l) + q) (fun y hy => ?_)
        (fun a _ b _ e => by simp only at e; omega)) hG1
      simp only [Finset.mem_coe, List.mem_toFinset] at hy
      simp only [F, p0, p1, List.mem_filter, List.mem_range'_1,
        Bool.not_eq_true', decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hy
      obtain ⟨⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩ := hy
      simp only [Finset.mem_coe, Finset.mem_filter]
      refine ⟨hy4, by omega, fun h => hy3 (s.mem_U (Or.inr (Or.inr ?_))), by omega⟩
      rwa [show y + s.xA (lc l) + q - q = y + s.xA (lc l) by omega] at h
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

end Sk

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

theorem armFit2 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    (hW : W ⊆ memb T u) (hP : ∀ x ∈ W, isP T x) (s : Sk) {G0 : List ℕ} {Wl Hl sl e : ℕ}
    (hF : s.F G0 Wl Hl sl e) (ht : s.tchk = true) (hr : s.r = #W)
    (htl : tLv T u = s.t) (hty : (pars T u).val.map (tyT T) = (s.tys : Multiset (ℕ × ℕ)))
    (hD : #(fLv T u) = #(cents T u) + e)
    (q : ℕ) (G : Finset ℕ) (hG1 : #(G.filter fun z => s.NN + q ≤ z ∧ z - q ∉ G0 ∧ z < s.a + s.b + q) ≤ sl) (hG : ∀ z ∈ G, s.Gd G0 sl q z) :
    ∃ pos, FitQ T.par col (piece T u W) u q G Wl Hl pos := by
  simp only [Sk.tchk, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨hks, hts⟩ := ht
  rw [← Sk.keys_eq] at hks
  rw [← Sk.tys_eq] at hts
  -- parents
  have hPe : IsEnum (pars T u) (arP T u) := enumOf_enum _ _
  have hPm : ∀ v ∈ pars T u, ∀ w ∈ pars T u, toLex (tyT T v) < toLex (tyT T w) →
      arP T u v < arP T u w := fun v hv w hw h => enumOf_lt hv hw h
  have hMP : (pars T u).val.map (fun c => toLex (tyT T c)) = ((s.tys.map toLex : List _) : Multiset _) := by
    rw [← Multiset.map_coe, ← hty, Multiset.map_map]; rfl
  have htysl : s.tys.length = s.L := by simp [Sk.tys]
  have hcP : #(pars T u) = s.L := by
    have := congrArg Multiset.card hty
    simp only [Multiset.card_map, Multiset.coe_card, htysl] at this
    exact this
  have hPk : ∀ p ∈ pars T u, arP T u p < s.L ∧ s.tyA (arP T u p) = tyT T p := by
    intro p hp
    obtain ⟨h1, h2⟩ := key_at hPe hPm hts hMP hp
    simp only [List.length_map, htysl] at h1
    refine ⟨h1, ?_⟩
    simp only [List.getElem_map, Sk.tys, List.getElem_range] at h2
    exact toLex_inj.1 h2
  -- grandchildren
  have hGe : IsEnum (gS T u) (arG T u) := enumOf_enum _ _
  have hGm : ∀ v ∈ gS T u, ∀ w ∈ gS T u, 2 * arP T u (T.par v) + flg T v <
      2 * arP T u (T.par w) + flg T w → arG T u v < arG T u w := fun v hv w hw h => enumOf_lt hv hw h
  have hkey : ∀ k < s.N, s.key k < 2 * s.L := fun k hk => by
    have := (hF.x1 k hk).2.2.1; unfold Sk.key; split_ifs <;> omega
  have hMG : (gS T u).val.map (fun g => 2 * arP T u (T.par g) + flg T g) = (s.keys : Multiset ℕ) := by
    ext x
    rw [Multiset.count_map, Multiset.coe_count]
    by_cases hx : x / 2 < s.L
    · obtain ⟨p, hp, hpx⟩ := hPe.surj (hcP ▸ hx)
      have hset : (gS T u).val.filter (fun g => x = 2 * arP T u (T.par g) + flg T g) =
          ((T.ch p).filter fun g => flg T g = x % 2).val := by
        rw [← Finset.filter_val]
        congr 1
        ext g
        simp only [mem_filter]
        constructor
        · rintro ⟨hg, hgx⟩
          obtain ⟨hpg, hgc, -⟩ := gS_par T hg
          have := flg_le T g
          have he : arP T u (T.par g) = arP T u p := by omega
          have := hPe.inj _ hpg _ hp he
          rw [← this]; exact ⟨hgc, by omega⟩
        · rintro ⟨hg, hgx⟩
          refine ⟨pars_gS T hp hg, ?_⟩
          rw [ch_par T hg]; have := flg_le T g; omega
      rw [hset]
      show #((T.ch p).filter fun g => flg T g = x % 2) = s.keys.count x
      have h1 := congrArg Prod.fst (hPk p hp).2
      have h2 := congrArg Prod.snd (hPk p hp).2
      simp only [Sk.tyA, tyT] at h1 h2
      have hx2 : x = 2 * arP T u p + x % 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h0
      · have e1 : ((T.ch p).filter fun g => flg T g = x % 2) = (T.ch p).filter fun g => T.ch g = ∅ := by
          ext g; simp only [mem_filter, flg, h0]; split_ifs with h <;> simp [h]
        rw [e1, ← h1, hx2, h0, add_zero]
      · have e1 : ((T.ch p).filter fun g => flg T g = x % 2) = (T.ch p).filter fun g => T.ch g ≠ ∅ := by
          ext g; simp only [mem_filter, flg, h0]; split_ifs with h <;> simp [h]
        rw [e1, ← h2, hx2, h0]
    · have e1 : (gS T u).val.filter (fun g => x = 2 * arP T u (T.par g) + flg T g) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro g hg
        have := (hPk _ (gS_par T hg).1).1; have := flg_le T g; omega
      have e2 : s.keys.count x = 0 := by
        rw [List.count_eq_zero]
        intro hm
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
        have := hkey k (List.mem_range.1 hk); omega
      rw [e1, e2]; rfl
  have hkl : s.keys.length = s.N := by simp [Sk.keys]
  have hGk : ∀ g ∈ gS T u, arG T u g < s.N ∧ s.pA (arG T u g) = arP T u (T.par g) ∧
      (s.cA (arG T u g) = true ↔ T.ch g ≠ ∅) := by
    intro g hg
    obtain ⟨h1, h2⟩ := key_at hGe hGm hks hMG hg
    rw [hkl] at h1
    simp only [Sk.keys, List.getElem_map, List.getElem_range, Sk.key] at h2
    have hf := flg_le T g
    have hfl : (if s.cA (arG T u g) then 1 else 0) = flg T g := by split_ifs at h2 ⊢ <;> omega
    refine ⟨h1, by split_ifs at h2 <;> omega, ⟨fun hc h0 => ?_, fun h0 => ?_⟩⟩
    · rw [hc] at hfl; simp [flg, h0] at hfl
    · by_contra hc
      rw [Bool.not_eq_true] at hc
      rw [hc] at hfl; simp [flg, h0] at hfl
  -- centres
  have hC : s.C = #(cents T u) := by
    have := congrArg (Multiset.countP (fun x => x % 2 = 1)) hMG
    rw [Multiset.countP_map, Multiset.coe_countP] at this
    have e1 : (gS T u).val.filter (fun g => (2 * arP T u (T.par g) + flg T g) % 2 = 1) =
        (cents T u).val := by
      rw [cents, Finset.filter_val]
      refine Multiset.filter_congr fun g _ => ?_
      unfold flg; split_ifs with h <;> simp [h] <;> omega
    have e2 : s.keys.countP (fun x => decide (x % 2 = 1)) = s.C := by
      simp only [Sk.keys, List.countP_map, Sk.C, Sk.crows, ← List.countP_eq_length_filter]
      refine List.countP_congr fun k _ => ?_
      simp only [Function.comp, Sk.key]
      split_ifs with h <;> simp [h] <;> omega
    rw [e1, e2] at this
    exact this.symm
  -- leaves
  have hcr : ∀ g ∈ cents T u, arG T u g ∈ s.crows := fun g hg => by
    obtain ⟨hg1, hg2⟩ := mem_filter.1 hg
    obtain ⟨h1, -, h3⟩ := hGk g hg1
    exact List.mem_filter.2 ⟨List.mem_range.2 h1, h3.2 hg2⟩
  have hidx : ∀ g ∈ cents T u, s.crows.idxOf (arG T u g) < s.C ∧
      s.crows.getD (s.crows.idxOf (arG T u g)) 0 = arG T u g := fun g hg => by
    have hl := List.idxOf_lt_length_of_mem (hcr g hg)
    refine ⟨hl, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, List.getElem_idxOf hl]
  have hreps : #((fLv T u).filter fun x => x = arRep T (T.par x)) = #(cents T u) := by
    refine card_bij (fun x _ => T.par x) (fun x hx => fLv_cent T (mem_filter.1 hx).1)
      (fun x hx y hy h => ?_) (fun g hg => ?_)
    · rw [(mem_filter.1 hx).2, (mem_filter.1 hy).2, h]
    · have hm := arRep_mem T (mem_filter.1 hg).2
      refine ⟨arRep T g, mem_filter.2 ⟨?_, ?_⟩, ch_par T hm⟩
      · rw [fLv_eq]; exact mem_biUnion.2 ⟨g, hg, hm⟩
      · rw [ch_par T hm]
  have hNR : #(arNR T u) = e := by
    have := card_filter_add_card_filter_not (s := fLv T u) (fun x => x = arRep T (T.par x))
    have e1 : #((fLv T u).filter fun x => ¬ x = arRep T (T.par x)) = #(arNR T u) := rfl
    omega
  have hXe : IsEnum (arNR T u) (arX T u) := enumOf_enum _ _
  have hL : ∀ x ∈ fLv T u, arL T s u x < s.C + e ∧ arLc T s u (arL T s u x) = arG T u (T.par x) := by
    intro x hx
    have hg := fLv_cent T hx
    by_cases hxr : x = arRep T (T.par x)
    · obtain ⟨h1, h2⟩ := hidx _ hg
      simp only [arL, if_pos hxr]
      refine ⟨by omega, ?_⟩
      simp only [arLc, if_pos h1]; exact h2
    · have hxN : x ∈ arNR T u := mem_filter.2 ⟨hx, hxr⟩
      have := hXe.lt x hxN
      simp only [arL, if_neg hxr]
      refine ⟨by omega, ?_⟩
      simp only [arLc, if_neg (show ¬ (s.C + arX T u x < s.C) by omega), Nat.add_sub_cancel_left,
        finv_e hXe u hxN]
  have hLi : ∀ x ∈ fLv T u, ∀ y ∈ fLv T u, arL T s u x = arL T s u y → x = y := by
    intro x hx y hy hxy
    have hgx := fLv_cent T hx
    have hgy := fLv_cent T hy
    by_cases hxr : x = arRep T (T.par x) <;> by_cases hyr : y = arRep T (T.par y)
    · simp only [arL, if_pos hxr, if_pos hyr] at hxy
      have e1 := (hidx _ hgx).2
      rw [hxy, (hidx _ hgy).2] at e1
      have := hGe.inj _ (mem_filter.1 hgy).1 _ (mem_filter.1 hgx).1 e1
      rw [hxr, hyr, this]
    · have := (hidx _ hgx).1
      simp only [arL, if_pos hxr, if_neg hyr] at hxy; omega
    · have := (hidx _ hgy).1
      simp only [arL, if_neg hxr, if_pos hyr] at hxy; omega
    · simp only [arL, if_neg hxr, if_neg hyr] at hxy
      exact hXe.inj x (mem_filter.2 ⟨hx, hxr⟩) y (mem_filter.2 ⟨hy, hyr⟩) (by omega)
  have hl1 : ∀ l < s.C, arLc T s u l = s.crows.getD l 0 := fun l hl => by simp [arLc, hl]
  have hl2 : ∀ l < s.C + e, s.C ≤ l → arLc T s u l ∈ s.crows := by
    intro l hl hCl
    simp only [arLc, if_neg (show ¬ l < s.C by omega)]
    obtain ⟨hm, -⟩ := finv_spec hXe u (r := l - s.C) (by omega)
    exact hcr _ (fLv_cent T (mem_filter.1 hm).1)
  obtain ⟨lp, hlay, hne⟩ := s.core2 hF q G hG1 hG rfl hl1 hl2
  have hDe : IsEnum (dLv T u) (oD T u) := enumOf_enum _ _
  have hdl : #(dLv T u) = s.t := by rw [← htl]; rfl
  obtain ⟨p0, hp0, hNe, -⟩ := bridge T col hcol u hlay (oD T u) (arP T u) (arG T u) (arL T s u)
    (fun v hv => hdl ▸ hDe.lt v hv) hDe.inj (fun v hv => (hPk v hv).1) hPe.inj
    (fun w hw => ⟨(hGk w hw).1, (hGk w hw).2.1⟩) hGe.inj hL hLi
  -- the arms
  obtain ⟨hA, hU⟩ := arms_P T col hcol u (W0 := ∅) (W := W) (empty_subset _) hW
    (disjoint_empty_left _) hP
  have hS := piece_isPiece T col hcol u (empty_subset (memb T u))
  have hp1 : FitQ T.par col (piece T u ∅) u q (G ∪ s.AS q) s.a s.b p0 := by
    rw [piece_empty]; exact hp0
  obtain ⟨h1, h2, hap, hinj, hsinj, hZ, hAS⟩ := s.arms hF q G hG
  rw [hr] at h1 h2 hap hinj hsinj hZ hAS
  have hri : ∀ i < #W, i < s.r := fun i hi => by rw [hr]; exact hi
  have hposH : ∀ v ∈ piece T u ∅, ∀ i < #W, ∀ j < 4, (col v = col u ↔ j % 2 = 1) →
      p0 v ≠ s.ap q i j := by
    intro v hv i hi j hj hcj
    by_cases ho : j % 2 = 1
    · have hcv := hcj.2 ho
      have := (h1 i hi j hj ho).1
      by_cases hvu : v = u
      · rw [hvu, hp1.root]; have := (h1 i hi j hj ho).2.1; omega
      · have := (hp1.mid v hv hcv hvu).2; omega
    · have hcv : col v ≠ col u := fun h => ho (hcj.1 h)
      have hv' : v ∈ shortT T u := by rwa [piece_empty] at hv
      obtain rfl | rfl : j = 0 ∨ j = 2 := by omega
      · rw [(hap i hi).1]; exact hNe _ (hne i (hri i hi)).1 v hv' hcv
      · rw [(hap i hi).2]; exact hNe _ (hne i (hri i hi)).2 v hv' hcv
  obtain ⟨pos, hpos, -, -⟩ := arms_glue T.par col hS hA
    ((hp1.mono (by have := hF.aW; omega) (by have := hF.bH; omega)).anti subset_union_left)
    (s.ap q) (fun i hi j hj ho => ⟨(h1 i hi j hj ho).2.1, (h1 i hi j hj ho).2.2⟩) h2 hinj
    hposH hsinj
    (fun v hv hvu i hi j hj h => hp1.avoid v hv hvu (h ▸ mem_union_right _ (hAS i hi j hj))) hZ
  refine ⟨pos, ?_⟩
  rw [hU, empty_union] at hpos
  exact hpos

end Tree

end SevenFifths
