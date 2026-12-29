import SFPlArm
import SFEnum

/-!
# The compressed arm test at the tree

`Sk.tchk`: the skeleton's rows are sorted by `2 · parent + centre` and its parent types
(bare count, centre count) are sorted lexicographically. `armFit`: a checked skeleton whose
parent types are those of the short tree, with `tLv` direct leaves and `e` extra leaves, places
the piece of the short tree and the `P` members `W` (`#W` arms) at every `q` and every admissible
guard. The enumerations: parents and grandchildren by monotone enumerations against the sorted
keys (`key_at`), one leaf per centre first.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Arm

theorem sorted_count {α : Type*} [LinearOrder α] {K : List α} (hK : K.Pairwise (· ≤ ·)) {j : ℕ}
    (hj : j < K.length) :
    K.countP (fun y => decide (y < K[j])) ≤ j ∧ j < K.countP (fun y => decide (y ≤ K[j])) := by
  have hs := List.pairwise_iff_getElem.1 hK
  constructor
  · have h1 : (K.drop j).countP (fun y => decide (y < K[j])) = 0 := by
      rw [List.countP_eq_zero]
      intro y hy
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
      rw [List.getElem_drop]
      simp only [decide_eq_true_eq, not_lt]
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp
      · exact hs _ _ hj (by simp at hm; omega) (by omega)
    have h2 := List.countP_append (l₁ := K.take j) (l₂ := K.drop j) (p := fun y => decide (y < K[j]))
    rw [List.take_append_drop] at h2
    have h3 := List.countP_le_length (l := K.take j) (p := fun y => decide (y < K[j]))
    simp only [List.length_take] at h3
    omega
  · have h1 : (K.take (j + 1)).countP (fun y => decide (y ≤ K[j])) = j + 1 := by
      rw [List.countP_eq_length.2]
      · simp; omega
      · intro y hy
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
        rw [List.getElem_take]
        simp only [decide_eq_true_eq]
        simp only [List.length_take] at hm
        rcases Nat.lt_or_ge m j with h | h
        · exact hs _ _ (by omega) hj h
        · have : m = j := by omega
          subst this; exact le_rfl
    have := (List.take_sublist (j + 1) K).countP_le (p := fun y => decide (y ≤ K[j]))
    omega

/-- A monotone enumeration of `S` against a sorted list with the same key multiset reads the key
at its index. -/
theorem key_at {V α : Type*} [DecidableEq V] [LinearOrder α] {S : Finset V} {κ : V → α}
    {e : V → ℕ} (he : IsEnum S e) (hm : ∀ v ∈ S, ∀ w ∈ S, κ v < κ w → e v < e w) {K : List α}
    (hK : K.Pairwise (· ≤ ·)) (hM : S.val.map κ = (K : Multiset α)) {v : V} (hv : v ∈ S) :
    ∃ h : e v < K.length, K[e v] = κ v := by
  have hlen : K.length = #S := by
    have := congrArg Multiset.card hM
    simp only [Multiset.card_map, Multiset.coe_card] at this
    rw [← this]; rfl
  have hcnt : ∀ (p : α → Prop) [DecidablePred p],
      K.countP (fun y => decide (p y)) = #(S.filter fun w => p (κ w)) := by
    intro p _
    have := congrArg (Multiset.countP p) hM
    rw [Multiset.countP_map, Multiset.coe_countP] at this
    rw [← this]; rfl
  have hi : e v < K.length := hlen ▸ he.lt v hv
  refine ⟨hi, ?_⟩
  have lo : #(S.filter fun w => κ w < κ v) ≤ e v := by
    have := card_le_card_of_injOn e (s := S.filter fun w => κ w < κ v) (t := range (e v)) (fun w hw => by
      obtain ⟨hw, hk⟩ := mem_filter.1 hw; exact mem_range.2 (hm w hw v hv hk))
      (fun a ha b hb h => he.inj a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 h)
    simpa using this
  have up : e v + 1 ≤ #(S.filter fun w => κ w ≤ κ v) := by
    have h1 := he.card_filter_lt (t := e v + 1) (by have := he.lt v hv; omega)
    rw [← h1]
    refine card_le_card fun w hw => ?_
    obtain ⟨hw, hk⟩ := mem_filter.1 hw
    refine mem_filter.2 ⟨hw, ?_⟩
    by_contra h
    have := hm v hv w hw (lt_of_not_ge h)
    omega
  obtain ⟨c1, c2⟩ := sorted_count hK hi
  rcases lt_trichotomy K[e v] (κ v) with h | h | h
  · exfalso
    have := List.countP_mono_left (l := K) (p := fun y => decide (y ≤ K[e v]))
      (q := fun y => decide (y < κ v)) (fun y _ hy => by
        simp only [decide_eq_true_eq] at hy ⊢; exact lt_of_le_of_lt hy h)
    rw [hcnt (· < κ v)] at this
    omega
  · exact h
  · exfalso
    have := List.countP_mono_left (l := K) (p := fun y => decide (y ≤ κ v))
      (q := fun y => decide (y < K[e v])) (fun y _ hy => by
        simp only [decide_eq_true_eq] at hy ⊢; exact lt_of_le_of_lt hy h)
    rw [hcnt (· ≤ κ v)] at this
    omega

end Arm

open Arm

namespace Sk

variable (s : Sk)

/-- Row keys `2 · parent + centre`. -/
def key (k : ℕ) : ℕ := 2 * s.pA k + if s.cA k then 1 else 0

def keys : List ℕ := (List.range s.N).map s.key

/-- Parent type: bare and centre counts. -/
def tyA (i : ℕ) : ℕ × ℕ := (s.keys.count (2 * i), s.keys.count (2 * i + 1))

def tys : List (ℕ × ℕ) := (List.range s.L).map s.tyA

def keysE : List ℕ := s.rw.map fun p => 2 * p.2.1 + if p.2.2 then 1 else 0

def tysE : List (ℕ × ℕ) := (List.range s.L).map fun i => (s.keysE.count (2 * i), s.keysE.count (2 * i + 1))

theorem keys_eq : s.keys = s.keysE :=
  map_range_getD s.rw (0, 0, false) fun p => 2 * p.2.1 + if p.2.2 then 1 else 0

theorem tys_eq : s.tys = s.tysE := by unfold tys tysE tyA; rw [keys_eq]

/-- The sortedness checks. -/
def tchk : Bool :=
  decide (s.keysE.Pairwise (· ≤ ·)) && decide ((s.tysE.map toLex).Pairwise (· ≤ ·))

end Sk

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- Type of a parent: bare and centre children. -/
noncomputable def tyT (c : V) : ℕ × ℕ :=
  (#((T.ch c).filter fun g => T.ch g = ∅), #((T.ch c).filter fun g => T.ch g ≠ ∅))

/-- Parents by type. -/
noncomputable def arP (u : V) : V → ℕ := enumOf (pars T u) fun c => toLex (tyT T c)

noncomputable def flg (g : V) : ℕ := if T.ch g = ∅ then 0 else 1

/-- Grandchildren by parent, bare first. -/
noncomputable def arG (u : V) : V → ℕ := enumOf (gS T u) fun g => 2 * arP T u (T.par g) + flg T g

/-- One chosen leaf per centre. -/
noncomputable def arRep (g : V) : V := if h : (T.ch g).Nonempty then h.choose else g

/-- The other leaves. -/
noncomputable def arNR (u : V) : Finset V := (fLv T u).filter fun x => x ≠ arRep T (T.par x)

noncomputable def arX (u : V) : V → ℕ := enumOf (arNR T u) fun _ => (0 : ℕ)

/-- Leaves: the chosen ones at their centre rows, the others after. -/
noncomputable def arL (s : Sk) (u : V) (x : V) : ℕ :=
  if x = arRep T (T.par x) then s.crows.idxOf (arG T u (T.par x)) else s.C + arX T u x

noncomputable def arLc (s : Sk) (u : V) (l : ℕ) : ℕ :=
  if l < s.C then s.crows.getD l 0 else arG T u (T.par (finv (arNR T u) (arX T u) u (l - s.C)))

theorem arRep_mem {g : V} (h : T.ch g ≠ ∅) : arRep T g ∈ T.ch g := by
  have hn : (T.ch g).Nonempty := nonempty_iff_ne_empty.2 h
  simp only [arRep, dif_pos hn]; exact hn.choose_spec

theorem pars_gS {u p g : V} (hp : p ∈ pars T u) (hg : g ∈ T.ch p) : g ∈ gS T u := by
  obtain ⟨hpc, h3, -⟩ := mem_filter.1 hp
  exact (mem_gS T).2 ⟨p, hpc, h3, hg⟩

theorem flg_le (g : V) : flg T g ≤ 1 := by unfold flg; split_ifs <;> omega

/-- **The compressed arm test at the tree.** -/
theorem armFit (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    (hW : W ⊆ memb T u) (hP : ∀ x ∈ W, isP T x) (s : Sk) {G0 : List ℕ} {Wl Hl sl e : ℕ}
    (hF : s.F G0 Wl Hl sl e) (ht : s.tchk = true) (hr : s.r = #W)
    (htl : tLv T u = s.t) (hty : (pars T u).val.map (tyT T) = (s.tys : Multiset (ℕ × ℕ)))
    (hD : #(fLv T u) = #(cents T u) + e)
    (q : ℕ) (G : Finset ℕ) (hG1 : #G ≤ 1) (hG : ∀ z ∈ G, s.Gd G0 sl q z) :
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
  obtain ⟨lp, hlay, hne⟩ := s.core hF q G hG1 hG rfl hl1 hl2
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
