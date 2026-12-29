import SFTup

/-!
# The tree–tuple bridge

Counting facts linking a vertex `u` to its local tuple `tupOf T u` (`source/cut/proof.tex`
l.254–266, `source/zero/scores.tex` l.12–30): the size of the short tree, the marks behind `η`,
validity, and the facts used by the terminal classification. Consumed by `SFScreen.lean`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

section Bridge

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V)

open Classical

theorem lvl_succ' (k : ℕ) (u : V) : T.lvl (k + 1) u = (T.ch u).biUnion (T.lvl k) := by
  induction k generalizing u with
  | zero => ext x; simp [RTree.lvl]
  | succ k ih =>
    show (T.lvl (k + 1) u).biUnion T.ch = _
    rw [ih, biUnion_biUnion]
    rfl

theorem htGe_succ {k : ℕ} {u : V} : T.HtGe (k + 1) u ↔ ∃ c ∈ T.ch u, T.HtGe k c := by
  unfold RTree.HtGe
  rw [lvl_succ', biUnion_nonempty]

theorem htGe_zero (u : V) : T.HtGe 0 u := ⟨u, by simp [RTree.lvl]⟩

theorem htGe_one {u : V} : T.HtGe 1 u ↔ T.ch u ≠ ∅ := by
  rw [htGe_succ, ← nonempty_iff_ne_empty]
  exact ⟨fun ⟨c, hc, _⟩ => ⟨c, hc⟩, fun ⟨c, hc⟩ => ⟨c, hc, htGe_zero T c⟩⟩

theorem htGe_mono {k : ℕ} {u : V} (h : T.HtGe (k + 1) u) : T.HtGe k u := by
  induction k generalizing u with
  | zero => exact htGe_zero T u
  | succ k ih =>
    obtain ⟨c, hc, h'⟩ := (htGe_succ T).1 h
    exact (htGe_succ T).2 ⟨c, hc, ih h'⟩

theorem htGe_of_ch {k : ℕ} {u c : V} (hc : c ∈ T.ch u) (h : T.HtGe k c) : T.HtGe (k + 1) u :=
  (htGe_succ T).2 ⟨c, hc, h⟩

theorem ch_par {a v : V} (h : v ∈ T.ch a) : T.par v = a := (RTree.mem_ch.1 h).2
theorem ch_ne_root {a v : V} (h : v ∈ T.ch a) : v ≠ T.root := (RTree.mem_ch.1 h).1
theorem ch_key {a v : V} (h : v ∈ T.ch a) : T.key a < T.key v := by
  have := T.key_lt v (ch_ne_root T h); rwa [ch_par T h] at this

theorem ch_disj {a b : V} (hab : a ≠ b) : Disjoint (T.ch a) (T.ch b) :=
  disjoint_left.2 fun v ha hb => hab ((ch_par T ha).symm.trans (ch_par T hb))

/-- Disjoint unions of children sets: each nonempty part adds at least one. -/
theorem card_le_biUnion (s : Finset V) (f : V → Finset V) (hf : ∀ c ∈ s, (f c).Nonempty)
    (hd : ∀ c ∈ s, f c ⊆ T.ch c) : #s ≤ #(s.biUnion f) := by
  rw [card_biUnion (fun a ha b hb hab =>
    (ch_disj T hab).mono (hd a ha) (hd b hb))]
  calc #s = ∑ _c ∈ s, 1 := by simp
    _ ≤ _ := sum_le_sum fun c hc => card_pos.2 (hf c hc)

theorem card_biUnion_ch (s : Finset V) : #(s.biUnion T.ch) = ∑ c ∈ s, #(T.ch c) :=
  card_biUnion fun _ _ _ _ hab => ch_disj T hab

/-! ### Short children -/

/-- A child of height below three has only leaves as grandchildren. -/
theorem gg_leaf {c w x : V} (hc : ¬ T.HtGe 3 c) (hw : w ∈ T.ch c) (hx : x ∈ T.ch w) :
    T.ch x = ∅ := by
  by_contra h
  exact hc (htGe_of_ch T hw (htGe_of_ch T hx ((htGe_one T).2 h)))

theorem mem_gS {u w : V} : w ∈ gS T u ↔ ∃ c ∈ T.ch u, ¬ T.HtGe 3 c ∧ w ∈ T.ch c := by
  simp only [gS, mem_biUnion, mem_filter, and_assoc]

theorem desc_short {c v : V} (hc : ¬ T.HtGe 3 c) :
    v ∈ T.desc c ↔ v = c ∨ v ∈ T.ch c ∨ ∃ w ∈ T.ch c, v ∈ T.ch w := by
  rw [RTree.mem_desc_iff]
  refine or_congr_right ⟨fun ⟨w, hw, hv⟩ => ?_, fun h => ?_⟩
  · rw [RTree.mem_desc_iff] at hv
    rcases hv with rfl | ⟨x, hx, hv⟩
    · exact Or.inl hw
    · rw [RTree.desc_leaf (gg_leaf T hc hw hx), mem_singleton] at hv
      exact Or.inr ⟨w, hw, hv ▸ hx⟩
  · rcases h with h | ⟨w, hw, hv⟩
    · exact ⟨v, h, RTree.self_mem_desc v⟩
    · exact ⟨w, hw, RTree.desc_ch_sub hv (RTree.self_mem_desc v)⟩

/-- The short children. -/
noncomputable def sC (u : V) : Finset V := (T.ch u).filter fun c => ¬ T.HtGe 3 c

theorem shortT_eq (u : V) :
    shortT T u = insert u (sC T u ∪ gS T u ∪ (gS T u).biUnion T.ch) := by
  ext v
  rw [mem_shortT]
  simp only [mem_insert, mem_union, mem_biUnion, sC, mem_filter, mem_gS]
  refine or_congr_right ⟨fun ⟨c, hc, h3, hv⟩ => ?_, fun h => ?_⟩
  · rcases (desc_short T h3).1 hv with rfl | hv | ⟨w, hw, hv⟩
    · exact Or.inl (Or.inl ⟨hc, h3⟩)
    · exact Or.inl (Or.inr ⟨c, hc, h3, hv⟩)
    · exact Or.inr ⟨w, ⟨c, hc, h3, hw⟩, hv⟩
  · rcases h with (⟨hc, h3⟩ | ⟨c, hc, h3, hv⟩) | ⟨w, ⟨c, hc, h3, hw⟩, hv⟩
    · exact ⟨v, hc, h3, RTree.self_mem_desc v⟩
    · exact ⟨c, hc, h3, (desc_short T h3).2 (Or.inr (Or.inl hv))⟩
    · exact ⟨c, hc, h3, (desc_short T h3).2 (Or.inr (Or.inr ⟨w, hw, hv⟩))⟩

theorem card_shortT (u : V) :
    #(shortT T u) = 1 + #(sC T u) + #(gS T u) + #((gS T u).biUnion T.ch) := by
  have hS : ∀ {c}, c ∈ sC T u → c ∈ T.ch u := fun h => (mem_filter.1 h).1
  have hG : ∀ {w}, w ∈ gS T u → ∃ c ∈ T.ch u, w ∈ T.ch c := fun h => by
    obtain ⟨c, hc, -, hw⟩ := (mem_gS T).1 h; exact ⟨c, hc, hw⟩
  have hL : ∀ {x}, x ∈ (gS T u).biUnion T.ch → ∃ w ∈ gS T u, x ∈ T.ch w := fun h => by
    simpa only [mem_biUnion] using h
  have d1 : Disjoint (sC T u) (gS T u) := disjoint_left.2 fun v h1 h2 => by
    obtain ⟨c, hc, hv⟩ := hG h2
    have e1 := ch_par T (hS h1); rw [ch_par T hv] at e1; subst e1
    exact RTree.par_ne_self (ch_ne_root T hc) (ch_par T hc)
  have d2 : Disjoint (sC T u ∪ gS T u) ((gS T u).biUnion T.ch) := by
    rw [disjoint_union_left]
    constructor
    · refine disjoint_left.2 fun v h1 h2 => ?_
      obtain ⟨w, hw, hv⟩ := hL h2
      obtain ⟨c, hc, hwc⟩ := hG hw
      have e1 := ch_par T (hS h1); rw [ch_par T hv] at e1; subst e1
      have := ch_key T hc; have := ch_key T hwc; omega
    · refine disjoint_left.2 fun v h1 h2 => ?_
      obtain ⟨w, hw, hv⟩ := hL h2
      obtain ⟨c, hc, hvc⟩ := hG h1
      obtain ⟨c', hc', hwc'⟩ := hG hw
      have e1 : c = w := (ch_par T hvc).symm.trans (ch_par T hv)
      subst e1
      have e2 : u = c' := (ch_par T hc).symm.trans (ch_par T hwc')
      subst e2
      exact RTree.par_ne_self (ch_ne_root T hc') (ch_par T hc')
  have d3 : u ∉ sC T u ∪ gS T u ∪ (gS T u).biUnion T.ch := by
    simp only [mem_union, not_or]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · have := ch_key T (hS h); omega
    · obtain ⟨c, hc, hv⟩ := hG h
      have := ch_key T hc; have := ch_key T hv; omega
    · obtain ⟨w, hw, hv⟩ := hL h
      obtain ⟨c, hc, hwc⟩ := hG hw
      have := ch_key T hc; have := ch_key T hwc; have := ch_key T hv; omega
  rw [shortT_eq, card_insert_of_notMem d3, card_union_of_disjoint d2, card_union_of_disjoint d1]
  omega

/-! ### The tuple counts -/

theorem sC_split (u : V) : #(sC T u) = tLv T u + #(hch T u) + s2 T u := by
  unfold sC tLv hch s2
  simp only [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  have h1 := htGe_one T (u := c)
  have m2 : T.HtGe 2 c → T.HtGe 1 c := htGe_mono T
  have m3 : T.HtGe 3 c → T.HtGe 2 c := htGe_mono T
  by_cases a : T.ch c = ∅ <;> by_cases b : T.HtGe 2 c <;> by_cases d : T.HtGe 3 c <;>
    simp_all

theorem gS_split (u : V) : #(gS T u) = #(bareG T u) + #(cents T u) := by
  unfold bareG cents
  rw [card_filter_add_card_filter_not]

theorem L3_eq (u : V) : (gS T u).biUnion T.ch = (cents T u).biUnion T.ch := by
  ext x
  simp only [mem_biUnion, cents, mem_filter]
  constructor
  · rintro ⟨w, hw, hx⟩
    exact ⟨w, ⟨hw, by rintro h; rw [h] at hx; simp at hx⟩, hx⟩
  · rintro ⟨w, ⟨hw, -⟩, hx⟩; exact ⟨w, hw, hx⟩

theorem cents_le (u : V) : #(cents T u) ≤ #((cents T u).biUnion T.ch) :=
  card_le_biUnion T _ _ (fun w hw => nonempty_iff_ne_empty.2 (mem_filter.1 hw).2)
    (fun _ _ => subset_rfl)

theorem mem_hch {u c : V} : c ∈ hch T u ↔ c ∈ T.ch u ∧ T.HtGe 1 c ∧ ¬ T.HtGe 2 c := by
  simp only [hch, mem_filter]

theorem mem_sch {u c : V} : c ∈ sch T u ↔ c ∈ T.ch u ∧ T.HtGe 2 c ∧ ¬ T.HtGe 3 c := by
  simp only [sch, mem_filter]

theorem mem_mixd {u c : V} : c ∈ mixd T u ↔ c ∈ sch T u ∧ ∃ w ∈ T.ch c, T.ch w = ∅ := by
  simp only [mixd, mem_filter]

theorem bare_ge (u : V) : #(hch T u) + #(mixd T u) ≤ #(bareG T u) := by
  set A := (hch T u).biUnion T.ch
  set B := (mixd T u).biUnion fun c => (T.ch c).filter fun w => T.ch w = ∅
  have hA : #(hch T u) ≤ #A := card_le_biUnion T _ _
    (fun c hc => nonempty_iff_ne_empty.2 ((htGe_one T).1 ((mem_hch T).1 hc).2.1))
    (fun _ _ => subset_rfl)
  have hB : #(mixd T u) ≤ #B := card_le_biUnion T _ _
    (fun c hc => by
      obtain ⟨w, hw, h⟩ := ((mem_mixd T).1 hc).2
      exact ⟨w, mem_filter.2 ⟨hw, h⟩⟩)
    (fun _ _ => filter_subset _ _)
  have hAB : Disjoint A B := by
    refine disjoint_left.2 fun x hx1 hx2 => ?_
    simp only [A, B, mem_biUnion, mem_filter] at hx1 hx2
    obtain ⟨c, hc, hx⟩ := hx1
    obtain ⟨c', hc', hx', -⟩ := hx2
    have := (ch_par T hx).symm.trans (ch_par T hx'); subst this
    exact ((mem_hch T).1 hc).2.2 ((mem_sch T).1 ((mem_mixd T).1 hc').1).2.1
  have hsub : A ∪ B ⊆ bareG T u := by
    intro x hx
    simp only [A, B, mem_union, mem_biUnion, mem_filter] at hx
    simp only [bareG, mem_filter, mem_gS]
    rcases hx with ⟨c, hc, hx⟩ | ⟨c, hc, hx, h⟩
    · obtain ⟨hcu, h1, h2⟩ := (mem_hch T).1 hc
      refine ⟨⟨c, hcu, fun h3 => h2 (htGe_mono T h3), hx⟩, ?_⟩
      by_contra hne
      exact h2 (htGe_of_ch T hx ((htGe_one T).2 hne))
    · obtain ⟨hcu, -, h3⟩ := (mem_sch T).1 ((mem_mixd T).1 hc).1
      exact ⟨⟨c, hcu, h3, hx⟩, h⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hAB] at this
  omega

/-- **Bridge 1** (`source/cut/proof.tex` l.262–266): `n₀ = 1 + s + 2M + E`. -/
theorem tup_n0' (u : V) : n0 T u = (tupOf T u).n0 := by
  unfold n0
  rw [card_shortT, sC_split, gS_split, L3_eq]
  have h1 := bare_ge T u
  have h2 := cents_le T u
  simp only [Tup.n0, Tup.M, Tup.E, tupOf]
  omega

/-- **Bridge 2**: the lower bound `η` is a mark. -/
theorem tup_eta' (u : V) (h : (tupOf T u).eta = 1) : T.Marked u := by
  unfold Tup.eta Tup.T at h
  split_ifs at h with hc
  simp only [tupOf] at hc
  left
  have hg : ∀ {w}, w ∈ gS T u → w ∈ T.gch u := fun hw => by
    obtain ⟨c, hc, -, hw⟩ := (mem_gS T).1 hw
    exact mem_biUnion.2 ⟨c, hc, hw⟩
  rcases hc with hc | hc
  · have h1 := bare_ge T u
    obtain ⟨w, hw⟩ : (bareG T u).Nonempty := card_pos.1 (by omega)
    obtain ⟨hw, hl⟩ := mem_filter.1 hw
    exact ⟨w, hg hw, Or.inl hl⟩
  · have h2 := cents_le T u
    rw [card_biUnion_ch] at hc h2
    have : ∑ w ∈ cents T u, #(T.ch w) < ∑ _w ∈ cents T u, 2 := by
      rw [sum_const, smul_eq_mul]
      generalize ∑ w ∈ cents T u, #(T.ch w) = S at hc h2 ⊢
      generalize #(cents T u) = N at hc h2 ⊢
      omega
    obtain ⟨w, hw, hlt⟩ := exists_lt_of_sum_lt this
    obtain ⟨hw, hne⟩ := mem_filter.1 hw
    have h1 : #(T.ch w) = 1 := by have := card_pos.2 (nonempty_iff_ne_empty.2 hne); omega
    obtain ⟨x, hx⟩ := card_eq_one.1 h1
    obtain ⟨c, -, h3, hwc⟩ := (mem_gS T).1 hw
    exact ⟨w, hg hw, Or.inr ⟨x, hx, gg_leaf T h3 hwc (by rw [hx]; exact mem_singleton_self x)⟩⟩

/-- **Bridge 3**: the tuple of a vertex is valid. -/
theorem tup_valid' (u : V) : Valid (tupOf T u) := by
  have hsP : #(sch T u) ≤ #(cents T u) := by
    refine (card_le_biUnion T (sch T u) (fun c => (T.ch c).filter fun w => T.ch w ≠ ∅)
      (fun c hc => ?_) (fun _ _ => filter_subset _ _)).trans (card_le_card fun w hw => ?_)
    · obtain ⟨-, h2, -⟩ := (mem_sch T).1 hc
      obtain ⟨w, hw, h1⟩ := (htGe_succ T).1 h2
      exact ⟨w, mem_filter.2 ⟨hw, (htGe_one T).1 h1⟩⟩
    · simp only [mem_biUnion, mem_filter] at hw
      obtain ⟨c, hc, hwc, hne⟩ := hw
      obtain ⟨hcu, -, h3⟩ := (mem_sch T).1 hc
      exact mem_filter.2 ⟨(mem_gS T).2 ⟨c, hcu, h3, hwc⟩, hne⟩
  refine ⟨hsP, card_le_card (filter_subset _ _), fun hs => ?_, fun hl => ?_⟩
  · have hs' : sch T u = ∅ := card_eq_zero.1 hs
    have hc : cents T u = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => ?_
      obtain ⟨hw, hne⟩ := mem_filter.1 hw
      obtain ⟨c, hc, h3, hwc⟩ := (mem_gS T).1 hw
      have : c ∈ sch T u := (mem_sch T).2 ⟨hc, htGe_of_ch T hwc ((htGe_one T).2 hne), h3⟩
      rw [hs'] at this; simp at this
    simp [tupOf, hc]
  · simp only [tupOf] at hl ⊢
    have hb : bareG T u = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => ?_
      obtain ⟨hw, hl0⟩ := mem_filter.1 hw
      obtain ⟨c, hc, h3, hwc⟩ := (mem_gS T).1 hw
      have h1 : T.HtGe 1 c := (htGe_one T).2 (ne_empty_of_mem hwc)
      by_cases h2 : T.HtGe 2 c
      · have : c ∈ mixd T u := (mem_mixd T).2 ⟨(mem_sch T).2 ⟨hc, h2, h3⟩, w, hwc, hl0⟩
        rw [card_eq_zero.1 (by omega : #(mixd T u) = 0)] at this; simp at this
      · have : c ∈ hch T u := (mem_hch T).2 ⟨hc, h1, h2⟩
        rw [card_eq_zero.1 (by omega : #(hch T u) = 0)] at this; simp at this
    simp [hb]

/-- **Bridge 3b**: a terminal of `J` has a height-two child. -/
theorem tup_term_s' (u : V) (hu : T.HtGe 3 u) (h0 : memb T u = ∅) : 0 < (tupOf T u).s := by
  obtain ⟨c, hc, h2⟩ := (htGe_succ T).1 hu
  have h3 : ¬ T.HtGe 3 c := fun h3 => by
    have : c ∈ memb T u := (mem_memb T).2 ⟨hc, h3⟩
    rw [h0] at this; simp at this
  exact card_pos.2 ⟨c, (mem_sch T).2 ⟨hc, h2, h3⟩⟩

/-- **Bridge 4**: `s = h = 0` is the bare type `J`. -/
theorem tup_J' (u : V) (h : (tupOf T u).s = 0 ∧ (tupOf T u).h = 0) : JType T u := by
  intro c hc h3
  by_contra hne
  have h1 := (htGe_one T).2 hne
  by_cases h2 : T.HtGe 2 c
  · have : c ∈ sch T u := (mem_sch T).2 ⟨hc, h2, h3⟩
    have := card_pos.2 ⟨c, this⟩
    exact absurd h.1 (by simp only [tupOf, s2] at this ⊢; unfold sch at this; omega)
  · have := card_pos.2 ⟨c, (mem_hch T).2 ⟨hc, h1, h2⟩⟩
    exact absurd h.2 (by simp only [tupOf] at this ⊢; omega)

/-- **Bridge 5**: the extra terminal mark (second marking rule). -/
theorem tup_mark2' (u : V) (hu : T.HtGe 3 u) (h0 : memb T u = ∅)
    (hl : (tupOf T u).h + (tupOf T u).l = 0) (hs : (tupOf T u).s = 1) (ht : (tupOf T u).t ≤ 1) :
    T.Marked u := by
  have hno3 : ∀ c ∈ T.ch u, ¬ T.HtGe 3 c := fun c hc h3 => by
    have : c ∈ memb T u := (mem_memb T).2 ⟨hc, h3⟩
    rw [h0] at this; simp at this
  have hh : hch T u = ∅ := card_eq_zero.1 (by simp only [tupOf] at hl; omega)
  have heq : ((T.ch u).filter fun c => T.ch c ≠ ∅) = sch T u := by
    ext c
    rw [mem_filter, mem_sch]
    constructor
    · rintro ⟨hc, hne⟩
      refine ⟨hc, ?_, hno3 c hc⟩
      by_contra h2
      have : c ∈ hch T u := (mem_hch T).2 ⟨hc, (htGe_one T).2 hne, h2⟩
      rw [hh] at this; simp at this
    · rintro ⟨hc, h2, -⟩
      exact ⟨hc, (htGe_one T).1 (htGe_mono T h2)⟩
  right
  refine ⟨hu, fun h4 => ?_, ?_, ?_⟩
  · obtain ⟨c, hc, h3⟩ := (htGe_succ T).1 h4
    exact hno3 c hc h3
  · rw [← hs]
    simp only [tupOf, s2]
    convert congrArg card heq using 2
    rfl
  · convert ht using 1
    simp only [tupOf, tLv]

end Bridge

section Virt

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- A terminal unit profile is a virtual member (`source/cut/proof.tex` l.286–289); a short tree
with a height-two child forces `A ≥ 1` (indeed `A ≥ 2`). -/
theorem virt_of_uprof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u : V}
    (hs : 0 < (tupOf T u).s) {A B : ℕ} (h : UProf T.par col (shortT T u) u A B) :
    Virt T col u (A + 1) (B + 1) ∧ 1 ≤ A := by
  classical
  refine ⟨⟨fun q Z _ => ?_, fun h => absurd h (by simp)⟩, ?_⟩
  · obtain ⟨pos, hp⟩ := h q Z trivial
    refine ⟨pos, ?_⟩
    have hpe : piece T u ∅ = shortT T u := by simp [piece]
    rw [hpe]
    exact hp.mono (by simp) (by simpa [enH] using le_allow h2 Z (B + #Z))
  · obtain ⟨c, hc⟩ := card_pos.1 hs
    obtain ⟨hcu, h2, h3⟩ := (mem_sch T).1 hc
    obtain ⟨w, hw, -⟩ := (htGe_succ T).1 h2
    obtain ⟨pos, hp⟩ := h 0 ∅ trivial
    have hwS : w ∈ shortT T u := (mem_shortT T).2 (Or.inr ⟨c, hcu, h3,
      RTree.desc_ch_sub hw (RTree.self_mem_desc w)⟩)
    have hwu : w ≠ u := by
      rintro rfl; have := ch_key T hcu; have := ch_key T hw; omega
    have hcw : col w = col u := by
      have a := hcol w (ch_ne_root T hw); have b := hcol c (ch_ne_root T hcu)
      rw [ch_par T hw] at a; rw [ch_par T hcu] at b
      revert a b; cases col w <;> cases col c <;> cases col u <;> simp
    have := hp.two_le hwS hcw hwu
    simp at this; omega

end Virt

end SevenFifths
