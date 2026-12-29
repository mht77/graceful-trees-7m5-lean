import SFGen

/-!
# Enumerations of the short tree for the list refinements (`source/cut/proof.tex` l.336–382)

Generic tools (a bijection `S → range #S` weakly monotone in a key, its inverse, the card transfer
and the down-set prefix-mean bound), then the row data of `generic`'s first refinement
`hb + pa + g`: profiles.tex Lemma 1 case O (`lemma1_ord`) at the tree.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

section Tools

variable {V : Type*} [DecidableEq V]

/-- A bijection of `S` onto `range #S`, weakly monotone in the key `κ`. -/
theorem exists_enum {α : Type*} [LinearOrder α] (S : Finset V) (κ : V → α) :
    ∃ e : V → ℕ, (∀ v ∈ S, e v < #S) ∧ (∀ v ∈ S, ∀ w ∈ S, e v = e w → v = w) ∧
      (∀ v ∈ S, ∀ w ∈ S, κ v < κ w → e v < e w) := by
  refine Finset.induction_on_max_value κ S ⟨fun _ => 0, by simp, by simp, by simp⟩ ?_
  rintro a s ha hmax ⟨e, h1, h2, h3⟩
  have hc : #(insert a s) = #s + 1 := card_insert_of_notMem ha
  refine ⟨fun v => if v = a then #s else e v, fun v hv => ?_, fun v hv w hw hvw => ?_,
    fun v hv w hw hk => ?_⟩
  · rw [hc]
    rcases mem_insert.1 hv with rfl | hv
    · simp
    · have := h1 v hv; simp only [if_neg (show v ≠ a from fun e => ha (e ▸ hv))]; omega
  · rcases mem_insert.1 hv with rfl | hv' <;> rcases mem_insert.1 hw with rfl | hw'
    · rfl
    · have := h1 w hw'
      simp only [↓reduceIte, if_neg (show w ≠ v from fun e => ha (e ▸ hw'))] at hvw; omega
    · have := h1 v hv'
      simp only [↓reduceIte, if_neg (show v ≠ w from fun e => ha (e ▸ hv'))] at hvw; omega
    · simp only [if_neg (show v ≠ a from fun e => ha (e ▸ hv')),
        if_neg (show w ≠ a from fun e => ha (e ▸ hw'))] at hvw
      exact h2 v hv' w hw' hvw
  · rcases mem_insert.1 hv with rfl | hv' <;> rcases mem_insert.1 hw with rfl | hw'
    · exact absurd hk (lt_irrefl _)
    · exact absurd hk (not_lt.2 (hmax w hw'))
    · have := h1 v hv'
      simp only [↓reduceIte, if_neg (show v ≠ w from fun e => ha (e ▸ hv'))]; omega
    · simp only [if_neg (show v ≠ a from fun e => ha (e ▸ hv')),
        if_neg (show w ≠ a from fun e => ha (e ▸ hw'))]
      exact h3 v hv' w hw' hk

/-- An enumeration of `S`: injective into `range #S`. -/
structure IsEnum (S : Finset V) (e : V → ℕ) : Prop where
  lt : ∀ v ∈ S, e v < #S
  inj : ∀ v ∈ S, ∀ w ∈ S, e v = e w → v = w

theorem IsEnum.surj {S : Finset V} {e : V → ℕ} (h : IsEnum S e) {r : ℕ} (hr : r < #S) :
    ∃ v ∈ S, e v = r := by
  have hsub : S.image e ⊆ range #S := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx; exact mem_range.2 (h.lt v hv)
  have hcard : #(range #S) ≤ #(S.image e) := by
    rw [card_range, card_image_of_injOn (fun v hv w hw hvw => h.inj v hv w hw hvw)]
  have := eq_of_subset_of_card_le hsub hcard
  have hr' : r ∈ S.image e := this ▸ mem_range.2 hr
  obtain ⟨v, hv, e⟩ := mem_image.1 hr'
  exact ⟨v, hv, e⟩

/-- The inverse of an enumeration (default `d` off the range). -/
noncomputable def finv (S : Finset V) (e : V → ℕ) (d : V) (r : ℕ) : V :=
  if h : ∃ v ∈ S, e v = r then Classical.choose h else d

theorem finv_spec {S : Finset V} {e : V → ℕ} (h : IsEnum S e) (d : V) {r : ℕ} (hr : r < #S) :
    finv S e d r ∈ S ∧ e (finv S e d r) = r := by
  have hx := h.surj hr
  unfold finv
  rw [dif_pos hx]
  exact Classical.choose_spec hx

theorem finv_e {S : Finset V} {e : V → ℕ} (h : IsEnum S e) (d : V) {v : V} (hv : v ∈ S) :
    finv S e d (e v) = v := by
  have := finv_spec h d (h.lt v hv)
  exact h.inj _ this.1 _ hv this.2

/-- Card transfer: rows below `#S` with a property of their vertex. -/
theorem card_rows {S : Finset V} {e : V → ℕ} (h : IsEnum S e) (d : V) (Q : V → Prop)
    [DecidablePred Q] :
    #((range #S).filter (fun r => Q (finv S e d r))) = #(S.filter Q) := by
  symm
  refine card_bij (fun v _ => e v) (fun v hv => ?_) (fun v hv w hw hvw => ?_) (fun r hr => ?_)
  · obtain ⟨hv, hq⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨mem_range.2 (h.lt v hv), by rw [finv_e h d hv]; exact hq⟩
  · exact h.inj v (mem_filter.1 hv).1 w (mem_filter.1 hw).1 hvw
  · obtain ⟨hr, hq⟩ := mem_filter.1 hr
    have := finv_spec h d (mem_range.1 hr)
    exact ⟨_, mem_filter.2 ⟨this.1, hq⟩, this.2⟩

/-- **Down-set prefix mean**: on `I = {v ∈ S | e v < t}`, with `f` monotone across the cut,
`#S · Σ_I f ≤ #I · Σ_S f`. -/
theorem downset_sum (S : Finset V) (e : V → ℕ) (t : ℕ) (f : V → ℚ)
    (hf : ∀ v ∈ S, ∀ w ∈ S, e v < t → t ≤ e w → f v ≤ f w) :
    (#S : ℚ) * ∑ v ∈ S.filter (e · < t), f v ≤
      (#(S.filter (e · < t)) : ℚ) * ∑ v ∈ S, f v := by
  set I := S.filter (e · < t)
  set J := S.filter (fun v => ¬ e v < t)
  have hS : ∑ v ∈ S, f v = ∑ v ∈ I, f v + ∑ v ∈ J, f v := (sum_filter_add_sum_filter_not _ _ _).symm
  have hc : (#S : ℚ) = #I + #J := by
    have := card_filter_add_card_filter_not (s := S) (fun v => e v < t); exact_mod_cast this.symm
  have key : (#J : ℚ) * ∑ v ∈ I, f v ≤ (#I : ℚ) * ∑ v ∈ J, f v := by
    have e1 : (#J : ℚ) * ∑ v ∈ I, f v = ∑ j ∈ J, ∑ i ∈ I, f i := by
      rw [sum_const, nsmul_eq_mul]
    have e2 : (#I : ℚ) * ∑ v ∈ J, f v = ∑ j ∈ J, ∑ i ∈ I, f j := by
      rw [sum_comm, sum_const, nsmul_eq_mul]
    rw [e1, e2]
    refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
    obtain ⟨hi, hit⟩ := mem_filter.1 hi
    obtain ⟨hj, hjt⟩ := mem_filter.1 hj
    exact hf i hi j hj hit (not_lt.1 hjt)
  rw [hS, hc]
  nlinarith [key]

/-- A chosen weakly monotone enumeration. -/
noncomputable def enumOf {α : Type*} [LinearOrder α] (S : Finset V) (κ : V → α) : V → ℕ :=
  Classical.choose (exists_enum S κ)

theorem enumOf_enum {α : Type*} [LinearOrder α] (S : Finset V) (κ : V → α) :
    IsEnum S (enumOf S κ) :=
  ⟨(Classical.choose_spec (exists_enum S κ)).1, (Classical.choose_spec (exists_enum S κ)).2.1⟩

theorem enumOf_lt {α : Type*} [LinearOrder α] {S : Finset V} {κ : V → α} {v w : V} (hv : v ∈ S)
    (hw : w ∈ S) (h : κ v < κ w) : enumOf S κ v < enumOf S κ w :=
  (Classical.choose_spec (exists_enum S κ)).2.2 v hv w hw h

theorem enumOf_le {α : Type*} [LinearOrder α] {S : Finset V} {κ : V → α} {v w : V} (hv : v ∈ S)
    (hw : w ∈ S) (h : enumOf S κ v < enumOf S κ w) : κ v ≤ κ w :=
  not_lt.1 fun h' => lt_asymm h (enumOf_lt hw hv h')

theorem IsEnum.card_filter_lt {S : Finset V} {e : V → ℕ} (h : IsEnum S e) {t : ℕ} (ht : t ≤ #S) :
    #(S.filter (e · < t)) = t := by
  refine (card_bij (t := range t) (fun v _ => e v) (fun v hv => mem_range.2 (mem_filter.1 hv).2)
    (fun v hv w hw hvw => h.inj v (mem_filter.1 hv).1 w (mem_filter.1 hw).1 hvw)
    (fun r hr => ?_)).trans (card_range t)
  obtain ⟨v, hv, rfl⟩ := h.surj (lt_of_lt_of_le (mem_range.1 hr) ht)
  exact ⟨v, mem_filter.2 ⟨hv, mem_range.1 hr⟩, rfl⟩

/-- Rows of a chosen enumeration have weakly increasing keys. -/
theorem rows_mono {α : Type*} [LinearOrder α] {S : Finset V} {κ : V → α} (d : V) {i i' : ℕ}
    (hii : i ≤ i') (hi' : i' < #S) :
    κ (finv S (enumOf S κ) d i) ≤ κ (finv S (enumOf S κ) d i') := by
  have a := finv_spec (enumOf_enum S κ) d (lt_of_le_of_lt hii hi')
  have b := finv_spec (enumOf_enum S κ) d hi'
  by_contra hlt
  have := enumOf_lt b.1 a.1 (lt_of_not_ge hlt)
  rw [a.2, b.2] at this
  omega

end Tools

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-! ### Classes of the short tree -/

theorem pars_eq (u : V) : pars T u = hch T u ∪ sch T u := by
  ext c
  simp only [pars, hch, sch, mem_union, mem_filter]
  have h1 := htGe_one T (u := c)
  have m2 : T.HtGe 2 c → T.HtGe 1 c := htGe_mono T
  have m3 : T.HtGe 3 c → T.HtGe 2 c := htGe_mono T
  by_cases a : T.ch c = ∅ <;> by_cases b : T.HtGe 2 c <;> by_cases d : T.HtGe 3 c <;> simp_all

theorem hch_sch_disj (u : V) : Disjoint (hch T u) (sch T u) :=
  disjoint_left.2 fun c h1 h2 => ((mem_hch T).1 h1).2.2 ((mem_sch T).1 h2).2.1

theorem card_pars (u : V) : #(pars T u) = #(hch T u) + s2 T u := by
  rw [pars_eq, card_union_of_disjoint (hch_sch_disj T u)]; rfl

theorem hch_pars {u c : V} (h : c ∈ hch T u) : c ∈ pars T u := by
  rw [pars_eq]; exact mem_union_left _ h

theorem sch_pars {u c : V} (h : c ∈ sch T u) : c ∈ pars T u := by
  rw [pars_eq]; exact mem_union_right _ h

theorem bare_gS {u w : V} (h : w ∈ bareG T u) : w ∈ gS T u := (mem_filter.1 h).1
theorem cent_gS {u w : V} (h : w ∈ cents T u) : w ∈ gS T u := (mem_filter.1 h).1

theorem par_cent {u w : V} (hw : w ∈ cents T u) : T.par w ∈ sch T u := by
  obtain ⟨hw, hne⟩ := mem_filter.1 hw
  obtain ⟨hp, hwc, -⟩ := gS_par T hw
  have h2 : T.HtGe 2 (T.par w) := htGe_of_ch T hwc ((htGe_one T).2 hne)
  rcases mem_union.1 ((pars_eq T u) ▸ hp) with h | h
  · exact absurd h2 ((mem_hch T).1 h).2.2
  · exact h

theorem ch_hch_bare {u c w : V} (hc : c ∈ hch T u) (hw : w ∈ T.ch c) : w ∈ bareG T u := by
  obtain ⟨hcu, -, h2⟩ := (mem_hch T).1 hc
  refine mem_filter.2 ⟨(mem_gS T).2 ⟨c, hcu, fun h3 => h2 (htGe_mono T h3), hw⟩, ?_⟩
  by_contra hne
  exact h2 (htGe_of_ch T hw ((htGe_one T).2 hne))

theorem fLv_eq (u : V) : fLv T u = (cents T u).biUnion T.ch := L3_eq T u

theorem fLv_cent {u x : V} (hx : x ∈ fLv T u) : T.par x ∈ cents T u := by
  obtain ⟨hw, hxw⟩ := fLv_par T hx
  exact mem_filter.2 ⟨hw, ne_empty_of_mem hxw⟩

theorem card_bareG (u : V) : #(bareG T u) = (tupOf T u).T := by
  have := bare_ge T u
  simp only [Tup.T, tupOf]; omega

theorem card_fLv (u : V) : #(fLv T u) = (tupOf T u).D := by
  have := cents_le T u
  rw [fLv_eq]; simp only [Tup.D, tupOf]; omega

theorem card_fLv_sum (u : V) : #(fLv T u) = ∑ w ∈ cents T u, #(T.ch w) := by
  rw [fLv_eq, card_biUnion_ch]

/-! ### The orders -/

/-- Mean leaf count of the family of centres of a parent. -/
noncomputable def omean (u c : V) : ℚ :=
  (∑ w ∈ (cents T u).filter (T.par · = c), (#(T.ch w) : ℚ)) / #((cents T u).filter (T.par · = c))

/-- Height-one parents by child count. -/
noncomputable def oR1 (u : V) : V → ℕ := enumOf (hch T u) fun c => #(T.ch c)
/-- Height-two parents by mean leaf count. -/
noncomputable def oR2 (u : V) : V → ℕ := enumOf (sch T u) (omean T u)

/-- Parent order: the first `h - g` height-one parents, the height-two parents, the last `g`. -/
noncomputable def oP (u : V) (g : ℕ) (v : V) : ℕ :=
  if v ∈ hch T u then (if oR1 T u v < #(hch T u) - g then oR1 T u v else oR1 T u v + s2 T u)
  else #(hch T u) - g + oR2 T u v

/-- Centres by (parent, leaf count). -/
noncomputable def oC (u : V) (g : ℕ) : V → ℕ :=
  enumOf (cents T u) fun w => toLex (oP T u g (T.par w), #(T.ch w))

/-- Group of a bare grandchild: rank of its height-one parent, or `h`. -/
noncomputable def ogr (u w : V) : ℕ := if T.par w ∈ hch T u then oR1 T u (T.par w) else #(hch T u)

noncomputable def oB (u : V) : V → ℕ := enumOf (bareG T u) (ogr T u)

noncomputable def oG (u : V) (g : ℕ) (w : V) : ℕ :=
  if w ∈ bareG T u then oB T u w else #(bareG T u) + oC T u g w

noncomputable def oL (u : V) (g : ℕ) : V → ℕ := enumOf (fLv T u) fun x => oC T u g (T.par x)

noncomputable def oD (u : V) : V → ℕ := enumOf (dLv T u) fun _ => (0 : ℕ)

noncomputable def opb (u : V) (g r : ℕ) : ℕ := oP T u g (T.par (finv (bareG T u) (oB T u) u r))
noncomputable def opc (u : V) (g j : ℕ) : ℕ := oP T u g (T.par (finv (cents T u) (oC T u g) u j))
noncomputable def olc (u : V) (g l : ℕ) : ℕ := oC T u g (T.par (finv (fLv T u) (oL T u g) u l))

theorem oP_hch_lt {u c : V} {g : ℕ} (hc : c ∈ hch T u) (h : oR1 T u c < #(hch T u) - g) :
    oP T u g c = oR1 T u c := by simp only [oP, if_pos hc, if_pos h]

theorem oP_hch_ge {u c : V} {g : ℕ} (hc : c ∈ hch T u) (h : #(hch T u) - g ≤ oR1 T u c) :
    oP T u g c = oR1 T u c + s2 T u := by
  simp only [oP, if_pos hc, if_neg (not_lt.2 h)]

theorem oP_sch {u c : V} {g : ℕ} (hc : c ∈ sch T u) :
    oP T u g c = #(hch T u) - g + oR2 T u c := by
  simp only [oP, if_neg (Finset.disjoint_right.1 (hch_sch_disj T u) hc)]

theorem oR1_lt {u c : V} (hc : c ∈ hch T u) : oR1 T u c < #(hch T u) := (enumOf_enum _ _).lt c hc
theorem oR2_lt {u c : V} (hc : c ∈ sch T u) : oR2 T u c < s2 T u := (enumOf_enum _ _).lt c hc

theorem oP_lt {u v : V} (g : ℕ) (hv : v ∈ pars T u) : oP T u g v < #(hch T u) + s2 T u := by
  rcases mem_union.1 ((pars_eq T u) ▸ hv) with h | h
  · have := oR1_lt T h
    by_cases h' : oR1 T u v < #(hch T u) - g
    · rw [oP_hch_lt T h h']; omega
    · rw [oP_hch_ge T h (not_lt.1 h')]; omega
  · have := oR2_lt T h; rw [oP_sch T h]; omega

theorem oP_inj {u : V} (g : ℕ) {v w : V} (hv : v ∈ pars T u) (hw : w ∈ pars T u)
    (h : oP T u g v = oP T u g w) : v = w := by
  have i1 : ∀ v ∈ hch T u, ∀ w ∈ hch T u, oR1 T u v = oR1 T u w → v = w :=
    (enumOf_enum (hch T u) fun c => #(T.ch c)).inj
  have i2 : ∀ v ∈ sch T u, ∀ w ∈ sch T u, oR2 T u v = oR2 T u w → v = w :=
    (enumOf_enum (sch T u) (omean T u)).inj
  rcases mem_union.1 ((pars_eq T u) ▸ hv) with hv | hv <;>
    rcases mem_union.1 ((pars_eq T u) ▸ hw) with hw | hw
  · have a1 := oR1_lt T hv; have a2 := oR1_lt T hw
    by_cases c1 : oR1 T u v < #(hch T u) - g <;> by_cases c2 : oR1 T u w < #(hch T u) - g
    · rw [oP_hch_lt T hv c1, oP_hch_lt T hw c2] at h; exact i1 v hv w hw h
    · rw [oP_hch_lt T hv c1, oP_hch_ge T hw (not_lt.1 c2)] at h; omega
    · rw [oP_hch_ge T hv (not_lt.1 c1), oP_hch_lt T hw c2] at h; omega
    · rw [oP_hch_ge T hv (not_lt.1 c1), oP_hch_ge T hw (not_lt.1 c2)] at h
      exact i1 v hv w hw (by omega)
  · have := oR2_lt T hw; rw [oP_sch T hw] at h
    by_cases c1 : oR1 T u v < #(hch T u) - g
    · rw [oP_hch_lt T hv c1] at h; omega
    · rw [oP_hch_ge T hv (not_lt.1 c1)] at h; omega
  · have := oR2_lt T hv; rw [oP_sch T hv] at h
    by_cases c2 : oR1 T u w < #(hch T u) - g
    · rw [oP_hch_lt T hw c2] at h; omega
    · rw [oP_hch_ge T hw (not_lt.1 c2)] at h; omega
  · rw [oP_sch T hv, oP_sch T hw] at h; exact i2 v hv w hw (by omega)

/-! ### The prefix properties of the two list stages -/

theorem bare_pre (u : V) {t : ℕ} (ht : t ≤ #(hch T u)) :
    #(hch T u) * #((bareG T u).filter (ogr T u · < t)) ≤ t * #(bareG T u) := by
  have hset : (bareG T u).filter (ogr T u · < t) =
      ((hch T u).filter (oR1 T u · < t)).biUnion T.ch := by
    ext w
    simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hw, hg⟩
      unfold ogr at hg
      split_ifs at hg with hp
      · exact ⟨T.par w, ⟨hp, hg⟩, (gS_par T (bare_gS T hw)).2.1⟩
      · omega
    · rintro ⟨c, ⟨hc, hr⟩, hwc⟩
      refine ⟨ch_hch_bare T hc hwc, ?_⟩
      unfold ogr; rw [ch_par T hwc, if_pos hc]; exact hr
  rw [hset, card_biUnion_ch]
  have hd := downset_sum (hch T u) (oR1 T u) t (fun c => (#(T.ch c) : ℚ))
    (fun v hv w hw h1 h2 => by
      have := enumOf_le (κ := fun c => #(T.ch c)) hv hw (show oR1 T u v < oR1 T u w by omega)
      exact_mod_cast this)
  have hI : #((hch T u).filter (oR1 T u · < t)) = t :=
    (enumOf_enum (hch T u) fun c => #(T.ch c)).card_filter_lt ht
  rw [hI] at hd
  have hS : ∑ c ∈ hch T u, #(T.ch c) ≤ #(bareG T u) := by
    rw [← card_biUnion_ch]
    exact card_le_card fun w hw => by
      obtain ⟨c, hc, hwc⟩ := mem_biUnion.1 hw; exact ch_hch_bare T hc hwc
  have hS' : (∑ c ∈ hch T u, (#(T.ch c) : ℚ)) ≤ (#(bareG T u) : ℚ) := by exact_mod_cast hS
  have : (#(hch T u) : ℚ) * ∑ c ∈ (hch T u).filter (oR1 T u · < t), (#(T.ch c) : ℚ) ≤
      (t : ℚ) * #(bareG T u) :=
    hd.trans (mul_le_mul_of_nonneg_left hS' (by positivity))
  exact_mod_cast this

/-- Bare row `r` has group index at least `I(T, h)_r`. -/
theorem bare_rows (u : V) {r : ℕ} (hr : r < #(bareG T u)) :
    ((r + 1) * #(hch T u) - 1) / #(bareG T u) ≤ ogr T u (finv (bareG T u) (oB T u) u r) :=
  Scr.group_index (fun i => ogr T u (finv (bareG T u) (oB T u) u i))
    (fun _ _ h h' => rows_mono (S := bareG T u) (κ := ogr T u) u h h')
    (fun t ht => by
      unfold oB
      rw [card_rows (enumOf_enum (bareG T u) (ogr T u)) u (fun w => ogr T u w < t)]
      exact bare_pre T u ht) hr

theorem oC_key_le {u : V} {g : ℕ} {v w : V} (hv : v ∈ cents T u) (hw : w ∈ cents T u)
    (h : oC T u g v < oC T u g w) :
    oP T u g (T.par v) < oP T u g (T.par w) ∨
      oP T u g (T.par v) = oP T u g (T.par w) ∧ #(T.ch v) ≤ #(T.ch w) := by
  have := enumOf_le (κ := fun w => toLex (oP T u g (T.par w), #(T.ch w))) hv hw h
  exact Prod.Lex.toLex_le_toLex.1 this

theorem leaf_pre (u : V) (g : ℕ) {t : ℕ} (ht : t ≤ #(cents T u)) :
    #(cents T u) * #((fLv T u).filter (fun x => oC T u g (T.par x) < t)) ≤ t * #(fLv T u) := by
  set I := (cents T u).filter (oC T u g · < t) with hIdef
  have hset : (fLv T u).filter (fun x => oC T u g (T.par x) < t) = I.biUnion T.ch := by
    ext x
    simp only [mem_filter, mem_biUnion, I]
    constructor
    · rintro ⟨hx, hlt⟩
      exact ⟨T.par x, ⟨fLv_cent T hx, hlt⟩, (fLv_par T hx).2⟩
    · rintro ⟨w, ⟨hw, hlt⟩, hxw⟩
      refine ⟨?_, by rw [ch_par T hxw]; exact hlt⟩
      rw [fLv_eq]; exact mem_biUnion.2 ⟨w, hw, hxw⟩
  rw [hset, card_biUnion_ch]
  set f : V → ℚ := fun w => (#(T.ch w) : ℚ)
  set μ : V → ℚ := fun w => omean T u (T.par w)
  have hmaps : ∀ w ∈ cents T u, T.par w ∈ sch T u := fun w hw => par_cent T hw
  have hmapsI : ∀ w ∈ I, T.par w ∈ sch T u := fun w hw => par_cent T (mem_filter.1 hw).1
  -- (i) leaves of a prefix are at most its means
  have h1 : ∑ w ∈ I, f w ≤ ∑ w ∈ I, μ w := by
    rw [← sum_fiberwise_of_maps_to hmapsI f, ← sum_fiberwise_of_maps_to hmapsI μ]
    refine sum_le_sum fun c _ => ?_
    set F := (cents T u).filter (T.par · = c) with hF
    have hIF : I.filter (T.par · = c) = F.filter (oC T u g · < t) := by
      ext w; simp only [I, F, mem_filter]; tauto
    rw [hIF]
    have hμ : ∀ w ∈ F.filter (oC T u g · < t), μ w = omean T u c := fun w hw => by
      simp only [μ, (mem_filter.1 (mem_filter.1 hw).1).2]
    rw [sum_congr rfl hμ, sum_const, nsmul_eq_mul]
    have hd := downset_sum F (oC T u g) t f (fun v hv w hw h1 h2 => by
      obtain ⟨hv, ev⟩ := mem_filter.1 hv
      obtain ⟨hw, ew⟩ := mem_filter.1 hw
      rcases oC_key_le T hv hw (show oC T u g v < oC T u g w by omega) with h | ⟨-, h⟩
      · rw [ev, ew] at h; exact absurd h (lt_irrefl _)
      · simp only [f]; exact_mod_cast h)
    unfold omean
    rw [← hF]
    rcases Nat.eq_zero_or_pos #F with h0 | hpos
    · rw [card_eq_zero.1 h0]; simp
    · have hp : (0 : ℚ) < #F := by exact_mod_cast hpos
      rw [mul_div_assoc', le_div_iff₀ hp]
      linarith [hd]
  -- (ii) prefix mean of the means
  have h2 := downset_sum (cents T u) (oC T u g) t μ (fun v hv w hw hvt htw => by
    have hpv := sch_pars T (par_cent T hv)
    have hpw := sch_pars T (par_cent T hw)
    rcases oC_key_le T hv hw (show oC T u g v < oC T u g w by omega) with h | ⟨h, -⟩
    · rw [oP_sch T (par_cent T hv), oP_sch T (par_cent T hw)] at h
      exact enumOf_le (S := sch T u) (κ := omean T u) (par_cent T hv) (par_cent T hw)
        (show oR2 T u (T.par v) < oR2 T u (T.par w) by omega)
    · simp only [μ]; rw [oP_inj T g hpv hpw h])
  have hI : #I = t := (enumOf_enum (cents T u) _).card_filter_lt ht
  rw [hI] at h2
  -- (iii) the means sum to the leaves
  have h3 : ∑ w ∈ cents T u, μ w = ∑ w ∈ cents T u, f w := by
    rw [← sum_fiberwise_of_maps_to hmaps f, ← sum_fiberwise_of_maps_to hmaps μ]
    refine sum_congr rfl fun c _ => ?_
    set F := (cents T u).filter (T.par · = c) with hF
    have hμ : ∀ w ∈ F, μ w = omean T u c := fun w hw => by
      simp only [μ, (mem_filter.1 hw).2]
    rw [sum_congr rfl hμ, sum_const, nsmul_eq_mul]
    unfold omean
    rw [← hF]
    rcases Nat.eq_zero_or_pos #F with h0 | hpos
    · rw [card_eq_zero.1 h0]; simp
    · have hp : (0 : ℚ) < #F := by exact_mod_cast hpos
      simp only [f]
      rw [mul_div_cancel₀ _ hp.ne']
  have hD : (#(fLv T u) : ℚ) = ∑ w ∈ cents T u, f w := by
    rw [card_fLv_sum]; push_cast; rfl
  have hfin : (#(cents T u) : ℚ) * ∑ w ∈ I, f w ≤ (t : ℚ) * #(fLv T u) := by
    rw [hD, ← h3]
    calc (#(cents T u) : ℚ) * ∑ w ∈ I, f w ≤ (#(cents T u) : ℚ) * ∑ w ∈ I, μ w :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := h2
  have e : (∑ w ∈ I, f w) = ((∑ w ∈ I, #(T.ch w) : ℕ) : ℚ) := by push_cast; rfl
  rw [e] at hfin
  exact_mod_cast hfin

/-- Leaf row `l` has centre rank at least `I(D, P)_l`. -/
theorem leaf_rows (u : V) (g : ℕ) {l : ℕ} (hl : l < #(fLv T u)) :
    ((l + 1) * #(cents T u) - 1) / #(fLv T u) ≤ olc T u g l :=
  Scr.group_index (fun i => olc T u g i)
    (fun _ _ h h' => rows_mono (S := fLv T u) (κ := fun x => oC T u g (T.par x)) u h h')
    (fun t ht => by
      unfold olc oL
      rw [card_rows (enumOf_enum (fLv T u) fun x => oC T u g (T.par x)) u
        (fun x => oC T u g (T.par x) < t)]
      exact leaf_pre T u g ht) hl

/-! ### Enumerations and row data -/

theorem bare_or_cent {u w : V} (hw : w ∈ gS T u) (hb : w ∉ bareG T u) : w ∈ cents T u :=
  mem_filter.2 ⟨hw, fun h => hb (mem_filter.2 ⟨hw, h⟩)⟩

theorem cent_not_bare {u w : V} (hw : w ∈ cents T u) : w ∉ bareG T u := fun h =>
  (mem_filter.1 hw).2 (mem_filter.1 h).2

theorem oB_lt {u w : V} (hw : w ∈ bareG T u) : oB T u w < #(bareG T u) :=
  (enumOf_enum (bareG T u) (ogr T u)).lt w hw
theorem oC_lt {u w : V} (g : ℕ) (hw : w ∈ cents T u) : oC T u g w < #(cents T u) :=
  (enumOf_enum (cents T u) _).lt w hw
theorem oL_lt {u x : V} (g : ℕ) (hx : x ∈ fLv T u) : oL T u g x < #(fLv T u) :=
  (enumOf_enum (fLv T u) _).lt x hx

theorem opb_eq {u w : V} (g : ℕ) (hw : w ∈ bareG T u) : opb T u g (oB T u w) = oP T u g (T.par w) := by
  unfold opb; rw [finv_e (S := bareG T u) (e := oB T u) (enumOf_enum _ _) u hw]
theorem opc_eq {u w : V} (g : ℕ) (hw : w ∈ cents T u) : opc T u g (oC T u g w) = oP T u g (T.par w) := by
  unfold opc; rw [finv_e (S := cents T u) (e := oC T u g) (enumOf_enum _ _) u hw]
theorem olc_eq {u x : V} (g : ℕ) (hx : x ∈ fLv T u) : olc T u g (oL T u g x) = oC T u g (T.par x) := by
  unfold olc; rw [finv_e (S := fLv T u) (e := oL T u g) (enumOf_enum _ _) u hx]

theorem oG_bare {u w : V} {g : ℕ} (hw : w ∈ bareG T u) : oG T u g w = oB T u w := by
  simp only [oG, if_pos hw]
theorem oG_cent {u w : V} {g : ℕ} (hw : w ∈ cents T u) : oG T u g w = #(bareG T u) + oC T u g w := by
  simp only [oG, if_neg (cent_not_bare T hw)]

/-- The enumerations of the first refinement realise the row data. -/
theorem enum_gen (u : V) (g : ℕ) :
    Enum T u (tLv T u) (#(hch T u) + s2 T u) (#(bareG T u) + #(cents T u)) #(fLv T u)
      (fun r => if r < #(bareG T u) then opb T u g r else opc T u g (r - #(bareG T u)))
      (fun l => #(bareG T u) + olc T u g l) (oD T u) (oP T u g) (oG T u g) (oL T u g) where
  hD v hv := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
  hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
  hP v hv := oP_lt T g hv
  hPi v hv w hw h := oP_inj T g hv hw h
  hG w hw := by
    by_cases hb : w ∈ bareG T u
    · have := oB_lt T hb
      rw [oG_bare T hb, if_pos this, opb_eq T g hb]
      exact ⟨by omega, rfl⟩
    · have hc := bare_or_cent T hw hb
      have := oC_lt T g hc
      rw [oG_cent T hc, if_neg (by omega), Nat.add_sub_cancel_left, opc_eq T g hc]
      exact ⟨by omega, rfl⟩
  hGi v hv w hw h := by
    have iB : ∀ v ∈ bareG T u, ∀ w ∈ bareG T u, oB T u v = oB T u w → v = w :=
      (enumOf_enum (bareG T u) (ogr T u)).inj
    have iC : ∀ v ∈ cents T u, ∀ w ∈ cents T u, oC T u g v = oC T u g w → v = w :=
      (enumOf_enum (cents T u) _).inj
    by_cases hbv : v ∈ bareG T u <;> by_cases hbw : w ∈ bareG T u
    · rw [oG_bare T hbv, oG_bare T hbw] at h; exact iB v hbv w hbw h
    · have hcw := bare_or_cent T hw hbw
      have := oB_lt T hbv
      rw [oG_bare T hbv, oG_cent T hcw] at h; omega
    · have hcv := bare_or_cent T hv hbv
      have := oB_lt T hbw
      rw [oG_cent T hcv, oG_bare T hbw] at h; omega
    · have hcv := bare_or_cent T hv hbv
      have hcw := bare_or_cent T hw hbw
      rw [oG_cent T hcv, oG_cent T hcw] at h; exact iC v hcv w hcw (by omega)
  hL x hx := ⟨oL_lt T g hx, by rw [olc_eq T g hx, oG_cent T (fLv_cent T hx)]⟩
  hLi := (enumOf_enum (fLv T u) _).inj

theorem getD_map_sub (l : List ℤ) (b : ℤ) {i : ℕ} (hi : i < l.length) :
    (l.map (· - b)).getD i 0 = l.getD i 0 - b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
  rfl

/-- The row data of `stage.tex` (ordinary) for the first refinement, any `(g, b, c)` passing the
two list tests on the vectors `min(I(T, h), h - g) - b`, `min(I(D, P), P - 1 - g) - c`. -/
theorem ordhyp_gen (u : V) {g b c : ℕ} (hgh : g ≤ #(hch T u)) (hgP : g + c + 1 ≤ #(cents T u))
    (hb : b ≤ #(hch T u) - g)
    (h1 : Scr.ListOK ((Scr.cutV #(bareG T u) #(hch T u) (#(hch T u) - g) true).map (· - (b : ℤ))))
    (h2 : Scr.ListOK ((Scr.cutV #(fLv T u) #(cents T u) (#(cents T u) - 1 - g) true).map
      (· - (c : ℤ)))) :
    OrdHyp (#(hch T u) + s2 T u) #(hch T u) g b c #(bareG T u) #(cents T u) #(fLv T u)
      (opb T u g) (opc T u g) (olc T u g) where
  first := ⟨_, h1, by simp [Scr.cutV_len], fun r hr => by
    rw [getD_map_sub _ _ (by rw [Scr.cutV_len]; exact hr), Scr.cutV_getD hr]
    simp only [↓reduceIte]
    have hI := bare_rows T u hr
    set w := finv (bareG T u) (oB T u) u r with hwdef
    have hw := (finv_spec (S := bareG T u) (e := oB T u) (enumOf_enum _ _) u hr)
    have hpb : opb T u g r = oP T u g (T.par w) := rfl
    have key : (ogr T u w < #(hch T u) - g → opb T u g r = ogr T u w) ∧
        (#(hch T u) - g ≤ ogr T u w → #(hch T u) - g ≤ opb T u g r) := by
      rw [hpb]
      unfold ogr
      by_cases hp : T.par w ∈ hch T u
      · rw [if_pos hp]
        refine ⟨fun h => oP_hch_lt T hp h, fun h => by rw [oP_hch_ge T hp h]; omega⟩
      · rw [if_neg hp]
        have hs : T.par w ∈ sch T u := by
          rcases mem_union.1 ((pars_eq T u) ▸ (gS_par T (bare_gS T hw.1)).1) with h | h
          · exact absurd h hp
          · exact h
        rw [oP_sch T hs]
        exact ⟨fun h => by omega, fun _ => by omega⟩
    push_cast [Nat.cast_min]
    omega⟩
  last := ⟨_, h2, by simp [Scr.cutV_len], fun l hl => by
    rw [getD_map_sub _ _ (by rw [Scr.cutV_len]; exact hl), Scr.cutV_getD hl]
    simp only [↓reduceIte]
    have hI := leaf_rows T u g hl
    push_cast [Nat.cast_min]
    omega⟩
  hpb r hr := by
    have hw := (finv_spec (S := bareG T u) (e := oB T u) (enumOf_enum _ _) u hr)
    exact oP_lt T g (gS_par T (bare_gS T hw.1)).1
  hpc j hj := by
    have hw := (finv_spec (S := cents T u) (e := oC T u g) (enumOf_enum _ _) u hj)
    have hs := par_cent T hw.1
    have := oR2_lt T hs
    show _ ≤ oP T u g _ ∧ oP T u g _ + g + 1 ≤ _
    rw [oP_sch T hs]
    omega
  hmono j hj := by
    have := rows_mono (S := cents T u) (κ := fun w => toLex (oP T u g (T.par w), #(T.ch w))) u
      (Nat.le_succ j) hj
    rcases Prod.Lex.toLex_le_toLex.1 this with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  hlc l hl := by
    have hx := (finv_spec (S := fLv T u) (e := oL T u g) (enumOf_enum _ _) u hl)
    exact oC_lt T g (fLv_cent T hx.1)
  hbh := hb
  hgP := hgP

/-- **First refinement at the tree** (profiles.tex Lemma 1 case O with the enumerations above):
for any `(g, b, c)` passing the two list tests, a forced continuation and a terminal profile at
widths `(A, B)` of score `formula + 6(b + g + c)`. -/
theorem gen_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {g b c : ℕ}
    (hgh : g ≤ (tupOf T u).h) (hgP : g + c + 1 ≤ (tupOf T u).P) (hb : b ≤ (tupOf T u).h - g)
    (h1 : Scr.ListOK ((Scr.cutV ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) (tupOf T u).h
      ((tupOf T u).h - g) true).map (· - (b : ℤ))))
    (h2 : Scr.ListOK ((Scr.cutV ((tupOf T u).P + (tupOf T u).e) (tupOf T u).P
      ((tupOf T u).P - 1 - g) true).map (· - (c : ℤ)))) :
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * ((b + g + c : ℕ) : ℤ) := by
  have eT : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = #(bareG T u) := (card_bareG T u).symm
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have eP : (tupOf T u).P = #(cents T u) := rfl
  rw [eT, eh] at h1
  rw [eD, eP] at h2
  have hO := ordhyp_gen T u (g := g) (b := b) (c := c) hgh hgP hb h1 h2
  obtain ⟨hS, hU⟩ := lemma1_ord T col hcol u hO (enum_gen T u g)
  refine ⟨_, _, cont_of_slot' T col hcol u hS, hU, ?_⟩
  have hn := tup_n0' T u
  have es : s2 T u = (tupOf T u).s := rfl
  have et : tLv T u = (tupOf T u).t := rfl
  have hz : ((tupOf T u).eta : ℤ) = (if 0 < (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ ∨
      (tupOf T u).e < (tupOf T u).P then 1 else 0) := by
    unfold Tup.eta Tup.T; split_ifs <;> simp
  have hbL : b ≤ #(hch T u) + s2 T u + (#(bareG T u) + #(cents T u)) := by omega
  have hgc : g + c ≤ #(hch T u) + s2 T u + #(fLv T u) + #(cents T u) - 1 := by omega
  have h1X : 1 ≤ #(hch T u) + s2 T u + #(fLv T u) + #(cents T u) := by omega
  have zT : ((#(bareG T u) : ℕ) : ℤ) = (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ := by
    rw [← eT]; push_cast; ring
  have zD : ((#(fLv T u) : ℕ) : ℤ) = (tupOf T u).P + (tupOf T u).e := by
    rw [← eD]; push_cast; ring
  have zh : ((#(hch T u) : ℕ) : ℤ) = (tupOf T u).h := rfl
  have zP : ((#(cents T u) : ℕ) : ℤ) = (tupOf T u).P := rfl
  have zs : ((s2 T u : ℕ) : ℤ) = (tupOf T u).s := rfl
  have zt : ((tLv T u : ℕ) : ℤ) = (tupOf T u).t := rfl
  unfold sc Scr.formula
  simp only
  rw [hn, ← hz]
  unfold Tup.n0 Tup.M Tup.E
  push_cast [Nat.cast_sub hbL, Nat.cast_sub hgc, Nat.cast_sub h1X]
  simp only [zT, zD, zh, zP, zs, zt]
  ring

end Tree

namespace Scr

theorem foldr_max_mem : ∀ l : List ℕ, l ≠ [] → l.foldr max 0 ∈ l
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: l, _ => by
    have ih := foldr_max_mem (b :: l) (List.cons_ne_nil _ _)
    rw [List.foldr_cons]
    rcases max_choice a ((b :: l).foldr max 0) with e | e
    · rw [e]; exact List.mem_cons_self
    · rw [e]; exact List.mem_cons_of_mem _ ih

/-- `generic` is attained at some `g`, by one of its two refinements. -/
theorem generic_cases (τ : Tup) : ∃ g, g ≤ min τ.h (τ.P - 1) ∧
    (generic τ = cutR (τ.h + τ.l + τ.ρ) τ.h (τ.h - g) true + cutR (τ.P + τ.e) τ.P (τ.P - 1 - g) true + g ∨
      g ≤ (τ.h + 1) / 2 ∧ generic τ = max ((τ.s - τ.l) / 3) (pureR τ.s τ.l τ.P) +
        cutR (τ.P + τ.e) τ.P (τ.P - 1 - g) false + g) := by
  unfold generic
  simp only
  have hm := foldr_max_mem _ (by simp : ((List.range (min τ.h (τ.P - 1) + 1)).map fun g =>
    max (cutR (τ.h + τ.l + τ.ρ) τ.h (τ.h - g) true + cutR (τ.P + τ.e) τ.P (τ.P - 1 - g) true + g)
      (if g ≤ (τ.h + 1) / 2 then max ((τ.s - τ.l) / 3) (pureR τ.s τ.l τ.P) +
        cutR (τ.P + τ.e) τ.P (τ.P - 1 - g) false + g else 0)) ≠ [])
  obtain ⟨g, hg, he⟩ := List.mem_map.1 hm
  refine ⟨g, by simp at hg; omega, ?_⟩
  rw [← he]
  rcases max_choice (cutR (τ.h + τ.l + τ.ρ) τ.h (τ.h - g) true + cutR (τ.P + τ.e) τ.P (τ.P - 1 - g) true + g)
    (if g ≤ (τ.h + 1) / 2 then max ((τ.s - τ.l) / 3) (pureR τ.s τ.l τ.P) +
        cutR (τ.P + τ.e) τ.P (τ.P - 1 - g) false + g else 0) with e | e
  · exact Or.inl e
  · by_cases hc : g ≤ (τ.h + 1) / 2
    · rw [if_pos hc] at e ⊢; exact Or.inr ⟨hc, e⟩
    · left; rw [if_neg hc, max_eq_left (Nat.zero_le _)]

/-- Entries of the mean vector: `I(n, m)_j ≥ j - (n - m)`, also after the cap. -/
theorem cutV_lb {n m cap j : ℕ} (hmn : m ≤ n) (hj : j < n) (hc : j + m ≤ n + cap) :
    (j : ℤ) + m - n ≤ (cutV n m cap true).getD j 0 := by
  rw [cutV_getD hj]
  simp only [↓reduceIte]
  refine le_min (by omega) ?_
  by_cases hk : j + m ≤ n
  · have : (0 : ℤ) ≤ ((((j + 1) * m - 1) / n : ℕ) : ℤ) := by positivity
    omega
  · obtain ⟨k, hk'⟩ : ∃ k, j + m = n + k := ⟨j + m - n, by omega⟩
    have hkm : k < m := by omega
    have key : k * n + 1 ≤ (j + 1) * m := by
      have e1 : (j + 1) * m = j * m + m := by ring
      zify at hk' hkm hmn ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 hmn) (sub_nonneg.2 hkm.le)]
    have : k ≤ ((j + 1) * m - 1) / n := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have : (k : ℤ) ≤ ((((j + 1) * m - 1) / n : ℕ) : ℤ) := by exact_mod_cast this
    omega

/-- The half-list saving on a mean vector: `⌊(n - 1)/2⌋ ∸ (n - m)` passes. -/
theorem cutV_half {n m cap : ℕ} (hmn : m ≤ n) (hc : m ≤ cap + 1) :
    ListOK ((cutV n m cap true).map (· - (((n - 1) / 2 - (n - m) : ℕ) : ℤ))) := by
  by_cases h0 : (n - 1) / 2 ≤ n - m
  · rw [Nat.sub_eq_zero_of_le h0]
    refine listOK_nonneg fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    simpa using cutV_nonneg n m cap true y hy
  · refine listOK_half fun j hj => ?_
    simp only [List.length_map, cutV_len] at hj ⊢
    rw [getD_map_sub _ _ (by rw [cutV_len]; exact hj)]
    have := cutV_lb (cap := cap) hmn hj (by omega)
    push_cast [Nat.cast_sub (show n - m ≤ (n - 1) / 2 by omega), Nat.cast_sub hmn]
    omega

theorem cutM_arith (τ : Tup) (hM : 3 * τ.s + 26 ≤ τ.h + τ.P) (hE : τ.e + τ.l + τ.ρ ≤ τ.s + 7) :
    8 ≤ formula τ + 6 * (((τ.h + τ.l + τ.ρ - 1) / 2 - (τ.l + τ.ρ) + 0 +
      ((τ.P + τ.e - 1) / 2 - τ.e) : ℕ) : ℤ) := by
  unfold formula
  simp only
  split_ifs <;> push_cast <;> omega

end Scr

section Half

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- **Half-list instance of the first refinement** (`source/cut/proof.tex` l.522–531 with [H]):
`g = 0`, first saving `⌊(T-1)/2⌋ ∸ (ℓ + ρ)`, last saving `⌊(D-1)/2⌋ ∸ e`. -/
theorem half_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) :
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) +
        6 * ((((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ - 1) / 2 - ((tupOf T u).l + (tupOf T u).ρ) +
          0 + (((tupOf T u).P + (tupOf T u).e - 1) / 2 - (tupOf T u).e) : ℕ) : ℤ) := by
  have hP : 1 ≤ (tupOf T u).P := le_trans hs (tup_valid' T u).1
  have h1 := Scr.cutV_half (n := (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) (m := (tupOf T u).h)
    (cap := (tupOf T u).h - 0) (by omega) (by omega)
  have h2 := Scr.cutV_half (n := (tupOf T u).P + (tupOf T u).e) (m := (tupOf T u).P)
    (cap := (tupOf T u).P - 1 - 0) (by omega) (by omega)
  rw [show (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ - (tupOf T u).h =
    (tupOf T u).l + (tupOf T u).ρ by omega] at h1
  rw [show (tupOf T u).P + (tupOf T u).e - (tupOf T u).P = (tupOf T u).e by omega] at h2
  exact gen_sav T col hcol u (g := 0) (Nat.zero_le _) (by omega) (by omega) h1 h2

end Half

end SevenFifths
