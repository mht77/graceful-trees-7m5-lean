import SFFinX

/-!
# `x_W` from the generic terminal construction

The unit profile `(A + k, B + k)` of the seven `X` words is `profiles.tex` Lemma 1 case O
(`lemma1_ord`) at `g = b = 0`, `c = ⌊P/3⌋`; with it `x_W_of_unit` gives `x_W`. The counts of the
short tree are read off the parent word through `ch_shape`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- Word children of `i`: vertex `j + 1` has parent `w[j]`. -/
def chW (w : List ℕ) (i : ℕ) : Finset ℕ :=
  ((range w.length).filter (fun j => w.getD j 0 = i)).image (· + 1)

def lvlW (w : List ℕ) : ℕ → ℕ → Finset ℕ
  | 0, i => {i}
  | k + 1, i => (lvlW w k i).biUnion (chW w)

theorem chW_sub (w : List ℕ) (i : ℕ) : chW w i ⊆ range (w.length + 1) := by
  intro j hj
  simp only [chW, mem_image, mem_filter, mem_range] at hj
  obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hj
  exact mem_range.2 (by omega)

theorem lvlW_sub (w : List ℕ) : ∀ k i, i < w.length + 1 → lvlW w k i ⊆ range (w.length + 1)
  | 0, i, hi => by simp [lvlW, hi]
  | k + 1, i, _ => by
    intro j hj
    simp only [lvlW, mem_biUnion] at hj
    obtain ⟨a, -, ha⟩ := hj
    exact chW_sub w a ha

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {T : RTree V} {u : V} {w : List ℕ} {f : ℕ → V}

theorem ch_shape (hf0 : f 0 = u) (hinj : Set.InjOn f (range (w.length + 1) : Set ℕ))
    (hd : T.desc u = (range (w.length + 1)).image f)
    (hp : ∀ i < w.length, T.par (f (i + 1)) = f (w.getD i 0))
    (hb : ∀ i < w.length, w.getD i 0 < w.length + 1) {i : ℕ} (hi : i < w.length + 1) :
    T.ch (f i) = (chW w i).image f := by
  have hfi : f i ∈ T.desc u := hd ▸ mem_image_of_mem f (mem_range.2 hi)
  ext v
  simp only [RTree.mem_ch, chW, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨hvr, hpv⟩
    have hv : v ∈ T.desc u := by
      obtain ⟨m, hm⟩ := RTree.mem_desc.1 hfi
      exact RTree.mem_desc.2 ⟨m + 1, by rw [Function.iterate_succ_apply, hpv, hm]⟩
    rw [hd] at hv
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hv
    rcases m with _ | j
    · exfalso
      rw [hf0] at hvr hpv
      have hu : u ∈ T.ch (T.par u) := RTree.mem_ch.2 ⟨hvr, rfl⟩
      obtain ⟨n, hn⟩ := RTree.mem_desc.1 (hpv ▸ hfi)
      exact RTree.not_anc_of_ch hu n hn
    · have hj : j < w.length := by simp at hm; omega
      refine ⟨j + 1, ⟨j, ⟨hj, ?_⟩, rfl⟩, rfl⟩
      rw [hp j hj] at hpv
      exact hinj (by simpa using hb j hj) (by simpa using hi) hpv
  · rintro ⟨_, ⟨j, ⟨hj, hji⟩, rfl⟩, rfl⟩
    refine ⟨fun hr => ?_, by rw [hp j hj, hji]⟩
    have hm : f (j + 1) ∈ T.desc u := hd ▸ mem_image_of_mem f (mem_range.2 (by omega))
    have hu := RTree.root_of_mem_desc (hr ▸ hm)
    rw [← hu, ← hf0] at hr
    have := hinj (by simp; omega) (by simp) hr
    omega

/-- Levels below `f i` are images of word levels. -/
theorem lvl_shape (hf0 : f 0 = u) (hinj : Set.InjOn f (range (w.length + 1) : Set ℕ))
    (hd : T.desc u = (range (w.length + 1)).image f)
    (hp : ∀ i < w.length, T.par (f (i + 1)) = f (w.getD i 0))
    (hb : ∀ i < w.length, w.getD i 0 < w.length + 1) :
    ∀ k i, i < w.length + 1 → T.lvl k (f i) = (lvlW w k i).image f
  | 0, i, _ => by simp [RTree.lvl, lvlW]
  | k + 1, i, hi => by
    rw [RTree.lvl, lvl_shape hf0 hinj hd hp hb k i hi, lvlW, image_biUnion, biUnion_image]
    refine biUnion_congr rfl fun j hj => ?_
    exact ch_shape hf0 hinj hd hp hb (mem_range.1 (lvlW_sub w k i hi hj))


theorem img_filter {S : Finset ℕ} (p : V → Prop) [DecidablePred p] (q : ℕ → Prop) [DecidablePred q]
    (h : ∀ i ∈ S, p (f i) ↔ q i) : (S.image f).filter p = (S.filter q).image f := by
  ext v
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hp⟩
    exact ⟨i, ⟨hi, (h i hi).1 hp⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hq⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, (h i hi).2 hq⟩

theorem card_img (hinj : Set.InjOn f (range (w.length + 1) : Set ℕ)) {S : Finset ℕ}
    (hS : S ⊆ range (w.length + 1)) : #(S.image f) = #S :=
  card_image_of_injOn fun a ha b hb e => hinj (by simpa using hS ha) (by simpa using hS hb) e

/-- The data of a shape with bounded parent entries. -/
structure ShD (T : RTree V) (u : V) (w : List ℕ) (f : ℕ → V) : Prop where
  f0 : f 0 = u
  inj : Set.InjOn f (range (w.length + 1) : Set ℕ)
  desc : T.desc u = (range (w.length + 1)).image f
  par : ∀ i < w.length, T.par (f (i + 1)) = f (w.getD i 0)
  bd : ∀ i < w.length, w.getD i 0 < w.length + 1

theorem ShD.ch (h : ShD T u w f) {i : ℕ} (hi : i < w.length + 1) : T.ch (f i) = (chW w i).image f :=
  ch_shape h.f0 h.inj h.desc h.par h.bd hi

theorem ShD.ht (h : ShD T u w f) (k : ℕ) {i : ℕ} (hi : i < w.length + 1) :
    T.HtGe k (f i) ↔ (lvlW w k i).Nonempty := by
  rw [RTree.HtGe, lvl_shape h.f0 h.inj h.desc h.par h.bd k i hi, image_nonempty]

theorem ShD.chE (h : ShD T u w f) {i : ℕ} (hi : i < w.length + 1) : T.ch (f i) = ∅ ↔ chW w i = ∅ := by
  rw [h.ch hi, image_eq_empty]

theorem ShD.bU (h : ShD T u w f) {S : Finset ℕ} (hS : S ⊆ range (w.length + 1)) :
    (S.image f).biUnion T.ch = (S.biUnion (chW w)).image f := by
  rw [image_biUnion, biUnion_image]
  exact biUnion_congr rfl fun i hi => h.ch (mem_range.1 (hS hi))

theorem bU_sub {S : Finset ℕ} : S.biUnion (chW w) ⊆ range (w.length + 1) := fun j hj => by
  obtain ⟨i, -, hi⟩ := mem_biUnion.1 hj
  exact chW_sub w i hi

theorem filt_sub {S : Finset ℕ} (hS : S ⊆ range (w.length + 1)) (q : ℕ → Prop) [DecidablePred q] :
    S.filter q ⊆ range (w.length + 1) := (filter_subset _ _).trans hS

end Tree

/-! ### Word-level classes of the root `0` -/

def chR (w : List ℕ) : Finset ℕ := chW w 0
def shW (w : List ℕ) : Finset ℕ := (chR w).filter fun c => ¬ (lvlW w 3 c).Nonempty
def gSW (w : List ℕ) : Finset ℕ := (shW w).biUnion (chW w)
def hchW (w : List ℕ) : Finset ℕ :=
  (chR w).filter fun c => (lvlW w 1 c).Nonempty ∧ ¬ (lvlW w 2 c).Nonempty
def s2W (w : List ℕ) : Finset ℕ :=
  (chR w).filter fun c => (lvlW w 2 c).Nonempty ∧ ¬ (lvlW w 3 c).Nonempty
def bareW (w : List ℕ) : Finset ℕ := (gSW w).filter fun x => chW w x = ∅
def centW (w : List ℕ) : Finset ℕ := (gSW w).filter fun x => chW w x ≠ ∅
def fLvW (w : List ℕ) : Finset ℕ := (gSW w).biUnion (chW w)
def tLvW (w : List ℕ) : Finset ℕ := (chR w).filter fun c => chW w c = ∅

section Tree2

variable {V : Type*} [Fintype V] [DecidableEq V] {T : RTree V} {u : V} {w : List ℕ} {f : ℕ → V}

theorem ShD.chu (h : ShD T u w f) : T.ch u = (chR w).image f := by
  rw [← h.f0]; exact h.ch (by omega)

theorem chR_sub (w : List ℕ) : chR w ⊆ range (w.length + 1) := chW_sub w 0

open Classical in
theorem ShD.sh_eq (h : ShD T u w f) : (T.ch u).filter (fun c => ¬ T.HtGe 3 c) = (shW w).image f := by
  classical
  rw [h.chu]
  convert img_filter (fun c => ¬ T.HtGe 3 c) (fun c => ¬ (lvlW w 3 c).Nonempty) fun i hi =>
    not_congr (h.ht 3 (mem_range.1 (chR_sub w hi)))
  ext c; simp [shW]

theorem ShD.gS_eq (h : ShD T u w f) : gS T u = (gSW w).image f := by
  classical
  unfold gS gSW
  rw [h.sh_eq]
  exact h.bU (filt_sub (chR_sub w) _)

theorem gSW_sub (w : List ℕ) : gSW w ⊆ range (w.length + 1) := bU_sub

theorem ShD.hch_eq (h : ShD T u w f) : hch T u = (hchW w).image f := by
  classical
  unfold hch hchW
  rw [h.chu]
  convert img_filter (fun c => T.HtGe 1 c ∧ ¬ T.HtGe 2 c)
    (fun c => (lvlW w 1 c).Nonempty ∧ ¬ (lvlW w 2 c).Nonempty) fun i hi => and_congr (h.ht 1 (mem_range.1 (chR_sub w hi)))
    (not_congr (h.ht 2 (mem_range.1 (chR_sub w hi))))

theorem ShD.s2_eq (h : ShD T u w f) : s2 T u = #(s2W w) := by
  classical
  unfold s2 s2W
  rw [h.chu]
  rw [img_filter (fun c => T.HtGe 2 c ∧ ¬ T.HtGe 3 c)
    (fun c => (lvlW w 2 c).Nonempty ∧ ¬ (lvlW w 3 c).Nonempty) fun i hi =>
      and_congr (h.ht 2 (mem_range.1 (chR_sub w hi))) (not_congr (h.ht 3 (mem_range.1 (chR_sub w hi))))]
  exact card_img h.inj (filt_sub (chR_sub w) _)

theorem ShD.tLv_eq (h : ShD T u w f) : tLv T u = #(tLvW w) := by
  classical
  unfold tLv tLvW
  rw [h.chu]
  rw [img_filter (fun c => T.ch c = ∅) (fun c => chW w c = ∅) fun i hi =>
    h.chE (mem_range.1 (chR_sub w hi))]
  exact card_img h.inj (filt_sub (chR_sub w) _)

theorem ShD.bare_eq (h : ShD T u w f) : #(bareG T u) = #(bareW w) := by
  classical
  unfold bareG bareW
  rw [h.gS_eq]
  rw [img_filter (fun c => T.ch c = ∅) (fun c => chW w c = ∅) fun i hi =>
    h.chE (mem_range.1 (gSW_sub w hi))]
  exact card_img h.inj (filt_sub (gSW_sub w) _)

theorem ShD.cent_eq (h : ShD T u w f) : #(cents T u) = #(centW w) := by
  classical
  unfold cents centW
  rw [h.gS_eq]
  rw [img_filter (fun c => T.ch c ≠ ∅) (fun c => chW w c ≠ ∅) fun i hi =>
    not_congr (h.chE (mem_range.1 (gSW_sub w hi)))]
  exact card_img h.inj (filt_sub (gSW_sub w) _)

theorem ShD.fLv_eq (h : ShD T u w f) : #(fLv T u) = #(fLvW w) := by
  unfold fLv fLvW
  rw [h.gS_eq, h.bU (gSW_sub w)]
  exact card_img h.inj bU_sub

theorem ShD.hchc_eq (h : ShD T u w f) : #(hch T u) = #(hchW w) := by
  rw [h.hch_eq]; exact card_img h.inj (filt_sub (chR_sub w) _)

/-- With no child of height three the short tree is everything below `u`. -/
theorem ShD.shortT_eq (h : ShD T u w f) (h3 : ∀ c ∈ chR w, ¬ (lvlW w 3 c).Nonempty) :
    shortT T u = T.desc u := by
  classical
  have hf : (T.ch u).filter (fun c => ¬ T.HtGe 3 c) = T.ch u := by
    refine filter_true_of_mem fun c hc => ?_
    rw [h.chu] at hc
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
    rw [h.ht 3 (mem_range.1 (chR_sub w hi))]
    exact h3 i hi
  ext v
  rw [shortT, hf, mem_insert, mem_biUnion, RTree.mem_desc_iff]

end Tree2


section Unit

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- A word with two height-two children, no bare grandchild, `P` centres and `D` final leaves has
the terminal unit profile `(2 + P, 2 + D + P - 1 - c)` whenever the last list test passes at `c`. -/
theorem unit_of_word (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {w : List ℕ}
    (hs : IsShape T u w) (hbd : ∀ i < w.length, w.getD i 0 < w.length + 1)
    (h3 : ∀ c ∈ chR w, ¬ (lvlW w 3 c).Nonempty) {P D c A B : ℕ} (hh : #(hchW w) = 0)
    (hs2 : #(s2W w) = 2) (hbare : #(bareW w) = 0) (hcent : #(centW w) = P) (hf : #(fLvW w) = D)
    (ht : #(tLvW w) = 0) (hc : c + 1 ≤ P)
    (hL : Scr.ListOK ((Scr.cutV D P (P - 1) true).map (· - (c : ℤ))))
    (hA : A = 2 + P) (hB : B = 2 + D + P - 1 - c) :
    UProf T.par col (T.desc u) u A B := by
  obtain ⟨f, hf0, hinj, hd, hp⟩ := hs
  have h : ShD T u w f := ⟨hf0, hinj, hd, hp, hbd⟩
  have e1 : #(hch T u) = 0 := by rw [h.hchc_eq, hh]
  have e2 : s2 T u = 2 := by rw [h.s2_eq, hs2]
  have e3 : #(bareG T u) = 0 := by rw [h.bare_eq, hbare]
  have e4 : #(cents T u) = P := by rw [h.cent_eq, hcent]
  have e5 : #(fLv T u) = D := by rw [h.fLv_eq, hf]
  have e6 : tLv T u = 0 := by rw [h.tLv_eq, ht]
  have h1 : Scr.ListOK ((Scr.cutV #(bareG T u) #(hch T u) (#(hch T u) - 0) true).map
      (· - ((0 : ℕ) : ℤ))) := by
    rw [e1, e3]; exact Scr.listOK_nonneg (by simp [Scr.cutV])
  have h2 : Scr.ListOK ((Scr.cutV #(fLv T u) #(cents T u) (#(cents T u) - 1 - 0) true).map
      (· - (c : ℤ))) := by
    rw [e4, e5]; simpa using hL
  have hO := ordhyp_gen T u (g := 0) (b := 0) (c := c) (Nat.zero_le _) (by omega) (by omega) h1 h2
  have hU := (lemma1_ord T col hcol u hO (enum_gen T u 0)).2
  rw [h.shortT_eq h3, e1, e2, e3, e4, e5, e6] at hU
  rw [hA, hB]
  convert hU using 2 <;> omega

theorem okX1 : Scr.ListOK ((Scr.cutV 3 3 (3 - 1) true).map (· - ((1 : ℕ) : ℤ))) :=
  Scr.okL_sound (by decide) (by decide)
theorem okX2 : Scr.ListOK ((Scr.cutV 5 4 (4 - 1) true).map (· - ((1 : ℕ) : ℤ))) :=
  Scr.okL_sound (by decide) (by decide)
theorem okX3 : Scr.ListOK ((Scr.cutV 6 6 (6 - 1) true).map (· - ((2 : ℕ) : ℤ))) :=
  Scr.okL_sound (by decide) (by decide)

/-- The unit profile of the seven `X` words (`source-18b/zerox/proof.tex` l.20–29: the terminal
widths at `b = 0`, `S = ⌊P/3⌋`). -/
theorem x_unit (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {e : List ℕ × ℕ × ℕ}
    (he : e ∈ Xlist) (hs : IsShape T u e.1) : UProf T.par col (T.desc u) u e.2.1 e.2.2 := by
  simp only [Xlist, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact unit_of_word T col hcol u hs (by decide) (by decide) (P := 3) (D := 3) (c := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) okX1 rfl rfl
  all_goals first
    | exact unit_of_word T col hcol u hs (by decide) (by decide) (P := 4) (D := 5) (c := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) okX2 rfl rfl
    | exact unit_of_word T col hcol u hs (by decide) (by decide) (P := 6) (D := 6) (c := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) okX3 rfl rfl

/-- **[X] Lemma 1** (`x_W` of `SFPlace`). -/
theorem x_W_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {e : List ℕ × ℕ × ℕ}
    (he : e ∈ Xlist) (hs : IsShape T u e.1) :
    Prof T.par col (T.desc u) u ((⟨2, 2, true, true⟩ : Sl).lenX (e.2.1 - 1))
      ((⟨2, 2, true, true⟩ : Sl).lenY (e.2.2 - 1)) :=
  x_W_of_unit T col hcol u he hs (x_unit T col hcol u he hs)

end Unit

end SevenFifths
