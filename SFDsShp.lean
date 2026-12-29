import SFDsGen

/-!
# Shapes of the short tree for the special rows

Per-parent counts (`bch`, `cch`: bare and centre children), the three count identities, an
excess bound, and the parent order `ePk κ` (height-one parents by child count, then the
height-two parents by a key `κ`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

theorem excess2 {α : Type*} [DecidableEq α] {S : Finset α} {g : α → ℕ} (h1 : ∀ x ∈ S, 1 ≤ g x)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : g x + g y + (#S - 2) ≤ ∑ z ∈ S, g z := by
  have hy' : y ∈ S.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
  rw [← add_sum_erase S g hx, ← add_sum_erase _ g hy']
  have : #((S.erase x).erase y) = #S - 2 := by
    rw [card_erase_of_mem hy', card_erase_of_mem hx]; omega
  have h2 : #((S.erase x).erase y) ≤ ∑ z ∈ (S.erase x).erase y, g z := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun z hz => h1 z (mem_of_mem_erase (mem_of_mem_erase hz))
  omega

theorem excess1 {α : Type*} [DecidableEq α] {S : Finset α} {g : α → ℕ} (h1 : ∀ x ∈ S, 1 ≤ g x)
    {x : α} (hx : x ∈ S) : g x + (#S - 1) ≤ ∑ z ∈ S, g z := by
  rw [← add_sum_erase S g hx]
  have h2 : #(S.erase x) ≤ ∑ z ∈ S.erase x, g z := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun z hz => h1 z (mem_of_mem_erase hz)
  rw [card_erase_of_mem hx] at h2
  omega

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

noncomputable def bch (c : V) : Finset V := (T.ch c).filter fun w => T.ch w = ∅
noncomputable def cch (c : V) : Finset V := (T.ch c).filter fun w => T.ch w ≠ ∅

theorem ch_split (c : V) : #(T.ch c) = #(bch T c) + #(cch T c) := by
  unfold bch cch; rw [card_filter_add_card_filter_not]

theorem ds_gS_eq (u : V) : gS T u = (pars T u).biUnion T.ch := by
  ext w
  simp only [mem_gS, pars, mem_biUnion, mem_filter]
  constructor
  · rintro ⟨c, hc, h3, hw⟩; exact ⟨c, ⟨hc, h3, ne_empty_of_mem hw⟩, hw⟩
  · rintro ⟨c, ⟨hc, h3, -⟩, hw⟩; exact ⟨c, hc, h3, hw⟩

theorem card_bareG_sum (u : V) : #(bareG T u) = ∑ c ∈ pars T u, #(bch T c) := by
  have : bareG T u = (pars T u).biUnion (bch T) := by
    unfold bareG bch; rw [ds_gS_eq, filter_biUnion]
  rw [this]
  exact Finset.card_biUnion fun a _ b _ hab => (ch_disj T hab).mono (filter_subset _ _)
    (filter_subset _ _)

theorem card_cents_sum (u : V) : #(cents T u) = ∑ c ∈ pars T u, #(cch T c) := by
  have : cents T u = (pars T u).biUnion (cch T) := by
    unfold cents cch; rw [ds_gS_eq, filter_biUnion]
  rw [this]
  exact Finset.card_biUnion fun a _ b _ hab => (ch_disj T hab).mono (filter_subset _ _)
    (filter_subset _ _)

theorem sum_pars (u : V) (g : V → ℕ) :
    ∑ c ∈ pars T u, g c = ∑ c ∈ hch T u, g c + ∑ c ∈ sch T u, g c := by
  rw [pars_eq, sum_union (hch_sch_disj T u)]

theorem hch_cch {u c : V} (hc : c ∈ hch T u) : cch T c = ∅ :=
  filter_eq_empty_iff.2 fun w hw hne =>
    ((mem_hch T).1 hc).2.2 (htGe_of_ch T hw ((htGe_one T).2 hne))

theorem hch_ch {u c : V} (hc : c ∈ hch T u) : 1 ≤ #(T.ch c) ∧ #(bch T c) = #(T.ch c) := by
  have h := ch_split T c
  rw [hch_cch T hc, card_empty] at h
  exact ⟨card_pos.2 (nonempty_iff_ne_empty.2 ((htGe_one T).1 ((mem_hch T).1 hc).2.1)), by omega⟩

theorem sch_cch {u c : V} (hc : c ∈ sch T u) : 1 ≤ #(cch T c) := by
  obtain ⟨-, h2, -⟩ := (mem_sch T).1 hc
  obtain ⟨w, hw, h1⟩ := (htGe_succ T).1 h2
  exact card_pos.2 ⟨w, mem_filter.2 ⟨hw, (htGe_one T).1 h1⟩⟩

theorem sch_bch {u c : V} (hc : c ∈ sch T u) (hm : c ∉ mixd T u) : #(bch T c) = 0 :=
  card_eq_zero.2 (filter_eq_empty_iff.2 fun w hw h => hm ((mem_mixd T).2 ⟨hc, w, hw, h⟩))

theorem mixd_bch {u c : V} (hm : c ∈ mixd T u) : 1 ≤ #(bch T c) := by
  obtain ⟨-, w, hw, h⟩ := (mem_mixd T).1 hm
  exact card_pos.2 ⟨w, mem_filter.2 ⟨hw, h⟩⟩

theorem cent_ch {u w : V} (hw : w ∈ cents T u) : 1 ≤ #(T.ch w) :=
  card_pos.2 (nonempty_iff_ne_empty.2 (mem_filter.1 hw).2)

/-- The three count identities. -/
theorem sum_bare (u : V) : ∑ c ∈ hch T u, #(T.ch c) + ∑ c ∈ sch T u, #(bch T c) =
    (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ := by
  have e : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = (tupOf T u).T := rfl
  rw [e, ← card_bareG T u, card_bareG_sum, sum_pars]
  congr 1
  exact sum_congr rfl fun c hc => (hch_ch T hc).2.symm

theorem sum_cent (u : V) : ∑ c ∈ sch T u, #(cch T c) = (tupOf T u).P := by
  have e : (tupOf T u).P = #(cents T u) := rfl
  rw [e, card_cents_sum, sum_pars]
  have : ∑ c ∈ hch T u, #(cch T c) = 0 := sum_eq_zero fun c hc => by rw [hch_cch T hc, card_empty]
  omega

theorem sum_leaf (u : V) : ∑ w ∈ cents T u, #(T.ch w) = (tupOf T u).P + (tupOf T u).e := by
  rw [← card_fLv_sum, card_fLv]; rfl

theorem cent_par_cch {u w : V} (hw : w ∈ cents T u) : w ∈ cch T (T.par w) := by
  obtain ⟨-, hwc, -⟩ := gS_par T (cent_gS T hw)
  exact mem_filter.2 ⟨hwc, (mem_filter.1 hw).2⟩

theorem bare_ch {u w : V} (hw : w ∈ bareG T u) : #(T.ch w) = 0 := by
  rw [(mem_filter.1 hw).2, card_empty]

/-! ### Parent order -/

/-- Height-one parents by child count, then height-two parents by `κ`. -/
noncomputable def ePk (u : V) (κ : V → ℕ) (c : V) : ℕ :=
  if c ∈ hch T u then oR1 T u c else #(hch T u) + enumOf (sch T u) κ c

theorem ePk_hch {u c : V} {κ : V → ℕ} (hc : c ∈ hch T u) : ePk T u κ c = oR1 T u c := by
  simp only [ePk, if_pos hc]

theorem ePk_sch {u c : V} {κ : V → ℕ} (hc : c ∈ sch T u) :
    ePk T u κ c = #(hch T u) + enumOf (sch T u) κ c := by
  simp only [ePk, if_neg (disjoint_right.1 (hch_sch_disj T u) hc)]

theorem ePk_lt (u : V) (κ : V → ℕ) : ∀ v ∈ pars T u, ePk T u κ v < #(hch T u) + s2 T u := by
  intro v hv
  rcases mem_union.1 ((pars_eq T u) ▸ hv) with h | h
  · rw [ePk_hch T h]; have := oR1_lt T h; omega
  · rw [ePk_sch T h]; have := (enumOf_enum (sch T u) κ).lt v h
    have e : s2 T u = #(sch T u) := rfl
    omega

theorem ePk_inj (u : V) (κ : V → ℕ) :
    ∀ v ∈ pars T u, ∀ w ∈ pars T u, ePk T u κ v = ePk T u κ w → v = w := by
  intro v hv w hw h
  have i1 := (enumOf_enum (hch T u) fun c => #(T.ch c)).inj
  have i2 := (enumOf_enum (sch T u) κ).inj
  rcases mem_union.1 ((pars_eq T u) ▸ hv) with a | a <;>
    rcases mem_union.1 ((pars_eq T u) ▸ hw) with b | b
  · rw [ePk_hch T a, ePk_hch T b] at h; exact i1 v a w b h
  · rw [ePk_hch T a, ePk_sch T b] at h; have := oR1_lt T a; omega
  · rw [ePk_sch T a, ePk_hch T b] at h; have := oR1_lt T b; omega
  · rw [ePk_sch T a, ePk_sch T b] at h; exact i2 v a w b (by omega)

/-- `hlk` reduces to the centres. -/
theorem hlk_of {u : V} {lk : ℕ → ℕ} {eG : V → ℕ}
    (h : ∀ w ∈ cents T u, #(T.ch w) ≤ lk (eG w)) : ∀ w ∈ gS T u, #(T.ch w) ≤ lk (eG w) := by
  intro w hw
  by_cases hb : w ∈ bareG T u
  · rw [bare_ch T hb]; exact Nat.zero_le _
  · exact h w (bare_or_cent T hw hb)

/-- `hrc` from the two kinds of parents. -/
theorem hrc_of {u : V} {rc : ℕ → ℕ} {eP : V → ℕ}
    (h1 : ∀ c ∈ hch T u, #(T.ch c) ≤ rc (eP c)) (h2 : ∀ c ∈ sch T u, #(T.ch c) ≤ rc (eP c)) :
    ∀ c ∈ pars T u, #(T.ch c) ≤ rc (eP c) := by
  intro c hc
  rcases mem_union.1 ((pars_eq T u) ▸ hc) with a | a
  · exact h1 c a
  · exact h2 c a

end Tree

end SevenFifths
