import SFDsDisp

/-!
# Tree facts for the shape dispatch (`ρ = 0`)
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

theorem mem_profOf {c : V} {x : ℕ} : x ∈ profOf T c ↔ ∃ w ∈ T.ch c, #(T.ch w) = x := by
  unfold profOf; rw [Multiset.mem_sort, Multiset.mem_map]; rfl

theorem profOf_sum (c : V) : (profOf T c).sum = ∑ w ∈ T.ch c, #(T.ch w) := by
  unfold profOf
  rw [← Multiset.sum_coe, Multiset.sort_eq]; rfl

/-- With `ρ = 0`: one bare child per height-one parent, profiles of height-two parents in
`profU m lo E`, and the three sums of the profile vector. -/
theorem disp_facts (u : V) (hρ : (tupOf T u).ρ = 0 ∨ ((tupOf T u).ρ = 1 ∧ (tupOf T u).l = 0)) {m lo E : ℕ}
    (hm : 1 + ((tupOf T u).P - (tupOf T u).s) + (tupOf T u).l ≤ m) (hE : 1 + (tupOf T u).e ≤ E)
    (hlo : lo = 0 ∨ (lo = 1 ∧ (tupOf T u).l = 0)) :
    ((tupOf T u).ρ = 0 → ∀ c ∈ hch T u, #(T.ch c) = 1 ∧ #(bch T c) = 1) ∧
    (∀ c ∈ sch T u, profOf T c ∈ profU m lo E) ∧
    ∀ κ : V → ℕ, ((vsOf T u κ).map List.length).sum = (tupOf T u).P + (tupOf T u).l ∧
      ((vsOf T u κ).map fun p => p.countP (· == 0)).sum = (tupOf T u).l ∧
      ((vsOf T u κ).map List.sum).sum = (tupOf T u).P + (tupOf T u).e := by
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have es : (tupOf T u).s = #(sch T u) := rfl
  have em : (tupOf T u).l = #(mixd T u) := rfl
  have eP : (tupOf T u).P = #(cents T u) := rfl
  have hsb := sum_bare T u
  have hsc := sum_cent T u
  have hsl := sum_leaf T u
  have g1 : ∀ x ∈ hch T u, 1 ≤ #(T.ch x) := fun x hx => (hch_ch T hx).1
  have shch : #(hch T u) ≤ ∑ c ∈ hch T u, #(T.ch c) := by
    rw [card_eq_sum_ones]; exact sum_le_sum g1
  have smix : #(mixd T u) ≤ ∑ c ∈ sch T u, #(bch T c) := by
    have hsub : mixd T u ⊆ sch T u := filter_subset _ _
    calc #(mixd T u) = ∑ c ∈ mixd T u, 1 := by simp
      _ ≤ ∑ c ∈ mixd T u, #(bch T c) := sum_le_sum fun c hc => mixd_bch T hc
      _ ≤ ∑ c ∈ sch T u, #(bch T c) := sum_le_sum_of_subset hsub
  have sB : ∑ c ∈ sch T u, #(bch T c) = (tupOf T u).l := by
    rcases hρ with h | ⟨-, hl⟩
    · omega
    · have h0 : mixd T u = ∅ := card_eq_zero.1 hl
      rw [hl]
      exact sum_eq_zero fun c hc => sch_bch T hc (by simp [h0])
  have hh1 : (tupOf T u).ρ = 0 → ∀ c ∈ hch T u, #(T.ch c) = 1 ∧ #(bch T c) = 1 := fun hρ c hc => by
    have := excess1 (S := hch T u) (g := fun c => #(T.ch c)) g1 hc
    beta_reduce at this
    have := (hch_ch T hc).2; have := g1 c hc
    omega
  refine ⟨hh1, fun c hc => ?_, fun κ => ?_⟩
  · have hb : #(bch T c) ≤ (tupOf T u).l := sB ▸ single_le_sum (f := fun c => #(bch T c))
      (fun _ _ => Nat.zero_le _) hc
    have hcc := excess1 (S := sch T u) (g := fun c => #(cch T c)) (fun x hx => sch_cch T hx) hc
    beta_reduce at hcc
    have h1 := sch_cch T hc
    have hsp := ch_split T c
    refine mem_profU (by rw [profOf_length]; omega) (by rw [profOf_length]; omega)
      (profOf_sorted T c) (fun x hx => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := (mem_profOf T).1 hx
      have hwg : w ∈ gS T u := by
        rw [ds_gS_eq]; exact mem_biUnion.2 ⟨c, sch_pars T hc, hw⟩
      by_cases hb0 : T.ch w = ∅
      · refine ⟨?_, by rw [hb0, card_empty]; omega⟩
        rcases hlo with rfl | ⟨rfl, hl0⟩
        · exact Nat.zero_le _
        · exfalso
          have h0 : mixd T u = ∅ := card_eq_zero.1 hl0
          have := sch_bch T hc (by simp [h0])
          exact (card_pos.2 ⟨w, mem_filter.2 ⟨hw, hb0⟩⟩).ne' this
      · have hwc : w ∈ cents T u := mem_filter.2 ⟨hwg, hb0⟩
        have := excess1 (S := cents T u) (g := fun w => #(T.ch w)) (fun x hx => cent_ch T hx) hwc
        beta_reduce at this
        have := cent_ch T hwc
        refine ⟨?_, by omega⟩
        rcases hlo with rfl | ⟨rfl, -⟩ <;> omega
    · obtain ⟨w, hw⟩ := card_pos.1 (lt_of_lt_of_le zero_lt_one h1)
      obtain ⟨hwc, hne⟩ := mem_filter.1 hw
      exact ⟨_, (mem_profOf T).2 ⟨w, hwc, rfl⟩, card_pos.2 (nonempty_iff_ne_empty.2 hne)⟩
  · rw [sum_vsOf, sum_vsOf, sum_vsOf]
    refine ⟨?_, ?_, ?_⟩
    · rw [sum_congr rfl fun c _ => profOf_length T c]
      have : ∑ c ∈ sch T u, #(T.ch c) = ∑ c ∈ sch T u, #(bch T c) + ∑ c ∈ sch T u, #(cch T c) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun c _ => ch_split T c
      omega
    · rw [← sB]
      refine sum_congr rfl fun c _ => ?_
      rw [profOf_countP]
      unfold bch
      congr 1; ext w; simp [Finset.card_eq_zero]
    · rw [sum_congr rfl fun c _ => profOf_sum T c, ← hsl]
      have hg : ∑ w ∈ gS T u, #(T.ch w) = ∑ c ∈ pars T u, ∑ w ∈ T.ch c, #(T.ch w) := by
        rw [ds_gS_eq, sum_biUnion fun a _ b _ hab => ch_disj T hab]
      have hsplit : ∑ w ∈ gS T u, #(T.ch w) = ∑ w ∈ cents T u, #(T.ch w) :=
        (sum_filter_ne_zero (gS T u)).symm.trans (by
          unfold cents; exact sum_congr (by ext w; simp [Finset.card_eq_zero]) fun _ _ => rfl)
      rw [← hsplit, hg, sum_pars]
      have : ∑ c ∈ hch T u, ∑ w ∈ T.ch c, #(T.ch w) = 0 := sum_eq_zero fun c hc =>
        sum_eq_zero fun w hw => by rw [bare_ch T (ch_hch_bare T hc hw)]
      omega

theorem hch_prof {u c : V} (hc : c ∈ hch T u) : profOf T c = List.replicate #(T.ch c) 0 := by
  refine List.eq_replicate_iff.2 ⟨profOf_length T c, fun x hx => ?_⟩
  obtain ⟨w, hw, rfl⟩ := (mem_profOf T).1 hx
  exact bare_ch T (ch_hch_bare T hc hw)

/-- `ρ = 1`, `ℓ = 0`: the last height-one parent has two (bare) children, the others one. -/
theorem rho1_prof (u : V) (hρ : (tupOf T u).ρ = 1) (hl : (tupOf T u).l = 0) :
    ∀ c ∈ hch T u, profOf T c = if oR1 T u c = (tupOf T u).h - 1 then [0, 0] else [0] := by
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have hsb := sum_bare T u
  have h0 : mixd T u = ∅ := card_eq_zero.1 hl
  have sB : ∑ c ∈ sch T u, #(bch T c) = 0 := sum_eq_zero fun c hc => sch_bch T hc (by simp [h0])
  have g1 : ∀ x ∈ hch T u, 1 ≤ #(T.ch x) := fun x hx => (hch_ch T hx).1
  have shch : #(hch T u) ≤ ∑ c ∈ hch T u, #(T.ch c) := by
    rw [card_eq_sum_ones]; exact sum_le_sum g1
  obtain ⟨c2, hc2, h2⟩ : ∃ c2 ∈ hch T u, 2 ≤ #(T.ch c2) := by
    by_contra hn
    push Not at hn
    have : ∑ c ∈ hch T u, #(T.ch c) ≤ #(hch T u) := by
      rw [card_eq_sum_ones]; exact sum_le_sum fun c hc => by have := hn c hc; omega
    omega
  have hx2 := excess1 (S := hch T u) (g := fun c => #(T.ch c)) g1 hc2
  beta_reduce at hx2
  have one : ∀ c ∈ hch T u, c ≠ c2 → #(T.ch c) = 1 := fun c hc hne => by
    have := excess2 (S := hch T u) (g := fun c => #(T.ch c)) g1 hc hc2 hne
    beta_reduce at this
    have := g1 c hc; omega
  have two : #(T.ch c2) = 2 := by omega
  have hE := enumOf_enum (hch T u) fun c => #(T.ch c)
  have hlt : ∀ c ∈ hch T u, c ≠ c2 → oR1 T u c < oR1 T u c2 := fun c hc hne =>
    enumOf_lt hc hc2 (by rw [one c hc hne, two]; omega)
  have hr2 : oR1 T u c2 = #(hch T u) - 1 := by
    have := card_le_card_of_injOn (oR1 T u) (s := (hch T u).erase c2) (t := range (oR1 T u c2))
      (fun c hc => by
        have hc' := mem_erase.1 (mem_coe.1 hc)
        exact mem_coe.2 (mem_range.2 (hlt c hc'.2 hc'.1)))
      (fun a ha b hb h => hE.inj a (mem_erase.1 (mem_coe.1 ha)).2 b (mem_erase.1 (mem_coe.1 hb)).2 h)
    rw [card_range, card_erase_of_mem hc2] at this
    have := oR1_lt T hc2
    omega
  intro c hc
  rw [hch_prof T hc, eh]
  by_cases hne : c = c2
  · subst hne; rw [if_pos (by omega), two]; rfl
  · have := hlt c hc hne
    rw [if_neg (by omega), one c hc hne]; rfl

theorem enum_dispG (u : V) (κ : V → ℕ) {H S L N D : ℕ} {pp lc rs rc ls lk σ : ℕ → ℕ}
    {ord vs : List (List ℕ)} (hH : #(hch T u) = H) (hS : s2 T u = S) (hL : H + S = L)
    (hH0 : ∀ c ∈ hch T u, profOf T c = ord.getD (oR1 T u c) []) (hv : vsOf T u κ = vs)
    (tσ : ∀ j < S, σ j < S) (tσi : ∀ j < S, ∀ j' < S, σ j = σ j' → j = j')
    (tordS : ∀ j < S, vs.getD j [] = ord.getD (H + σ j) [])
    (tP : ∀ p < L, ∀ i < rc p, rs p + i < N ∧ pp (rs p + i) = p)
    (tL : ∀ r < N, ∀ j < lk r, ls r + j < D ∧ lc (ls r + j) = r)
    (trc : ∀ p < L, (ord.getD p []).length ≤ rc p)
    (tlk : ∀ p < L, ∀ i < rc p, (ord.getD p []).getD i 0 ≤ lk (rs p + i)) :
    Enum T u (tLv T u) L N D pp lc (oD T u) (eDisp T u κ σ) (eGs T (eDisp T u κ σ) rs)
      (eLs T (eDisp T u κ σ) rs ls) := by
  have hE := enumOf_enum (sch T u) κ
  have eh : ∀ c ∈ hch T u, eDisp T u κ σ c = oR1 T u c := fun c hc => by simp only [eDisp, if_pos hc]
  have es : ∀ c ∈ sch T u, eDisp T u κ σ c = H + σ (enumOf (sch T u) κ c) := fun c hc => by
    simp only [eDisp, if_neg (disjoint_right.1 (hch_sch_disj T u) hc), hH]
  have hsl : ∀ c ∈ sch T u, enumOf (sch T u) κ c < S := fun c hc => by
    rw [← hS, es2]; exact hE.lt c hc
  refine enum_prof T u (ord := ord) (fun v hv' => ?_) (fun v hv' w hw h => ?_) (fun c hc => ?_)
    tP tL trc tlk
  · rcases mem_union.1 ((pars_eq T u) ▸ hv') with a | a
    · rw [eh v a]; have := oR1_lt T a; omega
    · rw [es v a]; have := tσ _ (hsl v a); omega
  · rcases mem_union.1 ((pars_eq T u) ▸ hv') with a | a <;>
      rcases mem_union.1 ((pars_eq T u) ▸ hw) with b | b
    · rw [eh v a, eh w b] at h; exact (enumOf_enum (hch T u) fun c => #(T.ch c)).inj v a w b h
    · rw [eh v a, es w b] at h; have := oR1_lt T a; omega
    · rw [es v a, eh w b] at h; have := oR1_lt T b; omega
    · rw [es v a, es w b] at h
      exact hE.inj v a w b (tσi _ (hsl v a) _ (hsl w b) (by omega))
  · rcases mem_union.1 ((pars_eq T u) ▸ hc) with a | a
    · rw [eh c a, hH0 c a]
    · rw [es c a, ← tordS _ (hsl c a), ← hv, vsOf_getD T u κ a]

end Tree

end SevenFifths
