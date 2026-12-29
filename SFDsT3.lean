import SFDsT2

/-!
# [R] Theorem 1, tree side: the profile data of a plan satisfy `ProfOK`
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

theorem DsD.plan_len {mixed pure : List ℕ} {fs : List ℕ × List ℕ} (h : fs ∈ Scr.plans mixed pure) :
    fs.1.length + fs.2.length = mixed.length + pure.length := by
  rcases DsD.plans_shape h with ⟨k, hk, rfl⟩ | ⟨hm, rfl⟩
  · simp; omega
  · rcases mixed.eq_nil_or_concat with h | ⟨L, b, rfl⟩
    · exact absurd h hm
    · simp; omega

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

theorem ordK_getD (u : V) (k : ℕ) {p : ℕ} (hp : p < #(hch T u) + s2 T u) :
    (ordK T u k).getD p [] = profOf T (parK T u k p) := by
  unfold ordK
  rw [DsD.getD_map' _ 0 [] (by simpa using hp), List.getD_eq_getElem?_getD, List.getElem?_range hp,
    Option.getD_some]

theorem sum_parK (u : V) {k : ℕ} (hk : k ≤ #(pureS T u)) (F : V → ℕ) :
    ∑ p ∈ range (#(hch T u) + s2 T u), F (parK T u k p) = ∑ c ∈ pars T u, F c := by
  rw [← card_pars]; exact sum_finv (ePK_enum T u hk) u F

theorem nbOf_hch {u c : V} (hc : c ∈ hch T u) : nbOf T c = #(T.ch c) := (hch_ch T hc).2

theorem sum_nb (u : V) {k : ℕ} (hk : k ≤ #(pureS T u)) :
    ∑ p ∈ range (#(hch T u) + s2 T u), nbOf T (parK T u k p) =
      (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ := by
  rw [sum_parK T u hk, sum_pars, ← sum_bare T u]
  congr 1
  exact sum_congr rfl fun c hc => nbOf_hch T hc

theorem sum_cc (u : V) {k : ℕ} (hk : k ≤ #(pureS T u)) :
    ∑ i ∈ range (s2 T u), ccOf T (parK T u k (#(hch T u) + i)) = (tupOf T u).P := by
  have h1 := sum_parK T u hk (ccOf T)
  rw [sum_range_add, sum_pars] at h1
  have z1 : ∑ p ∈ range #(hch T u), ccOf T (parK T u k p) = 0 :=
    sum_eq_zero fun p hp => by
      unfold ccOf; rw [hch_cch T (parK_hch T u hk (mem_range.1 hp)), card_empty]
  have z2 : ∑ c ∈ hch T u, ccOf T c = 0 := sum_eq_zero fun c hc => by
    unfold ccOf; rw [hch_cch T hc, card_empty]
  rw [z1, z2, zero_add, zero_add] at h1
  rw [h1]; exact sum_cent T u

theorem profOf_zero (c : V) :
    ∀ t < (profOf T c).length, ((profOf T c).getD t 0 = 0 ↔ t < nbOf T c) := by
  refine zero_prefix _ _ (profOf_sorted T c) ?_
  rw [profOf_countP]
  unfold nbOf bch
  congr 1
  exact filter_congr fun w _ => by simp [card_eq_zero]

theorem sum_leaves (u : V) {k : ℕ} (hk : k ≤ #(pureS T u)) :
    ∑ p ∈ range (#(hch T u) + s2 T u), (profOf T (parK T u k p)).sum =
      (tupOf T u).P + (tupOf T u).e := by
  rw [sum_parK T u hk (fun c => (profOf T c).sum)]
  simp only [profOf_sum]
  rw [← sum_biUnion (fun a _ b _ hab => ch_disj T hab), ← ds_gS_eq, ← sum_leaf T u]
  symm
  refine sum_filter_of_ne fun w _ hw => ?_
  intro h; exact hw (by rw [h, card_empty])

/-- **The profile data of a plan**. -/
theorem profOK_tree (u : V) (hs : 0 < s2 T u) {first second : List ℕ} {k : ℕ}
    (hk : k ≤ #(pureS T u))
    (hlen : first.length + second.length = #(mixd T u) + #(pureS T u))
    (hl1 : first.length = #(mixd T u) + #(pureS T u) - k ∨
      (k = #(pureS T u) ∧ mixL T u ≠ [] ∧ first.length + 1 = #(mixd T u)))
    (hget : ∀ i, (first ++ second).getD i 0 = if i < #(mixd T u) then (mixL T u).getD i 0 else
      if i < #(mixd T u) + #(pureS T u) then
        (pureL T u).getD (DsD.piInv #(pureS T u) k (i - #(mixd T u))) 0 else 0) :
    DsD.ProfOK #(hch T u) (s2 T u) #(mixd T u) (tupOf T u).ρ (tupOf T u).e (ordK T u k)
      (fun p => nbOf T (parK T u k p)) (fun i => ccOf T (parK T u k (#(hch T u) + i)))
      first second := by
  have hcm := card_mix_pure T u
  have hlenO : ∀ p < #(hch T u) + s2 T u, DsD.lenO (ordK T u k) p = #(T.ch (parK T u k p)) := fun p hp => by
    unfold DsD.lenO; rw [ordK_getD T u k hp, profOf_length]
  have hnb0 : ∀ i, #(mixd T u) ≤ i → i < s2 T u → nbOf T (parK T u k (#(hch T u) + i)) = 0 := fun i h1 h2 =>
    sch_bch T (parK_sch T u hk h2).1 (fun hm => by have := (mix_pos T u hk h2).1 hm; omega)
  refine ⟨hs, fun i hi => ?_, by omega, fun i hi => sch_cch T (parK_sch T u hk hi).1,
    fun p hp => ?_, fun p hp t ht => ?_, fun i hi1 hi2 => ?_, fun i hi => ?_, ?_⟩
  · rw [hget, cc_pos T u hk hi]
    split_ifs <;> first | rfl | omega
  · rw [hlenO p hp, ch_split]
    split_ifs with h1
    · unfold nbOf at *; rw [hch_cch T (parK_hch T u hk h1), card_empty]
    · rw [show p = #(hch T u) + (p - #(hch T u)) by omega, Nat.add_sub_cancel_left]; rfl
  · unfold DsD.lenO at ht
    rw [ordK_getD T u k hp] at ht ⊢
    exact profOf_zero T _ t ht
  · rcases hl1 with h1 | ⟨-, -, h1⟩ <;> exact hnb0 i (by omega) hi2
  · have hsplit : ∑ p ∈ range (#(hch T u) + s2 T u), nbOf T (parK T u k p) =
        ∑ p ∈ range (#(hch T u) + i + 1), nbOf T (parK T u k p) +
          ∑ i' ∈ Ioo i (s2 T u), nbOf T (parK T u k (#(hch T u) + i')) := by
      rw [show #(hch T u) + s2 T u = (#(hch T u) + i + 1) + (s2 T u - i - 1) by omega, sum_range_add]
      congr 1
      rw [show Ioo i (s2 T u) = Ico (i + 1) (s2 T u) by ext; simp, sum_Ico_eq_sum_range]
      exact sum_congr rfl fun t _ => by rw [show #(hch T u) + (i + 1 + t) = #(hch T u) + i + 1 + t by omega]
    have htot := sum_nb T u hk
    unfold DsD.later
    split_ifs with hil
    · have hge : #(hch T u) + i + 1 ≤ ∑ p ∈ range (#(hch T u) + i + 1), nbOf T (parK T u k p) := by
        have : ∑ p ∈ range (#(hch T u) + i + 1), 1 ≤ ∑ p ∈ range (#(hch T u) + i + 1), nbOf T (parK T u k p) :=
          sum_le_sum fun p hp => by
            have hp' := mem_range.1 hp
            by_cases hph : p < #(hch T u)
            · rw [nbOf_hch T (parK_hch T u hk hph)]; exact (hch_ch T (parK_hch T u hk hph)).1
            · have hm : p - #(hch T u) < #(mixd T u) := by omega
              have := (mix_pos T u hk (j := p - #(hch T u)) (by omega)).2 hm
              rw [show #(hch T u) + (p - #(hch T u)) = p by omega] at this
              exact mixd_bch T this
        simpa using this
      have e1 : (tupOf T u).h = #(hch T u) := rfl
      have e2 : (tupOf T u).l = #(mixd T u) := rfl
      omega
    · rw [sum_eq_zero fun i' hi' => hnb0 i' (by have := mem_Ioo.1 hi'; omega) (mem_Ioo.1 hi').2]
  · show DsD.bs (DsD.lkO (ordK T u k) (#(hch T u) + s2 T u)) (DsD.rsO (ordK T u k) (#(hch T u) + s2 T u)) = _
    rw [sum_cc T u hk]
    unfold DsD.bs
    rw [DsD.sum_rows, ← sum_leaves T u hk]
    refine sum_congr rfl fun p hp => ?_
    have hp' := mem_range.1 hp
    rw [sum_congr rfl fun t ht => DsD.lkO_blk hp' (mem_range.1 ht), ← DsD.take_sum]
    unfold DsD.lenO
    rw [List.take_length, ordK_getD T u k hp']

end Tree

end SevenFifths
