import SFDsG8

/-!
# [R] Theorem 1 at the profile level: `descProf`
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace DsD

set_option maxHeartbeats 1000000 in
/-- **[R] Theorem 1, profile form**: the `trydesc` data of one plan and first choice give the
tree-free core at cut `b' ≤ b` and offset `u'`. -/
theorem descProf {h s l ρ e P b c b' u' : ℕ} {ord : List (List ℕ)} {nb cnt : ℕ → ℕ}
    {first second : List ℕ} (H : ProfOK h s l ρ e ord nb cnt first second)
    (hP : ∑ i ∈ range s, cnt i = P) (hbc : (b, c) ∈ Scr.firstChoices second) (hb' : b' ≤ b)
    (hu' : u' < P)
    (hok : Scr.ListOK ((List.replicate e ((Scr.ranks h P l ρ first second b c).headD 0) ++
      Scr.ranks h P l ρ first second b c).map (· - (u' : ℤ)))) :
    CoreP (rsO ord (h + s) + (h + s) - b') ((h + s) + lsO ord (h + s) (rsO ord (h + s)) + P - 1 - u')
      (h + s) (rsO ord (h + s)) (lsO ord (h + s) (rsO ord (h + s))) (ppO ord (h + s))
      (lcO ord (h + s) (rsO ord (h + s))) := by
  have hlen : first.length + second.length = s := H.hlen
  have hPM : P = first.sum + second.sum := by
    rw [← hP, H.hM, H.hS2, sum_range_add_sum_Ico _ (show first.length ≤ s by omega)]
  have hNTP : rsO ord (h + s) = (∑ p ∈ range (h + s), nb p) + P := by rw [H.hN, hP]
  have hsec : second.length ≤ second.sum := by
    rw [H.hS2]
    have : ∑ i ∈ Ico first.length s, 1 ≤ ∑ i ∈ Ico first.length s, cnt i :=
      sum_le_sum fun i hi => H.hcnt1 i (mem_Ico.1 hi).2
    simp only [sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨hbcr, hokI⟩ : b + c ≤ second.length ∧
      Scr.okL ((indsOf second).map fun (i : ℕ) => min ((i : ℤ) - (b : ℤ)) (c : ℤ)) = true := by
    rcases firstChoices_spec hbc with ⟨h1, h2⟩ | ⟨_, _, _, h3, h4⟩
    · simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      subst h1
      exact ⟨le_rfl, rfl⟩
    · exact ⟨h3, h4⟩
  obtain ⟨d1, hd1, hd1l, hd1v⟩ := hd1_of hokI
  have hP1 : 1 ≤ P := by
    rw [← hP]
    exact (H.hcnt1 0 H.hs1).trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 H.hs1))
  have hpp : ∀ r < rsO ord (h + s), ppO ord (h + s) r < (h + s) := fun r hr => (row_blk hr).1
  have hmono : ∀ r r', r ≤ r' → r' < rsO ord (h + s) → ppO ord (h + s) r ≤ ppO ord (h + s) r' :=
    fun r r' h _ => bp_mono _ _ h
  have hlc : ∀ l < lsO ord (h + s) (rsO ord (h + s)), lcO ord (h + s) (rsO ord (h + s)) l < rsO ord (h + s) := fun l hl => bp_lt _ hl
  have hF : ∀ r < (∑ p ∈ range (h + s), nb p) + first.sum, ppO ord (h + s) r ≤ h + first.length := by
    intro r hr
    have hrN : r < rsO ord (h + s) := by omega
    rcases Nat.lt_or_ge first.length s with has | has
    · have e1 := H.hTM has
      by_contra hc; push Not at hc
      have e2 : rsO ord (ppO ord (h + s) r) ≤ r := (bp_spec (lenO ord) hrN).1
      have e3 := rsO_mono ord (show h + first.length + 1 ≤ ppO ord (h + s) r by omega)
      have e4 := rsO_succ ord (h + first.length)
      have e5 := H.nb_le (p := h + first.length) (by omega)
      omega
    · have := hpp r hrN; omega
  have hS : ∀ r, (∑ p ∈ range (h + s), nb p) + first.sum ≤ r → r < rsO ord (h + s) → h + first.length ≤ ppO ord (h + s) r := by
    intro r h1 h2
    obtain ⟨i2, hi2, hb1, hb2⟩ := H.secBlk (j := r - ((∑ p ∈ range (h + s), nb p) + first.sum)) (by omega)
    have e1 := H.secPP (by omega) hi2 hb1 hb2
    rw [show (∑ p ∈ range (h + s), nb p) + first.sum + (r - ((∑ p ∈ range (h + s), nb p) + first.sum)) = r by omega] at e1
    omega
  have hd1b : ∀ j < P - first.sum, d1.getD j 0 ≤ min (((h + s) : ℤ) - 1 - ppO ord (h + s) ((∑ p ∈ range (h + s), nb p) + first.sum + j) - b') c := by
    intro j hj
    obtain ⟨i2, hi2, hb1, hb2⟩ := H.secBlk (j := j) (by omega)
    have e1 := H.secPP (by omega) hi2 hb1 hb2
    rw [hd1v j i2 hi2 hb1 hb2, e1]
    refine min_le_min ?_ le_rfl
    push_cast; omega
  have hdef : ∀ j < second.sum, (defsOf second).getD j 0 + (h + first.length) = ppO ord (h + s) ((∑ p ∈ range (h + s), nb p) + first.sum + j) := by
    intro j hj
    obtain ⟨i2, hi2, hb1, hb2⟩ := H.secBlk hj
    have e1 := H.secPP (by omega) hi2 hb1 hb2
    have e2 := flat_getD (fun i => i) 0 second 0 i2 j hi2 hb1 hb2
    unfold defsOf; rw [e2, e1]; omega
  have hm : ∀ A ⊆ Ico ((∑ p ∈ range (h + s), nb p) + first.sum) (rsO ord (h + s)), ∀ k, #A = k + 1 →
      (k + 1) * mOf second k ≤ ∑ r ∈ A, (ppO ord (h + s) r - (h + first.length)) + k := by
    intro A hA
    have hNe : rsO ord (h + s) = (∑ p ∈ range (h + s), nb p) + first.sum + second.sum := by omega
    exact hm_of rfl hdef (fun r r' h _ => bp_mono _ _ h) A (hNe ▸ hA)
  have hd2 : ∀ rk : ℕ → ℕ, (∀ r, (∑ p ∈ range (h + s), nb p) + first.sum ≤ r → r < rsO ord (h + s) → rk r < P - first.sum) →
      (∀ r r', (∑ p ∈ range (h + s), nb p) + first.sum ≤ r → r < rsO ord (h + s) → (∑ p ∈ range (h + s), nb p) + first.sum ≤ r' → r' < rsO ord (h + s) → rk r = rk r' → r = r') →
      Scr.ListOK ((List.range (lsO ord (h + s) (rsO ord (h + s)))).map fun l =>
        vD P first.sum (∑ p ∈ range (h + s), nb p) (h + s) b' c (h + first.length) (ppO ord (h + s)) (mOf second) rk (lcO ord (h + s) (rsO ord (h + s)) l) - u') := by
    intro rk hrk hrki
    set Cn := (range (rsO ord (h + s))).filter fun r => 1 ≤ lkO ord (h + s) r with hCn
    have hcard : #Cn = P := by rw [hCn, H.card_centres, hP]
    set v := v1Of h P l ρ first c ++ v2Of h P first second b c with hv
    have hvl : v.length = #Cn := by rw [hv, List.length_append, v1_length, v2_length, hcard]; omega
    rw [ranks_eq] at hok
    set ι : ℕ → ℕ := fun r => if r < (∑ p ∈ range (h + s), nb p) + first.sum then
      (first.take (ppO ord (h + s) r - h)).sum + (r - rsO ord (ppO ord (h + s) r) - nb (ppO ord (h + s) r)) else first.sum + rk r
      with hιdef
    have key : ∀ x ∈ Cn, x < (∑ p ∈ range (h + s), nb p) + first.sum → ∃ i < first.length, ∃ t < cnt i, x = rsO ord (h + i) + nb (h + i) + t ∧
        ppO ord (h + s) x = h + i ∧ ι x = (first.take i).sum + t ∧
        (first.take (i + 1)).sum = (first.take i).sum + cnt i ∧ (first.take (i + 1)).sum ≤ first.sum := by
      intro x hx hxF
      obtain ⟨hxN', hc⟩ := mem_filter.1 hx
      obtain ⟨i, hia, t, ht, hxe, hpx⟩ := H.firstCentre hxF (mem_range.1 hxN') hc
      refine ⟨i, hia, t, ht, hxe, hpx, ?_, ?_, ?_⟩
      · simp only [hιdef, if_pos hxF, hpx, Nat.add_sub_cancel_left]; omega
      · rw [H.first_take (by omega), H.first_take (by omega), sum_range_succ]
      · have := take_mono first (show i + 1 ≤ first.length by omega)
        rwa [List.take_length] at this
    refine leafOK (N := rsO ord (h + s)) (lk := lkO ord (h + s)) (Cn := Cn) (filter_subset _ _) ?_ ?_ ?_ (v := v) hvl
      (ι := ι) ?_ ?_ (u := (u' : ℤ))
      (val := fun r => vD P first.sum (∑ p ∈ range (h + s), nb p) (h + s) b' c (h + first.length) (ppO ord (h + s)) (mOf second) rk r) hok
    · intro r hr hrC
      by_contra h'
      exact hrC (mem_filter.2 ⟨mem_range.2 hr, by omega⟩)
    · intro r hr; exact (mem_filter.1 hr).2
    · show bs (lkO ord (h + s)) (rsO ord (h + s)) = #Cn + e
      rw [hcard, ← hP]; exact H.hD
    · intro r hr
      have hrN := mem_range.1 (mem_filter.1 hr).1
      by_cases hrF : r < (∑ p ∈ range (h + s), nb p) + first.sum
      · obtain ⟨i, hia, t, ht, hreq, hpx, hιr, hti, hM1⟩ := key r hr hrF
        rw [hιr]
        refine ⟨by rw [hv, List.length_append, v1_length]; omega, ?_⟩
        rw [hv, getD_append_left' (by rw [v1_length]; omega), v1_getD hia (by omega) (by omega)]
        simp only [vD, if_pos hrF]
        apply mono_v1
        rw [hpx]
        have e1 := H.rsO_h (i := i) (by omega)
        have e2 := H.first_take (i := i) (by omega)
        have e3 := H.nb_split (i := i) (by omega)
        have e4 := H.hB i hia
        have e5 : ∑ p ∈ range (h + i + 1), nb p = ∑ p ∈ range (h + i), nb p + nb (h + i) :=
          sum_range_succ _ _
        have hN1 : (∑ p ∈ range (h + s), nb p) + (first.take i).sum ≤
            rsO ord (h + i) + nb (h + i) + later l ρ i := by omega
        rw [hreq]
        unfold dOf
        unfold later at hN1
        split_ifs at hN1 ⊢ <;> omega
      · push Not at hrF
        have hk := hrk r hrF hrN
        have hιr : ι r = first.sum + rk r := by simp only [hιdef, if_neg (show ¬ r < (∑ p ∈ range (h + s), nb p) + first.sum by omega)]
        rw [hιr]
        refine ⟨by rw [hv, List.length_append, v1_length, v2_length]; omega, ?_⟩
        rw [hv, show first.sum + rk r = (v1Of h P l ρ first c).length + rk r by rw [v1_length],
          getD_append_right', v2_getD (by omega)]
        simp only [vD, if_neg (show ¬ r < (∑ p ∈ range (h + s), nb p) + first.sum by omega)]
        apply mono_v2
        push_cast; omega
    · intro r hr r' hr' heq
      have hrN := mem_range.1 (mem_filter.1 hr).1
      have hrN' := mem_range.1 (mem_filter.1 hr').1
      by_cases h1 : r < (∑ p ∈ range (h + s), nb p) + first.sum <;> by_cases h2 : r' < (∑ p ∈ range (h + s), nb p) + first.sum
      · obtain ⟨i, hi, t, ht, e1, -, e2, e3, -⟩ := key r hr h1
        obtain ⟨i', hi', t', ht', e1', -, e2', e3', -⟩ := key r' hr' h2
        have hii := blk_unique first (j := ι r) (i := i) (i' := i') (by omega) (by omega)
          (by omega) (by omega)
        subst hii; omega
      · obtain ⟨i, hi, t, ht, -, -, e2, e3, e4⟩ := key r hr h1
        have : ι r' = first.sum + rk r' := by simp only [hιdef, if_neg h2]
        omega
      · obtain ⟨i, hi, t, ht, -, -, e2, e3, e4⟩ := key r' hr' h2
        have : ι r = first.sum + rk r := by simp only [hιdef, if_neg h1]
        omega
      · have e1 : ι r = first.sum + rk r := by simp only [hιdef, if_neg h1]
        have e2 : ι r' = first.sum + rk r' := by simp only [hιdef, if_neg h2]
        exact hrki r r' (by omega) hrN (by omega) hrN' (by omega)
  exact coreD (L := (h + s)) (g := h + first.length) (N := rsO ord (h + s)) (T := (∑ p ∈ range (h + s), nb p)) (P := P) (M := first.sum) (D := lsO ord (h + s) (rsO ord (h + s)))
    (b := b') (c := c) (u := u') (pp := ppO ord (h + s)) (lc := lcO ord (h + s) (rsO ord (h + s))) (m := mOf second) (d1 := d1)
    (by omega) (by omega) hP1 (by omega) (by omega) hu' hpp hmono hF hS hlc hd1 (by omega) hd1b hm hd2

end DsD

end SevenFifths
