import SFDsT3

/-!
# [R] Theorem 1 at the tree (`real_desc` without the `Real` wrapper)
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

theorem enum_plan (u : V) {k : ℕ} (hk : k ≤ #(pureS T u)) :
    Enum T u (tLv T u) (#(hch T u) + s2 T u) (DsD.rsO (ordK T u k) (#(hch T u) + s2 T u))
      (DsD.lsO (ordK T u k) (#(hch T u) + s2 T u) (DsD.rsO (ordK T u k) (#(hch T u) + s2 T u)))
      (DsD.ppO (ordK T u k) (#(hch T u) + s2 T u))
      (DsD.lcO (ordK T u k) (#(hch T u) + s2 T u) (DsD.rsO (ordK T u k) (#(hch T u) + s2 T u)))
      (oD T u) (ePK T u k) (eGs T (ePK T u k) (DsD.rsO (ordK T u k)))
      (eLs T (ePK T u k) (DsD.rsO (ordK T u k)) (DsD.lsO (ordK T u k) (#(hch T u) + s2 T u))) := by
  have hE := ePK_enum T u hk
  refine enum_prof T u (rc := DsD.lenO (ordK T u k)) (lk := DsD.lkO (ordK T u k) (#(hch T u) + s2 T u))
    (fun c hc => by rw [← card_pars]; exact hE.lt c hc) (fun c hc c' hc' h => hE.inj c hc c' hc' h)
    (fun c hc => ?_) (DsD.tP_O _ _) (DsD.tL_O _ _) (fun p _ => le_rfl)
    (fun p hp i hi => (DsD.lkO_blk hp hi).ge)
  have hlt : ePK T u k c < #(hch T u) + s2 T u := by rw [← card_pars]; exact hE.lt c hc
  rw [ordK_getD T u k hlt]
  unfold parK; rw [finv_e hE u hc]

set_option maxHeartbeats 1000000 in
/-- **[R] Theorem 1**: when `trydesc` passes at saving `S > 0`, forced and terminal savings at
score `formula + 6 S`. -/
theorem desc_tree (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) {S : ℤ} (hS : 0 < S) (hd : Scr.trydesc (tupOf T u) S = true) :
    ∃ A B, Sav T col u .forced A B ∧ Sav T col u .term A B ∧
      sc T u (A + 1) (B + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 * S := by
  have hs' : 0 < s2 T u := hs
  have hcm := card_mix_pure T u
  simp only [Scr.trydesc, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true] at hd
  rcases hd with h0 | hd
  · omega
  have hmem : (mixL T u, pureL T u) ∈ Scr.allgroups (tupOf T u).s (tupOf T u).P (tupOf T u).l :=
    DsD.mem_allgroups (mixL_sorted T u) (pureL_sorted T u) (mixL_pos T u) (pureL_pos T u)
      (mixL_length T u) (by rw [pureL_length]; show _ = s2 T u - #(mixd T u); omega)
      (by show #(mixd T u) ≤ s2 T u; omega) (mixL_pureL_sum T u)
  obtain ⟨fs, hfs, bc, hbc, hu, hok⟩ := hd _ hmem
  simp only at hfs
  obtain ⟨k, hk, hl1, hget⟩ := DsD.plan_getD hfs
  simp only [mixL_length, pureL_length] at hk hl1 hget
  have hlen := DsD.plan_len hfs
  simp only [mixL_length, pureL_length] at hlen
  have H := profOK_tree T u hs' hk hlen hl1 hget
  have hbc' : (bc.1, bc.2) ∈ Scr.firstChoices fs.2 := hbc
  have hbs : bc.1 < #(hch T u) + s2 T u := by
    rcases DsD.firstChoices_spec hbc' with ⟨-, h2⟩ | ⟨-, -, h3, h4, -⟩
    · simp only [Prod.mk.injEq] at h2; omega
    · omega
  set b := bc.1
  set u' : ℕ := (max 0 (S - b)).toNat with hu'
  set b' : ℕ := if (b : ℤ) ≤ S then b else S.toNat with hb'
  have hu'e : ((u' : ℕ) : ℤ) = max 0 (S - b) := Int.toNat_of_nonneg (le_max_left _ _)
  have hbb : b' ≤ b := by
    rw [hb']; split_ifs with h
    · exact le_rfl
    · omega
  have hsum : ((b' + u' : ℕ) : ℤ) = S := by
    push_cast; rw [hu'e, hb']; split_ifs with h
    · rw [max_eq_right (by omega)]; ring
    · rw [max_eq_left (by omega), Int.toNat_of_nonneg (by omega)]; ring
  have hok' : Scr.ListOK ((List.replicate (tupOf T u).e ((Scr.ranks #(hch T u) (tupOf T u).P
      #(mixd T u) (tupOf T u).ρ fs.1 fs.2 b bc.2).headD 0) ++ Scr.ranks #(hch T u) (tupOf T u).P
      #(mixd T u) (tupOf T u).ρ fs.1 fs.2 b bc.2).map (· - (u' : ℤ))) := by
    rw [hu'e, DsD.ranks_eq]
    exact DsD.okL_trydesc (by rw [← DsD.ranks_eq]; exact hok)
  have hC := DsD.descProf H (sum_cc T u hk) hbc' hbb (by omega) hok'
  have hN := H.hN
  have hD := H.hD
  beta_reduce at hN hD
  rw [sum_nb T u hk, sum_cc T u hk] at hN
  rw [sum_cc T u hk] at hD
  obtain ⟨-, A, B, hf, ht, hsc⟩ := sp_of_core T col hcol u hC (enum_plan T u hk) rfl hN hD rfl
    (by omega) (by omega)
  exact ⟨A, B, hf, ht, by rw [hsc, hsum]⟩

end Tree

end SevenFifths
