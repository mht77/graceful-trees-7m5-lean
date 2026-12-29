import SFScreenOpen
import SFScMix
import SFScWF
import SFScDouble
import SFScZero
import SFScCut2
import SFScWdRAll
import SFDsWR
import SFDsWF
import SFScWdG0
import SFDsSpR
import SFDsT4
import SFScTTD
import SFDsHigh
import SFDsHR
import SFDsHW

/-!
# The [L] interfaces of `SFScreen` from the proved pieces

`SFScreen.lean` stays as it is (thousands of modules import it); its sorried theorems are not
used downstream. Here they are proved, in namespace `SevenFifths.SP`, from the savings and
descending files; `menu_big` and `term_hi` go through the weakened scores `Scr.scrW` / `Scr.scrH`
and the two screens of `SFScreenOpen`. Statements of `base_wd`, `menu_big`, `term_hi`,
`term_two` are those of `SFScreen`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace SP

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem real_ratesG (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) :
    Real T col u .ord (Scr.formula (tupOf T u) + 6 * (Scr.rates (tupOf T u)).2.1) :=
  ratesG_glue T col hcol u hs (hA_proof T col hcol u) (hC_proof T col hcol u)

theorem real_sp (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hp : 0 < Scr.sp (tupOf T u)) :
    Real T col u .forced (Scr.formula (tupOf T u) + 6 * (Scr.sp (tupOf T u) : ℤ)) ∧
    Real T col u .term (Scr.formula (tupOf T u) + 6 * (Scr.sp (tupOf T u) : ℤ)) := by
  obtain ⟨A, B, hf, ht, hsc⟩ := ds_sp_sav T col hcol u hp
  exact ⟨⟨A, B, hf, hsc, by simp⟩, ⟨A, B, ht, hsc, by simp⟩⟩

theorem real_desc (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) {S : ℤ} (hS : 0 < S) (hd : Scr.trydesc (tupOf T u) S = true) :
    Real T col u .forced (Scr.formula (tupOf T u) + 6 * S) ∧
    Real T col u .term (Scr.formula (tupOf T u) + 6 * S) := by
  obtain ⟨A, B, hf, ht, hsc⟩ := desc_tree T col hcol u hs hS hd
  exact ⟨⟨A, B, hf, hsc, by simp⟩, ⟨A, B, ht, hsc, by simp⟩⟩

theorem real_double (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (1, 1, 1, 0, 0, 1)) :
    Real T col u .virt (Scr.formula (tupOf T u) + 6) :=
  real_double_proof T col hcol u hu hτ

theorem cut_P (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) (hP : 40 ≤ (tupOf T u).P) :
    ∃ d, 8 ≤ d ∧ Real T col u .forced d ∧ Real T col u .term d :=
  cut_P_proof T col hcol u hs hP

theorem s0_big (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hm : (memb T u).Nonempty) (hs : (tupOf T u).s = 0) (hc : clsOf (tupOf T u) = none) :
    ∃ d, 8 ≤ d ∧ Real T col u .ord d :=
  s0_big_proof T col hcol u hu hm hs hc

theorem real_fsc (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hs : 0 < (tupOf T u).s) {t' : ℕ} (ht : t' ≤ (tupOf T u).t) :
    Real T col u .forced (Scr.fsc ((tupOf T u).wt t') + 2 * (((tupOf T u).t - t' : ℕ) : ℤ)) ∧
    Real T col u .term (Scr.fsc ((tupOf T u).wt t') + 2 * (((tupOf T u).t - t' : ℕ) : ℤ)) := by
  set c : ℤ := 2 * (((tupOf T u).t - t' : ℕ) : ℤ) with hc
  have e : ∀ X : ℤ, Scr.formula ((tupOf T u).wt t') + X + c = Scr.formula (tupOf T u) + X :=
    fun X => by rw [Scr.formula_wt, hc]; push_cast [Nat.cast_sub ht]; ring
  refine Scr.fsc_of ((tupOf T u).wt t')
    (fun x => Real T col u .forced (x + c) ∧ Real T col u .term (x + c))
    (fun a b d ha hb hd => ?_) ?_ ?_ (fun hp => ?_) (fun S hS hd => ?_)
  · have hd' : d + c = a + c ∨ d + c = b + c := by rcases hd with rfl | rfl <;> simp
    exact ⟨Real.of_or T col ha.1 hb.1 hd', Real.of_or T col ha.2 hb.2 hd'⟩
  · show Real T col u .forced (_ + c) ∧ Real T col u .term (_ + c)
    rw [e]; exact real_ratesF T col hcol u hu hs ht
  · show Real T col u .forced (_ + c) ∧ Real T col u .term (_ + c)
    rw [e, Scr.generic_wt]; exact real_generic T col hcol u hu hs
  · show Real T col u .forced (_ + c) ∧ Real T col u .term (_ + c)
    rw [Scr.sp_wt] at hp ⊢; rw [e]; exact SP.real_sp T col hcol u hp
  · show Real T col u .forced (_ + c) ∧ Real T col u .term (_ + c)
    rw [Scr.trydesc_wt] at hd; rw [e]; exact SP.real_desc T col hcol u hs hS hd

theorem real_high (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hH : Scr.HighT (tupOf T u)) :
    (Scr.formula (tupOf T u) ≤ 0 → Real T col u .virt (Scr.formula (tupOf T u) + 12)) ∧
    Real T col u .term (Scr.formula (tupOf T u) + 6) :=
  real_highR T col hcol u hu hH

theorem real_scr (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hu : T.HtGe 3 u) (hs : 0 < (tupOf T u).s) :
    Real T col u .forced ((Scr.scr (tupOf T u).zt).1 + 2 * (tupOf T u).t) ∧
    Real T col u .term ((Scr.scr (tupOf T u).zt).1 + 2 * (tupOf T u).t) ∧
    Real T col u .ord (Scr.scr (tupOf T u)).2.1 ∧ Real T col u .term (Scr.scrH (tupOf T u)).2.2.1 ∧
    Real T col u .virt (Scr.scrH (tupOf T u)).2.2.2 := by
  have h0 := SP.real_fsc T col hcol u hu hs (Nat.zero_le (tupOf T u).t)
  have ht := SP.real_fsc T col hcol u hu hs (le_refl (tupOf T u).t)
  rw [Nat.sub_zero] at h0
  rw [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, Scr.wt_self] at ht
  have hz : (Scr.scr (tupOf T u).zt).1 = Scr.fsc ((tupOf T u).wt 0) := Scr.scr_fst _
  rw [hz]
  have hV : Real T col u .term (Scr.formula (tupOf T u) + 6 * Scr.ratesW (tupOf T u)) :=
    ratesW_full T col hcol u hs
  refine ⟨h0.1, h0.2, ?_, ?_, ?_⟩
  · exact Real.of_or T col (SP.real_ratesG T col hcol u hs) (Real.ord T col ht.1)
      (Scr.scr_snd_cases _)
  · rcases Scr.scrH_trd_cases (tupOf T u) with e | e | ⟨h1, e⟩
    · rw [e]; exact hV
    · rw [e]; exact ht.2
    · rw [e]; exact (SP.real_high T col hcol u hu h1).2
  · rcases Scr.scrH_fth_cases (tupOf T u) with ⟨h1, hg, e⟩ | ⟨h2, e⟩ | e | e | ⟨h1, e⟩
    · rw [e]; exact (SP.real_high T col hcol u hu h1).1 hg
    · rw [e]; exact SP.real_double T col hcol u hu h2
    · rw [e]; exact term_virt T col hcol hs hV
    · rw [e]; exact term_virt T col hcol hs ht.2
    · rw [e]; exact term_virt T col hcol hs (SP.real_high T col hcol u hu h1).2

theorem cutoff (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hs : 0 < (tupOf T u).s) (hr : ¬ InRegion (tupOf T u)) :
    ∃ d, 8 ≤ d ∧ Real T col u .forced d ∧ Real T col u .term d := by
  unfold InRegion at hr
  by_cases h1 : 40 ≤ (tupOf T u).P
  · exact SP.cut_P T col hcol u hs h1
  by_cases h2 : 3 * (tupOf T u).s + 26 ≤ (tupOf T u).h + (tupOf T u).P
  · exact cut_M T col hcol u hu hs h2
  by_cases h3 : (tupOf T u).s + 8 ≤ (tupOf T u).e + (tupOf T u).l + (tupOf T u).ρ
  · exact cut_E T col hcol u hu hs h3
  have h4 : 3 ≤ (tupOf T u).P ∧ (tupOf T u).s + 5 ≤ (tupOf T u).e + min (tupOf T u).h (tupOf T u).P := by
    by_contra h
    exact hr ⟨by omega, by omega, by omega, fun h5 => by
      by_contra h6; exact h ⟨h5, by omega⟩⟩
  exact cut_E3 T col hcol u hu hs h4.1 h4.2

/-- `menu_big` of `SFScreen`. -/
theorem menu_big (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hm : (memb T u).Nonempty) (hc : clsOf (tupOf T u) = none) :
    ∃ g d, (g = .Og ∨ g = .Vg) ∧ 8 ≤ d ∧ ∃ a b, Base T col u g d a b := by
  classical
  have hv := tup_valid T u
  have base_ord : ∀ d, Real T col u .ord d → ∃ a b, Base T col u .Og d a b := by
    rintro d ⟨A, B, hS, hd, -⟩
    exact ⟨A + 1, B + 1, (tupOf T u).eta, Tup.eta_le _, tup_eta T u, hd.symm, hS,
      by simp, by simp, by simp, by simp⟩
  by_cases hs : (tupOf T u).s = 0
  · obtain ⟨d, h8, hR⟩ := SP.s0_big T col hcol u hu hm hs hc
    exact ⟨.Og, d, Or.inl rfl, h8, base_ord d hR⟩
  have hs' : 0 < (tupOf T u).s := Nat.pos_of_ne_zero hs
  have hR := SP.real_scr T col hcol u hu hs'
  by_cases hr : InRegion (tupOf T u)
  · rcases screen_bigO hv hs' hr hc with h | h | h
    · exact ⟨.Og, _, Or.inl rfl, h, base_ord _ hR.1.ord⟩
    · exact ⟨.Og, _, Or.inl rfl, h, base_ord _ hR.2.2.1⟩
    · have h' := Scr.scrH_big _ h
      obtain ⟨A, B, hS, hd, hA⟩ := hR.2.2.2.2
      have hA' := hA rfl
      exact ⟨.Vg, _, Or.inr rfl, h', A + 1, B + 1, (tupOf T u).eta, Tup.eta_le _, tup_eta T u,
        hd.symm, hS, by simp, by simp, fun _ => by omega, fun _ => by omega⟩
  · obtain ⟨d, h8, hf, -⟩ := SP.cutoff T col hcol u hu hs' hr
    exact ⟨.Og, d, Or.inl rfl, h8, base_ord d hf.ord⟩

/-- `term_hi` of `SFScreen`. -/
theorem term_hi (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (h0 : memb T u = ∅) (ht : termOf (tupOf T u) = none) :
    ∃ A B η, η ≤ 1 ∧ (η = 1 → T.Marked u) ∧ UProf T.par col (shortT T u) u A B ∧
      4 ≤ sc T u (A + 1) (B + 1) η := by
  classical
  have hv := tup_valid T u
  have hs := tup_term_s T u hu h0
  have hR := SP.real_scr T col hcol u hu hs
  have fin : ∀ d, 4 ≤ d → Real T col u .term d → ∃ A B η, η ≤ 1 ∧ (η = 1 → T.Marked u) ∧
      UProf T.par col (shortT T u) u A B ∧ 4 ≤ sc T u (A + 1) (B + 1) η := by
    rintro d h4 ⟨A, B, hS, hd, -⟩
    exact ⟨A, B, _, Tup.eta_le _, tup_eta T u, hS, hd ▸ h4⟩
  by_cases hr : InRegion (tupOf T u)
  · rcases screen_termO hv hs hr ht with h | h
    · exact fin _ (by omega) hR.2.1
    · have h' := Scr.scrH_term _ _ h (by split_ifs <;> norm_num)
      split_ifs at h' with hx
      · obtain ⟨A, B, hS, hd, -⟩ := hR.2.2.2.1
        have he : (tupOf T u).eta = 0 := by
          have hρ := hv.2.2.2 hx.1
          unfold Tup.eta Tup.T
          rw [if_neg]; omega
        refine ⟨A, B, 1, le_rfl, fun _ => tup_mark2 T u hu h0 hx.1 hx.2.1 hx.2.2.1, hS, ?_⟩
        rw [he] at hd
        have : sc T u (A + 1) (B + 1) 1 = sc T u (A + 1) (B + 1) 0 + 2 := by
          unfold sc; push_cast; ring
        omega
      · exact fin _ (by omega) hR.2.2.2.1
  · obtain ⟨d, h8, -, ht'⟩ := SP.cutoff T col hcol u hu hs hr
    exact fin d (by omega) ht'

/-- `term_two` of `SFScreen`. -/
theorem term_two (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (h0 : memb T u = ∅) (ht : termOf (tupOf T u) = some .p2) {A B : ℕ}
    (hw : twid (tupOf T u) = some (A, B)) :
    ∃ η, η ≤ 1 ∧ (η = 1 → T.Marked u) ∧ UProf T.par col (shortT T u) u A B ∧
      sc T u (A + 1) (B + 1) η = 2 := by
  unfold termOf at ht; unfold twid at hw
  exact ttwo_all T col hcol u hu h0 (spider_hG T col hcol u) ht hw

theorem wd_R (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {c : GD} (hc : clsOf (tupOf T u) = some c) (hg : c.g = .R)
    {a b : ℕ} (hab : (a, b) ∈ wdT T u) :
    Chg T col u c.g a b ∧ sc T u a b (tupOf T u).eta = c.d := by
  rw [hg]; unfold wdT at hab; rw [wd_eq hc (by rw [hg]; decide)] at hab
  exact wdR_all T col hcol u (ds_rsp T col hcol u) hc hg hab

theorem wd_F (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {c : GD} (hc : clsOf (tupOf T u) = some c) (hg : c.g = .F)
    {a b : ℕ} (hab : (a, b) ∈ wdT T u) :
    Chg T col u c.g a b ∧ sc T u a b (tupOf T u).eta = c.d := by
  obtain ⟨h1, h2⟩ := ds_wdF T col hcol u hc hg hab
  exact ⟨by rw [hg]; exact h1, h2⟩

theorem wd_G (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {c : GD} (hc : clsOf (tupOf T u) = some c) (hg : c.g = .G)
    {a b : ℕ} (hab : (a, b) ∈ wdT T u) :
    Chg T col u c.g a b ∧ sc T u a b (tupOf T u).eta = c.d := by
  rw [hg]; unfold wdT at hab; rw [wd_eq hc (by rw [hg]; decide)] at hab
  exact wdG_all T col hcol u hc hg hab

theorem wd_V (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {c : GD} (hc : clsOf (tupOf T u) = some c) (hg : c.g = .V)
    {a b : ℕ} (hab : (a, b) ∈ wdT T u) :
    Chg T col u c.g a b ∧ sc T u a b (tupOf T u).eta = c.d := by
  rw [hg]; unfold wdT at hab; rw [wd_eq hc (by rw [hg]; decide)] at hab
  exact wdV_full T col hcol u hc hg hab

/-- `base_wd` of `SFScreen`. -/
theorem base_wd (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hm : (memb T u).Nonempty) {c : GD} (hc : clsOf (tupOf T u) = some c) {a b : ℕ}
    (hab : (a, b) ∈ wdT T u) : Base T col u c.g c.d a b := by
  classical
  have hW : ∀ g, c.g = g → Chg T col u c.g a b ∧ sc T u a b (tupOf T u).eta = c.d := by
    intro g hg
    cases g with
    | R => exact SP.wd_R T col hcol u hc hg hab
    | F => exact SP.wd_F T col hcol u hc hg hab
    | G => exact SP.wd_G T col hcol u hc hg hab
    | V => exact SP.wd_V T col hcol u hc hg hab
    | J => exact wd_J T col hcol u hu hm hc hg hab
    | Og => exact absurd hg c.not_big.1
    | Vg => exact absurd hg c.not_big.2
  obtain ⟨hC, hd⟩ := hW c.g rfl
  obtain ⟨e, -, hτ, hce, hw, hok⟩ := ent_of hc
  unfold entOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hJ, hV⟩, -⟩ := hok
  have hwd : ∀ g, c.g = g → g ≠ .F → (a, b) ∈ e.w := by
    intro g hg hF
    have := wd_eq hc (hg ▸ hF) (mixC T u) (pure2 T u)
    unfold wdT at hab
    rw [this, hw] at hab
    exact hab
  refine ⟨(tupOf T u).eta, Tup.eta_le _, tup_eta T u, hd.symm, hC, fun hg => ?_, fun hg => ?_,
    fun hg => absurd hg c.not_big.2, fun hg => ?_⟩
  · have hab' := hwd _ hg (by simp)
    rcases hJ with h | ⟨⟨⟨hs, hh⟩, hw1⟩, hd2⟩
    · exact absurd (hce ▸ hg) h
    · rw [hw1] at hab'
      simp only [List.mem_singleton, Prod.mk.injEq] at hab'
      rw [← hce]
      refine ⟨hab'.1, hab'.2.trans (by rw [hτ]; rfl), tup_J T u ⟨hτ ▸ hs, hτ ▸ hh⟩,
        by rw [hd2, hτ]; rfl⟩
  · have hab' := hwd _ hg (by simp)
    rcases hV with h | h
    · exact absurd (hce ▸ hg) h
    · exact (h _ hab').1
  · rcases hg with hg | hg
    · have hab' := hwd _ hg (by simp)
      rcases hV with h | h
      · exact absurd (hce ▸ hg) h
      · exact (h _ hab').2
    · exact absurd hg c.not_big.2

end Tree

end SP

end SevenFifths
