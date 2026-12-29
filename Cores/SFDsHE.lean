import SFDsHTb
import SFDsShp
import SFDsHA

/-!
# The tree side of `high.tex` Theorem 1 for two parents with bare grandchildren

`HE.Fit`: parent data of a shape `(a, b, d)` (parent `0`: `a` bare children and a one-leaf
centre; parent `1`: `b` bare children and a centre with at most `d` leaves). `HE.enum`: its
enumerations. `HE.real_of`: terminal `formula + 6` and virtual `formula + 12` from a core.
`HE.fit_exists`: every high tuple with `ℓ ≥ 1` has one of the shapes S3..S10.
`HE.real_rest`: both savings from `HandA` for the eight shapes.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace HE

theorem rank_top {V : Type*} [DecidableEq V] {S : Finset V} {κ : V → ℕ} {w : V} (hw : w ∈ S)
    (h : ∀ v ∈ S, v ≠ w → κ v < κ w) : #S - 1 ≤ enumOf S κ w := by
  have hsub : (S.erase w).image (enumOf S κ) ⊆ range (enumOf S κ w) := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    obtain ⟨hvw, hv⟩ := mem_erase.1 hv
    exact mem_range.2 (enumOf_lt hv hw (h v hv hvw))
  have := card_le_card hsub
  rw [card_image_of_injOn (fun v hv v' hv' e => (enumOf_enum S κ).inj v
    (mem_erase.1 (mem_coe.1 hv)).2 v' (mem_erase.1 (mem_coe.1 hv')).2 e),
    card_erase_of_mem hw, card_range] at this
  exact this

def rs (a p : ℕ) : ℕ := if p = 0 then 0 else a + 1
def rc (a b p : ℕ) : ℕ := if p = 0 then a + 1 else b + 1
def ls (a r : ℕ) : ℕ := if r = a then 0 else 1
def lk (a b d r : ℕ) : ℕ := if r = a then 1 else if r = a + b + 1 then d else 0

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- Parent data of the shape `(a, b, d)`. -/
structure Fit (u : V) (a b d : ℕ) (eP : V → ℕ) : Prop where
  lt : ∀ v ∈ pars T u, eP v < 2
  inj : ∀ v ∈ pars T u, ∀ w ∈ pars T u, eP v = eP w → v = w
  nch : ∀ c ∈ pars T u, #(T.ch c) = if eP c = 0 then a + 1 else b + 1
  one : ∀ c ∈ pars T u, #(cch T c) ≤ 1
  lv : ∀ w ∈ cents T u, #(T.ch w) ≤ if eP (T.par w) = 0 then 1 else d

theorem enum {u : V} {a b d : ℕ} {eP : V → ℕ} (hF : Fit T u a b d eP) :
    Enum T u (tLv T u) 2 (2 + a + b) (1 + d) (HL.Shp.pp ⟨a, b, d, 0⟩) (HL.Shp.lc ⟨a, b, d, 0⟩) (oD T u)
      eP (eGs T eP (rs a)) (eLs T eP (rs a) (ls a)) := by
  refine enum_shape T u hF.lt hF.inj (rc := rc a b) (lk := lk a b d)
    (fun c hc => by rw [hF.nch c hc]; unfold rc; split_ifs <;> omega)
    (hlk_of T fun w hw => ?_) ?_ ?_
  · obtain ⟨hp, hwc, -⟩ := gS_par T (cent_gS T hw)
    have hcc : w ∈ cch T (T.par w) := cent_par_cch T hw
    have hw1 := cent_ch T hw
    have top : #(T.ch (T.par w)) - 1 ≤ rkS T w := by
      unfold rkS
      refine rank_top hwc fun v hv hvw => ?_
      have : T.ch v = ∅ := by
        by_contra hne
        exact hvw (card_le_one.1 (hF.one _ hp) v (mem_filter.2 ⟨hv, hne⟩) w hcc)
      simp only [this, card_empty]; omega
    have := rkS_lt T hwc
    have hn := hF.nch _ hp
    have hl := hF.lv w hw
    show #(T.ch w) ≤ lk a b d (rs a (eP (T.par w)) + rkS T w)
    unfold lk rs
    split_ifs at hn hl ⊢ <;> omega
  · intro p hp i hi
    unfold rs; unfold rc at hi
    simp only [HL.Shp.pp]
    interval_cases p <;> simp only [if_true, if_false, one_ne_zero] at hi ⊢ <;>
      split_ifs <;> omega
  · intro r hr j hj
    unfold lk at hj; unfold ls
    simp only [HL.Shp.lc, HL.Shp.n]
    split_ifs at hj ⊢ <;> omega

theorem sc_hi {u : V} (hh : (tupOf T u).h = 0) (hs : (tupOf T u).s = 2) (hP : (tupOf T u).P = 2)
    (he : (tupOf T u).e ≤ 1) (A B : ℕ) :
    sc T u (A + 1) (B + 1) (tupOf T u).eta + 6 * ((A : ℤ) + B) = Scr.formula (tupOf T u) + 54 +
      6 * (((tupOf T u).e + (tupOf T u).l + (tupOf T u).ρ + (tupOf T u).t : ℕ) : ℤ) := by
  have hn := tup_n0' T u
  have zs : ((s2 T u : ℕ) : ℤ) = (tupOf T u).s := rfl
  have heta : (tupOf T u).eta = 1 := by unfold Tup.eta; rw [if_pos (Or.inr (by omega))]
  unfold sc Scr.formula
  simp only
  rw [hn, zs, heta, if_pos (Or.inr (by omega))]
  unfold Tup.n0 Tup.M Tup.E
  simp only [hh, hs, hP]
  push_cast
  ring

theorem real_of (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u : V} {a b d : ℕ}
    {eP : V → ℕ} (hF : Fit T u a b d eP)
    (hC : ∀ q (G : Finset ℕ), ∃ yp xp lp, Lay2 q G (2 + a + b + 1 + #G + if G = ∅ then 1 else 0)
      (1 + d + 2 + #G) 0 2 (2 + a + b) (1 + d) (HL.Shp.pp ⟨a, b, d, 0⟩) (HL.Shp.lc ⟨a, b, d, 0⟩)
      (fun _ => 0) yp xp lp)
    (hab : a + b = (tupOf T u).l + (tupOf T u).ρ) (hd : d = 1 + (tupOf T u).e)
    (hh : (tupOf T u).h = 0) (hs : (tupOf T u).s = 2) (hP : (tupOf T u).P = 2)
    (he : (tupOf T u).e ≤ 1) :
    RealD T col u .term (Scr.formula (tupOf T u) + 6) ∧
      RealD T col u .virt (Scr.formula (tupOf T u) + 12) := by
  have hen := enum T hF
  have et : tLv T u = (tupOf T u).t := rfl
  refine ⟨⟨2 + a + b + 2, 1 + d + 2 + (tupOf T u).t, ?_, ?_, fun h => by cases h⟩,
    ⟨2 + a + b + 1, 1 + d + 2 + (tupOf T u).t, ?_, ?_, fun _ => by omega⟩⟩
  · intro q Z _
    obtain ⟨dl, a0, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
    have hc := card_downG Z a0
    obtain ⟨yp, xp, lp, hl⟩ := hC q (downG Z a0)
    have hsh := hl.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hl.yp_G i hi))
      (fun r hr => not_mem_of_downG (hl.row_G r hr))
      (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
    have hm := hsh.mono (X' := 2 + a + b + 2 + #Z) (Y' := 1 + d + 2 + (tupOf T u).t + #Z)
      (by split_ifs <;> omega) (by omega)
    obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm (oD T u) eP _ _ hen.hD hen.hDi hen.hP
      hen.hPi hen.hG hen.hGi hen.hL hen.hLi
    exact ⟨pos, hfit⟩
  · have := sc_hi T hh hs hP he (2 + a + b + 2) (1 + d + 2 + (tupOf T u).t)
    push_cast at this
    omega
  · show Chain T col false u ∅ (2 + a + b + 1 + 1 - 1) (1 + d + 2 + (tupOf T u).t + 1 - 1) false
    refine ⟨fun q Z hZ => ?_, fun h => absurd h (by simp)⟩
    have hZ1 : 1 ≤ #Z := hZ.1
    obtain ⟨dl, a0, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
    have hc := card_downG Z a0
    obtain ⟨yp, xp, lp, hl⟩ := hC q (downG Z a0)
    have hsh := hl.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hl.yp_G i hi))
      (fun r hr => not_mem_of_downG (hl.row_G r hr))
      (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
    have hm := hsh.mono (X' := 2 + a + b + 1 + 1 - 1 + #Z)
      (Y' := allow (enH false) Z (1 + d + 2 + (tupOf T u).t + 1 - 1 + #Z))
      (by split_ifs with hE
          · rw [hE, card_empty]; omega
          · omega) (le_trans (by omega) (le_allow _ _ _))
    obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm (oD T u) eP _ _ hen.hD hen.hDi hen.hP
      hen.hPi hen.hG hen.hGi hen.hL hen.hLi
    rw [piece_empty]
    exact ⟨pos, hfit⟩
  · have := sc_hi T hh hs hP he (2 + a + b + 1) (1 + d + 2 + (tupOf T u).t)
    push_cast at this
    omega

theorem cents_sum (u : V) (g : V → ℕ) :
    ∑ w ∈ cents T u, g w = ∑ c ∈ pars T u, ∑ w ∈ cch T c, g w := by
  have : cents T u = (pars T u).biUnion (cch T) := by
    unfold cents cch; rw [ds_gS_eq, filter_biUnion]
  rw [this, sum_biUnion]
  exact fun a _ b _ hab => (ch_disj T hab).mono (filter_subset _ _) (filter_subset _ _)

theorem fit_exists {u : V} (hh : (tupOf T u).h = 0) (hs : (tupOf T u).s = 2)
    (hP : (tupOf T u).P = 2) (he : (tupOf T u).e ≤ 1) (hlr : (tupOf T u).l + (tupOf T u).ρ ≤ 2)
    (hl : 1 ≤ (tupOf T u).l) :
    ∃ a b d eP, Fit T u a b d eP ∧ a + b = (tupOf T u).l + (tupOf T u).ρ ∧
      d = 1 + (tupOf T u).e ∧ ((d = 1 ∧ a ≤ b) ∨ d = 2) := by
  have h0 : hch T u = ∅ := card_eq_zero.1 hh
  have hpe : pars T u = sch T u := by rw [pars_eq, h0, empty_union]
  have hs' : #(sch T u) = 2 := hs
  obtain ⟨ml, hml⟩ : ∃ ml : V → ℕ, ∀ c, ml c = ∑ w ∈ cch T c, #(T.ch w) := ⟨_, fun _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : V → ℕ, ∀ c, κ c = 3 * ml c + #(bch T c) := ⟨_, fun _ => rfl⟩
  have eS : ∀ c ∈ sch T u, ePk T u κ c = enumOf (sch T u) κ c := fun c hc => by
    rw [ePk_sch T hc, h0, card_empty, zero_add]
  obtain ⟨c0, hc0, e0⟩ := (enumOf_enum (sch T u) κ).surj (show 0 < #(sch T u) by omega)
  obtain ⟨c1, hc1, e1⟩ := (enumOf_enum (sch T u) κ).surj (show 1 < #(sch T u) by omega)
  have hne : c0 ≠ c1 := fun h => by rw [h] at e0; omega
  have hpair : sch T u = {c0, c1} := (eq_of_subset_of_card_le (fun x hx => by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    (by rw [card_pair hne]; omega)).symm
  have sum2 : ∀ g : V → ℕ, ∑ c ∈ sch T u, g c = g c0 + g c1 := fun g => by
    rw [hpair, sum_pair hne]
  have hcent := sum_cent T u
  have hbare := sum_bare T u
  rw [h0, sum_empty] at hbare
  have hleaf := sum_leaf T u
  rw [cents_sum, hpe] at hleaf
  rw [sum2] at hcent hbare hleaf
  rw [← hml, ← hml] at hleaf
  have cc0 := sch_cch T hc0
  have cc1 := sch_cch T hc1
  have ml1 : ∀ c ∈ sch T u, 1 ≤ ml c := fun c hc => by
    obtain ⟨w, hw⟩ := card_pos.1 (sch_cch T hc)
    have : #(T.ch w) ≤ ml c := hml c ▸ single_le_sum (f := fun w => #(T.ch w)) (fun _ _ => Nat.zero_le _) hw
    have := card_pos.2 (nonempty_iff_ne_empty.2 (mem_filter.1 hw).2)
    omega
  have m0 := ml1 c0 hc0
  have m1 := ml1 c1 hc1
  have hk : κ c0 ≤ κ c1 := enumOf_le hc0 hc1 (by rw [e0, e1]; omega)
  rw [hκ, hκ] at hk
  have hm0 : ml c0 = 1 := by omega
  refine ⟨#(bch T c0), #(bch T c1), ml c1, ePk T u κ, ⟨fun v hv => ?_, ePk_inj T u κ,
    fun c hc => ?_, fun c hc => ?_, fun w hw => ?_⟩, by omega, by omega, by omega⟩
  · have := ePk_lt T u κ v hv; rw [h0, card_empty] at this
    have : (tupOf T u).s = s2 T u := rfl
    omega
  · rw [hpe, hpair] at hc
    rw [ch_split]
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · rw [eS c hc0, e0, if_pos rfl]; omega
    · rw [eS c hc1, e1, if_neg one_ne_zero]; omega
  · rw [hpe, hpair] at hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl <;> omega
  · have hp := par_cent T hw
    have hle : #(T.ch w) ≤ ml (T.par w) :=
      hml _ ▸ single_le_sum (f := fun w => #(T.ch w)) (fun _ _ => Nat.zero_le _) (cent_par_cch T hw)
    have hp' := hp
    rw [hpair] at hp'
    simp only [mem_insert, mem_singleton] at hp'
    rcases hp' with e | e
    · rw [e] at hle ⊢; rw [eS _ hc0, e0, if_pos rfl]; omega
    · rw [e] at hle ⊢; rw [eS _ hc1, e1, if_neg one_ne_zero]; exact hle

/-- **Both savings** for every high tuple with `ℓ ≥ 1`, from `HandA` for the eight shapes. -/
theorem real_rest (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v)
    (h3 : HL.HandA 0 1 1) (h4 : HL.HandA 1 1 1) (h5 : HL.HandA 0 2 1) (h6 : HL.HandA 0 1 2)
    (h7 : HL.HandA 1 0 2) (h8 : HL.HandA 1 1 2) (h9 : HL.HandA 0 2 2) (h10 : HL.HandA 2 0 2)
    (u : V) (hH : Scr.HighT (tupOf T u)) (hl : 1 ≤ (tupOf T u).l) :
    RealD T col u .term (Scr.formula (tupOf T u) + 6) ∧
      RealD T col u .virt (Scr.formula (tupOf T u) + 12) := by
  obtain ⟨hs, hP, hh, hT, he⟩ := hH
  obtain ⟨a, b, d, eP, hF, hab, hd, hc⟩ := fit_exists T hh hs hP he (by omega) hl
  have key : HL.Tabs a b d ∧ HL.HandA a b d := by
    have ha : a ≤ 2 := by omega
    have hb : b ≤ 2 := by omega
    have hab1 : 1 ≤ a + b := by omega
    rcases hc with ⟨rfl, hle⟩ | rfl <;> interval_cases a <;> interval_cases b <;>
      first | (exfalso; omega) | exact ⟨HL.tabs3, h3⟩ | exact ⟨HL.tabs4, h4⟩ |
        exact ⟨HL.tabs5, h5⟩ | exact ⟨HL.tabs6, h6⟩ | exact ⟨HL.tabs7, h7⟩ |
        exact ⟨HL.tabs8, h8⟩ | exact ⟨HL.tabs9, h9⟩ | exact ⟨HL.tabs10, h10⟩
  exact real_of T col hcol hF (HL.coreAll key.1 key.2) hab hd hh hs hP he

theorem termRest_of (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v)
    (h3 : HL.HandA 0 1 1) (h4 : HL.HandA 1 1 1) (h5 : HL.HandA 0 2 1) (h6 : HL.HandA 0 1 2)
    (h7 : HL.HandA 1 0 2) (h8 : HL.HandA 1 1 2) (h9 : HL.HandA 0 2 2) (h10 : HL.HandA 2 0 2) :
    TermRest T col := fun u _ hH hl _ =>
  (real_rest T col hcol h3 h4 h5 h6 h7 h8 h9 h10 u hH hl).1

theorem virtRest_of (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v)
    (h3 : HL.HandA 0 1 1) (h4 : HL.HandA 1 1 1) (h5 : HL.HandA 0 2 1) (h6 : HL.HandA 0 1 2)
    (h7 : HL.HandA 1 0 2) (h8 : HL.HandA 1 1 2) (h9 : HL.HandA 0 2 2) (h10 : HL.HandA 2 0 2) :
    VirtRest T col := fun u _ hH hl _ =>
  (real_rest T col hcol h3 h4 h5 h6 h7 h8 h9 h10 u hH hl).2

end Tree

end HE

end SevenFifths
