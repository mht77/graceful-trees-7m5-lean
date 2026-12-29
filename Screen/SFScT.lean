import SFScEnum

/-!
# The `t`-stage of the screens

For a hard tuple `τ0` (`t = 0`) the two screen conclusions at every `t` (`GoodT`): from
`trydesc` at `u` (`goodT_of_desc`), or from a checked code per `t` (`excOK`, `goodT_of_exc`).
-/

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Scr

def spec (τ : Tup) : Prop := τ.s = 2 ∧ τ.P = 2 ∧ τ.h = 0 ∧ τ.h + τ.l + τ.ρ ≤ 2 ∧ τ.e ≤ 1

instance (τ : Tup) : Decidable (spec τ) := by unfold spec; infer_instance

def row111 (τ : Tup) : Prop := (τ.h, τ.s, τ.P, τ.e, τ.l, τ.ρ) = (1, 1, 1, 0, 0, 1)

instance (τ : Tup) : Decidable (row111 τ) := by unfold row111; infer_instance

def excS (τ : Tup) : Prop := τ.h + τ.l + τ.ρ = 0 ∧ τ.e = 0 ∨ τ.e = 1 ∧ τ.l = 1

instance (τ : Tup) : Decidable (excS τ) := by unfold excS; infer_instance

def plus (τ : Tup) : ℤ := if τ.h + τ.l = 0 ∧ τ.s = 1 ∧ τ.t ≤ 1 ∧ τ.P ≤ τ.e then 2 else 0

theorem scrW_fth (τ : Tup) : (scrW τ).2.2.2 = if spec τ then formula τ + 12 else
    if row111 τ then formula τ + 6 else max (formula τ + 6 * ratesW τ) (fsc τ) := by
  dsimp only [scrW]
  by_cases h1 : τ.s = 2 ∧ τ.P = 2 ∧ τ.h = 0 ∧ τ.h + τ.l + τ.ρ ≤ 2 ∧ τ.e ≤ 1
  · rw [if_pos h1, if_pos (show spec τ from h1)]
  · rw [if_neg h1, if_neg (show ¬ spec τ from h1)]
    by_cases h2 : (τ.h, τ.s, τ.P, τ.e, τ.l, τ.ρ) = (1, 1, 1, 0, 0, 1)
    · rw [if_pos h2, if_pos (show row111 τ from h2)]
    · rw [if_neg h2, if_neg (show ¬ row111 τ from h2)]

theorem scrW_trd (τ : Tup) : (scrW τ).2.2.1 = if spec τ then
    max (max (formula τ + 6 * ratesW τ) (fsc τ)) (if excS τ then formula τ + 6 else formula τ + 12)
    else max (formula τ + 6 * ratesW τ) (fsc τ) := by
  dsimp only [scrW]
  by_cases h1 : τ.s = 2 ∧ τ.P = 2 ∧ τ.h = 0 ∧ τ.h + τ.l + τ.ρ ≤ 2 ∧ τ.e ≤ 1
  · rw [if_pos h1, if_pos (show spec τ from h1)]
    by_cases h3 : τ.h + τ.l + τ.ρ = 0 ∧ τ.e = 0 ∨ τ.e = 1 ∧ τ.l = 1
    · rw [if_pos h3, if_pos (show excS τ from h3)]
    · rw [if_neg h3, if_neg (show ¬ excS τ from h3)]
  · rw [if_neg h1, if_neg (show ¬ spec τ from h1)]
    by_cases h2 : (τ.h, τ.s, τ.P, τ.e, τ.l, τ.ρ) = (1, 1, 1, 0, 0, 1)
    · rw [if_pos h2]
    · rw [if_neg h2]

def gvalMax (L : LBT) (τ : Tup) : ℕ :=
  ((List.range (min τ.h (τ.P - 1) + 1)).map fun g =>
    max (gval1 L τ g) (if g ≤ (τ.h + 1) / 2 then gval2 L τ g else 0)).foldr max 0

theorem foldr_max_le {c : ℕ} : ∀ {l : List ℕ}, (∀ x ∈ l, x ≤ c) → l.foldr max 0 ≤ c
  | [], _ => Nat.zero_le _
  | a :: l, h => max_le (h a (List.mem_cons_self ..)) (foldr_max_le fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem gvalMax_le {L : LBT} (hL : L.OK) (τ : Tup) : gvalMax L τ ≤ generic τ := by
  obtain ⟨hA, hB, hP⟩ := hL
  refine foldr_max_le fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
  have hge := generic_ge τ (List.mem_range.1 hg)
  refine max_le ?_ ?_
  · unfold gval1
    have := hA (τ.h + τ.l + τ.ρ) τ.h (τ.h - g)
    have := hB (τ.P + τ.e) τ.P (τ.P - 1 - g) true
    have := le_max_left (cutR (τ.h + τ.l + τ.ρ) τ.h (τ.h - g) true + cutR (τ.P + τ.e) τ.P (τ.P - 1 - g) true + g)
      (if g ≤ (τ.h + 1) / 2 then max ((τ.s - τ.l) / 3) (pureR τ.s τ.l τ.P) +
        cutR (τ.P + τ.e) τ.P (τ.P - 1 - g) false + g else 0)
    omega
  · split_ifs with h2
    · unfold gval2
      rw [if_pos h2] at hge
      have := hB (τ.P + τ.e) τ.P (τ.P - 1 - g) false
      have : max ((τ.s - τ.l) / 3) (L.pu τ.s τ.l τ.P) ≤ max ((τ.s - τ.l) / 3) (pureR τ.s τ.l τ.P) :=
        max_le_max le_rfl (hP _ _ _)
      have := le_max_right (cutR (τ.h + τ.l + τ.ρ) τ.h (τ.h - g) true + cutR (τ.P + τ.e) τ.P (τ.P - 1 - g) true + g)
        (max ((τ.s - τ.l) / 3) (pureR τ.s τ.l τ.P) + cutR (τ.P + τ.e) τ.P (τ.P - 1 - g) false + g)
      omega
    · exact Nat.zero_le _

def d1Of (dl : List (Tup × ℤ)) (τ : Tup) : List ℤ := (dl.filter (fun p => p.1 == τ.zt)).map Prod.snd

/-- A lower bound of `fsc τ` from `rates`, the tables, `sp` and the listed `trydesc` facts. -/
def fscLo (L : LBT) (dl : List (Tup × ℤ)) (τ : Tup) : ℤ :=
  let f := max (formula τ + 6 * (rates τ).1)
    (min 8 (formula τ + 6 * ((max (gvalMax L τ) (sp τ) : ℕ) : ℤ)))
  let u := Int.fdiv (13 - formula τ) 6
  max f (max (if (d1Of dl τ).contains u then 8 else f)
    (if (d1Of dl τ).contains (u - 1) then min 6 (formula τ + 6 * u - 6) else f))

theorem zt_zt (τ : Tup) : τ.zt.zt = τ.zt := rfl

theorem trydesc_zt (τ : Tup) (S : ℤ) : trydesc τ.zt S = trydesc τ S := trydesc_wt τ 0 S

theorem fscLo_le {L : LBT} (hL : L.OK) {dl : List (Tup × ℤ)} (hdl : ∀ p ∈ dl, trydesc p.1 p.2 = true)
    (τ : Tup) : fscLo L dl τ ≤ fsc τ := by
  have hd : ∀ S, (d1Of dl τ).contains S = true → trydesc τ S = true := fun S h => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 h)
    obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
    rw [beq_iff_eq] at hp2
    rw [← trydesc_zt, ← hp2]
    exact hdl p hp1
  have hF := fsc_ge_F τ
  have hG := fsc_ge_gen τ
  have hS := fsc_ge_sp τ
  have hg := gvalMax_le hL τ
  have hf : max (formula τ + 6 * (rates τ).1)
      (min 8 (formula τ + 6 * ((max (gvalMax L τ) (sp τ) : ℕ) : ℤ))) ≤ fsc τ := by
    refine max_le hF ?_
    rcases le_total (gvalMax L τ) (sp τ) with h | h
    · rw [max_eq_right h]; exact hS
    · rw [max_eq_left h]
      have : (gvalMax L τ : ℤ) ≤ generic τ := by exact_mod_cast hg
      refine le_trans ?_ hG
      exact min_le_min le_rfl (by omega)
  unfold fscLo
  simp only
  refine max_le hf (max_le ?_ ?_)
  · split_ifs with h
    · exact fsc_ge_desc τ (hd _ h)
    · exact hf
  · split_ifs with h
    · exact fsc_ge_desc1 τ (hd _ h)
    · exact hf

/-- The two screen conclusions at `τ`. -/
def Good (τ : Tup) : Prop :=
  (clsOf τ = none → 8 ≤ (scr τ.zt).1 + 2 * τ.t ∨ 8 ≤ (scr τ).2.1 ∨ 8 ≤ (scrW τ).2.2.2) ∧
  (termOf τ = none → 8 ≤ (scr τ.zt).1 + 2 * τ.t ∨ 4 ≤ (scrW τ).2.2.1 + plus τ)

def GoodT (τ0 : Tup) : Prop := ∀ t, Good (τ0.wt t)

theorem good_of_fsc {τ : Tup} (h : 8 ≤ fsc τ.zt + 2 * τ.t) : Good τ := by
  rw [← scr_fst] at h
  exact ⟨fun _ => Or.inl h, fun _ => Or.inl h⟩

theorem wt_zt {τ0 : Tup} (ht : τ0.t = 0) (t : ℕ) : (τ0.wt t).zt = τ0 := by
  cases τ0; simp only at ht; subst ht; rfl

theorem goodT_of_desc {τ0 : Tup} (ht : τ0.t = 0)
    (h : trydesc τ0 (Int.fdiv (13 - formula τ0) 6) = true) : GoodT τ0 := fun t => good_of_fsc (by
  have h8 := fsc_ge_desc τ0 h
  rw [wt_zt ht]
  have : (0 : ℤ) ≤ ((τ0.wt t).t : ℤ) := by positivity
  omega)

/-- `t`-stage codes. Big: 0 forced score at `t = 0` plus `2t`, 1 listed in `tab`, 2 ordinary,
3 forced at `t`, 4 virtual. Term: 0 forced at `t = 0` plus `2t`, 1 listed in `ttab`, 2 terminal. -/
def bigC (L : LBT) (dl : List (Tup × ℤ)) (f : ℤ) (τ : Tup) : ℕ → Bool
  | 0 => decide (8 ≤ f + 2 * τ.t)
  | 1 => (clsOf τ).isSome
  | 2 => decide (8 ≤ formula τ + 6 * (rates τ).2.1)
  | 3 => decide (8 ≤ fscLo L dl τ)
  | 4 => if spec τ then decide (8 ≤ formula τ + 12) else if row111 τ then decide (8 ≤ formula τ + 6)
      else decide (8 ≤ formula τ + 6 * ratesW τ)
  | k + 5 => (tab[k]?.map Ent.τ) == some τ

def termV (L : LBT) (dl : List (Tup × ℤ)) (τ : Tup) : ℤ :=
  max (max (formula τ + 6 * ratesW τ) (fscLo L dl τ))
    (if spec τ then (if excS τ then formula τ + 6 else formula τ + 12) else formula τ + 6 * ratesW τ)

def termC (L : LBT) (dl : List (Tup × ℤ)) (f : ℤ) (τ : Tup) : ℕ → Bool
  | 0 => decide (8 ≤ f + 2 * τ.t)
  | 1 => (termOf τ).isSome
  | 2 => decide (4 ≤ termV L dl τ + plus τ)
  | k + 3 => (ttab[k]?.map TEnt.τ) == some τ

/-- `f` is a lower bound of the forced score of `τ0`; `cs t` the codes at `t < 8`. -/
def excOK (L : LBT) (dl : List (Tup × ℤ)) (τ0 : Tup) (f : ℤ) (cs : List (ℕ × ℕ)) : Bool :=
  decide (f ≤ fscLo L dl τ0) && decide (-8 ≤ f) && decide (τ0.t = 0) &&
    (List.range 8).all fun t =>
      bigC L dl f (τ0.wt t) (cs.getD t (0, 0)).1 && termC L dl f (τ0.wt t) (cs.getD t (0, 0)).2

theorem bigC_sound {L : LBT} (hL : L.OK) {dl : List (Tup × ℤ)} (hdl : ∀ p ∈ dl, trydesc p.1 p.2 = true)
    {f : ℤ} {τ : Tup} {c : ℕ} (hf : f ≤ fsc τ.zt) (h : bigC L dl f τ c = true) (hc : clsOf τ = none) :
    8 ≤ (scr τ.zt).1 + 2 * τ.t ∨ 8 ≤ (scr τ).2.1 ∨ 8 ≤ (scrW τ).2.2.2 := by
  rw [scr_fst, scr_snd]
  match c, h with
  | 0, h => left; simp only [bigC, decide_eq_true_eq] at h; omega
  | 1, h => simp [bigC, hc] at h
  | 2, h => right; left; simp only [bigC, decide_eq_true_eq] at h; exact le_trans h (le_max_left _ _)
  | 3, h =>
    right; left; simp only [bigC, decide_eq_true_eq] at h
    exact le_trans (le_trans h (fscLo_le hL hdl τ)) (le_max_right _ _)
  | k + 5, h =>
    exfalso
    simp only [bigC, beq_iff_eq, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    unfold clsOf at hc
    have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 hc) e (List.mem_of_getElem? he)
    simp at this
  | 4, h =>
    right; right
    rw [scrW_fth]
    simp only [bigC] at h
    split_ifs at h ⊢ <;> simp only [decide_eq_true_eq] at h
    · exact h
    · exact h
    · exact le_trans h (le_max_left _ _)

theorem termC_sound {L : LBT} (hL : L.OK) {dl : List (Tup × ℤ)} (hdl : ∀ p ∈ dl, trydesc p.1 p.2 = true)
    {f : ℤ} {τ : Tup} {c : ℕ} (hf : f ≤ fsc τ.zt) (h : termC L dl f τ c = true) (hc : termOf τ = none) :
    8 ≤ (scr τ.zt).1 + 2 * τ.t ∨ 4 ≤ (scrW τ).2.2.1 + plus τ := by
  rw [scr_fst]
  match c, h with
  | 0, h => left; simp only [termC, decide_eq_true_eq] at h; omega
  | 1, h => simp [termC, hc] at h
  | k + 3, h =>
    exfalso
    simp only [termC, beq_iff_eq, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    unfold termOf at hc
    have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 hc) e (List.mem_of_getElem? he)
    simp at this
  | 2, h =>
    right
    simp only [termC, decide_eq_true_eq] at h
    have hlo := fscLo_le hL hdl τ
    have : termV L dl τ ≤ (scrW τ).2.2.1 := by
      rw [scrW_trd]; unfold termV
      split_ifs
      · exact max_le_max (max_le_max le_rfl hlo) le_rfl
      · exact max_le_max (max_le_max le_rfl hlo) le_rfl
      · exact max_le (max_le_max le_rfl hlo) (le_max_left _ _)
    omega

theorem goodT_of_exc {L : LBT} (hL : L.OK) {dl : List (Tup × ℤ)} (hdl : ∀ p ∈ dl, trydesc p.1 p.2 = true)
    {τ0 : Tup} {f : ℤ} {cs : List (ℕ × ℕ)} (h : excOK L dl τ0 f cs = true) : GoodT τ0 := by
  unfold excOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hf, h8⟩, ht⟩, hall⟩ := h
  have hf' : f ≤ fsc τ0 := hf.trans (fscLo_le hL hdl τ0)
  intro t
  have hfz : f ≤ fsc (τ0.wt t).zt := by rw [wt_zt ht]; exact hf'
  by_cases h8t : t < 8
  · obtain ⟨hb, htm⟩ := hall t h8t
    exact ⟨bigC_sound hL hdl hfz hb, termC_sound hL hdl hfz htm⟩
  · refine good_of_fsc ?_
    have : ((τ0.wt t).t : ℤ) = t := rfl
    omega

/-- The screens from `GoodT` of every hard tuple. -/
theorem good_of_hard {L : LBT} (hL : L.OK)
    (hgood : ∀ P < 40, ∀ s, 0 < s → s ≤ P → ∀ τ0 ∈ hardPS L P s, GoodT τ0)
    {τ : Tup} (hv : Valid τ) (hs : 0 < τ.s) (hr : InRegion τ) : Good τ := by
  have hz : τ.zt.wt τ.t = τ := by cases τ; rfl
  rcases hard_sound hL (τ := τ.zt) hv hs hr rfl with h | h
  · refine good_of_fsc ?_
    have : (0 : ℤ) ≤ τ.t := by positivity
    omega
  · rw [← hz]
    exact hgood τ.P (by have := hr.1; omega) τ.s hs hv.1 τ.zt h τ.t

/-- A hard tuple is in the list `DL` (closed by `trydesc` elsewhere) or has a `t`-stage certificate. -/
def hardGood (L : LBT) (dl : List (Tup × ℤ)) (DL : List Tup) (EX : List (Tup × ℤ × List (ℕ × ℕ)))
    (τ : Tup) : Bool :=
  DL.contains τ || match EX.find? (fun x => x.1 == τ) with
    | some x => excOK L dl τ x.2.1 x.2.2
    | none => false

theorem hardGood_sound {L : LBT} (hL : L.OK) {dl : List (Tup × ℤ)}
    (hdl : ∀ p ∈ dl, trydesc p.1 p.2 = true) {DL : List Tup} {EX : List (Tup × ℤ × List (ℕ × ℕ))}
    {l : List Tup} (h : l.all (hardGood L dl DL EX) = true) : ∀ τ ∈ l, τ ∈ DL ∨ GoodT τ := by
  intro τ hτ
  have h1 := List.all_eq_true.1 h τ hτ
  unfold hardGood at h1
  rcases Bool.or_eq_true_iff.1 h1 with h2 | h2
  · exact Or.inl (List.contains_iff_mem.1 h2)
  · right
    split at h2
    · exact goodT_of_exc hL hdl h2
    · exact absurd h2 (by simp)

theorem good_ps {l DL : List Tup} (h : ∀ τ ∈ l, τ ∈ DL ∨ GoodT τ) (ht : ∀ τ ∈ l, τ.t = 0)
    (hd : ∀ τ ∈ DL, trydesc τ (Int.fdiv (13 - formula τ) 6) = true) : ∀ τ ∈ l, GoodT τ := fun τ hτ =>
  (h τ hτ).elim (fun h' => goodT_of_desc (ht τ hτ) (hd τ h')) id

theorem hardRho_t {L : LBT} {h s P e l : ℕ} {τ : Tup} (hm : τ ∈ hardRho L h s P e l) : τ.t = 0 := by
  unfold hardRho at hm
  obtain ⟨ρ, _, hρ⟩ := List.mem_filterMap.1 hm
  split_ifs at hρ
  cases hρ; rfl

theorem hardB_t {L : LBT} {h s P e : ℕ} {τ : Tup} (hm : τ ∈ hardB L h s P e) : τ.t = 0 := by
  unfold hardB at hm
  split_ifs at hm
  · obtain ⟨l, _, hl⟩ := List.mem_flatMap.1 hm
    split_ifs at hl
    · simp at hl
    · exact hardRho_t hl
  · simp at hm

theorem hardPS_t {L : LBT} {P s : ℕ} : ∀ τ ∈ hardPS L P s, τ.t = 0 := by
  intro τ hm
  unfold hardPS at hm
  obtain ⟨h, _, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨e, _, hm⟩ := List.mem_flatMap.1 hm
  exact hardB_t hm

theorem all_mem_app {α : Type*} {p : α → Prop} {l1 l2 : List α} (h1 : ∀ x ∈ l1, p x)
    (h2 : ∀ x ∈ l2, p x) : ∀ x ∈ l1 ++ l2, p x := fun x hx =>
  (List.mem_append.1 hx).elim (h1 x) (h2 x)

end Scr

end SevenFifths
