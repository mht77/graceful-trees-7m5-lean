import SFScScr
import SFScreen

/-!
# Enumeration of the screen region at `t = 0`

`hardPS L P s` lists the region tuples (`t = 0`) with `P`, `s` whose forced score is not seen to
reach eight by `rates`, `generic` (through the lower-bound tables `L`) or the block bounds.
`hard_sound`: every other region tuple has `fsc ≥ 8`.
-/

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Scr

/-- Lower-bound tables for `cutR` (avg), `cutR`, `pureR`. -/
structure LBT where
  cA : ℕ → ℕ → ℕ → ℕ
  cB : ℕ → ℕ → ℕ → Bool → ℕ
  pu : ℕ → ℕ → ℕ → ℕ

def LBT.OK (L : LBT) : Prop :=
  (∀ n m c, L.cA n m c ≤ cutR n m c true) ∧ (∀ n m c v, L.cB n m c v ≤ cutR n m c v) ∧
    ∀ s l p, L.pu s l p ≤ pureR s l p

def gval1 (L : LBT) (τ : Tup) (g : ℕ) : ℕ :=
  L.cA (τ.h + τ.l + τ.ρ) τ.h (τ.h - g) + L.cB (τ.P + τ.e) τ.P (τ.P - 1 - g) true + g

def gval2 (L : LBT) (τ : Tup) (g : ℕ) : ℕ :=
  max ((τ.s - τ.l) / 3) (L.pu τ.s τ.l τ.P) + L.cB (τ.P + τ.e) τ.P (τ.P - 1 - g) false + g

def genOK (L : LBT) (τ : Tup) : Bool :=
  (List.range (min τ.h (τ.P - 1) + 1)).any fun g =>
    decide (8 ≤ formula τ + 6 * (gval1 L τ g : ℤ)) ||
      (decide (g ≤ (τ.h + 1) / 2) && decide (8 ≤ formula τ + 6 * (gval2 L τ g : ℤ)))

theorem le_foldr_max {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → x ≤ l.foldr max 0
  | a :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max h) (le_max_right _ _)

theorem generic_ge (τ : Tup) {g : ℕ} (hg : g < min τ.h (τ.P - 1) + 1) :
    max (cutR (τ.h + τ.l + τ.ρ) τ.h (τ.h - g) true + cutR (τ.P + τ.e) τ.P (τ.P - 1 - g) true + g)
      (if g ≤ (τ.h + 1) / 2 then max ((τ.s - τ.l) / 3) (pureR τ.s τ.l τ.P) +
        cutR (τ.P + τ.e) τ.P (τ.P - 1 - g) false + g else 0) ≤ generic τ := by
  unfold generic
  exact le_foldr_max (List.mem_map.2 ⟨g, List.mem_range.2 hg, rfl⟩)

theorem genOK_sound {L : LBT} (hL : L.OK) {τ : Tup} (h : genOK L τ = true) : 8 ≤ fsc τ := by
  obtain ⟨hA, hB, hP⟩ := hL
  unfold genOK at h
  obtain ⟨g, hg, hx⟩ := List.any_eq_true.1 h
  have hg' := List.mem_range.1 hg
  have hge := generic_ge τ hg'
  have h8 : 8 ≤ formula τ + 6 * (generic τ : ℤ) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
    rcases hx with hx | ⟨hg2, hx⟩
    · have : gval1 L τ g ≤ generic τ := by
        unfold gval1
        have := hA (τ.h + τ.l + τ.ρ) τ.h (τ.h - g)
        have := hB (τ.P + τ.e) τ.P (τ.P - 1 - g) true
        omega
      have : (gval1 L τ g : ℤ) ≤ generic τ := by exact_mod_cast this
      omega
    · rw [if_pos hg2] at hge
      have : gval2 L τ g ≤ generic τ := by
        unfold gval2
        have := hP τ.s τ.l τ.P
        have := hB (τ.P + τ.e) τ.P (τ.P - 1 - g) false
        have : max ((τ.s - τ.l) / 3) (L.pu τ.s τ.l τ.P) ≤ max ((τ.s - τ.l) / 3) (pureR τ.s τ.l τ.P) :=
          max_le_max le_rfl (hP _ _ _)
        omega
      have : (gval2 L τ g : ℤ) ≤ generic τ := by exact_mod_cast this
      omega
  have := fsc_ge_gen τ
  rw [min_eq_left h8] at this
  exact this

def tupCheap (L : LBT) (τ : Tup) : Bool :=
  decide (8 ≤ formula τ + 6 * (rates τ).1) || genOK L τ

theorem tupCheap_sound {L : LBT} (hL : L.OK) {τ : Tup} (h : tupCheap L τ = true) : 8 ≤ fsc τ := by
  unfold tupCheap at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact le_trans (of_decide_eq_true h) (fsc_ge_F τ)
  · exact genOK_sound hL h

def ord0 (h P : ℕ) : ℕ :=
  max ((h + P) / 3 - (if P = 1 ∧ h % 3 = 2 then 1 else 0))
    (h / 3 + min (P - 1) (min ((P - 1 + (h - 2 * (h / 3))) / 2) (P / 3 + (h - 2 * (h / 3)))))

def ur (h P e : ℕ) : ℕ := min (P - 1) (min ((P - 1 + (h + 1) / 2) / 2) ((P - e) / 3 + (h + 1) / 2))

def bdz (h s P e l : ℕ) : ℤ :=
  2 + 2 * (if 0 < h + l ∨ e < P then 1 else 0) - 2 * s + 2 * ((e + l : ℕ) - (h + P : ℕ) : ℤ)

theorem ord0_le (τ : Tup) : (ord0 τ.h τ.P : ℤ) ≤ (rates τ).1 := by
  obtain ⟨h1, h2, h3⟩ := rates_F_ge τ
  unfold ord0
  rw [Nat.cast_max]
  refine max_le ?_ h3
  split_ifs with hc
  · omega
  · have := h2 hc; omega

theorem ur_le (τ : Tup) : ((τ.s - τ.l) / 3 + ur τ.h τ.P τ.e : ℕ) ≤ (rates τ).1 := by
  have := rates_F0_le τ
  unfold ur
  exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) this

theorem formula_bdz (τ : Tup) (ht : τ.t = 0) (hρ : τ.h + τ.l = 0 → τ.ρ = 0) :
    formula τ = bdz τ.h τ.s τ.P τ.e τ.l + 2 * τ.ρ := by
  unfold formula bdz
  rw [ht]
  have : (0 < τ.h + τ.l + τ.ρ ∨ τ.e < τ.P) ↔ (0 < τ.h + τ.l ∨ τ.e < τ.P) := by
    constructor
    · rintro (h | h)
      · by_cases h0 : τ.h + τ.l = 0
        · have := hρ h0; omega
        · exact Or.inl (by omega)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (by omega)
      · exact Or.inr h
  simp only [this]
  push_cast
  split_ifs <;> ring

theorem bdz_mono (h s P e l : ℕ) : bdz h s P e 0 + 2 * l ≤ bdz h s P e l := by
  unfold bdz
  push_cast
  split_ifs <;> omega

def lcond (L : LBT) (h s P e l : ℕ) : Bool :=
  let bd := bdz h s P e l
  let cu := L.cB (P + e) P (P - 1) false
  decide (8 ≤ bd + 6 * (ord0 h P : ℤ)) ||
    decide (8 ≤ bd + 6 * (((s - l) / 3 + max (ur h P e) cu : ℕ) : ℤ)) ||
    decide (8 ≤ bd + 6 * ((max ((s - l) / 3) (L.pu s l P) + cu : ℕ) : ℤ))

def bcond (L : LBT) (h s P e : ℕ) : Bool :=
  let bb := bdz h s P e 0
  decide (8 ≤ bb + 6 * (ord0 h P : ℤ)) ||
    decide (8 ≤ bb + 2 * s - 4 + 6 * ((max (ur h P e) (L.cB (P + e) P (P - 1) false) : ℕ) : ℤ))

def hardRho (L : LBT) (h s P e l : ℕ) : List Tup :=
  let n := if h + l = 0 then 1 else s + 8 - e - l
  let m := ((8 - bdz h s P e l - 6 * (ord0 h P : ℤ) + 1) / 2).toNat
  (List.range (min n m)).filterMap fun ρ =>
    if tupCheap L ⟨h, s, P, e, l, ρ, 0⟩ then none else some ⟨h, s, P, e, l, ρ, 0⟩

def hardB (L : LBT) (h s P e : ℕ) : List Tup :=
  if (3 ≤ P → e + min h P ≤ s + 4) ∧ bcond L h s P e = false then
    (List.range (min s (s + 7 - e) + 1)).flatMap fun l =>
      if lcond L h s P e l then [] else hardRho L h s P e l
  else []

def hardPS (L : LBT) (P s : ℕ) : List Tup :=
  (List.range (3 * s + 26 - P)).flatMap fun h => (List.range (s + 8)).flatMap fun e => hardB L h s P e

/-- The generic bound from `g = 0`, second branch. -/
theorem generic_ge0 {L : LBT} (hL : L.OK) (τ : Tup) :
    max ((τ.s - τ.l) / 3) (L.pu τ.s τ.l τ.P) + L.cB (τ.P + τ.e) τ.P (τ.P - 1) false ≤ generic τ ∧
    (τ.s - τ.l) / 3 + L.cB (τ.P + τ.e) τ.P (τ.P - 1) false ≤ generic τ := by
  obtain ⟨-, hB, hP⟩ := hL
  have h0 := generic_ge τ (g := 0) (by omega)
  rw [if_pos (by omega)] at h0
  have h1 := hB (τ.P + τ.e) τ.P (τ.P - 1) false
  have h2 : max ((τ.s - τ.l) / 3) (L.pu τ.s τ.l τ.P) ≤ max ((τ.s - τ.l) / 3) (pureR τ.s τ.l τ.P) :=
    max_le_max le_rfl (hP _ _ _)
  simp only [Nat.sub_zero, Nat.add_zero] at h0
  constructor <;> omega

theorem gen8 {τ : Tup} {x : ℕ} (hx : x ≤ generic τ) (h : 8 ≤ formula τ + 6 * (x : ℤ)) :
    8 ≤ fsc τ := by
  have := fsc_ge_gen τ
  have : (x : ℤ) ≤ generic τ := by exact_mod_cast hx
  rw [min_eq_left (by omega)] at *
  omega

theorem hard_sound {L : LBT} (hL : L.OK) {τ : Tup} (hv : Valid τ) (hs : 0 < τ.s) (hr : InRegion τ)
    (ht : τ.t = 0) : 8 ≤ fsc τ ∨ τ ∈ hardPS L τ.P τ.s := by
  obtain ⟨hsP, hls, -, hρ⟩ := hv
  obtain ⟨hP39, hhP, helr, h3⟩ := hr
  have hf := formula_bdz τ ht hρ
  have hmono := bdz_mono τ.h τ.s τ.P τ.e τ.l
  have hord := ord0_le τ
  have hur := ur_le τ
  obtain ⟨hg1, hg2⟩ := generic_ge0 hL τ
  have hF := fsc_ge_F τ
  by_cases hb : bcond L τ.h τ.s τ.P τ.e = true
  · left
    unfold bcond at hb
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with hb | hb
    · have : (0 : ℤ) ≤ τ.ρ := by positivity
      omega
    · rcases le_total (ur τ.h τ.P τ.e) (L.cB (τ.P + τ.e) τ.P (τ.P - 1) false) with hm | hm
      · rw [max_eq_right hm] at hb
        refine gen8 hg2 ?_
        push_cast
        have : (0 : ℤ) ≤ τ.ρ := by positivity
        have : (τ.s : ℤ) - τ.l ≤ 3 * (((τ.s - τ.l) / 3 : ℕ) : ℤ) + 2 := by omega
        omega
      · rw [max_eq_left hm] at hb
        push_cast at hur
        have : (0 : ℤ) ≤ τ.ρ := by positivity
        have : (τ.s : ℤ) - τ.l ≤ 3 * (((τ.s - τ.l) / 3 : ℕ) : ℤ) + 2 := by omega
        omega
  by_cases hl : lcond L τ.h τ.s τ.P τ.e τ.l = true
  · left
    unfold lcond at hl
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hl
    have : (0 : ℤ) ≤ τ.ρ := by positivity
    rcases hl with (hl | hl) | hl
    · omega
    · rcases le_total (ur τ.h τ.P τ.e) (L.cB (τ.P + τ.e) τ.P (τ.P - 1) false) with hm | hm
      · rw [max_eq_right hm] at hl
        exact gen8 hg2 (by push_cast at hl ⊢; omega)
      · rw [max_eq_left hm] at hl
        push_cast at hur hl
        omega
    · exact gen8 hg1 (by push_cast at hl ⊢; omega)
  by_cases hc : tupCheap L τ = true
  · exact Or.inl (tupCheap_sound hL hc)
  by_cases hm : ((8 - bdz τ.h τ.s τ.P τ.e τ.l - 6 * (ord0 τ.h τ.P : ℤ) + 1) / 2).toNat ≤ τ.ρ
  · left
    have := Int.self_le_toNat ((8 - bdz τ.h τ.s τ.P τ.e τ.l - 6 * (ord0 τ.h τ.P : ℤ) + 1) / 2)
    have : (((8 - bdz τ.h τ.s τ.P τ.e τ.l - 6 * (ord0 τ.h τ.P : ℤ) + 1) / 2).toNat : ℤ) ≤ τ.ρ := by
      exact_mod_cast hm
    omega
  right
  unfold hardPS
  refine List.mem_flatMap.2 ⟨τ.h, List.mem_range.2 (by omega), List.mem_flatMap.2
    ⟨τ.e, List.mem_range.2 (by omega), ?_⟩⟩
  unfold hardB
  rw [if_pos ⟨h3, by simpa using hb⟩]
  refine List.mem_flatMap.2 ⟨τ.l, List.mem_range.2 (by omega), ?_⟩
  rw [if_neg hl]
  unfold hardRho
  refine List.mem_filterMap.2 ⟨τ.ρ, List.mem_range.2 ?_, ?_⟩
  · refine lt_min ?_ (by omega)
    split_ifs with h0
    · have := hρ h0; omega
    · omega
  · obtain ⟨h, s, P, e, l, ρ, t⟩ := τ
    simp only at ht
    subst ht
    simp only [Bool.not_eq_true] at hc
    simp [hc]

end Scr

end SevenFifths
