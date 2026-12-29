import SFPlMany
import SFUnits
import SFScreen

/-!
# Arm pieces for many arms (`source-18b/zero/placements.tex` l.114–156)

Lemma `many` applied to the short tree with one `P` (or one compact `K`) as the old piece, whose
one-guard lengths come from the charge `Chg` of the group (continuation or virtual unit join).
This gives XY, Y and M for `P^r` and Y for `K P^r` once `r ≥ B + 9`; the finite range below is
left as an explicit hypothesis. Also: Y on `P^r` at `d = 4` from M on `P^(r-1)` (`markerLast`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

section Gen

variable {V : Type*} [DecidableEq V] (par : V → V) (col : V → Bool)

theorem zero_of_oneG {S : Finset V} {ρ : V} {X Y : ℕ} (h : OneG par col S ρ X Y) :
    Zero par col S ρ X Y := by
  intro q Z hZ
  subst hZ
  obtain ⟨pos, hp⟩ := h q {0} (card_singleton 0)
  exact ⟨pos, hp.anti (empty_subset _)⟩

theorem oneG_mono {S : Finset V} {ρ : V} {X Y X' Y' : ℕ} (h : OneG par col S ρ X Y) (hX : X ≤ X')
    (hY : Y ≤ Y') : OneG par col S ρ X' Y' := fun q Z hZ => by
  obtain ⟨pos, hp⟩ := h q Z hZ
  exact ⟨pos, hp.mono hX hY⟩

theorem zero_mono {S : Finset V} {ρ : V} {X Y X' Y' : ℕ} (h : Zero par col S ρ X Y) (hX : X ≤ X')
    (hY : Y ≤ Y') : Zero par col S ρ X' Y' := fun q Z hZ => by
  obtain ⟨pos, hp⟩ := h q Z hZ
  exact ⟨pos, hp.mono hX hY⟩

end Gen

theorem tab_b0 : tab0.all (fun e => e.c == .J2 || e.w.all fun w => decide (1 ≤ w.2)) = true := by
  decide +kernel
theorem tab_b1 : tab1.all (fun e => e.c == .J2 || e.w.all fun w => decide (1 ≤ w.2)) = true := by
  decide +kernel
theorem tab_b2 : tab2.all (fun e => e.c == .J2 || e.w.all fun w => decide (1 ≤ w.2)) = true := by
  decide +kernel
theorem tab_b3 : tab3.all (fun e => e.c == .J2 || e.w.all fun w => decide (1 ≤ w.2)) = true := by
  decide +kernel
theorem tab_b4 : tab4.all (fun e => e.c == .J2 || e.w.all fun w => decide (1 ≤ w.2)) = true := by
  decide +kernel
theorem tab_b5 : tab5.all (fun e => e.c == .J2 || e.w.all fun w => decide (1 ≤ w.2)) = true := by
  decide +kernel
theorem tab_b6 : tab6.all (fun e => e.c == .J2 || e.w.all fun w => decide (1 ≤ w.2)) = true := by
  decide +kernel
theorem tab_b7 : tab7.all (fun e => e.c == .J2 || e.w.all fun w => decide (1 ≤ w.2)) = true := by
  decide +kernel
theorem tab_b8 : tab8.all (fun e => e.c == .J2 || e.w.all fun w => decide (1 ≤ w.2)) = true := by
  decide +kernel
theorem tab_b9 : tab9.all (fun e => e.c == .J2 || e.w.all fun w => decide (1 ≤ w.2)) = true := by
  decide +kernel
theorem tab_b10 : tab10.all (fun e => e.c == .J2 || e.w.all fun w => decide (1 ≤ w.2)) = true := by
  decide +kernel
theorem tab_b11 : tab11.all (fun e => e.c == .J2 || e.w.all fun w => decide (1 ≤ w.2)) = true := by
  decide +kernel

theorem wd_b_pos (τ : Tup) (mc : ℕ) (p2 : Bool) {c : GD} (hc : clsOf τ = some c) (hJ : c ≠ .J2)
    {ab : ℕ × ℕ} (hab : ab ∈ wd τ mc p2) : 1 ≤ ab.2 := by
  have hall : tab.all (fun e => e.c == .J2 || e.w.all fun w => decide (1 ≤ w.2)) = true := by
    simp only [tab, List.all_append, tab_b0, tab_b1, tab_b2, tab_b3, tab_b4, tab_b5, tab_b6, tab_b7,
      tab_b8, tab_b9, tab_b10, tab_b11, Bool.and_self]
  obtain ⟨e, he, hτ, hce, hw, -⟩ := ent_of hc
  have h1 := List.all_eq_true.1 hall e he
  simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h1
  rcases h1 with h | h
  · exact absurd (hce ▸ h) hJ
  · unfold wd at hab
    split_ifs at hab <;> first
      | (rw [hw] at hab; exact h ab hab)
      | (simp at hab; rcases hab with rfl | rfl <;> simp)
      | simp at hab

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- The marker test with the guard `y = Y`. -/
theorem marker_of_oneG {S : Finset V} {ρ : V} (hS : IsPiece T.par col S ρ) {X Y : ℕ}
    (h : OneG T.par col S ρ (X + 1) Y) : Marker T.par col S ρ X Y := by
  intro q
  obtain ⟨pos, hp⟩ := h q {Y} (card_singleton Y)
  beta_reduce at hp
  refine ⟨pos, Y, le_rfl, (hp.mono le_rfl (Nat.le_succ Y)).anti (empty_subset _),
    fun v hv hc => (hp.lt2 v hv hc).ne, fun v hv hvρ => ⟨fun e => hp.avoid v hv hvρ (by simp [e]), ?_⟩⟩
  have := FitQ.sum_le col hp hS (by omega) hv hvρ
  omega

/-- The unit slopes. -/
def uS : Sl := ⟨1, 1, false, false⟩

theorem uS_legal : uS.Legal := by
  simp [Sl.Legal, uS, Sl.rank]

theorem allow_le_one {Z : Finset ℕ} (hZ : #Z ≤ 1) (y : ℕ) : allow h2 Z y = y := by
  refine le_antisymm (Nat.find_min' _ ?_) (le_allow _ _ _)
  have : #(Z.filter (· < y)) ≤ 1 := (card_filter_le _ _).trans hZ
  simp only [h2]; omega

/-- One guard on the short tree with one member from a continuation charge. -/
theorem oneG_of_cont {u x : V} {ok : V → Prop} {forced : Bool} {a b A1 B1 : ℕ}
    (hC : Cont T col u ok forced a b) (hx : x ∈ memb T u) (hok : ok x)
    (hp : ProfOn T.par col (fun q _ => forced = true → 1 ≤ q) (T.desc x) x (A1 + ·) (B1 + ·)) :
    OneG T.par col (piece T u {x}) u (a + B1 + 1) (b + A1 + 1) := by
  have h := hC x hx hok uS A1 B1 uS_legal (by
    intro q Z hq
    obtain ⟨pos, hpos⟩ := hp q Z hq
    exact ⟨pos, by simpa [uS, Sl.lenX, Sl.lenY, Sl.len] using hpos⟩)
  intro q Z hZ
  obtain ⟨pos, hpos⟩ := h q Z trivial
  exact ⟨pos, by simpa [uS, Sl.swap, Sl.lenX, Sl.lenY, Sl.len, hZ] using hpos⟩

/-- One guard on the short tree with one member from a virtual charge (unit join). -/
theorem oneG_of_virt (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u x : V} {a b A1 B1 : ℕ}
    (hC : Virt T col u a b) (hx : x ∈ memb T u) (hp : UProf T.par col (T.desc x) x A1 B1)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    OneG T.par col (piece T u {x}) u (a + B1 + 1) (b + A1 + 1) := by
  have hA := memb_two_le T col hcol hx hp
  have h := chain_unit_proof T col hcol u (W := ∅) (empty_subset _) hC hx (notMem_empty x) hp hA
  intro q Z hZ
  obtain ⟨pos, hpos⟩ := h q Z trivial
  refine ⟨pos, ?_⟩
  have e1 : allow (enH false) Z (b - 1 + 1 + A1 + #Z) = b + A1 + 1 := by
    rw [show enH false = h2 by simp [enH], allow_le_one hZ.le, hZ]; omega
  simp only at hpos ⊢
  rw [e1, hZ, show a - 1 + 1 + B1 + 1 = a + B1 + 1 by omega] at hpos
  simpa [insert_empty_eq] using hpos

/-- One guard at `(a + 3, b + 3)` for the short tree with one `P`, from the charge of any group. -/
theorem oneG_P1 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u x : V} {g : Grp} {a b : ℕ}
    (hC : Chg T col u g a b) (hv : g = .V ∨ g = .Vg → 1 ≤ a ∧ 1 ≤ b) (hx : x ∈ memb T u)
    (hP : isP T x) : OneG T.par col (piece T u {x}) u (a + 3) (b + 3) := by
  have hU : UProf T.par col (T.desc x) x 2 2 := unit_I_proof T col hcol x .P hP
  have hU' : ∀ forced : Bool,
      ProfOn T.par col (fun q _ => forced = true → 1 ≤ q) (T.desc x) x (2 + ·) (2 + ·) :=
    fun _ q Z _ => hU q Z trivial
  cases g with
  | V => exact oneG_of_virt T col hcol hC hx hU (hv (Or.inl rfl)).1 (hv (Or.inl rfl)).2
  | Vg => exact oneG_of_virt T col hcol hC hx hU (hv (Or.inr rfl)).1 (hv (Or.inr rfl)).2
  | R => exact oneG_of_cont T col hC hx trivial (hU' true)
  | F => exact oneG_of_cont T col hC hx trivial (hU' true)
  | Og => exact oneG_of_cont T col hC hx trivial (hU' false)
  | G => exact oneG_of_cont T col hC hx trivial (hU' false)
  | J => exact oneG_of_cont T col hC hx trivial (hU' false)

/-- One guard at `(a + 4, b + 4)` for the short tree with one compact `K`, forced charge. -/
theorem oneG_K1 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u x : V} {a b : ℕ}
    (hC : Cont T col u (fun _ => True) true a b) (hx : x ∈ memb T u) (hK : isK T x) :
    OneG T.par col (piece T u {x}) u (a + 4) (b + 4) :=
  oneG_of_cont T col (A1 := 3) (B1 := 3) hC hx trivial fun q Z hq =>
    unit_c_proof T col hcol x .K (by decide) hK q Z (hq rfl)

/-- Lemma `many` on the piece of one member `x` and the `P` members `W`. -/
theorem large_core (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {x : V}
    {W : Finset V} (hx : x ∈ memb T u) (hW : W ⊆ memb T u) (hxW : x ∉ W) (hP : ∀ y ∈ W, isP T y)
    {a b : ℕ} (ha : 2 ≤ a) (hb : 3 ≤ b) (hr : b + 5 ≤ #W)
    (h1 : OneG T.par col (piece T u {x}) u (a + 1) (b + 1)) :
    OneG T.par col (piece T u (insert x W)) u (a + 3 * #W - 2) (b + 3 * #W - 1) := by
  have hx1 : {x} ⊆ memb T u := singleton_subset_iff.2 hx
  have hS := piece_isPiece T col hcol u hx1
  obtain ⟨hA, hU⟩ := arms_P T col hcol u hx1 hW (disjoint_singleton_left.2 hxW) hP
  have := many_oneG T.par col hS hA ha hb hr h1
  rwa [hU, ← insert_eq] at this

/-- `P^r` for `r ≥ b + 8` (`b` the stored second width, `b ≥ 1`): one guard at
`(a + 3r - 3, b + 3r - 2)`. -/
theorem large_P (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    (hW : W ⊆ memb T u) (hP : ∀ y ∈ W, isP T y) {g : Grp} {a b : ℕ} (hC : Chg T col u g a b)
    (hv : g = .V ∨ g = .Vg → 1 ≤ a ∧ 1 ≤ b) (hb : 1 ≤ b) (hr : b + 8 ≤ #W) :
    OneG T.par col (piece T u W) u (a + 3 * #W - 3) (b + 3 * #W - 2) := by
  obtain ⟨x, hxW⟩ : W.Nonempty := card_pos.1 (by omega)
  have hx := hW hxW
  have h1 := oneG_P1 T col hcol hC hv hx (hP x hxW)
  have hc : #(W.erase x) + 1 = #W := card_erase_add_one hxW
  have := large_core T col hcol u hx ((erase_subset x W).trans hW) (notMem_erase x W)
    (fun y hy => hP y (mem_of_mem_erase hy)) (a := a + 2) (b := b + 2) (by omega) (by omega)
    (by omega) h1
  rw [insert_erase hxW] at this
  exact oneG_mono T.par col this (by omega) (by omega)

/-- `K P^r` for `r ≥ b + 8`, compact `K`, forced charge: one guard at `(a + 3r + 1, b + 3r + 2)`. -/
theorem large_KP (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {k : V} {W : Finset V}
    (hk : k ∈ memb T u) (hkK : isK T k) (hW : W ⊆ memb T u) (hkW : k ∉ W)
    (hP : ∀ y ∈ W, isP T y) {a b : ℕ} (hC : Cont T col u (fun _ => True) true a b) (hb : 1 ≤ b)
    (hr : b + 8 ≤ #W) :
    OneG T.par col (piece T u (insert k W)) u (a + 3 * #W + 1) (b + 3 * #W + 2) := by
  have h1 := oneG_K1 T col hcol hC hk hkK
  have := large_core T col hcol u hk hW hkW hP (a := a + 3) (b := b + 3) (by omega) (by omega)
    (by omega) h1
  exact oneG_mono T.par col this (by omega) (by omega)

/-- Retained widths of `V` entries have `a ≥ 3`, `b ≥ 1` (`entOK`). -/
theorem wd_V_pos {u : V} {c : GD} (hc : clsOf (tupOf T u) = some c) (hg : c.g = .V)
    {ab : ℕ × ℕ} (hab : ab ∈ wdT T u) : 1 ≤ ab.1 ∧ 1 ≤ ab.2 := by
  obtain ⟨e, -, -, hce, hw, hok⟩ := ent_of hc
  have h' : ab ∈ e.w := by
    have := wd_eq hc (by rw [hg]; decide) (mixC T u) (pure2 T u)
    unfold wdT at hab; rwa [this, hw] at hab
  unfold entOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    decide_eq_true_eq] at hok
  rcases hok.1.2 with h | h
  · exact absurd (hce ▸ hg) h
  · have := h ab h'; omega

variable (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {c : GD}
  (hc : clsOf (tupOf T u) = some c) (hwd : ∀ ab ∈ wdT T u, Chg T col u c.g ab.1 ab.2)
include hcol hc hwd

theorem hv_of : ∀ ab ∈ wdT T u, c.g = .V ∨ c.g = .Vg → 1 ≤ ab.1 ∧ 1 ≤ ab.2 := by
  intro ab hab h
  rcases h with h | h
  · exact wd_V_pos T hc h hab
  · exact absurd h (GD.not_big c).2

/-- **P_xyR, many arms**. -/
theorem xyR_large (hP : ∀ x ∈ memb T u, isP T x) {ab : ℕ × ℕ} (hab : ab ∈ wdT T u)
    (hb : 1 ≤ ab.2) (hr : ab.2 + 8 ≤ #(memb T u)) :
    Concl.XY.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 3 * #(memb T u) - 1) (ab.2 + 3 * #(memb T u) - 1) := by
  have h := large_P T col hcol u (subset_refl _) hP (hwd ab hab) (hv_of T col hcol u hc hwd ab hab)
    hb (by omega)
  exact ⟨zero_mono T.par col (zero_of_oneG T.par col h) (by omega) (by omega),
    oneG_mono T.par col h (by omega) (by omega)⟩

/-- **Y on `P^r`, many arms** (any group). -/
theorem yP_large (hP : ∀ x ∈ memb T u, isP T x) {ab : ℕ × ℕ} (hab : ab ∈ wdT T u)
    (hb : 1 ≤ ab.2) (hr : ab.2 + 8 ≤ #(memb T u)) :
    Concl.Y.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 3 * #(memb T u) - 1) (ab.2 + 3 * #(memb T u) - 1) := by
  have h := large_P T col hcol u (subset_refl _) hP (hwd ab hab) (hv_of T col hcol u hc hwd ab hab)
    hb (by omega)
  exact zero_mono T.par col (zero_of_oneG T.par col h) (by omega) (by omega)

/-- **M on `P^r`, many arms** (any group). -/
theorem mP_large {W : Finset V} (hW : W ⊆ memb T u) (hP : ∀ x ∈ W, isP T x) {ab : ℕ × ℕ}
    (hab : ab ∈ wdT T u) (hb : 1 ≤ ab.2) (hr : ab.2 + 8 ≤ #W) :
    Marker T.par col (piece T u W) u (ab.1 + 3 * #W - 1) (ab.2 + 3 * #W - 1) := by
  have h := large_P T col hcol u hW hP (hwd ab hab) (hv_of T col hcol u hc hwd ab hab) hb hr
  exact marker_of_oneG T col (piece_isPiece T col hcol u hW)
    (oneG_mono T.par col h (by omega) (by omega))

/-- **P_kpR, many arms** (forced charge). -/
theorem kpR_large (hg : c.g = .R) {k : V} (hk : k ∈ memb T u) (hkK : isK T k)
    (hP : ∀ x ∈ memb T u, x ≠ k → isP T x) {ab : ℕ × ℕ} (hab : ab ∈ wdT T u) (hb : 1 ≤ ab.2)
    (hr : ab.2 + 9 ≤ #(memb T u)) :
    Concl.Y.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 3 * #(memb T u)) (ab.2 + 3 * #(memb T u)) := by
  have hC : Cont T col u (fun _ => True) true ab.1 ab.2 := by
    have := hwd ab hab; rw [hg] at this; exact this
  have hc' : #((memb T u).erase k) + 1 = #(memb T u) := card_erase_add_one hk
  have h := large_KP T col hcol u hk hkK (erase_subset k _) (notMem_erase k _)
    (fun y hy => hP y (mem_of_mem_erase hy) (ne_of_mem_erase hy)) hC hb (by omega)
  rw [insert_erase hk] at h
  exact zero_mono T.par col (zero_of_oneG T.par col h) (by omega) (by omega)

theorem bpos (hJ : c ≠ .J2) : ∀ ab ∈ wdT T u, 1 ≤ ab.2 := fun _ hab =>
  wd_b_pos _ _ _ hc hJ hab

/-- **P_xyR modulo the finite range** `r < b + 8` for every retained width. -/
theorem xyR_red (hg : c.g = .R) (hP : ∀ x ∈ memb T u, isP T x)
    (hsmall : (∀ ab ∈ wdT T u, #(memb T u) < ab.2 + 8) → ∃ ab ∈ wdT T u,
      Concl.XY.Holds T.par col (piece T u (memb T u)) u
        (ab.1 + 3 * #(memb T u) - 1) (ab.2 + 3 * #(memb T u) - 1)) :
    ∃ ab ∈ wdT T u, Concl.XY.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 3 * #(memb T u) - 1) (ab.2 + 3 * #(memb T u) - 1) := by
  by_cases h : ∃ ab ∈ wdT T u, ab.2 + 8 ≤ #(memb T u)
  · obtain ⟨ab, hab, hr⟩ := h
    exact ⟨ab, hab, xyR_large T col hcol u hc hwd hP hab
      (bpos T col hcol u hc hwd (by intro e; subst e; simp [GD.g] at hg) ab hab) hr⟩
  · exact hsmall fun ab hab => by by_contra h'; exact h ⟨ab, hab, by omega⟩

/-- **Y on `P^r` modulo the finite range** (any group except `J2`). -/
theorem yP_red (hJ : c ≠ .J2) (hP : ∀ x ∈ memb T u, isP T x)
    (hsmall : (∀ ab ∈ wdT T u, #(memb T u) < ab.2 + 8) → ∃ ab ∈ wdT T u,
      Concl.Y.Holds T.par col (piece T u (memb T u)) u
        (ab.1 + 3 * #(memb T u) - 1) (ab.2 + 3 * #(memb T u) - 1)) :
    ∃ ab ∈ wdT T u, Concl.Y.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 3 * #(memb T u) - 1) (ab.2 + 3 * #(memb T u) - 1) := by
  by_cases h : ∃ ab ∈ wdT T u, ab.2 + 8 ≤ #(memb T u)
  · obtain ⟨ab, hab, hr⟩ := h
    exact ⟨ab, hab, yP_large T col hcol u hc hwd hP hab (bpos T col hcol u hc hwd hJ ab hab) hr⟩
  · exact hsmall fun ab hab => by by_contra h'; exact h ⟨ab, hab, by omega⟩

/-- **M on `P^r` modulo the finite range** (any group except `J2`). -/
theorem mP_red (hJ : c ≠ .J2) {W : Finset V} (hW : W ⊆ memb T u) (hP : ∀ x ∈ W, isP T x)
    (hsmall : (∀ ab ∈ wdT T u, #W < ab.2 + 8) → ∃ ab ∈ wdT T u,
      Marker T.par col (piece T u W) u (ab.1 + 3 * #W - 1) (ab.2 + 3 * #W - 1)) :
    ∃ ab ∈ wdT T u, Marker T.par col (piece T u W) u (ab.1 + 3 * #W - 1) (ab.2 + 3 * #W - 1) := by
  by_cases h : ∃ ab ∈ wdT T u, ab.2 + 8 ≤ #W
  · obtain ⟨ab, hab, hr⟩ := h
    exact ⟨ab, hab, mP_large T col hcol u hc hwd hW hP hab (bpos T col hcol u hc hwd hJ ab hab) hr⟩
  · exact hsmall fun ab hab => by by_contra h'; exact h ⟨ab, hab, by omega⟩

/-- **P_kpR modulo the finite range** `#memb < b + 9`. -/
theorem kpR_red (hg : c.g = .R) {k : V} (hk : k ∈ memb T u) (hkK : isK T k)
    (hP : ∀ x ∈ memb T u, x ≠ k → isP T x)
    (hsmall : (∀ ab ∈ wdT T u, #(memb T u) < ab.2 + 9) → ∃ ab ∈ wdT T u,
      Concl.Y.Holds T.par col (piece T u (memb T u)) u
        (ab.1 + 3 * #(memb T u)) (ab.2 + 3 * #(memb T u))) :
    ∃ ab ∈ wdT T u, Concl.Y.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 3 * #(memb T u)) (ab.2 + 3 * #(memb T u)) := by
  by_cases h : ∃ ab ∈ wdT T u, ab.2 + 9 ≤ #(memb T u)
  · obtain ⟨ab, hab, hr⟩ := h
    exact ⟨ab, hab, kpR_large T col hcol u hc hwd hg hk hkK hP hab
      (bpos T col hcol u hc hwd (by intro e; subst e; simp [GD.g] at hg) ab hab) hr⟩
  · exact hsmall fun ab hab => by by_contra h'; exact h ⟨ab, hab, by omega⟩

omit hc hwd in
/-- **Y on `P^r` from M on `P^(r-1)`** (`markerLast`). -/
theorem yP_of_marker (hP : ∀ x ∈ memb T u, isP T x) (h2 : 2 ≤ #(memb T u))
    (hM : ∀ W ⊆ memb T u, W.Nonempty → (∀ x ∈ W, isP T x) → ∃ ab ∈ wdT T u,
      Marker T.par col (piece T u W) u (ab.1 + 3 * #W - 1) (ab.2 + 3 * #W - 1)) :
    ∃ ab ∈ wdT T u, Concl.Y.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 3 * #(memb T u) - 1) (ab.2 + 3 * #(memb T u) - 1) := by
  obtain ⟨x, hx⟩ : (memb T u).Nonempty := card_pos.1 (by omega)
  have hc' : #((memb T u).erase x) + 1 = #(memb T u) := card_erase_add_one hx
  have hne : ((memb T u).erase x).Nonempty := card_pos.1 (by omega)
  obtain ⟨ab, hab, hMk⟩ := hM _ (erase_subset x _) hne
    (fun y hy => hP y (mem_of_mem_erase hy))
  have h := markerLast_proof T col hcol u (erase_subset x _) hMk hx (notMem_erase x _)
    (unit_I_proof T col hcol x .P (hP x hx))
  rw [insert_erase hx] at h
  refine ⟨ab, hab, ?_⟩
  have e1 : ab.1 + 3 * #((memb T u).erase x) - 1 + 1 + Shp.P.B1 = ab.1 + 3 * #(memb T u) - 1 := by
    simp only [Shp.B1]; omega
  have e2 : ab.2 + 3 * #((memb T u).erase x) - 1 + 1 + Shp.P.A1 = ab.2 + 3 * #(memb T u) - 1 := by
    simp only [Shp.A1]; omega
  rwa [e1, e2] at h

end Tree

end SevenFifths
