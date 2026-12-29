import SFScLay

/-!
# The double parent (`source-18b/fifth/proof.tex` Lemma `double`, l.614–683)

Tuple `(h, s, P, e, ℓ, ρ) = (1, 1, 1, 0, 0, 1)`: a height-one parent with two leaves and a
height-two parent with one centre carrying one leaf. Virtual widths `(A, B) = (4, 3 + t)`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace Dbl

/-- Rows `0, 1` (bare) at parent `0`, row `2` (the centre) at parent `1`. -/
def pp (r : ℕ) : ℕ := if r < 2 then 0 else 1
def lc (_ : ℕ) : ℕ := 2

/-- A layout from six values: parents `p` (double) and `pc`, first positions `x1, x2` at `p`,
the centre `g` at `pc`, its leaf at `y`. -/
theorem mk6 {q : ℕ} {G : Finset ℕ} {X Y p pc x1 x2 g y : ℕ}
    (h2 : p ≠ pc ∧ y ≠ p ∧ y ≠ pc ∧ p < Y ∧ pc < Y ∧ y < Y)
    (h1 : x1 ≠ x2 ∧ x1 ≠ g ∧ x2 ≠ g ∧ q + 1 ≤ x1 ∧ q + 1 ≤ x2 ∧ q + 1 ≤ g ∧
      x1 < q + X ∧ x2 < q + X ∧ g < q + X)
    (hs : [p, pc, x1 + p, x2 + p, g + pc, y + g].Nodup)
    (hG : p ∉ G ∧ pc ∉ G ∧ x1 + p ∉ G ∧ x2 + p ∉ G ∧ g + pc ∉ G ∧ y + g ∉ G) :
    Lay2 q G X Y 0 2 3 1 pp lc (fun _ => 0) (fun i => if i = 0 then p else pc)
      (fun r => if r = 0 then x1 else if r = 1 then x2 else g) (fun _ => y) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hs
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b2, b3, b4, b5⟩, ⟨c3, c4, c5⟩, ⟨d4, d5⟩, e5⟩ := hs
  refine
    { pp_lt := fun r hr => by unfold pp; split_ifs <;> omega
      lc_lt := fun _ _ => by unfold lc; omega
      dl_lt := fun j hj => absurd hj (by omega)
      dl_inj := fun j hj => absurd hj (by omega)
      dl_G := fun j hj => absurd hj (by omega)
      dl_yp := fun j hj => absurd hj (by omega)
      dl_lp := fun j hj => absurd hj (by omega)
      yp_lt := fun i hi => ?_
      yp_inj := fun i hi i' hi' e => ?_
      yp_G := fun i hi => ?_
      yp_lp := fun i hi l hl => ?_
      yp_row := fun i hi r hr => ?_
      yp_lf := fun i hi l hl => ?_
      xp_rng := fun r hr => ?_
      xp_inj := fun r hr r' hr' e => ?_
      row_inj := fun r hr r' hr' e => ?_
      row_G := fun r hr => ?_
      row_lf := fun r hr l hl => ?_
      lp_lt := fun l hl => h2.2.2.2.2.2
      lp_inj := fun l hl l' hl' _ => by omega
      lf_inj := fun l hl l' hl' _ => by omega
      lf_G := fun l hl => by simpa [lc] using hG.2.2.2.2.2 } <;>
    (try interval_cases i) <;> (try interval_cases i') <;> (try interval_cases r) <;>
    (try interval_cases r') <;> (try interval_cases l) <;>
    simp only [pp, lc, if_true, if_false, Nat.reduceLT, Nat.lt_irrefl, Nat.one_ne_zero,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.zero_lt_one, Nat.one_lt_two,
      ↓reduceIte] at * <;> first | omega | tauto

/-- No guards: lengths `(5, 3)`. -/
theorem core_empty (q : ℕ) : ∃ yp xp lp, Lay2 q ∅ 5 3 0 2 3 1 pp lc (fun _ => 0) yp xp lp :=
  ⟨_, _, _, mk6 (p := 0) (pc := 1) (x1 := q + 2) (x2 := q + 3) (g := q + 4) (y := 2)
    (by omega) (by omega) (by simp; omega) (by simp)⟩

theorem dbl_free (G : Finset ℕ) (m : ℕ) : ∃ n, m < n ∧ n ∉ G := by
  refine ⟨m + G.sup id + 1, by omega, fun h => ?_⟩
  have := Finset.le_sup (f := id) h; simp only [id] at this; omega

/-- At least one guard: lengths `(4 + k, 3 + k)`. -/
theorem core_ne (q : ℕ) (G : Finset ℕ) (hne : G.Nonempty) :
    ∃ yp xp lp, Lay2 q G (4 + #G) (3 + #G) 0 2 3 1 pp lc (fun _ => 0) yp xp lp := by
  classical
  set k := #G with hk
  have hk1 : 1 ≤ k := card_pos.2 hne
  obtain ⟨l, hlG, hlmin⟩ : ∃ l, l ∉ G ∧ ∀ n < l, n ∈ G := by
    have h0 : ∃ n, n ∉ G := let ⟨n, _, h⟩ := dbl_free G 0; ⟨n, h⟩
    exact ⟨Nat.find h0, Nat.find_spec h0, fun n hn => by
      have := Nat.find_min h0 hn; simpa using this⟩
  obtain ⟨r, hlr, hrG, hrmin⟩ : ∃ r, l < r ∧ r ∉ G ∧ ∀ n, l < n → n < r → n ∈ G := by
    have h0 := dbl_free G l
    exact ⟨Nat.find h0, (Nat.find_spec h0).1, (Nat.find_spec h0).2, fun n hn1 hn2 => by
      have := Nat.find_min h0 hn2; push_neg at this; by_contra h; exact absurd (this hn1) h⟩
  -- guards below `r` and above `r`
  set A1 := #(G.filter (· < r))
  set A2 := #(G.filter (r < ·))
  have hA1 : r - 1 ≤ A1 := by
    have : (range r).erase l ⊆ G.filter (· < r) := fun n hn => by
      simp only [mem_erase, mem_range] at hn
      simp only [mem_filter]
      refine ⟨?_, hn.2⟩
      rcases lt_or_gt_of_ne hn.1 with h | h
      · exact hlmin n h
      · exact hrmin n h hn.2
    have := card_le_card this
    rw [card_erase_of_mem (by simp; omega), card_range] at this
    exact this
  have hA12 : A1 + A2 ≤ k := by
    rw [← card_union_of_disjoint (disjoint_left.2 fun z h1 h2 => by
      simp only [mem_filter] at h1 h2; omega)]
    exact card_le_card fun z hz => by simp only [mem_union, mem_filter] at hz; tauto
  set M := q + k + 3 with hM
  -- the centre `c`
  have hcs : ((Icc (q + 1) M).filter fun c => c + r ∉ G).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hn
    have := card_le_card_of_injOn (fun c => c + r) (s := Icc (q + 1) M) (t := G.filter (r < ·))
      (fun c hc => by
        have := hn hc; simp only [not_not] at this
        simp only [coe_filter, Set.mem_ofPred_eq]; simp only [coe_Icc, Set.mem_Icc] at hc
        exact ⟨this, by omega⟩)
      (fun a _ b _ h => by simpa using h)
    simp only [Nat.card_Icc] at this; omega
  set c := ((Icc (q + 1) M).filter fun c => c + r ∉ G).max' hcs
  have hc := max'_mem _ hcs
  simp only [mem_filter, mem_Icc] at hc
  obtain ⟨⟨hc1, hcM⟩, hcG⟩ := hc
  have hcmax : ∀ c', c < c' → c' ≤ M → c' + r ∈ G := fun c' h1 h2 => by
    by_contra h
    have := le_max' ((Icc (q + 1) M).filter fun c => c + r ∉ G) c'
      (by simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, h2⟩, h⟩)
    omega
  -- the final leaf `j`
  have hjs : ((Ioc r (k + 2)).filter fun j => c + j ∉ G).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hn
    have := card_le_card_of_injOn (fun j => c + j) (s := Ioc r (k + 2)) (t := G.filter (r < ·))
      (fun j hj => by
        have := hn hj; simp only [not_not] at this
        simp only [coe_filter, Set.mem_ofPred_eq]; simp only [coe_Ioc, Set.mem_Ioc] at hj
        exact ⟨this, by omega⟩)
      (fun a _ b _ h => by simpa using h)
    simp only [Nat.card_Ioc] at this; omega
  obtain ⟨j, hj⟩ := hjs
  simp only [mem_filter, mem_Ioc] at hj
  obtain ⟨⟨hj1, hj2⟩, hjG⟩ := hj
  -- the bare first positions
  set m0 := max (q + 1) (r + 1 - l)
  set X := (Ico m0 c).filter fun x => x + l ∉ G
  set Bd := (Ico m0 c).filter fun x => x + l ∈ G
  have hXB : #X + #Bd = c - m0 := by
    rw [← Nat.card_Ico]
    have := card_filter_add_card_filter_not (s := Ico m0 c) (fun x => x + l ∉ G)
    simp only [not_not] at this; exact this
  have hBd : #Bd + (M - c) ≤ A2 := by
    have d : Disjoint (Bd.image (· + l)) ((Ioc c M).image (· + r)) :=
      disjoint_left.2 fun z h1 h2 => by
        simp only [Bd, mem_image, mem_filter, mem_Ico, mem_Ioc] at h1 h2
        obtain ⟨x, ⟨⟨-, hx⟩, -⟩, rfl⟩ := h1; obtain ⟨y, ⟨hy, -⟩, e⟩ := h2; omega
    have hsub : Bd.image (· + l) ∪ (Ioc c M).image (· + r) ⊆ G.filter (r < ·) := by
      intro z hz
      simp only [Bd, mem_union, mem_image, mem_filter, mem_Ico, mem_Ioc] at hz
      simp only [mem_filter]
      rcases hz with ⟨x, ⟨⟨hx, -⟩, hxG⟩, rfl⟩ | ⟨y, ⟨hy1, hy2⟩, rfl⟩
      · exact ⟨hxG, by omega⟩
      · exact ⟨hcmax y hy1 hy2, by omega⟩
    have := card_le_card hsub
    rw [card_union_of_disjoint d, card_image_of_injective _ (add_left_injective l),
      card_image_of_injective _ (add_left_injective r), Nat.card_Ioc] at this
    exact this
  have hr1 : r ≤ k + 1 := by omega
  by_cases hX2 : 2 ≤ #X
  · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hX2
    simp only [X, mem_filter, mem_Ico] at ha hb
    exact ⟨_, _, _, mk6 (p := l) (pc := r) (x1 := a) (x2 := b) (g := c) (y := j)
      (by omega) (by omega) (by simp; omega) ⟨hlG, hrG, ha.2, hb.2, hcG, by rwa [add_comm]⟩⟩
  -- the low case: `q = 0`, `l = 0`
  have hql : q = 0 ∧ l = 0 := by omega
  obtain ⟨rfl, rfl⟩ := hql
  have hX1 : 1 ≤ #X := by omega
  obtain ⟨A, hA⟩ := card_pos.1 hX1
  simp only [X, mem_filter, mem_Ico, Nat.add_zero] at hA
  obtain ⟨⟨hA1', hAc⟩, hAG⟩ := hA
  have hA1 : r + 1 ≤ A := by simp only [m0] at hA1'; omega
  -- every guard is accounted for
  have acc : ∀ z ∈ G, (0 < z ∧ z < r) ∨ (r < z ∧ z < c) ∨ (c + r < z ∧ z ≤ M + r) := by
    have hsub : Bd.image (· + 0) ∪ (Ioc c M).image (· + r) ⊆ G.filter (r < ·) := by
      intro z hz
      simp only [Bd, mem_union, mem_image, mem_filter, mem_Ico, mem_Ioc] at hz
      simp only [mem_filter]
      rcases hz with ⟨x, ⟨⟨hx, -⟩, hxG⟩, rfl⟩ | ⟨y, ⟨hy1, hy2⟩, rfl⟩
      · exact ⟨hxG, by simp only [m0] at hx; omega⟩
      · exact ⟨hcmax y hy1 hy2, by omega⟩
    have d : Disjoint (Bd.image (· + 0)) ((Ioc c M).image (· + r)) :=
      disjoint_left.2 fun z h1 h2 => by
        simp only [Bd, mem_image, mem_filter, mem_Ico, mem_Ioc] at h1 h2
        obtain ⟨x, ⟨⟨-, hx⟩, -⟩, rfl⟩ := h1; obtain ⟨y, ⟨hy, -⟩, e⟩ := h2; omega
    have heq := eq_of_subset_of_card_le hsub (by
      rw [card_union_of_disjoint d, card_image_of_injective _ (add_left_injective 0),
        card_image_of_injective _ (add_left_injective r), Nat.card_Ioc]
      omega)
    intro z hz
    rcases lt_trichotomy z r with h | rfl | h
    · left; refine ⟨Nat.pos_of_ne_zero fun e => hlG (e ▸ hz), h⟩
    · exact absurd hz hrG
    · have : z ∈ G.filter (r < ·) := mem_filter.2 ⟨hz, h⟩
      rw [← heq] at this
      simp only [Bd, mem_union, mem_image, mem_filter, mem_Ico, mem_Ioc] at this
      rcases this with ⟨x, ⟨⟨-, hx⟩, -⟩, rfl⟩ | ⟨y, ⟨hy1, hy2⟩, rfl⟩
      · right; left; omega
      · right; right; omega
  have nG : ∀ v, ¬ ((0 < v ∧ v < r) ∨ (r < v ∧ v < c) ∨ (c + r < v ∧ v ≤ M + r)) → v ∉ G :=
    fun v hv h => hv (acc v h)
  rcases lt_or_eq_of_le hcM with hcM' | hcM'
  · exact ⟨_, _, _, mk6 (p := r) (pc := 0) (x1 := A - r) (x2 := c - r) (g := c + 1)
      (y := M + r - c) (by omega) (by omega) (by simp; omega)
      ⟨hrG, hlG, by rw [Nat.sub_add_cancel (by omega)]; exact hAG,
        by rw [Nat.sub_add_cancel (by omega)]; exact nG _ (by omega), nG _ (by omega), nG _ (by omega)⟩⟩
  · have hA0 : A + 0 ∉ G := by simpa using hAG
    by_cases hAM : A = M - 1
    · exact ⟨_, _, _, mk6 (p := 0) (pc := A) (x1 := r) (x2 := M) (g := M - 1) (y := M - 2)
        (by omega) (by omega) (by simp; omega)
        ⟨hlG, by simpa using hAG, nG _ (by omega), nG _ (by omega), nG _ (by omega),
          nG _ (by omega)⟩⟩
    · exact ⟨_, _, _, mk6 (p := 0) (pc := A) (x1 := r) (x2 := M) (g := M - 1) (y := M - 1)
        (by omega) (by omega) (by simp; omega)
        ⟨hlG, by simpa using hAG, nG _ (by omega), nG _ (by omega), nG _ (by omega),
          nG _ (by omega)⟩⟩

end Dbl

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

namespace Dbl

noncomputable def eP (u v : V) : ℕ := if v ∈ hch T u then 0 else 1
noncomputable def eG (u w : V) : ℕ :=
  if w ∈ bareG T u then enumOf (bareG T u) (fun _ => (0 : ℕ)) w else 2

theorem enum (u : V) (hh : #(hch T u) = 1) (hs : s2 T u = 1) (hP : #(cents T u) = 1)
    (hl : #(mixd T u) = 0) (hT : #(bareG T u) = 2) (hD : #(fLv T u) = 1) :
    Enum T u (tLv T u) 2 3 1 pp lc (oD T u) (eP T u) (eG T u) (fun _ => 0) := by
  have hmix : mixd T u = ∅ := card_eq_zero.1 hl
  have bpar : ∀ w ∈ bareG T u, T.par w ∈ hch T u := fun w hw => by
    rcases bare_par T hw with h | h
    · exact h
    · rw [hmix] at h; simp at h
  have one : ∀ S : Finset V, #S = 1 → ∀ v ∈ S, ∀ w ∈ S, v = w := fun S h v hv w hw =>
    card_le_one.1 (by omega) v hv w hw
  have hs' : #(sch T u) = 1 := hs
  have ePh : ∀ v ∈ hch T u, eP T u v = 0 := fun v h => by simp only [eP, if_pos h]
  have ePs : ∀ v ∈ sch T u, eP T u v = 1 := fun v h => by
    simp only [eP, if_neg (fun h' => disjoint_left.1 (hch_sch_disj T u) h' h)]
  have eB := enumOf_enum (bareG T u) (fun _ => (0 : ℕ))
  have eGb : ∀ w ∈ bareG T u, eG T u w = enumOf (bareG T u) (fun _ => (0 : ℕ)) w :=
    fun w hw => by simp only [eG, if_pos hw]
  have eGc : ∀ w ∈ cents T u, eG T u w = 2 := fun w hw => by
    simp only [eG, if_neg (cent_not_bare T hw)]
  exact {
    hD := fun v hv => (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
    hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
    hP := fun v hv => by unfold eP; split_ifs <;> omega
    hPi := fun v hv w hw h => by
      rcases mem_union.1 ((pars_eq T u) ▸ hv) with a | a <;>
        rcases mem_union.1 ((pars_eq T u) ▸ hw) with b | b
      · exact one _ hh v a w b
      · rw [ePh v a, ePs w b] at h; omega
      · rw [ePs v a, ePh w b] at h; omega
      · exact one _ hs' v a w b
    hG := fun w hw => by
      by_cases hb : w ∈ bareG T u
      · have := eB.lt w hb
        rw [eGb w hb, ePh _ (bpar w hb)]
        exact ⟨by omega, by unfold pp; rw [if_pos (by omega)]⟩
      · have hc := bare_or_cent T hw hb
        rw [eGc w hc, ePs _ (par_cent T hc)]
        exact ⟨by omega, rfl⟩
    hGi := fun v hv w hw h => by
      by_cases hbv : v ∈ bareG T u <;> by_cases hbw : w ∈ bareG T u
      · rw [eGb v hbv, eGb w hbw] at h; exact eB.inj v hbv w hbw h
      · have := eB.lt v hbv; rw [eGb v hbv, eGc w (bare_or_cent T hw hbw)] at h; omega
      · have := eB.lt w hbw; rw [eGc v (bare_or_cent T hv hbv), eGb w hbw] at h; omega
      · exact one _ hP v (bare_or_cent T hv hbv) w (bare_or_cent T hw hbw)
    hL := fun x hx => ⟨by omega, by rw [eGc _ (fLv_cent T hx)]; rfl⟩
    hLi := fun v hv w hw _ => one _ hD v hv w hw }

end Dbl

/-- **[F] Lemma `double`** with the `t` direct leaves: the virtual member at `(A, B) = (4, 3 + t)`,
score `formula + 6`. -/
theorem double_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (1, 1, 1, 0, 0, 1)) :
    Sav T col u .virt 4 (3 + (tupOf T u).t) ∧
      sc T u (4 + 1) (3 + (tupOf T u).t + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 6 := by
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hτ
  have eT := card_bareG T u
  have eD := card_fLv T u
  unfold Tup.T at eT; unfold Tup.D at eD
  have he := Dbl.enum T u (by exact h1) (by exact h2) (by exact h3) (by exact h5) (by omega)
    (by omega)
  refine ⟨?_, ?_⟩
  · show Chain T col false u ∅ (4 + 1 - 1) (3 + (tupOf T u).t + 1 - 1) false
    refine ⟨fun q Z hZ => ?_, fun h => absurd h (by simp)⟩
    have hZ1 : 1 ≤ #Z := hZ.1
    obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
    have hc := card_downG Z a
    have key : ∃ X0 Y0 yp xp lp, Lay2 q (downG Z a) X0 Y0 0 2 3 1 Dbl.pp Dbl.lc (fun _ => 0)
        yp xp lp ∧ X0 ≤ 4 + #Z ∧ Y0 + a ≤ 3 + tLv T u + #Z := by
      by_cases hE : downG Z a = ∅
      · obtain ⟨yp, xp, lp, hl⟩ := Dbl.core_empty q
        rw [← hE] at hl
        exact ⟨5, 3, yp, xp, lp, hl, by omega, by omega⟩
      · obtain ⟨yp, xp, lp, hl⟩ := Dbl.core_ne q _ (nonempty_iff_ne_empty.2 hE)
        exact ⟨_, _, yp, xp, lp, hl, by omega, by omega⟩
    obtain ⟨X0, Y0, yp, xp, lp, hl, hX, hY⟩ := key
    have hs := hl.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hl.yp_G i hi))
      (fun r hr => not_mem_of_downG (hl.row_G r hr)) (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
    have hm := hs.mono (X' := 4 + 1 - 1 + #Z)
      (Y' := allow (enH false) Z (3 + (tupOf T u).t + 1 - 1 + #Z)) (by omega)
      (le_trans (by show Y0 + a ≤ 3 + tLv T u + 1 - 1 + #Z; omega) (le_allow _ _ _))
    obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm (oD T u) (Dbl.eP T u) (Dbl.eG T u)
      (fun _ => 0) he.hD he.hDi he.hP he.hPi he.hG he.hGi he.hL he.hLi
    rw [piece_empty]
    exact ⟨pos, hfit⟩
  · have hn := tup_n0' T u
    have zs : ((s2 T u : ℕ) : ℤ) = (tupOf T u).s := rfl
    unfold sc Scr.formula
    simp only
    rw [hn, zs]
    unfold Tup.n0 Tup.M Tup.E Tup.eta Tup.T
    simp only [h1, h2, h3, h4, h5, h6]
    norm_num
    ring

/-- The terminal unit profile `(5, 3 + t)` of the double tuple (every guard set), score `2t`
(the `ttab` row `(1,1,1,0,0,1,1)`, widths `(5, 4)`). -/
theorem double_term (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (1, 1, 1, 0, 0, 1)) :
    UProf T.par col (shortT T u) u 5 (3 + (tupOf T u).t) ∧
      sc T u (5 + 1) (3 + (tupOf T u).t + 1) (tupOf T u).eta = 2 * ((tupOf T u).t : ℤ) := by
  simp only [Prod.mk.injEq] at hτ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hτ
  have eT := card_bareG T u
  have eD := card_fLv T u
  unfold Tup.T at eT; unfold Tup.D at eD
  have he := Dbl.enum T u (by exact h1) (by exact h2) (by exact h3) (by exact h5) (by omega)
    (by omega)
  refine ⟨fun q Z _ => ?_, ?_⟩
  · obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
    have hc := card_downG Z a
    have key : ∃ X0 Y0 yp xp lp, Lay2 q (downG Z a) X0 Y0 0 2 3 1 Dbl.pp Dbl.lc (fun _ => 0)
        yp xp lp ∧ X0 ≤ 5 + #Z ∧ Y0 + a ≤ 3 + tLv T u + #Z := by
      by_cases hE : downG Z a = ∅
      · obtain ⟨yp, xp, lp, hl⟩ := Dbl.core_empty q
        rw [← hE] at hl
        exact ⟨5, 3, yp, xp, lp, hl, by omega, by omega⟩
      · obtain ⟨yp, xp, lp, hl⟩ := Dbl.core_ne q _ (nonempty_iff_ne_empty.2 hE)
        exact ⟨_, _, yp, xp, lp, hl, by omega, by omega⟩
    obtain ⟨X0, Y0, yp, xp, lp, hl, hX, hY⟩ := key
    have hs := hl.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hl.yp_G i hi))
      (fun r hr => not_mem_of_downG (hl.row_G r hr)) (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
    have hm := hs.mono (X' := 5 + #Z) (Y' := 3 + (tupOf T u).t + #Z) hX
      (by show Y0 + a ≤ 3 + tLv T u + #Z; omega)
    obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm (oD T u) (Dbl.eP T u) (Dbl.eG T u)
      (fun _ => 0) he.hD he.hDi he.hP he.hPi he.hG he.hGi he.hL he.hLi
    exact ⟨pos, hfit⟩
  · have hn := tup_n0' T u
    have zs : ((s2 T u : ℕ) : ℤ) = (tupOf T u).s := rfl
    unfold sc
    rw [hn, zs]
    unfold Tup.n0 Tup.M Tup.E Tup.eta Tup.T
    simp only [h1, h2, h3, h4, h5, h6]
    norm_num
    ring

/-- `real_double` with `Real` unfolded (SFScreen): widths `(4, 3 + t)`. -/
theorem real_double_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hu : T.HtGe 3 u)
    (hτ : ((tupOf T u).h, (tupOf T u).s, (tupOf T u).P, (tupOf T u).e, (tupOf T u).l,
      (tupOf T u).ρ) = (1, 1, 1, 0, 0, 1)) :
    ∃ A B, Sav T col u .virt A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta =
      Scr.formula (tupOf T u) + 6 ∧ (Kind.virt = .virt → 1 ≤ A) := by
  obtain ⟨h1, h2⟩ := double_sav T col hcol u hτ
  exact ⟨4, _, h1, h2, fun _ => by omega⟩

end Tree

end SevenFifths
