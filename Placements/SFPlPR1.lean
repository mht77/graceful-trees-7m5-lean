import SFPlPFP

/-!
# `P_pathF`, row `(1, 0, 0, 0, 0, 0, 0)` (`source/fifth/proof.tex` Lemma `simple`, "Two initial arms",
l.1114–1142)

A root `u` with one child `y` of height two (one leaf `g`) and the member `x` carrying the path
`x, b₁, c, d`. `core100`: positions by increasing sums (`y`, `x` the first two free values, then `g`,
`b₁`, `c`, `d` by first unguarded sums); the lengths fit unless `q = 0` and every guard was passed in
the scans, and then `d` is moved below `g` (sum `x + 2` or `x + g`, in a window free of guards).
Model: `work/place/pr100.py`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace PR

/-- Guards in `[l, r)`. -/
def cnt (Z : Finset ℕ) (l r : ℕ) : ℕ := #(Z.filter fun s => l ≤ s ∧ s < r)

theorem cnt_nf (Z : Finset ℕ) (t : ℕ) : cnt Z t (nf Z t) = nf Z t - t := by
  have : Z.filter (fun s => t ≤ s ∧ s < nf Z t) = Ico t (nf Z t) := by
    ext s; simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro h; exact ⟨nf_min Z h.1 h.2, h⟩
  rw [cnt, this, Nat.card_Ico]

theorem cnt_two (Z : Finset ℕ) {r1 l2 r2 : ℕ} (h1 : r1 ≤ l2) (h2 : r1 ≤ r2) :
    cnt Z 0 r1 + cnt Z l2 r2 ≤ cnt Z 0 r2 := by
  unfold cnt
  rw [← card_union_of_disjoint (disjoint_left.2 fun s hs hs' => by
    simp only [mem_filter] at hs hs'; omega)]
  refine card_le_card fun s hs => ?_
  simp only [mem_union, mem_filter] at hs ⊢
  rcases hs with ⟨hz, h⟩ | ⟨hz, h⟩
  · exact ⟨hz, by omega, by omega⟩
  · exact ⟨hz, by omega, by omega⟩

theorem cnt_le (Z : Finset ℕ) (l r : ℕ) : cnt Z l r ≤ #Z := card_filter_le _ _

theorem cnt_pos {Z : Finset ℕ} {l r s : ℕ} (hs : s ∈ Z) (h1 : l ≤ s) (h2 : s < r) : 1 ≤ cnt Z l r :=
  card_pos.2 ⟨s, mem_filter.2 ⟨hs, h1, h2⟩⟩

/-- The conditions on `y, g` (short tree) and `a, c, b, d` (path `x, b₁, c, d`) at `(q, Z)`, `k = #Z`,
lengths `(4 + k, 3 + k)`. -/
structure Ok (q k : ℕ) (Z : Finset ℕ) (y g a c b d : ℕ) : Prop where
  hy : y < 3 + k
  ha : a < 3 + k
  hb : b < 3 + k
  ya : y ≠ a
  yb : y ≠ b
  ab : a ≠ b
  hg : q + 1 ≤ g ∧ g < q + (4 + k)
  hc : q + 1 ≤ c ∧ c < q + (4 + k)
  hd : q + 1 ≤ d ∧ d < q + (4 + k)
  gc : g ≠ c
  gd : g ≠ d
  cd : c ≠ d
  z1 : y ∉ Z
  z2 : g + y ∉ Z
  z3 : a ∉ Z
  z4 : a + c ∉ Z
  z5 : c + b ∉ Z
  z6 : b + d ∉ Z
  s12 : y ≠ g + y
  s13 : y ≠ a
  s14 : y ≠ a + c
  s15 : y ≠ c + b
  s16 : y ≠ b + d
  s23 : g + y ≠ a
  s24 : g + y ≠ a + c
  s25 : g + y ≠ c + b
  s26 : g + y ≠ b + d
  s34 : a ≠ a + c
  s35 : a ≠ c + b
  s36 : a ≠ b + d
  s45 : a + c ≠ c + b
  s46 : a + c ≠ b + d
  s56 : c + b ≠ b + d

theorem core100 (q : ℕ) (Z : Finset ℕ) : ∃ y g a c b d, Ok q #Z Z y g a c b d := by
  set k := #Z with hk
  set y := nf Z 0 with hy
  set a := nf Z (y + 1) with ha
  set G0 := max (q + 1) (a - y + 1) with hG0
  set gs := nf Z (y + G0) with hgs
  set g := gs - y with hg
  set cs := nf Z (a + g + 1) with hcs
  set c := cs - a with hc
  set bs := nf Z (c + a + 1) with hbs
  set b := bs - c with hb
  set ds := nf Z (b + c + 1) with hds
  set d0 := ds - b with hd0
  have e2 : y + 1 ≤ a := le_nf Z (y + 1)
  have e3 : y + G0 ≤ gs := le_nf Z (y + G0)
  have e4 : a + g + 1 ≤ cs := le_nf Z (a + g + 1)
  have e5 : c + a + 1 ≤ bs := le_nf Z (c + a + 1)
  have e6 : b + c + 1 ≤ ds := le_nf Z (b + c + 1)
  have n1 : y ∉ Z := nf_notMem Z 0
  have n2 : a ∉ Z := nf_notMem Z (y + 1)
  have n3 : gs ∉ Z := nf_notMem Z (y + G0)
  have n4 : cs ∉ Z := nf_notMem Z (a + g + 1)
  have n5 : bs ∉ Z := nf_notMem Z (c + a + 1)
  have n6 : ds ∉ Z := nf_notMem Z (b + c + 1)
  have w1 : cnt Z 0 y = y - 0 := cnt_nf Z 0
  have w2 : cnt Z (y + 1) a = a - (y + 1) := cnt_nf Z (y + 1)
  have w3 : cnt Z (y + G0) gs = gs - (y + G0) := cnt_nf Z (y + G0)
  have w4 : cnt Z (a + g + 1) cs = cs - (a + g + 1) := cnt_nf Z (a + g + 1)
  have w5 : cnt Z (c + a + 1) bs = bs - (c + a + 1) := cnt_nf Z (c + a + 1)
  have w6 : cnt Z (b + c + 1) ds = ds - (b + c + 1) := cnt_nf Z (b + c + 1)
  have hG1 : q + 1 ≤ G0 := le_max_left _ _
  have hG2 : a - y + 1 ≤ G0 := le_max_right _ _
  have hG3 : G0 = q + 1 ∨ G0 = a - y + 1 := by omega
  have t1 := cnt_two Z (r1 := y) (l2 := y + 1) (r2 := a) (by omega) (by omega)
  have t2 := cnt_two Z (r1 := a) (l2 := y + G0) (r2 := gs) (by omega) (by omega)
  have t3 := cnt_two Z (r1 := gs) (l2 := gs + 1) (r2 := a + g + 1) (by omega) (by omega)
  have t4 := cnt_two Z (r1 := a + g + 1) (l2 := a + g + 1) (r2 := cs) le_rfl (by omega)
  have t5 := cnt_two Z (r1 := cs) (l2 := c + a + 1) (r2 := bs) (by omega) (by omega)
  have t6 := cnt_two Z (r1 := bs) (l2 := b + c + 1) (r2 := ds) (by omega) (by omega)
  have t7 := cnt_le Z 0 ds
  rw [w1, w2, w3, w4, w5, w6] at *
  set gap := cnt Z (gs + 1) (a + g + 1) with hgap
  by_cases hd : d0 < q + (4 + k)
  · refine ⟨y, g, a, c, b, d0, ?_⟩
    have z2 : g + y ∉ Z := by rw [show g + y = gs by omega]; exact n3
    have z4 : a + c ∉ Z := by rw [show a + c = cs by omega]; exact n4
    have z5 : c + b ∉ Z := by rw [show c + b = bs by omega]; exact n5
    have z6 : b + d0 ∉ Z := by rw [show b + d0 = ds by omega]; exact n6
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, hd⟩, by omega, by omega, by omega, n1, z2, n2, z4, z5, z6,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  · have hq : q = 0 := by omega
    have hy0 : y = 0 := by omega
    have hb1 : b = a + 1 := by omega
    have hgap0 : gap = 0 := by omega
    have hga : a + 1 ≤ g := by omega
    refine ⟨y, g, a, c, b, if g = a + 1 then 1 else g - 1, ?_⟩
    have z2 : g + y ∉ Z := by rw [show g + y = gs by omega]; exact n3
    have z4 : a + c ∉ Z := by rw [show a + c = cs by omega]; exact n4
    have z5 : c + b ∉ Z := by rw [show c + b = bs by omega]; exact n5
    have z6 : b + (if g = a + 1 then 1 else g - 1) ∉ Z := by
      intro hz
      have := cnt_pos (l := gs + 1) (r := a + g + 1) hz (by split_ifs <;> omega)
        (by split_ifs <;> omega)
      omega
    split_ifs at z6 ⊢ with hga1
    · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega, by omega, n1, z2, n2, z4, z5,
        z6, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega, by omega, n1, z2, n2, z4, z5,
        z6, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The short tree of the row: one parent at `y` with its leaf at `g`, pinned by `X = 2`. -/
theorem lay100 {y g Y : ℕ} {G : Finset ℕ} (hg : 1 ≤ g) (hy : y < Y) (hyG : y ∉ G)
    (hgG : g + y ∉ G) :
    Lay (g - 1) G 2 Y 0 1 1 0 id (fun _ => 0) (fun _ => 0) (fun _ => y) (fun _ => g) (fun _ => 0) where
  pp_lt := fun r hr => hr
  lc_lt := fun l hl => absurd hl (Nat.not_lt_zero _)
  dl_lt := fun j hj => absurd hj (Nat.not_lt_zero _)
  dl_inj := fun j hj => absurd hj (Nat.not_lt_zero _)
  dl_G := fun j hj => absurd hj (Nat.not_lt_zero _)
  dl_yp := fun j hj => absurd hj (Nat.not_lt_zero _)
  dl_lp := fun j hj => absurd hj (Nat.not_lt_zero _)
  yp_lt := fun _ _ => hy
  yp_inj := fun i hi i' hi' _ => by omega
  yp_G := fun _ _ => hyG
  yp_lp := fun _ _ l hl => absurd hl (Nat.not_lt_zero _)
  yp_row := fun _ _ r hr => by show y < g + y; omega
  xp_rng := fun _ _ => ⟨by omega, by omega⟩
  xp_inj := fun r hr r' hr' _ => by omega
  row_inj := fun r hr r' hr' _ => by omega
  row_G := fun _ _ => hgG
  row_lf := fun _ _ l hl => absurd hl (Nat.not_lt_zero _)
  lp_lt := fun l hl => absurd hl (Nat.not_lt_zero _)
  lp_inj := fun l hl => absurd hl (Nat.not_lt_zero _)
  lf_inj := fun l hl => absurd hl (Nat.not_lt_zero _)
  lf_G := fun l hl => absurd hl (Nat.not_lt_zero _)

end PR

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- `path_fit` (SFJoin) with the positions of the `u`-coloured path vertices as well. -/
theorem path_fit3 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u x : V} (hx : x ∈ memb T u)
    (hs : isP T x) {q X Y : ℕ} {Z : Finset ℕ} {a c b d : ℕ} (hab : a ≠ b) (hcd : c ≠ d)
    (ha : a < Y) (hb : b < Y) (hc : q + 1 ≤ c ∧ c < q + X) (hd : q + 1 ≤ d ∧ d < q + X)
    (s12 : a ≠ a + c) (s13 : a ≠ c + b) (s14 : a ≠ b + d) (s23 : a + c ≠ c + b)
    (s24 : a + c ≠ b + d) (s34 : c + b ≠ b + d)
    (z1 : a ∉ Z) (z2 : a + c ∉ Z) (z3 : c + b ∉ Z) (z4 : b + d ∉ Z) :
    ∃ pos, FitQ T.par col (insert u (T.desc x)) u q Z X Y pos ∧
      (∀ v ∈ insert u (T.desc x), col v ≠ col u → pos v = a ∨ pos v = b) ∧
      (∀ v ∈ insert u (T.desc x), v ≠ u → pos v + pos (T.par v) = a ∨
        pos v + pos (T.par v) = a + c ∨ pos v + pos (T.par v) = c + b ∨
        pos v + pos (T.par v) = b + d) ∧
      (∀ v ∈ insert u (T.desc x), col v = col u → v ≠ u → pos v = c ∨ pos v = d) := by
  obtain ⟨hpx, hxr⟩ := memb_par T hx
  have hP1 := RTree.desc_piece (T := T) col hcol x
  have hux : u ∉ T.desc x := RTree.not_mem_desc_ch ((mem_memb T).1 hx).1
  have hcx : col x ≠ col u := by have := hcol x hxr; rw [hpx] at this; exact Ne.symm this
  obtain ⟨f, hf0, hfi, hfd, hfp⟩ := hs
  simp only [Shp.word, List.length_cons, List.length_nil] at hfd hfi hfp
  have hmem : ∀ v ∈ T.desc x, ∃ j < 4, f j = v := fun v hv => by
    rw [hfd] at hv; obtain ⟨j, hj, rfl⟩ := mem_image.1 hv; exact ⟨j, mem_range.1 hj, rfl⟩
  have hfm : ∀ j < 4, f j ∈ T.desc x := fun j hj => by
    rw [hfd]; exact mem_image_of_mem f (mem_range.2 hj)
  have hinj : ∀ j < 4, ∀ j' < 4, f j = f j' → j = j' := fun j hj j' hj' e =>
    hfi (by simp; omega) (by simp; omega) e
  have par1 : T.par (f 1) = f 0 := hfp 0 (by omega)
  have par2 : T.par (f 2) = f 1 := hfp 1 (by omega)
  have par3 : T.par (f 3) = f 2 := hfp 2 (by omega)
  have pc : ∀ j, 1 ≤ j → j < 4 → col (T.par (f j)) ≠ col (f j) := fun j h1 h2 =>
    hP1.par_col _ (hfm j h2) (fun e => by rw [← hf0] at e; have := hinj j h2 0 (by omega) e; omega)
  have c0 : col (f 0) = col x := by rw [hf0]
  have c1 : col (f 1) = col u := by
    have := pc 1 le_rfl (by omega); rw [par1, c0] at this; exact bool3 (Ne.symm this) (Ne.symm hcx)
  have c2 : col (f 2) = col x := by
    have := pc 2 (by omega) (by omega); rw [par2, c1] at this; exact bool3 (Ne.symm this) hcx
  have c3 : col (f 3) = col u := by
    have := pc 3 (by omega) (by omega); rw [par3, c2] at this
    exact bool3 (Ne.symm this) (Ne.symm hcx)
  let sd : ℕ → Bool := fun j => [true, false, true, false].getD j false
  let g : ℕ → ℕ := fun j => [a, c, b, d].getD j 0
  let sg : ℕ → ℕ := fun j => [a, a + c, c + b, b + d].getD j 0
  have hcolj : ∀ j < 4, col (f j) = if sd j then col x else col u := by
    intro j hj
    interval_cases j <;> simp [sd, c0, c1, c2, c3]
  let pos : V → ℕ := fun v => if v = u then 0 else
    if h : ∃ j < 4, f j = v then g (Nat.find h) else 0
  have hposf : ∀ j < 4, pos (f j) = g j := by
    intro j hj
    have hne : f j ≠ u := fun e => hux (e ▸ hfm j hj)
    have h : ∃ j' < 4, f j' = f j := ⟨j, hj, rfl⟩
    simp only [pos, if_neg hne, dif_pos h]
    congr 1
    have hs := Nat.find_spec h
    exact hinj _ hs.1 _ hj hs.2
  have hu0 : pos u = 0 := by simp [pos]
  have hsumj : ∀ j < 4, pos (f j) + pos (T.par (f j)) = sg j := by
    intro j hj
    interval_cases j
    · rw [hf0, hpx, hu0, ← hf0, hposf 0 (by omega)]; simp [g, sg]
    · rw [par1, hposf 1 (by omega), hposf 0 (by omega)]; simp [g, sg]; omega
    · rw [par2, hposf 2 (by omega), hposf 1 (by omega)]; simp [g, sg]; omega
    · rw [par3, hposf 3 (by omega), hposf 2 (by omega)]; simp [g, sg]; omega
  have kinj : ∀ j < 4, ∀ j' < 4, sd j = sd j' → g j = g j' → j = j' := by
    intro j hj j' hj'
    interval_cases j <;> interval_cases j' <;> simp [sd, g] <;> omega
  have ksum : ∀ j < 4, ∀ j' < 4, sg j = sg j' → j = j' := by
    intro j hj j' hj'
    interval_cases j <;> interval_cases j' <;> simp [sg] <;> omega
  have kZ : ∀ j < 4, sg j ∉ Z := by
    intro j hj
    interval_cases j <;> simpa [sg]
  have krng : ∀ j < 4, (sd j = false → q + 1 ≤ g j ∧ g j < q + X) ∧ (sd j = true → g j < Y) := by
    intro j hj
    interval_cases j <;> simp [sd, g] <;> omega
  have hcases : ∀ v ∈ insert u (T.desc x), v = u ∨ ∃ j < 4, f j = v := fun v hv => by
    rcases mem_insert.1 hv with rfl | hv
    · exact Or.inl rfl
    · exact Or.inr (hmem v hv)
  have hfu : ∀ j < 4, f j ≠ u := fun j hj e => hux (e ▸ hfm j hj)
  have hside : ∀ j < 4, col (f j) = col u ↔ sd j = false := by
    intro j hj
    rw [hcolj j hj]
    cases sd j <;> simp [hcx]
  refine ⟨pos, ⟨hu0, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v hv w hw hvw hp
    rcases hcases v hv with rfl | ⟨j, hj, rfl⟩ <;> rcases hcases w hw with rfl | ⟨j', hj', rfl⟩
    · rfl
    · exfalso
      have := (hside j' hj').1 hvw.symm
      rw [hu0, hposf j' hj'] at hp
      have := ((krng j' hj').1 this).1; omega
    · exfalso
      have := (hside j hj).1 hvw
      rw [hu0, hposf j hj] at hp
      have := ((krng j hj).1 this).1; omega
    · rw [hposf j hj, hposf j' hj'] at hp
      rw [hcolj j hj, hcolj j' hj'] at hvw
      refine congrArg f (kinj j hj j' hj' ?_ hp)
      cases h1 : sd j <;> cases h2 : sd j' <;>
        simp only [h1, h2, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true] at hvw ⊢
      all_goals first | exact hcx hvw | exact hcx hvw.symm
  · intro v hv hvc hvu
    rcases hcases v hv with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hvu
    · rw [hposf j hj]; exact (krng j hj).1 ((hside j hj).1 hvc)
  · intro v hv hvc
    rcases hcases v hv with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hvc
    · rw [hposf j hj]
      have : sd j = true := by
        by_contra h; exact hvc ((hside j hj).2 (by simpa using h))
      exact (krng j hj).2 this
  · intro v hv w hw hvu hwu hp
    rcases hcases v hv with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hvu
    rcases hcases w hw with rfl | ⟨j', hj', rfl⟩
    · exact absurd rfl hwu
    rw [hsumj j hj, hsumj j' hj'] at hp
    exact congrArg f (ksum j hj j' hj' hp)
  · intro v hv hvu
    rcases hcases v hv with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hvu
    rw [hsumj j hj]; exact kZ j hj
  · intro v hv hvc
    rcases hcases v hv with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hvc
    rw [hposf j hj]
    have : sd j = true := by
      by_contra h; exact hvc ((hside j hj).2 (by simpa using h))
    interval_cases j
    · exact Or.inl rfl
    · exact absurd this (by decide)
    · exact Or.inr rfl
    · exact absurd this (by decide)
  · intro v hv hvu
    rcases hcases v hv with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hvu
    rw [hsumj j hj]
    interval_cases j <;> simp [sg]
  · intro v hv hvc hvu
    rcases hcases v hv with rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hvu
    rw [hposf j hj]
    have : sd j = false := (hside j hj).1 hvc
    interval_cases j
    · exact absurd this (by decide)
    · exact Or.inl rfl
    · exact absurd this (by decide)
    · exact Or.inr rfl

/-- **Row `(1, 0, 0, 0, 0, 0, 0)`** of `P_pathF`: unit profile `(4, 3)`. -/
theorem pathF_100 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (htup : tupOf T u = ⟨1, 0, 0, 0, 0, 0, 0⟩) {x : V} (hx : x ∈ memb T u) (hP : isP T x) :
    UProf T.par col (piece T u {x}) u 4 3 := by
  intro q Z _
  show ∃ pos, FitQ T.par col (piece T u {x}) u q Z (4 + #Z) (3 + #Z) pos
  obtain ⟨y, g, a, c, b, d, h⟩ := PR.core100 q Z
  have hl := PR.lay100 (G := PF.gP Z a c b d) (Y := 3 + #Z) (y := y) (g := g)
    (by have := h.hg.1; omega) h.hy
    (PF.not_mem_gP h.s13 h.s14 h.s15 h.s16 h.z1)
    (PF.not_mem_gP h.s23 h.s24 h.s25 h.s26 h.z2)
  have he := enumF T u htup
  obtain ⟨p0, h0, hsec0, -⟩ := bridge T col hcol u hl _ _ _ _ he.hD he.hDi he.hP he.hPi he.hG
    he.hGi he.hL he.hLi
  have hpin : ∀ v ∈ shortT T u, col v = col u → v ≠ u → p0 v = g := fun v hv hc hvu => by
    have := h0.mid v hv hc hvu; have := h.hg.1; omega
  have h0' := (h0.lower (q' := q) (by have := h.hg.1; omega)).mono
    (X' := 4 + #Z) (Y' := 3 + #Z) (by have := h.hg.2; omega) le_rfl
  obtain ⟨p1, h1, hcl2, hcls, hcl0⟩ := path_fit3 T col hcol hx hP (q := q) (X := 4 + #Z)
    (Y := 3 + #Z) (Z := Z) (a := a) (c := c) (b := b) (d := d) h.ab h.cd h.ha h.hb h.hc h.hd
    h.s34 h.s35 h.s36 h.s45 h.s46 h.s56 h.z3 h.z4 h.z5 h.z6
  have hp0 : IsPiece T.par col (shortT T u) u := by
    have := piece_isPiece T col hcol u (empty_subset (memb T u)); rwa [piece_empty] at this
  have hpar : ∀ w ∈ T.desc x, T.par w ∈ insert u (T.desc x) := fun w hw => by
    by_cases hwx : w = x
    · rw [hwx, (memb_par T hx).1]; exact mem_insert_self _ _
    · exact mem_insert_of_mem ((RTree.desc_piece (T := T) col hcol x).par_mem w hw hwx)
  have hpc : piece T u {x} = shortT T u ∪ T.desc x := by
    rw [show ({x} : Finset V) = insert x ∅ from rfl, piece_insert, piece_empty]
  rw [hpc]
  refine fit_union h0' hp0 h1 (disj_short T hx) hpar le_rfl le_rfl le_rfl le_rfl le_rfl
    (fun z hz => by simp only [PF.gP, mem_insert]; exact Or.inr (Or.inr (Or.inr (Or.inr hz))))
    (fun z hz => hz) (fun v hv w hw hc => ?_) (fun v hv hvu w hw => ?_)
  · have hwu : w ≠ u := fun e => (RTree.not_mem_desc_ch ((mem_memb T).1 hx).1) (e ▸ hw)
    by_cases hcu : col w = col u
    · have hm := h1.mid w (mem_insert_of_mem hw) hcu hwu
      by_cases hvu : v = u
      · rw [hvu, h0.root]; omega
      · rw [hpin v hv (hc.trans hcu) hvu]
        rcases hcl0 w (mem_insert_of_mem hw) hcu hwu with e | e <;> rw [e]
        · exact h.gc
        · exact h.gd
    · have hne : ∀ y', y ≠ y' → LayNe 0 1 0 (fun _ => 0) (fun _ => y) (fun _ => 0) y' :=
        fun y' hy' => ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => hy',
          fun l hl => absurd hl (Nat.not_lt_zero _)⟩
      rcases hcl2 w (mem_insert_of_mem hw) hcu with e | e <;> rw [e]
      · exact hsec0 _ (hne a h.ya) v hv (fun e => hcu (hc.symm.trans e))
      · exact hsec0 _ (hne b h.yb) v hv (fun e => hcu (hc.symm.trans e))
  · have hwu : w ≠ u := fun e => (RTree.not_mem_desc_ch ((mem_memb T).1 hx).1) (e ▸ hw)
    intro e
    apply h0'.avoid v hv hvu
    rw [e]
    rcases hcls w (mem_insert_of_mem hw) hwu with e' | e' | e' | e' <;> rw [e'] <;>
      simp only [PF.gP, mem_insert, true_or, or_true]

end Tree

end SevenFifths
