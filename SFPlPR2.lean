import SFPlPR1

/-!
# `P_pathF`, row `(2, 0, 0, 0, 0, 1, 0)` (`source/fifth/proof.tex` Lemma `simple`, "One double parent",
`h = 2`, l.1144–1150)

A root `u` with children `p` (one leaf `e`) and `r` (leaves `f₁, f₂`) and the member `x` carrying the
path `x, b₁, c, d`. `core210`: `x, p, r` are the first three free values; `f₁, f₂, e, b₁` follow above all
earlier positions of their colour with sums above all earlier sums; `c > r`, `d > b₁`. The lengths fit
unless every guard was passed in the scans, and then `d = b₁ - 1` (sum `b₁ + r`, in a window free of
guards). Model: `work/place/pr210.py` (`rule210`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace PR

/-- Positions `x, p, r, c` (other colour), `f1, f2, e, b1, d` (colour of `u`) at `(q, Z)`, `k = #Z`,
lengths `(7 + k, 4 + k)`. -/
structure Ok2 (q k : ℕ) (Z : Finset ℕ) (x p r c f1 f2 e b1 d : ℕ) : Prop where
  xp : x < p
  pr : p < r
  rc : r < c
  hc : c < 4 + k
  f1lo : q + 1 ≤ f1
  f12 : f1 < f2
  f2e : f2 < e
  eb : e < b1
  ed : e < d
  bd : b1 ≠ d
  hb : b1 < q + (7 + k)
  hd : d < q + (7 + k)
  z1 : x ∉ Z
  z2 : p ∉ Z
  z3 : r ∉ Z
  z4 : f1 + r ∉ Z
  z5 : f2 + r ∉ Z
  z6 : e + p ∉ Z
  z7 : x + b1 ∉ Z
  z8 : b1 + c ∉ Z
  z9 : c + d ∉ Z
  s1 : r < f1 + r
  s2 : f2 + r < e + p
  s3 : e + p < x + b1
  s4 : x + b1 < c + d
  s5 : x + b1 < b1 + c
  s6 : c + d ≠ b1 + c

set_option maxHeartbeats 2000000 in
theorem core210 (q : ℕ) (Z : Finset ℕ) : ∃ x p r c f1 f2 e b1 d, Ok2 q #Z Z x p r c f1 f2 e b1 d := by
  set k := #Z with hk
  set x := nf Z 0 with hx
  set p := nf Z (x + 1) with hp
  set r := nf Z (p + 1) with hr
  set fs1 := nf Z (r + (q + 1)) with hfs1
  set f1 := fs1 - r with hf1
  set fs2 := nf Z (r + f1 + 1) with hfs2
  set f2 := fs2 - r with hf2
  set es := nf Z (r + f2 + 1) with hes
  set e := es - p with he
  set bs := nf Z (p + e + 1) with hbs
  set b1 := bs - x with hb1
  set cs := nf Z (b1 + r + 1) with hcs
  set c := cs - b1 with hc
  set ds := nf Z (c + b1 + 1) with hds
  set d0 := ds - c with hd0
  have e2 : x + 1 ≤ p := le_nf Z (x + 1)
  have e3 : p + 1 ≤ r := le_nf Z (p + 1)
  have e4 : r + (q + 1) ≤ fs1 := le_nf Z (r + (q + 1))
  have e5 : r + f1 + 1 ≤ fs2 := le_nf Z (r + f1 + 1)
  have e6 : r + f2 + 1 ≤ es := le_nf Z (r + f2 + 1)
  have e7 : p + e + 1 ≤ bs := le_nf Z (p + e + 1)
  have e8 : b1 + r + 1 ≤ cs := le_nf Z (b1 + r + 1)
  have e9 : c + b1 + 1 ≤ ds := le_nf Z (c + b1 + 1)
  have n1 : x ∉ Z := nf_notMem Z 0
  have n2 : p ∉ Z := nf_notMem Z (x + 1)
  have n3 : r ∉ Z := nf_notMem Z (p + 1)
  have n4 : fs1 ∉ Z := nf_notMem Z (r + (q + 1))
  have n5 : fs2 ∉ Z := nf_notMem Z (r + f1 + 1)
  have n6 : es ∉ Z := nf_notMem Z (r + f2 + 1)
  have n7 : bs ∉ Z := nf_notMem Z (p + e + 1)
  have n8 : cs ∉ Z := nf_notMem Z (b1 + r + 1)
  have n9 : ds ∉ Z := nf_notMem Z (c + b1 + 1)
  have w1 : cnt Z 0 x = x - 0 := cnt_nf Z 0
  have w2 : cnt Z (x + 1) p = p - (x + 1) := cnt_nf Z (x + 1)
  have w3 : cnt Z (p + 1) r = r - (p + 1) := cnt_nf Z (p + 1)
  have w4 : cnt Z (r + (q + 1)) fs1 = fs1 - (r + (q + 1)) := cnt_nf Z (r + (q + 1))
  have w5 : cnt Z (r + f1 + 1) fs2 = fs2 - (r + f1 + 1) := cnt_nf Z (r + f1 + 1)
  have w6 : cnt Z (r + f2 + 1) es = es - (r + f2 + 1) := cnt_nf Z (r + f2 + 1)
  have w7 : cnt Z (p + e + 1) bs = bs - (p + e + 1) := cnt_nf Z (p + e + 1)
  have w8 : cnt Z (b1 + r + 1) cs = cs - (b1 + r + 1) := cnt_nf Z (b1 + r + 1)
  have w9 : cnt Z (c + b1 + 1) ds = ds - (c + b1 + 1) := cnt_nf Z (c + b1 + 1)
  have t1 := cnt_two Z (r1 := x) (l2 := x + 1) (r2 := p) (by omega) (by omega)
  have t2 := cnt_two Z (r1 := p) (l2 := p + 1) (r2 := r) (by omega) (by omega)
  have t3 := cnt_two Z (r1 := r) (l2 := r + (q + 1)) (r2 := fs1) (by omega) (by omega)
  have t4 := cnt_two Z (r1 := fs1) (l2 := r + f1 + 1) (r2 := fs2) (by omega) (by omega)
  have t5 := cnt_two Z (r1 := fs2) (l2 := r + f2 + 1) (r2 := es) (by omega) (by omega)
  have t6 := cnt_two Z (r1 := es) (l2 := p + e + 1) (r2 := bs) (by omega) (by omega)
  have t7 := cnt_two Z (r1 := bs) (l2 := bs + 1) (r2 := b1 + r + 1) (by omega) (by omega)
  have t8 := cnt_two Z (r1 := b1 + r + 1) (l2 := b1 + r + 1) (r2 := cs) le_rfl (by omega)
  have t9 := cnt_two Z (r1 := cs) (l2 := c + b1 + 1) (r2 := ds) (by omega) (by omega)
  have t10 := cnt_le Z 0 ds
  rw [w1, w2, w3, w4, w5, w6, w7, w8, w9] at *
  clear_value d0 ds c cs b1 bs e es f2 fs2 f1 fs1 r p x
  set gap := cnt Z (bs + 1) (b1 + r + 1) with hgap
  have z4 : f1 + r ∉ Z := by rw [show f1 + r = fs1 by omega]; exact n4
  have z5 : f2 + r ∉ Z := by rw [show f2 + r = fs2 by omega]; exact n5
  have z6 : e + p ∉ Z := by rw [show e + p = es by omega]; exact n6
  have z7 : x + b1 ∉ Z := by rw [show x + b1 = bs by omega]; exact n7
  have z8 : b1 + c ∉ Z := by rw [show b1 + c = cs by omega]; exact n8
  by_cases hd : d0 < q + (7 + k)
  · refine ⟨x, p, r, c, f1, f2, e, b1, d0, ?_⟩
    have z9 : c + d0 ∉ Z := by rw [show c + d0 = ds by omega]; exact n9
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, hd, n1, n2, n3, z4, z5, z6, z7, z8, z9, by omega, by omega, by omega, by omega,
      by omega, by omega⟩
  · have hgap0 : gap = 0 := by omega
    have hcr : c = r + 1 := by omega
    refine ⟨x, p, r, c, f1, f2, e, b1, b1 - 1, ?_⟩
    have z9 : c + (b1 - 1) ∉ Z := by
      intro hz
      have := cnt_pos (l := bs + 1) (r := b1 + r + 1) hz (by omega) (by omega)
      omega
    have a1 : x < p := by omega
    have a2 : p < r := by omega
    have a3 : r < c := by omega
    have a4 : c < 4 + k := by omega
    have a5 : q + 1 ≤ f1 := by omega
    have a6 : f1 < f2 := by omega
    have a7 : f2 < e := by omega
    have a8 : e < b1 := by omega
    have a9 : e < b1 - 1 := by omega
    have a10 : b1 ≠ b1 - 1 := by omega
    have a11 : b1 < q + (7 + k) := by omega
    have a12 : b1 - 1 < q + (7 + k) := by omega
    have a13 : r < f1 + r := by omega
    have a14 : f2 + r < e + p := by omega
    have a15 : e + p < x + b1 := by omega
    have a16 : x + b1 < c + (b1 - 1) := by omega
    have a17 : x + b1 < b1 + c := by omega
    have a18 : c + (b1 - 1) ≠ b1 + c := by omega
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, n1, n2, n3, z4, z5, z6, z7, z8, z9, a13,
      a14, a15, a16, a17, a18⟩

/-- The short tree of the row: parents at `p, r` (`r` the double parent, last), rows `e` (under `p`),
`f1, f2` (under `r`). -/
theorem lay210 {q X Y p r e f1 f2 : ℕ} {G : Finset ℕ} (hpr : p < r) (hr : r < Y) (hf1 : q + 1 ≤ f1)
    (h12 : f1 < f2) (h2e : f2 < e) (heX : e < q + X) (hs : f2 + r < e + p) (hpG : p ∉ G)
    (hrG : r ∉ G) (h1G : f1 + r ∉ G) (h2G : f2 + r ∉ G) (heG : e + p ∉ G) :
    Lay q G X Y 0 2 3 0 (fun i => if i < 2 then i else 2 - 1) (fun _ => 0) (fun _ => 0)
      (fun i => if i = 0 then p else r) (fun j => if j = 0 then e else if j = 1 then f1 else f2)
      (fun _ => 0) where
  pp_lt := fun i hi => by split_ifs <;> omega
  lc_lt := fun l hl => absurd hl (Nat.not_lt_zero _)
  dl_lt := fun j hj => absurd hj (Nat.not_lt_zero _)
  dl_inj := fun j hj => absurd hj (Nat.not_lt_zero _)
  dl_G := fun j hj => absurd hj (Nat.not_lt_zero _)
  dl_yp := fun j hj => absurd hj (Nat.not_lt_zero _)
  dl_lp := fun j hj => absurd hj (Nat.not_lt_zero _)
  yp_lt := fun i hi => by split_ifs <;> omega
  yp_inj := fun i hi i' hi' h => by split_ifs at h <;> omega
  yp_G := fun i hi => by split_ifs <;> assumption
  yp_lp := fun _ _ l hl => absurd hl (Nat.not_lt_zero _)
  yp_row := fun i hi j hj => by
    interval_cases i <;> interval_cases j <;> simp <;> omega
  xp_rng := fun j hj => by interval_cases j <;> simp <;> omega
  xp_inj := fun j hj j' hj' h => by
    interval_cases j <;> interval_cases j' <;> simp at h ⊢ <;> omega
  row_inj := fun j hj j' hj' h => by
    interval_cases j <;> interval_cases j' <;> simp at h ⊢ <;> omega
  row_G := fun j hj => by
    interval_cases j
    · show e + p ∉ G; exact heG
    · show f1 + r ∉ G; exact h1G
    · show f2 + r ∉ G; exact h2G
  row_lf := fun _ _ l hl => absurd hl (Nat.not_lt_zero _)
  lp_lt := fun l hl => absurd hl (Nat.not_lt_zero _)
  lp_inj := fun l hl => absurd hl (Nat.not_lt_zero _)
  lf_inj := fun l hl => absurd hl (Nat.not_lt_zero _)
  lf_G := fun l hl => absurd hl (Nat.not_lt_zero _)

end PR

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- **Row `(2, 0, 0, 0, 0, 1, 0)`** of `P_pathF`: unit profile `(7, 4)`. -/
theorem pathF_210 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (htup : tupOf T u = ⟨2, 0, 0, 0, 0, 1, 0⟩) {x : V} (hx : x ∈ memb T u) (hP : isP T x) :
    UProf T.par col (piece T u {x}) u 7 4 := by
  intro q Z _
  show ∃ pos, FitQ T.par col (piece T u {x}) u q Z (7 + #Z) (4 + #Z) pos
  obtain ⟨a, p, r, c, f1, f2, e, b1, d, h⟩ := PR.core210 q Z
  have hl := PR.lay210 (q := q) (X := e + 1 - q) (Y := 4 + #Z) (G := PF.gP Z a b1 c d) h.pr
    (by have := h.rc; have := h.hc; omega) h.f1lo h.f12 h.f2e (by have := h.f2e; omega) h.s2
    (PF.not_mem_gP (by have := h.xp; omega) (by have := h.s3; have := h.s2; have := h.s1; omega)
      (by have := h.s5; have := h.s3; have := h.s2; have := h.s1; omega)
      (by have := h.s4; have := h.s3; have := h.s2; have := h.s1; omega) h.z2)
    (PF.not_mem_gP (by have := h.xp; have := h.pr; omega)
      (by have := h.s3; have := h.s2; have := h.s1; omega)
      (by have := h.s5; have := h.s3; have := h.s2; have := h.s1; omega)
      (by have := h.s4; have := h.s3; have := h.s2; have := h.s1; omega) h.z3)
    (PF.not_mem_gP (by have := h.xp; have := h.pr; have := h.s1; omega)
      (by have := h.s3; have := h.s2; have := h.f12; omega)
      (by have := h.s5; have := h.s3; have := h.s2; have := h.f12; omega)
      (by have := h.s4; have := h.s3; have := h.s2; have := h.f12; omega) h.z4)
    (PF.not_mem_gP (by have := h.xp; have := h.pr; have := h.s1; have := h.f12; omega)
      (by have := h.s3; have := h.s2; omega)
      (by have := h.s5; have := h.s3; have := h.s2; omega)
      (by have := h.s4; have := h.s3; have := h.s2; omega) h.z5)
    (PF.not_mem_gP (by have := h.xp; have := h.pr; have := h.s1; have := h.f12; have := h.s2; omega)
      (by have := h.s3; omega)
      (by have := h.s5; have := h.s3; omega)
      (by have := h.s4; have := h.s3; omega) h.z6)
  obtain ⟨eD, eP, eG, eL, he⟩ := enumF1 T u htup (by norm_num)
  obtain ⟨p0, h0, hsec0, -⟩ := bridge T col hcol u hl eD eP eG eL he.hD he.hDi he.hP he.hPi he.hG
    he.hGi he.hL he.hLi
  obtain ⟨p1, h1, hcl2, hcls⟩ := path_fit T col hcol hx hP (q := e)
    (X := q + (7 + #Z) - e) (Y := 4 + #Z) (Z := Z) (a := a) (c := b1) (b := c) (d := d)
    (by have := h.xp; have := h.pr; have := h.rc; omega) h.bd
    (by have := h.xp; have := h.pr; have := h.rc; have := h.hc; omega) h.hc
    ⟨by have := h.eb; omega, by have := h.hb; have := h.eb; omega⟩
    ⟨by have := h.ed; omega, by have := h.hd; have := h.ed; omega⟩
    (by have := h.eb; omega) (by have := h.s5; omega) (by have := h.s4; omega) (by have := h.s5; omega)
    (by have := h.s4; omega) (Ne.symm h.s6) h.z1 h.z7 h.z8 h.z9
  have hp0 : IsPiece T.par col (shortT T u) u := by
    have := piece_isPiece T col hcol u (empty_subset (memb T u)); rwa [piece_empty] at this
  have hpar : ∀ w ∈ T.desc x, T.par w ∈ insert u (T.desc x) := fun w hw => by
    by_cases hwx : w = x
    · rw [hwx, (memb_par T hx).1]; exact mem_insert_self _ _
    · exact mem_insert_of_mem ((RTree.desc_piece (T := T) col hcol x).par_mem w hw hwx)
  have hpc : piece T u {x} = shortT T u ∪ T.desc x := by
    rw [show ({x} : Finset V) = insert x ∅ from rfl, piece_insert, piece_empty]
  have hne : ∀ y', p ≠ y' → r ≠ y' → LayNe 0 2 0 (fun _ => 0) (fun i => if i = 0 then p else r)
      (fun _ => 0) y' := fun y' h1 h2 =>
    ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => by show (if i = 0 then p else r) ≠ y'; split_ifs <;> assumption,
      fun l hl => absurd hl (Nat.not_lt_zero _)⟩
  rw [hpc]
  refine fit_union h0 hp0 h1 (disj_short T hx) hpar (by have := h.hb; have := h.eb; omega) le_rfl
    (by have := h.f1lo; have := h.f12; have := h.f2e; omega) (by have := h.hb; have := h.eb; omega)
    le_rfl
    (fun z hz => by simp only [PF.gP, mem_insert]; exact Or.inr (Or.inr (Or.inr (Or.inr hz))))
    (fun z hz => hz) (fun v hv w hw hc => ?_) (fun v hv hvu w hw => ?_)
  · have hwu : w ≠ u := fun e => (RTree.not_mem_desc_ch ((mem_memb T).1 hx).1) (e ▸ hw)
    by_cases hcu : col w = col u
    · have hm := h1.mid w (mem_insert_of_mem hw) hcu hwu
      by_cases hvu : v = u
      · rw [hvu, h0.root]; omega
      · have := h0.mid v hv (hc.trans hcu) hvu; omega
    · rcases hcl2 w (mem_insert_of_mem hw) hcu with e' | e' <;> rw [e']
      · exact hsec0 _ (hne a (by have := h.xp; omega) (by have := h.xp; have := h.pr; omega)) v hv
          (fun e => hcu (hc.symm.trans e))
      · exact hsec0 _ (hne c (by have := h.pr; have := h.rc; omega) (by have := h.rc; omega)) v hv
          (fun e => hcu (hc.symm.trans e))
  · have hwu : w ≠ u := fun e => (RTree.not_mem_desc_ch ((mem_memb T).1 hx).1) (e ▸ hw)
    intro e
    apply h0.avoid v hv hvu
    rw [e]
    rcases hcls w (mem_insert_of_mem hw) hwu with e' | e' | e' | e' <;> rw [e'] <;>
      simp only [PF.gP, mem_insert, true_or, or_true]

end Tree

end SevenFifths
