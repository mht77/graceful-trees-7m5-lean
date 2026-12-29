import SFPlTwoS3
import SFPlRd000
import SFPlRd001
import SFPlRd002
import SFPlRd003
import SFPlRd004
import SFPlRd005
import SFPlRd006
import SFPlRd011
import SFPlRd012
import SFPlRd014
import SFPlRd016
import SFPlRd017
import SFPlRd019
import SFPlRd021
import SFPlRd022
import SFPlRd023
import SFPlRd031
import SFPlRd034
import SFPlRd035
import SFPlRd039
import SFPlRd043
import SFPlRd048
import SFPlRd049
import SFPlRd056
import SFPlRd057
import SFPlRd060
import SFPlRd067
import SFPlRd068
import SFPlRd076
import SFPlRd080
import SFPlRd088
import SFPlRd090
import SFPlRd092
import SFPlRd094
import SFPlRd098
import SFPlRd102
import SFPlRd117
import SFPlRd125
import SFPlRd131
import SFPlRd134
import SFPlRd143
import SFPlRd150
import SFPlRd151
import SFPlRd153
import SFPlRd155
import SFPlRd156
import SFPlRd158
import SFPlRd161
import SFPlRd163
import SFPlRd165
import SFPlRd168
import SFPlRd170
import SFPlRd171
import SFPlRd173
import SFPlRd174
import SFPlRd176
import SFPlRd178
import SFPlRd180
import SFPlRd183
import SFPlRd187
import SFPlRd190
import SFPlRd193
import SFPlRd195
import SFPlRd196
import SFPlRd198
import SFPlRd201
import SFPlRd203
import SFPlRd205
import SFPlRd206
import SFPlRd208
import SFPlRd213
import SFPlRd215
import SFPlRd216
import SFPlRd217
import SFPlRd218
import SFPlRd219
import SFPlRd222
import SFPlRd223
import SFPlRd224
import SFPlRd225
import SFPlRd226
import SFPlRd228
import SFPlRd229
import SFPlRd230
import SFPlRd233
import SFPlRd234
import SFPlRd235
import SFPlRd236
import SFPlRd237
import SFPlRd239
import SFPlRd240
import SFPlRd241
import SFPlRd243
import SFPlRd244
import SFPlRd246
import SFPlRd248
import SFPlRd250
import SFPlRd251
import SFPlRd253
import SFPlRd255
import SFPlRd259
import SFPlRd261
import SFPlRd264
import SFPlRd269
import SFPlRd271
import SFPlRd272
import SFPlRd273
import SFPlRd274
import SFPlRd275
import SFPlRd279
import SFPlRd281
import SFPlRd282
import SFPlRd283
import SFPlRd288
import SFPlRd290
import SFPlRd291
import SFPlRd292
import SFPlRd294
import SFPlRd295
import SFPlRd296
import SFPlRd297
import SFPlRd299
import SFPlRd300
import SFPlRd301
import SFPlRd304
import SFPlRd305
import SFPlRd306
import SFPlRd308
import SFPlRd309
import SFPlRd311
import SFPlRd313
import SFPlRd315
import SFPlRd317
import SFPlRd323
import SFPlRd324
import SFPlRd325
import SFPlRd326
import SFPlRd328
import SFPlRd330
import SFPlRd331
import SFPlRd332
import SFPlRd334
import SFPlRd335
import SFPlRd337
import SFPlRd339
import SFPlRd340
import SFPlRd341
import SFPlRd343
import SFPlRd345
import SFPlRd349
import SFPlRd356
import SFPlRd357
import SFPlRd358
import SFPlRd360
import SFPlRd361
import SFPlRd362
import SFPlRd364
import SFPlRd365
import SFPlRd367
import SFPlRd368
import SFPlRd370
import SFPlRd372
import SFPlRd374
import SFPlRd376
import SFPlRd379
import SFPlRd380
import SFPlRd382
import SFPlRd384
import SFPlRd386
import SFPlRd394
import SFPlRd398
import SFPlRd400
import SFPlRd404
import SFPlRd414
import SFPlRd417
import SFPlRd418
import SFPlRd419
import SFPlRd420
import SFPlRd421
import SFPlRd422
import SFPlRd423
import SFPlRd427
import SFPlRd428
import SFPlRd429
import SFPlRd434
import SFPlRd435
import SFPlRd436
import SFPlRd438
import SFPlRd439
import SFPlRd440
import SFPlRd442
import SFPlRd443
import SFPlRd445
import SFPlRd446
import SFPlRd448
import SFPlRd450
import SFPlRd452
import SFPlRd454
import SFPlRd457
import SFPlRd458
import SFPlRd459
import SFPlRd462
import SFPlRd463
import SFPlRd464
import SFPlRd466
import SFPlRd467
import SFPlRd469
import SFPlRd471
import SFPlRd473
import SFPlRd480
import SFPlRd481
import SFPlRd482
import SFPlRd484
import SFPlRd485
import SFPlRd487
import SFPlRd488
import SFPlRd491
import SFPlRd496
import SFPlRd497
import SFPlRd500
import SFPlRd503
import SFPlRd510
import SFPlRd511
import SFPlRd512
import SFPlRd517
import SFPlRd519
import SFPlRd520
import SFPlRd522
import SFPlRd525
import SFPlRd526
import SFPlRd529
import SFPlRd532
import SFPlRd533
import SFPlRd535
import SFPlRd536
import SFPlRd539
import SFPlRd544
import SFPlRd550
import SFPlRd557
import SFPlRd558
import SFPlRd560
import SFPlRd562
import SFPlRd567
import SFPlRd579
import SFPlRd582

/-!
# Gap families: one check at `r₁` arms for every `r₁ + d` and every switch pattern

`Rel.mem2 d k0 k1 k2`: the arm-free part of `Rel.mem d 0` with the gap arms
`w_i = lo + r - 1 - i`, first offset `2i + [k1 ≤ i] + [k2 ≤ i]`, flip `[k0 ≤ i]`, depth-two
position `b + 2d + i`. `F2_mem`: a family whose base passes `Rel.chk` (no hole, no `pz`), with two
spare first positions and three spare sums below `a + b`, gives `S2.F` for every member, the low
guards `Gh` shifted by `d`. The leaf bound counts the `r` depth-one sums as a set (`cnt_lb2`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

open Arm

namespace Sk

variable (s : Sk)

/-- `cnt_lb` with the run given by `m` values at least `lI`. -/
theorem cnt_lb2 {G0 : List ℕ} {x lI m : ℕ} {G : List ℕ} {M : ℕ → ℕ} (hG : G.Nodup)
    (hGl : ∀ u ∈ G, u < lI) (h1 : s.NN + x ≤ lI) (h2 : lI ≤ s.b + x) (hM : ∀ i < m, lI ≤ M i)
    (hU : ∀ u ∈ s.U G0, s.NN + x ≤ u → u < s.b + x → u ∈ G ∨ ∃ i < m, M i = u) :
    (lI - (s.NN + x) - (G.filter fun u => decide (s.NN + x ≤ u)).length) + (s.b + x - (lI + m)) ≤
      s.cnt G0 x := by
  rw [cnt_eq_card]
  set A1 := (Finset.Ico (s.NN + x) lI).filter fun v => v ∉ G
  set I := (Finset.range m).filter fun i => M i < s.b + x
  set A2 := (Finset.Ico lI (s.b + x)).filter fun v => ∀ i < m, M i ≠ v
  set Gf := G.toFinset.filter fun u => s.NN + x ≤ u
  have hGf : Gf.card = (G.filter fun u => decide (s.NN + x ≤ u)).length := by
    rw [← List.toFinset_card_of_nodup (hG.filter _), List.toFinset_filter]; simp [Gf]
  have hsub : Finset.Ico (s.NN + x) lI ⊆ A1 ∪ Gf := by
    intro v hv
    by_cases h : v ∈ G
    · exact mem_union_right _ (by simp [Gf, h]; exact (mem_Ico.1 hv).1)
    · exact mem_union_left _ (by simp [A1, h]; exact mem_Ico.1 hv)
  have hc1 : lI - (s.NN + x) ≤ A1.card + Gf.card := by
    have := card_le_card hsub
    rw [Nat.card_Ico] at this
    exact this.trans (card_union_le _ _)
  have hsub2 : Finset.Ico lI (s.b + x) ⊆ A2 ∪ I.image M := by
    intro v hv
    by_cases h : ∀ i < m, M i ≠ v
    · exact mem_union_left _ (mem_filter.2 ⟨hv, h⟩)
    · push_neg at h
      obtain ⟨i, hi, rfl⟩ := h
      exact mem_union_right _ (mem_image.2 ⟨i, mem_filter.2 ⟨mem_range.2 hi, (mem_Ico.1 hv).2⟩, rfl⟩)
  have hIm : I.card ≤ m := by
    have : I ⊆ Finset.range m := filter_subset _ _
    simpa using card_le_card this
  have hc2 : s.b + x - lI ≤ A2.card + I.card := by
    have := card_le_card hsub2
    rw [Nat.card_Ico] at this
    exact this.trans ((card_union_le _ _).trans (by have := card_image_le (s := I) (f := M); omega))
  have hdis : Disjoint A1 A2 := by
    rw [disjoint_left]; intro v h1 h2
    simp only [A1, A2, mem_filter, mem_Ico] at h1 h2; omega
  have hmap : (A1 ∪ A2).image (fun v => v - x) ⊆
      (Finset.Ico s.NN s.b).filter fun y => y + x ∉ s.U G0 := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hy
    have hvr : s.NN + x ≤ v ∧ v < s.b + x ∧ v ∉ G ∧ ∀ i < m, M i ≠ v := by
      rcases mem_union.1 hv with h | h
      · simp only [A1, mem_filter, mem_Ico] at h
        exact ⟨h.1.1, by omega, h.2, fun i hi e => by have := hM i hi; omega⟩
      · simp only [A2, mem_filter, mem_Ico] at h
        exact ⟨by omega, h.1.2, fun hm => absurd (hGl v hm) (by omega), h.2⟩
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨by omega, by omega⟩, fun hu => ?_⟩
    rw [Nat.sub_add_cancel (by omega)] at hu
    rcases hU v hu hvr.1 hvr.2.1 with h | ⟨i, hi, h⟩
    · exact hvr.2.2.1 h
    · exact hvr.2.2.2 i hi h
  have hinj : Set.InjOn (fun v => v - x) ↑(A1 ∪ A2) := by
    intro v hv w hw e
    have : s.NN + x ≤ v := by
      rcases mem_union.1 hv with h | h
      · simp only [A1, mem_filter, mem_Ico] at h; omega
      · simp only [A2, mem_filter, mem_Ico] at h; omega
    have : s.NN + x ≤ w := by
      rcases mem_union.1 hw with h | h
      · simp only [A1, mem_filter, mem_Ico] at h; omega
      · simp only [A2, mem_filter, mem_Ico] at h; omega
    simp only at e; omega
  have := card_le_card hmap
  rw [card_image_of_injOn hinj, card_union_of_disjoint hdis] at this
  omega

end Sk

namespace Rel

variable (R : Rel)

/-- Gap of arm `i` with switches `k1`, `k2`. -/
def gg (k1 k2 i : ℕ) : ℕ := (if k1 ≤ i then 1 else 0) + (if k2 ≤ i then 1 else 0)

/-- Flip of arm `i` with switch `k0`. -/
def ee (k0 i : ℕ) : ℕ := if k0 ≤ i then 1 else 0

/-- The arm-free part of the member at `r1 + d` arms. -/
def memS (d : ℕ) : Sk := { R.mem d 0 with ar := [] }

/-- The gap member at `r1 + d` arms with switches `k0` (flip), `k1`, `k2` (gaps). -/
def mem2 (d k0 k1 k2 : ℕ) : S2 :=
  ⟨R.memS d, (List.range (R.r1 + d)).map fun i =>
    (R.lo + (R.r1 + d) - 1 - i, 2 * i + gg k1 k2 i, ee k0 i, R.b + 2 * d + i)⟩

variable {R} {d k0 k1 k2 : ℕ}

theorem mem2_n : (R.mem2 d k0 k1 k2).n = R.r1 + d := by simp [mem2, S2.n]

theorem mem2_am {i : ℕ} (hi : i < R.r1 + d) : (R.mem2 d k0 k1 k2).am.getD i (0, 0, 0, 0) =
    (R.lo + (R.r1 + d) - 1 - i, 2 * i + gg k1 k2 i, ee k0 i, R.b + 2 * d + i) := by
  simp [mem2, List.getD_eq_getElem?_getD, hi]

theorem gg_le (i : ℕ) : gg k1 k2 i ≤ 2 := by unfold gg; split_ifs <;> omega
theorem ee_le (i : ℕ) : ee k0 i ≤ 1 := by unfold ee; split_ifs <;> omega
theorem gg_mono {i i' : ℕ} (h : i ≤ i') : gg k1 k2 i ≤ gg k1 k2 i' := by
  unfold gg; split_ifs <;> omega

/-- Values of the member's arm data. -/
theorem mem2_vals (hb0 : R.hb = 0) (pz0 : R.pz = 0) (r1p : 1 ≤ R.r1) {i : ℕ} (hi : i < R.r1 + d) :
    (R.mem2 d k0 k1 k2).w i = R.lo + (R.r1 + d) - 1 - i ∧
    (R.mem2 d k0 k1 k2).f i = 2 * i + gg k1 k2 i ∧ (R.mem2 d k0 k1 k2).e i = ee k0 i ∧
    (R.mem2 d k0 k1 k2).y i = R.b + 2 * d + i ∧
    (R.mem2 d k0 k1 k2).s1 i = R.lI + 2 * d + i + gg k1 k2 i + ee k0 i ∧
    (R.mem2 d k0 k1 k2).tp i = R.a + R.b + 3 * d + 3 * i + gg k1 k2 i ∧
    (R.mem2 d k0 k1 k2).s.a = R.a + d ∧ (R.mem2 d k0 k1 k2).s.b = R.b + 2 * d ∧
    (R.mem2 d k0 k1 k2).s.NN = R.NN + d := by
  have e := mem2_am (k0 := k0) (k1 := k1) (k2 := k2) hi
  have ea : (R.mem2 d k0 k1 k2).s.a = R.a + d := rfl
  have eb : (R.mem2 d k0 k1 k2).s.b = R.b + 2 * d := rfl
  have hw : (R.mem2 d k0 k1 k2).w i = R.lo + (R.r1 + d) - 1 - i := by simp only [S2.w, e]
  have hf : (R.mem2 d k0 k1 k2).f i = 2 * i + gg k1 k2 i := by simp only [S2.f, e]
  have he : (R.mem2 d k0 k1 k2).e i = ee k0 i := by simp only [S2.e, e]
  have hy : (R.mem2 d k0 k1 k2).y i = R.b + 2 * d + i := by simp only [S2.y, e]
  refine ⟨hw, hf, he, hy, ?_, ?_, ea, eb, rfl⟩
  · unfold S2.s1 lI; rw [hw, hf, he, ea, hb0, pz0]; omega
  · unfold S2.tp; rw [hf, hy, ea]; omega

theorem ee_mono {i i' : ℕ} (h : i ≤ i') : ee k0 i ≤ ee k0 i' := by
  unfold ee; split_ifs <;> omega

/-- **Every gap member passes**, the low guards shifted by `d`, any slack up to the base's. -/
theorem F2_mem {W Ht sl e : ℕ} {Gh : List ℕ} (h : R.Hy W Ht sl e Gh) (hb0 : R.hb = 0)
    (pz0 : R.pz = 0) (haW : R.a + 2 * R.r1 + 2 ≤ W) (hroom : R.lI + R.r1 + 3 ≤ R.a + R.b)
    {sl' : ℕ} (hsl : sl' ≤ sl) :
    (R.mem2 d k0 k1 k2).F (Gh.map (· + d)) (W + 3 * d) (Ht + 3 * d) sl' e := by
  have r1p := h.r1p; have top := h.top; have lIN := h.lIN; have nb := h.nb; have bH := h.bH
  have a1 := h.a1
  have hlI : R.lI = R.a + R.lo + R.r1 - 1 := by unfold lI; rw [hb0, pz0]; rfl
  rw [hb0] at top lIN
  have V : ∀ i < R.r1 + d, _ := fun i hi => mem2_vals (d := d) (k0 := k0) (k1 := k1) (k2 := k2)
    hb0 pz0 r1p hi
  have hn : (R.mem2 d k0 k1 k2).n = R.r1 + d := mem2_n
  set k := R.mem2 d k0 k1 k2 with hk
  have eT : k.s.t = R.s0.t := by have := mem_t (R := R) (d := d) (k := 0); exact this
  have eL : k.s.L = R.s0.L := by have := mem_L (R := R) (d := d) (k := 0); exact this
  have eN : k.s.N = R.s0.N := by have := mem_N (R := R) (d := d) (k := 0); exact this
  have eNN : k.s.NN = R.NN + d := rfl
  have ea : k.s.a = R.a + d := rfl
  have eb : k.s.b = R.b + 2 * d := rfl
  have er : k.s.r = 0 := rfl
  have edA : ∀ j < R.s0.t, k.s.dA j = R.mv d (R.s0.dA j) := fun j hj => by
    have := mem_dA (R := R) (d := d) (k := 0) hj; exact this
  have eyA : ∀ i < R.s0.L, k.s.yA i = R.mv d (R.s0.yA i) := fun i hi => by
    have := mem_yA (R := R) (d := d) (k := 0) hi; exact this
  have exA : ∀ j < R.s0.N, k.s.xA j = R.s0.xA j + (if R.s0.yA (R.s0.pA j) < R.lo then d else 0) :=
    fun j hj => by have := mem_xA (R := R) (d := d) (k := 0) hj; exact this
  have epA : ∀ j < R.s0.N, k.s.pA j = R.s0.pA j := fun j hj => by
    have := mem_pA (R := R) (d := d) (k := 0) hj; exact this
  have egA : ∀ j < R.s0.N, k.s.gA j = R.s0.gA j + d := fun j hj => by
    have := mem_gA (R := R) (d := d) (k := 0) hj (h.x1 j hj).2.2.1; exact this
  have ecr : k.s.crows = R.s0.crows := by have := mem_crows (R := R) (d := d) (k := 0); exact this
  have eC : k.s.C = R.s0.C := by have := mem_C (R := R) (d := d) (k := 0); exact this
  have hdA : ∀ j < R.s0.t, R.mv d (R.s0.dA j) < R.lo ∨ R.lo + R.r1 + d ≤ R.mv d (R.s0.dA j) := by
    intro j hj; have := (h.d1 j hj).2.1; rw [hb0] at this; unfold mv; split_ifs <;> omega
  have hyA : ∀ i < R.s0.L, R.mv d (R.s0.yA i) < R.lo ∨ R.lo + R.r1 + d ≤ R.mv d (R.s0.yA i) := by
    intro i hi; have := (h.y1 i hi).2; rw [hb0] at this; unfold mv; split_ifs <;> omega
  have hmvN : ∀ p, p < R.NN → R.mv d p < R.NN + d := by intro p hp; unfold mv; split_ifs <;> omega
  have hGh : ∀ u ∈ Gh.map (· + d), R.NN + d ≤ u ∧ u < R.lI + d := by
    intro u hu; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    have := h.gh1 v (by simpa [gh] using hv); omega
  have hs1 : ∀ i < R.r1 + d, R.lI + 2 * d ≤ k.s1 i ∧ k.s1 i + 1 ≤ R.lI + 2 * d + (R.r1 + d) + 3 := by
    intro i hi; obtain ⟨-, -, -, -, h5, -⟩ := V i hi
    have := gg_le (k1 := k1) (k2 := k2) i; have := ee_le (k0 := k0) i; omega
  have hs1l : ∀ u ∈ k.s1l, ∃ i < R.r1 + d, k.s1 i = u := by
    intro u hu; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
    exact ⟨i, by rw [← hn]; exact List.mem_range.1 hi, rfl⟩
  have hG0' : ∀ u ∈ Gh.map (· + d) ++ k.s1l, R.NN + d ≤ u ∧
      (u < R.lI + d ∨ ∃ i < R.r1 + d, k.s1 i = u) := by
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ⟨(hGh u hu).1, Or.inl (hGh u hu).2⟩
    · obtain ⟨i, hi, rfl⟩ := hs1l u hu
      exact ⟨by have := (hs1 i hi).1; omega, Or.inr ⟨i, hi, rfl⟩⟩
  have hgN : ∀ j < R.s0.N, R.NN ≤ R.s0.gA j ∧ R.s0.gA j < R.lI := fun j hj =>
    ⟨(h.x1 j hj).2.2.2.1, (h.x1 j hj).2.2.2.2⟩
  refine ⟨⟨fun j hj => ?_, fun i hi => ?_, fun i hi => absurd hi (by omega), fun {i j} hi hj e => ?_,
    fun {i j} hi hj e => ?_, fun {i j} hi => absurd hi (by omega), fun {i j} hi => absurd hi (by omega),
    fun j hj => ?_, fun {i j} hi hj e => ?_, fun {i j} hi hj e => ?_, by omega, by omega,
    by omega, by omega, ?_⟩, rfl, fun i hi => ?_, fun {i i'} hi hi' e => ?_, fun i hi => ?_,
    fun i hi i' hi' hne => ?_, fun {i i'} hi hi' e => ?_, fun {i i'} hi hi' e => ?_,
    fun i hi i' hi' hne => ?_⟩
  · rw [eT] at hj; rw [edA j hj, eNN]
    obtain ⟨h1, -, h3⟩ := h.d1 j hj
    refine ⟨hmvN _ h1, fun hm => ?_, fun i hi => ?_⟩
    · have := (hG0' _ hm).1; have := hmvN _ h1; omega
    · rw [eL] at hi; rw [eyA i hi]; exact mv_lt (h3 i hi)
  · rw [eL] at hi; rw [eyA i hi, eNN]
    refine ⟨hmvN _ (h.y1 i hi).1, fun hm => ?_⟩
    have := (hG0' _ hm).1; have := hmvN _ (h.y1 i hi).1; omega
  · rw [eT] at hi hj; rw [edA i hi, edA j hj] at e; exact h.di hi hj (mv_inj e)
  · rw [eL] at hi hj; rw [eyA i hi, eyA j hj] at e; exact h.yi hi hj (mv_inj e)
  · rw [eN] at hj
    obtain ⟨x1, x2, x3, x4, x5⟩ := h.x1 j hj
    rw [exA j hj, epA j hj, eL, egA j hj, ea, eNN]
    refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, x3, by omega, fun hm => ?_,
      fun i hi => absurd hi (by omega)⟩
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨v, hv, hv'⟩ := List.mem_map.1 hm
      have hn' := h.gh
      have hg : R.s0.gA j ∈ R.s0.gl := by
        rw [Sk.gl_eq]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
      exact (List.nodup_append.1 hn').2.2 _ hg _ (by simpa [gh] using hv) (by omega)
    · obtain ⟨i, hi, hi'⟩ := hs1l _ hm
      have := (hs1 i hi).1; omega
  · rw [eN] at hi hj; rw [exA i hi, exA j hj] at e
    have s3 := h.s3 i hi j hj; have s3' := h.s3 j hj i hi
    have := h.xi hi hj
    split_ifs at e with c1 c2 c2 <;> first | exact this (by omega) | omega
  · rw [eN] at hi hj; rw [egA i hi, egA j hj] at e; exact h.gi hi hj (by omega)
  · -- leaf lists
    have hcr : ∀ j ∈ R.s0.crows, j < R.s0.N ∧ R.s0.cA j = true := fun j hj =>
      ⟨List.mem_range.1 (List.mem_filter.1 hj).1, (List.mem_filter.1 hj).2⟩
    have hcnt : ∀ j < R.s0.N, R.s0.cA j = true →
        (R.phi Gh (R.s0.xA j) : ℤ) ≤ k.s.cnt (Gh.map (· + d) ++ k.s1l) (k.s.xA j) := by
      intro j hj hc
      obtain ⟨c1, c2⟩ := h.s2 j hj hc
      set x := R.s0.xA j
      set δ := if R.s0.yA (R.s0.pA j) < R.lo then d else 0 with hδ
      have hxm : k.s.xA j = x + δ := exA j hj
      have hδd : δ = d ∨ δ = 0 := by rw [hδ]; split_ifs <;> simp
      set Gd := (R.s0.gl ++ Gh).map (· + d)
      have hG0 : ∀ v ∈ R.s0.gl ++ Gh, v < R.lI := by
        intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · rw [Sk.gl_eq] at hv
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
          exact (h.x1 i (List.mem_range.1 hi)).2.2.2.2
        · exact (h.gh1 v (by simpa [gh] using hv)).2
      have hGl : ∀ u ∈ Gd, u < R.lI + 2 * d := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
        have := hG0 v hv; omega
      have hlb := k.s.cnt_lb2 (G0 := Gh.map (· + d) ++ k.s1l) (x := x + δ) (lI := R.lI + 2 * d)
        (m := R.r1 + d) (G := Gd) (M := k.s1) (h.gh.map (fun a b e => by simpa using e)) hGl
        (by rw [eNN]; rcases hδd with h' | h' <;> rw [h'] <;> omega)
        (by rw [eb]; rcases hδd with h' | h' <;> rw [h'] <;> omega) (fun i hi => (hs1 i hi).1) (by
          intro u hu h1 h2
          simp only [Sk.U, List.mem_append] at hu
          rcases hu with (hu | hu) | hu | hu
          · left
            rw [Sk.gl_eq, eN] at hu
            obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
            have hi' := List.mem_range.1 hi
            rw [egA i hi']
            exact List.mem_map.2 ⟨R.s0.gA i, List.mem_append_left _
              (by rw [Sk.gl_eq]; exact List.mem_map.2 ⟨i, hi, rfl⟩), rfl⟩
          · rw [Sk.s1l_eq, er] at hu; simp at hu
          · left; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
            exact List.mem_map.2 ⟨v, List.mem_append_right _ hv, rfl⟩
          · right; exact hs1l u hu)
      have hfl : (Gd.filter fun u => decide (k.s.NN + (x + δ) ≤ u)).length ≤
          ((R.s0.gl ++ Gh).filter fun u => decide (R.NN + x ≤ u)).length := by
        simp only [Gd, List.filter_map, List.length_map, ← List.countP_eq_length_filter]
        exact List.countP_mono_left fun u _ hu => by
          simp only [Function.comp, decide_eq_true_eq, eNN] at hu ⊢; omega
      have hcntd : ((R.s0.gl ++ Gh).filter fun u => decide (R.NN + x ≤ u)).length ≤
          R.lI - (R.NN + x) := by
        rw [← List.toFinset_card_of_nodup (h.gh.filter _)]
        have : ((R.s0.gl ++ Gh).filter fun u => decide (R.NN + x ≤ u)).toFinset ⊆
            Finset.Ico (R.NN + x) R.lI := by
          intro u hu
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
          exact Finset.mem_Ico.2 ⟨hu.2, hG0 u hu.1⟩
        exact (Finset.card_le_card this).trans (by simp)
      rw [hxm]
      unfold phi
      rw [eNN, eb] at hlb; rw [eNN] at hfl
      rcases hδd with h' | h' <;> rw [h'] at hlb hfl ⊢ <;> push_cast <;> omega
    have hl : (R.pds Gh sl e).length =
        (k.s.ds (Gh.map (· + d) ++ k.s1l) (k.s.C + e) sl').length := by
      simp [pds, Sk.ds, ecr]
    refine listOK_vec e hl (fun j hj => ?_) h.ok
    have hj' : j < R.s0.crows.length := by simpa [pds] using hj
    have hm := Arm.getD_mem' (d := 0) hj'
    obtain ⟨hN, hc⟩ := hcr _ hm
    unfold pds Sk.ds
    rw [ecr, getD_map_lt 0 0 hj', getD_map_lt 0 0 hj', eC]
    have := hcnt _ hN hc
    omega
  · rw [hn] at hi
    obtain ⟨hw, -⟩ := V i hi
    rw [hw, eNN]
    refine ⟨by omega, fun j hj e => ?_, fun j hj e => ?_⟩
    · rw [eT] at hj; rw [edA j hj] at e; have := hdA j hj; omega
    · rw [eL] at hj; rw [eyA j hj] at e; have := hyA j hj; omega
  · rw [hn] at hi hi'; rw [(V i hi).1, (V i' hi').1] at e; omega
  · rw [hn] at hi
    obtain ⟨hw, hf, he, hy, hs, ht, -⟩ := V i hi
    have := gg_le (k1 := k1) (k2 := k2) i; have := ee_le (k0 := k0) i
    have h1 := hs1 i hi
    rw [hf, he, hy, ea, eb, eNN]
    refine ⟨ee_le i, by omega, by omega, by omega, by omega, by omega, fun hm => ?_, fun hm => ?_,
      fun hm => ?_⟩
    · have := (hGh _ hm).2; omega
    · have := (hGh _ hm).2; rw [ht] at this; omega
    · have := (hGh _ hm).2; rw [ht] at this; omega
  · rw [hn] at hi hi'
    rw [(V i hi).2.1, (V i' hi').2.1]
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · have := gg_mono (k1 := k1) (k2 := k2) h'.le; left; omega
    · have := gg_mono (k1 := k1) (k2 := k2) h'.le; right; omega
  · rw [hn] at hi hi'; rw [(V i hi).2.2.2.1, (V i' hi').2.2.2.1] at e; omega
  · rw [hn] at hi hi'; rw [(V i hi).2.2.2.2.1, (V i' hi').2.2.2.2.1] at e
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · have := gg_mono (k1 := k1) (k2 := k2) h'.le; have := ee_mono (k0 := k0) h'.le; omega
    · have := gg_mono (k1 := k1) (k2 := k2) h'.le; have := ee_mono (k0 := k0) h'.le; omega
  · rw [hn] at hi hi'
    rw [(V i hi).2.2.2.2.2.1, (V i' hi').2.2.2.2.2.1]
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · have := gg_mono (k1 := k1) (k2 := k2) h'.le; left; omega
    · have := gg_mono (k1 := k1) (k2 := k2) h'.le; right; omega

end Rel

end SevenFifths
