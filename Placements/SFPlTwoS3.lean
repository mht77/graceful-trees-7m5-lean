import SFPlTwoS2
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
# Boolean certificates for gap skeletons at a fixed number of arms

`S2.chk`: the arm-free check of `Sk` with the depth-one arm sums in the guard list, and the arm
facts. `list2SB`: a list of checked gap skeletons with an index per `q ≤ H + j` whose member
tolerates both sums; beyond `H + j` the head serves. `cov2S_of_list2SB`: `Cov2S` from it.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

open Arm

namespace S2

variable (k : S2)

def wl : List ℕ := (List.range k.n).map k.w
def yl : List ℕ := (List.range k.n).map k.y
def tpl : List ℕ := (List.range k.n).map k.tp
def tpl1 : List ℕ := (List.range k.n).map fun i => k.tp i + 1

/-- The check of a gap skeleton. -/
def chk (G0 : List ℕ) (W H sl e : ℕ) : Bool :=
  k.s.chk (G0 ++ k.s1l) W H sl e && k.s.ar.isEmpty && nd k.wl && nd k.yl && nd k.s1l &&
    (List.range k.n).all fun i => decide (k.w i < k.s.NN) && nm (k.w i) k.s.dl &&
      nm (k.w i) k.s.yp && decide (k.e i ≤ 1) && decide (k.s.a + k.f i + 2 ≤ W) &&
      decide (k.s.b ≤ k.y i) && decide (k.y i < H) && decide (k.s.NN ≤ k.s1 i) &&
      decide (k.s1 i < k.s.a + k.s.b) && nm (k.s1 i) G0 && nm (k.tp i) G0 && nm (k.tp i + 1) G0 &&
      (List.range k.n).all fun i' => i == i' ||
        ((decide (k.f i + 1 < k.f i') || decide (k.f i' + 1 < k.f i)) &&
          (decide (k.tp i + 1 < k.tp i') || decide (k.tp i' + 1 < k.tp i)))

theorem facts {G0 : List ℕ} {W H sl e : ℕ} (h : k.chk G0 W H sl e = true) : k.F G0 W H sl e := by
  simp only [chk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, nm_iff,
    nd_iff, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff, and_assoc] at h
  obtain ⟨hs, har, hw, hy, hs1, ha⟩ := h
  refine ⟨Sk.facts _ hs, by simp [Sk.r, har], fun i hi => ?_, inj_of_nodup hw, fun i hi => ?_,
    fun i hi i' hi' hne => ?_, inj_of_nodup hy, inj_of_nodup hs1, fun i hi i' hi' hne => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := ha i hi
    exact ⟨h1, fun j hj e => h2 (e ▸ Sk.dA_mem _ hj), fun j hj e => h3 (e ▸ Sk.yA_mem _ hj)⟩
  · obtain ⟨-, -, -, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := ha i hi
    exact ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13⟩ := ha i hi
    rcases h13 i' hi' with h | h
    · exact absurd h hne
    · exact h.1
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13⟩ := ha i hi
    rcases h13 i' hi' with h | h
    · exact absurd h hne
    · exact h.2

/-- A guard value (relative to `q`) the gap skeleton tolerates. -/
def genB (G0 : List ℕ) (sl v : ℕ) : Bool :=
  G0.contains v || (nm v k.s.gl && nm v k.s1l && nm v k.tpl && nm v k.tpl1 &&
    (decide (1 ≤ sl) || decide (k.s.a + k.s.b ≤ v)))

def okZ (G0 : List ℕ) (sl q z : ℕ) : Bool := decide (z < k.s.NN + q) || k.genB G0 sl (z - q)

def costZ (G0 : List ℕ) (q z : ℕ) : ℕ :=
  if k.s.NN + q ≤ z ∧ z - q ∉ G0 ∧ z < k.s.a + k.s.b + q then 1 else 0

theorem gd_of_okZ {G0 : List ℕ} {W H sl e q z : ℕ} (hF : k.F G0 W H sl e) (hz : k.s.NN ≤ z)
    (h : k.okZ G0 sl q z = true) : k.Gd G0 sl q z := by
  have hdN : ∀ j < k.s.t, k.s.dA j < k.s.NN := fun j hj => (hF.hs.d1 j hj).1
  have hyN : ∀ j < k.s.L, k.s.yA j < k.s.NN := fun j hj => (hF.hs.y1 j hj).1
  refine ⟨fun j hj e => by have := hdN j hj; omega, fun j hj e => by have := hyN j hj; omega,
    fun i hi e => by have := (hF.w1 i hi).1; omega, ?_⟩
  simp only [okZ, genB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, nm_iff,
    List.contains_iff_mem] at h
  rcases h with h | h | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨fun m hm e => h1 ?_, fun i hi => ⟨fun e => h2 ?_, fun e => h3 ?_,
      fun e => h4 ?_⟩, h5⟩)
    · rw [e, Sk.gl_eq]; exact List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩
    · rw [e]; exact k.s1_mem hi
    · rw [e]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
    · rw [e]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

end S2

/-- The member used at `q`. -/
def memAt2 (L : List (S2 × List ℕ × ℕ)) (ix : List ℕ) (q : ℕ) : S2 × List ℕ × ℕ :=
  L.getD (ix.getD q 0) (⟨⟨0, 0, 0, [], [], [], []⟩, []⟩, [], 0)

/-- Light check of a list for `Cov2S`. -/
def cov2SB (L : List (S2 × List ℕ × ℕ)) (H j : ℕ) (ix : List ℕ) : Bool :=
  decide (0 < L.length) && L.all (fun x => decide (x.1.s.NN ≤ H)) &&
    (List.range (H + j + 1)).all fun q =>
      decide (ix.getD q 0 < L.length) &&
      (memAt2 L ix q).1.okZ (memAt2 L ix q).2.1 (memAt2 L ix q).2.2 q H &&
      (memAt2 L ix q).1.okZ (memAt2 L ix q).2.1 (memAt2 L ix q).2.2 q (H + j) &&
      decide ((memAt2 L ix q).1.costZ (memAt2 L ix q).2.1 q H +
        (memAt2 L ix q).1.costZ (memAt2 L ix q).2.1 q (H + j) ≤ (memAt2 L ix q).2.2)

/-- Shape data of a gap skeleton. -/
def sh2B (k : S2) (t : ℕ) (tys : List (ℕ × ℕ)) (r : ℕ) : Bool :=
  k.s.tchk && k.n == r && k.s.t == t && k.s.tysE == tys

/-- The full Boolean certificate of one fixed-`r` list. -/
def list2SB (L : List (S2 × List ℕ × ℕ)) (W H j e t : ℕ) (tys : List (ℕ × ℕ)) (r : ℕ)
    (ix : List ℕ) : Bool :=
  L.all (fun x => x.1.chk x.2.1 W H x.2.2 e && sh2B x.1 t tys r) && cov2SB L H j ix

theorem cov2S_of_list2SB {L : List (S2 × List ℕ × ℕ)} {W H j e t r : ℕ} {tys : List (ℕ × ℕ)}
    {ix : List ℕ} (h : list2SB L W H j e t tys r ix = true) : Cov2S W H j e t tys r := by
  simp only [list2SB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hL, hc⟩ := h
  have hL' : ∀ x ∈ L, x.1.F x.2.1 W H x.2.2 e ∧ x.1.s.tchk = true ∧ x.1.n = r ∧ x.1.s.t = t ∧
      x.1.s.tysE = tys := fun x hx => by
    obtain ⟨h1, h2⟩ := hL x hx
    simp only [sh2B, Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨x.1.facts h1, h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
  simp only [cov2SB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hc
  obtain ⟨⟨hpos, hN⟩, hq⟩ := hc
  intro q
  have pick : ∀ x ∈ L, x.1.Gd x.2.1 x.2.2 q H → x.1.Gd x.2.1 x.2.2 q (H + j) →
      x.1.costZ x.2.1 q H + x.1.costZ x.2.1 q (H + j) ≤ x.2.2 →
      ∃ (k : S2) (G0 : List ℕ) (sl : ℕ), k.F G0 W H sl e ∧ k.Gd G0 sl q H ∧ k.Gd G0 sl q (H + j) ∧
        #(({H, H + j} : Finset ℕ).filter fun z => k.s.NN + q ≤ z ∧ z - q ∉ G0 ∧
          z < k.s.a + k.s.b + q) ≤ sl ∧
        k.s.tchk = true ∧ k.n = r ∧ k.s.t = t ∧ k.s.tysE = tys := fun x hx g1 g2 hc => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hL' x hx
    exact ⟨x.1, x.2.1, x.2.2, a1, g1, g2,
      (card_pair_filter _ _ _).trans (by simpa only [S2.costZ] using hc), a2, a3, a4, a5⟩
  by_cases hQ : q < H + j + 1
  · obtain ⟨⟨⟨hi, h1⟩, h2⟩, h3⟩ := hq q hQ
    have hx : memAt2 L ix q ∈ L := by unfold memAt2; exact Arm.getD_mem' hi
    have hNx := hN _ hx
    exact pick _ hx ((memAt2 L ix q).1.gd_of_okZ (hL' _ hx).1 hNx h1)
      ((memAt2 L ix q).1.gd_of_okZ (hL' _ hx).1 (by omega) h2) h3
  · have hx : L.getD 0 (⟨⟨0, 0, 0, [], [], [], []⟩, []⟩, [], 0) ∈ L := Arm.getD_mem' hpos
    have hNx := hN _ hx
    have hF := (hL' _ hx).1
    refine pick _ hx ?_ ?_ ?_
    all_goals first
      | (refine (S2.gd_of_okZ _ hF (by omega) ?_)
         simp only [S2.okZ, Bool.or_eq_true, decide_eq_true_eq]; left; omega)
      | (simp only [S2.costZ]; rw [if_neg (by omega), if_neg (by omega)]; omega)

end SevenFifths
